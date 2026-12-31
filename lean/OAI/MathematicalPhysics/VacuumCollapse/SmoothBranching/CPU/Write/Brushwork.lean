module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Quill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Tagged.Tests
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.DriverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonActual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.PolyBudget
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Writing terminal response polynomial

Cr–Cs. First the "nib" (independent of coordinate substitutions),
then "brushwork" — compiling the terminal response for the emission
solver and proving an estimate relative to solver variables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Ultra.UPar

/-!
# Terminal nib

The response polynomial for one waveform row. Sign-adjusted, modulus
factors removed. In particular for slot zero we have symbolically
canceled opposite powers of the phase coordinate from the sent row
and the mask.

The same polynomial is used:

* with actual variables at the writing terminal (replay);
* with Canvas variables (compilation for soft emission).

Inputs include a chart coordinate and a pole variable for the
remaining inverse powers. In the first slot the Tag can be supplied
at a displaced point, with a small difference variable for shifting
back. This will permit agreeing with a red (factored) phase coordinate.

An advantage of this choice of arguments: in the second use,
**all** non-Tag variables will be small. So we can evaluate the
leading test simply at zero.
-/

section
namespace Nib
open Ultra Param Cal Spec Stroke Quill Tagged Low Feas EAlg
open Quad (driverLvl)
open scoped ComplexConjugate

/-- Nib variable names:
* three side coordinates
* Lag value, differential lag, detuning, pole, derivative ratio
* mask chart coordinate
* tag displacement
* trim (adjustment of exterior quadratic)
-/
inductive Tip
  | side (i : Fin 3)
  | lag | dif | det | pole | step
  | chart
  | slide
  | trim
  deriving DecidableEq, Fintype

abbrev Args := Tip → ℝ

def side (x : Args) (j) := x (.side j)

def weight : Hy (Fin 4 → ℕ) := fun i => if i = 0 then depth i + 2 else 0

def shift : Hy (ℝ → (ℕ → ℂ) → ℕ → ℂ) :=
  fun s t j => series steps s (fun n => t (n+j))

def bite : Hy (Fin 4 → Key → Args → (ℕ → ℂ) → ℂ) :=
  fun i r x => sig r (weight i)
    (-Complex.I * x .lag) (x .dif) (x .det) (-Complex.I * x .pole) (-Complex.I * x .step)

/-- Contribution in one channel. -/
def vein [Device] [WriterMap] [Codec] [Cabinet] :
    Hy (ℤ → Lane → Fin 4 → Fld → Chan → Args → (ℕ → ℂ) → ℂ) :=
  fun k l i m c x t =>
    ∑ r ∈ keys cpOrder order, fill i (tile k l i m c r) (x .chart) * bite i r x t

def turn (i : Fin 4) (a : ℂ) : ℂ :=
  if i.val < 2 then a else conj a

section
variable [Device] [WriterMap] [Codec] [Cabinet] [Ink] [Shapes]

def gain : Hy (ℤ → Lane → Fin 4 → ℂ) :=
  fun k l i => if i = 0 then ink k l else 1

def raw : Hy (ℤ → Lane → Fin 4 → Fld → SymIx → P Tip) :=
  fun k l i m c x z =>
    gain k l i * (anchor i)⁻¹ * (1 + (x .trim : ℂ))^2 *
      ∑ s ∈ Taylor.through (Fin 3) order,
        Taylor.powMon s (side x) * vein k l i m (c,s) x (shift (x .slide) (z i))

def marking : Hy (ℤ → Lane → Fin 4 → Fld → SymIx → P Tip) :=
  fun k l i m c x z =>
    turn i (raw k l i m c x (fun j n => turn i (z j n)))
end

lemma stepsStd : Std driverLvl steps := by upar

lemma throughStd : Std driverLvl (Taylor.through (Fin 3) order) :=
  orderStd.map _

lemma weightStd (i : Fin 4) : Std YY (weight i) :=
  (std_depth i).map (fun n => if i=0 then n+2 else 0)

/-! ## Polynomial test -/

section
variable {T : Test driverLvl} {s : Finset (Fin 4)}

lemma good_series {a : TV (ℕ → P Tip)} (r : Tip)
    (ha : ∀ j : Hy ℕ, Std driverLvl j → Good T s 0 (a j)) :
    Good T s 0 (fun x z => series steps (x r) (fun j => a j x z)) := by
  unfold series
  have st := stepsStd.map (fun n => Finset.range (n+1))
  refine Good.sum (st.map Finset.card) (fun j hj =>
    Good.unit_mul (Good.unit_mul (Good.const ?_) ((Good.proj _).pow_unit (fin_std st hj)))
      (ha j (fin_std st hj)))
  simpa only [Rat.cast_inv, Rat.cast_natCast] using
    (Test.ok.ratCast (T := T) ((fin_std st hj).map fun j => ((j.factorial : ℚ)⁻¹)))

lemma good_conv {a b : TV (ℕ → P Tip)}
    (ha : ∀ j : Hy ℕ, Std driverLvl j → Good T ∅ 0 (a j))
    (hb : ∀ j : Hy ℕ, Std driverLvl j → Good T s 0 (b j))
    (n : Hy ℕ) (hn : Std driverLvl n) :
    Good T s 0 (fun x z => conv (fun j => a j x z) (fun j => b j x z) n) := by
  have st := hn.map (fun n => Finset.range (n+1))
  unfold conv
  refine Good.sum (st.map Finset.card) fun j hj => ?_
  have sj := fin_std st hj
  exact ((Good.const (.natCast (hn.map₂ sj Nat.choose))).unit_mul (ha _ sj)).unit_mul
    (hb _ (hn.map₂ sj (·-·)))

lemma good_bite
    (late : ∀ n : Hy ℕ, Std YY n → T.ok 0 (Nat.cast n))
    (i : Fin 4) (r : Hy Key) (hr : Std driverLvl r) :
    Good T {i} 0 (fun x z => bite i r x (shift (x .slide) (z i))) := by
  unfold bite sig
  refine good_conv ?_ ?_ _ (hr.map Prod.fst)
  · intro j hj
    exact Good.unit_mul (((Good.proj _).pow_unit hj).unit_mul
      (Good.const (.natCast (by ustd [hr,hj]))))
      (((Good.const (.neg .I)).unit_mul (Good.proj _)).pow_unit (by ustd [hr,hj]))
  intro n hn
  refine good_conv (fun _ hk => (Good.proj _).pow_unit hk) ?_ n hn
  intro p hp
  refine good_conv ?_ ?_ p hp
  · intro j hj
    exact (((Good.const (.neg .I)).unit_mul (Good.proj _)).pow_unit hj).unit_mul
      (Good.const (late _ ((weightStd i).map₂ (hj.mono (by decide)) Nat.descFactorial)))
  intro j hj
  refine (((Good.const (.neg .I)).unit_mul (Good.proj _)).pow_unit hj).unit_mul ?_
  unfold shift
  exact good_series _ fun n hn => Good.tag i (hn.map₂ hj (·+·))

lemma good_side {v : Hy (Multiset (Fin 3))} (hv : Std driverLvl v) :
    GoodReal T 0 (fun x => Taylor.powMon v (side x)) := by
  simp only [Taylor.powMon_eq_prod, side]
  exact GoodReal.prod_unit (.const _) fun i hi =>
    (GoodReal.proj _).pow_unit ((fin_std (.const _) hi).map₂ hv Multiset.count)

variable [Device] [WriterMap] [Codec] [Cabinet] [Ink] [Shapes]

lemma good_marking (k : TV ℤ) (l : TV Lane) (i : Fin 4) (m : TV Fld)
    (late : ∀ n : Hy ℕ, Std YY n → T.ok 0 (Nat.cast n))
    (hg : T.ok 0 (gain k l i)) (ha : T.ok 0 (anchor i)⁻¹)
    (ht : ∀ (c : Hy Chan), Ev (c ∈ channels) →
      ∀ (r : Hy Key), Std driverLvl r →
      ∀ (n : Hy ℕ), Std driverLvl n →
      T.ok 0 (dot i n (tile k l i m c r)))
    (c : SymIx) : Good T {i} 0 (marking k l i m c) := by
  suffices h : Good T {i} 0 (raw k l i m c) by
    unfold marking turn
    split
    · exact h
    exact h.conj
  unfold raw
  refine Good.unit_mul (((Good.const hg).unit_mul (Good.const ha)).unit_mul
    ((Good.one.add (Good.proj _)).pow_unit (.const 2))) ?_
  refine Good.sum (throughStd.map Finset.card) fun s hs =>
    (good_side (fin_std throughStd hs)).good.unit_mul ?_
  unfold vein fill
  exact Good.sum (keysStd.map Finset.card) fun r hr =>
    (good_series _ (fun n hn => Good.const (ht _
      (hs.mono fun h => Finset.mem_product.mpr ⟨Finset.mem_univ _, h⟩)
      r (fin_std keysStd hr) n hn))).unit_mul (good_bite late i r (fin_std keysStd hr))
end

lemma levels : driverLvl ≤ YY := by decide

section
variable [Device] [Ink] [InkOK] [Scale]
lemma gain_cost {k : Hy ℤ} {l : Hy Lane} (J : Job k l) (i : Fin 4) : Cost 0 (gain k l i) := by
  unfold gain; split
  · exact Cost.of_one ((InkOK.norm J).1.mono level_le_sub)
  exact Cost.const _
end

lemma early [Session] : driverLvl ≤ (plan .low).k :=
  show driverLvl ≤ ReaderLvl from by decide

section
variable [Device] [WriterMap] [Codec] [Cabinet] [Ink] [Shapes]
variable [Built] [Schedule] [Annual] [Pass.Paint] [Meter] [Pilot]
variable [DeviceOK] [WriterOK] [ScheduleOK] [DialAPI] [CabinetOK] [CodecOK]

lemma marking_arc [Scale] {k : Hy ℤ} {l : Hy Lane} (J : Job k l) (i : Fin 4)
    {m : Hy (ℝ → Fld)} (hm : ReadArc m) (c : SymIx) :
    Good (arcTest levels) {i} 0 (marking k l i (arcLift m) c) :=
  good_marking (T := arcTest levels) k l i (arcLift m) (fun _ _ => arc_ok.mpr (APoly.const _))
    (arc_ok.mpr (APoly.const _)) (arc_ok.mpr (APoly.const _))
    (fun c _ r _ n _ => arc_ok.mpr
      ((tile_poly J i c r m hm).map ((dot i n).restrictScalars ℝ))) c

variable [BuiltOK] [ShapesOK] [InkOK] [SpecTheory]

lemma marking_quality [Scale] {k : Hy ℤ} {l : Hy Lane} (J : Job k l) (i : Fin 4)
    {m : Hy Fld} (hm : ReadCost 0 m) (c : SymIx) :
    Quality driverLvl {i} 0 (marking k l i m c) := by
  refine Good.quality (h := J.year.ok) (hl := levels) (good_marking _ _ _ _ ?_ ?_ ?_ ?_ c)
  · exact fun n hn => cost_unit.mpr (Cost.std (hn.map Nat.cast)).bound_one
  · exact cost_unit.mpr (gain_cost J i).bound_one
  · exact cost_unit.mpr (Cost.std ((std_anchor i).map Inv.inv)).bound_one
  · exact fun c hc r hr n hn => cost_unit.mpr
      (dot_cost i (tile_shell J i hm hc hr) (hn.mono levels)).bound_one

variable [Session]
variable [CodecExec] [CabinetExec] [ShapesExec] [RpowAPI]

lemma marking_exec {W : Work} {k : Var ℤ} {b : Hy Bool} {s : Hy ℕ}
    (hk : WriteHere W k b s) {l : Hy Lane} (hl : Ev (l ∈ active))
    (i : Fin 4) {m : Var Fld} (hm : ReadExec .low W (start k) m) (c : SymIx) :
    Good (execTest (plan .low) W early) {i} 0 (marking (execLift k) l i (execLift m) c) := by
  refine good_marking _ _ _ _ (fun n hn => exec_ok.mpr (comp_nat hn))
    ?_ (exec_ok.mpr (comp_inv_anchor i)) ?_ c
  · unfold gain; split
    · exact exec_ok.mpr (InkOK.comp hk hl)
    exact exec_ok.mpr Comp.one_complex
  · exact fun c hc r hr n hn => exec_ok.mpr
      (dot_exec i (k := depth i) (tile_exec hk hl i hm c hr)
        (fun a => tile_shell (hk.job hl a) i (hm.unit a) hc hr) (hn.mono levels))
end

/-! ## At the origin -/

section
variable [UIdx]

lemma shift_zero (t) : shift 0 t = t := by
  funext j; simp [shift, series_zero]

omit [UIdx] in
private lemma conv_center (a b : ℕ → ℂ) (n : ℕ) (ha : ∀ j, j ≠ 0 → a j = 0) :
    conv a b n = a 0 * b n := by
  rw [conv, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))]
  · simp
  · intro j _ hj; rw [ha j hj, mul_zero, zero_mul]

lemma bite_center (i : Fin 4) (r : Key) (t : ℕ → ℂ) :
    bite i r 0 t = if r = 0 then t 0 else 0 := by
  by_cases hr : r = 0
  · rw [ite_eq_left hr, bite, hr, sig_null]
  simp only [bite, sig, Pi.zero_apply, Complex.ofReal_zero, mul_zero, ite_eq_right hr]
  rw [conv_center, conv_center, conv_center]
  · rcases r with ⟨a,b⟩
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun e => hr (Prod.ext ha e)
      simp [zero_pow hb]
    simp [zero_pow ha]
  all_goals intro j hj; simp [zero_pow hj]

variable [Device] [WriterMap] [Codec] [Cabinet]

lemma vein_center (k l i m c t) :
    vein k l i m c 0 t = dot i 0 (tile k l i m c 0) * t 0 := by
  rw [vein, Finset.sum_eq_single_of_mem 0 (zero_mem_keys ..)]
  · simp [bite_center, fill, series_zero]
  · intro r _ hr; simp [bite_center,hr]

variable [Ink] [Shapes]

lemma raw_center (k l i m c z) :
    raw k l i m c 0 z =
      gain k l i * (anchor i)⁻¹ * (dot i 0 (tile k l i m (c,0) 0) * z i 0) := by
  rw [raw, Finset.sum_eq_single_of_mem 0 (by simp [Taylor.mem_through])]
  · simp [Taylor.powMon, vein_center, shift_zero]
  · intro s _ hs
    induction s using Multiset.induction_on with
    | empty => exact False.elim (hs rfl)
    | @cons a r _ => simp [Taylor.powMon, side]
end

/-! ## Signed head -/

def margin : Hy (Lane → Fin 4 → ℝ) :=
  fun l i => (if l.2.isSome ∧ i = 1 then 1.5 else 0.1) * ι

lemma margin_bounds (l : Hy Lane) (i : Fin 4) :
    Ev (0 ≤ margin l i ∧ margin l i ≤ opacity l i + 0.4*ι ∧ margin l i ≤ 2*ι) := by
  filter_upwards [show Ev (0 ≤ ι) by upar] with _ h
  simp only [margin, opacity, black, Bool.and_eq_true, beq_iff_eq]
  split <;> refine ⟨?_, ?_, ?_⟩ <;> linarith only [h]

lemma turn_twice (i : Fin 4) (z : ℂ) : turn i (turn i z) = z := by
  unfold turn; split
  · rfl
  simp

lemma turn_mul (i : Fin 4) (z z' : ℂ) : turn i (z*z') = turn i z * turn i z' := by
  unfold turn; split
  · rfl
  exact map_mul _ _ _

lemma turn_cost [Scale] {a : Hy ℝ} {z : Hy ℂ} (h : Cost a z) (i : Fin 4) :
    Cost a (turn i z) := by
  unfold turn; split
  · exact h
  exact h.conj

lemma turn_diff [Scale] {a : Hy ℝ} {z z' : Hy ℂ} (h : Cost a (z-z')) (i : Fin 4) :
    Cost a (turn i z - turn i z') := by
  unfold turn; split
  · exact h
  exact h.conj.congr (.of_forall (map_sub ..))

section
variable [Device] [WriterMap] [Ink] [Shapes] [Meter] [Pilot]

def lead : Hy (ℤ → Lane → Fin 4 → Fld → SymIx → ℂ) :=
  fun k l i m => paintHead k l (if l.2.isSome then dye k l m else 1) i

lemma turn_lead [UIdx] (k l i m c) :
    turn i (gain k l i * (shade k l i m * pilotAt k l i (c,0))) = lead k l i m c := by
  unfold turn gain shade black pilotAt lead paintHead tagVec
  fin_cases i <;> simp

variable [Codec] [Cabinet] [Built] [Schedule] [Annual] [Pass.Paint]
variable [DeviceOK] [WriterOK] [ScheduleOK] [DialAPI] [CabinetOK] [CodecOK]
variable [BuiltOK] [ShapesOK] [InkOK] [SpecTheory] [PilotOK] [CabinetSense] [ListenAPI]
variable [Scale] {k : Hy ℤ} {l : Hy Lane} (J : Job k l) (i : Fin 4)
variable {m : Hy Fld} (hm : ReadCost (0.4*ι) m) (c : SymIx)
include J hm

lemma center_approx {z : Hy Tags} (hz : Cost 0 (z i 0)) :
    Cost (margin l i) (marking k l i m c 0 z - lead k l i m c * z i 0) := by
  have : Fact Scale.Ok := ⟨J.year.ok⟩
  have hc : Ev ((c,0) ∈ channels) := .of_forall (by simp)
  have shell := tile_shell J i (hm.mono J.year.ok (by upar)) hc (.const 0)
  have h := (tile_lead J i hm hc (.const 0)).mono
    ((margin_bounds l i).mono fun h => h.2.1)
  simp only [marking, raw_center, ← turn_lead]
  conv =>
    arg 2
    ext
    rhs
    arg 2
    rw [← turn_twice i (z i 0)]
  simp only [← turn_mul]
  refine turn_diff ?_ i
  refine (((gain_cost J i).mul_right (Cost.std ((std_anchor i).map Inv.inv))).mul_left
    (h.mul_right (turn_cost hz i))).of_eq ?_
  filter_upwards [shell.fit, anchor_ne i] with _ fit ne
  rw [dot_zero _ fit, impulse, ite_eq_left rfl]
  field_simp

lemma marking_approx {x : Hy Args} (hx : Cost (margin l i) x)
    {z : Hy Tags} (hz : ∀ j : Hy (Fin 4), ∀ n : Hy ℕ, Std driverLvl n → Cost 0 (z j n)) :
    Cost (margin l i) (marking k l i m c x z - lead k l i m c * z i 0) := by
  have : Fact Scale.Ok := ⟨J.year.ok⟩
  refine Cost.tri ?_ (center_approx J i hm c (hz i 0 (.const _)))
  have q := marking_quality J i (hm.mono J.year.ok (by upar)) c
  have hx' := hx.mono ((margin_bounds l i).mono And.left)
  have a := q.stable J.year.ok levels hx'.bound_one
    (Cost.const 0).bound_one (g := margin l i) (by simpa only [sub_zero] using hx.bound)
    0 (t := z) (u := z)
    (fun j _ n hn => ⟨hz j n hn, hz j n hn, Cost.diff_of_eq (.of_forall rfl)⟩)
  simpa only [Finset.sum_singleton, Pi.zero_apply, zero_add] using Cost.of_bound a
end

/-! ## Assigning nib arguments -/

section
variable [Scale] {κ E : Type} [Fintype κ] [NormedAddCommGroup E]
  {r : Hy ℝ} {f : Hy (κ → E)}

lemma cost_fn (hf : Cost r f) (i : Hy κ) : Cost r (f i) :=
  hf.of_norm_le (.of_forall (norm_le_pi_norm ..))

lemma cost_pi [Fact Scale.Ok] [NormedSpace ℝ E]
    (hf : ∀ i : κ, Cost r (f i)) : Cost r f :=
  (Typed.pi (f := fun _ => f) (p := 0) (x := (id (0 : ℝ))) fun i => Typed.const (hf i)).val

lemma cost_dot {x y : Hy (κ → ℝ)} (hx : Cost r x) (hy : Cost 0 y) : Cost r (x ⬝ᵥ y) :=
  Cost.sum (.const _) fun i _ => (cost_fn hx i).mul_right (cost_fn hy i)

lemma cost_harm {x : Hy (V 2)} (hx : Cost r x) (i : Fin 4) : Cost r (Quad.harm x i) := by
  fin_cases i
  · exact Cost.zero
  · exact cost_fn hx 0
  · exact cost_fn hx 1
  · exact Cost.zero
end

def speed : Hy (Fin 4 → ℝ) := fun i => if i = 0 then 3*α else 0.9*δ

lemma speed_std (i : Fin 4) : Std YY (speed i) := by unfold speed; split <;> upar

lemma speed_low (i : Fin 4) : Ev (speed i ≤ 3*α) := by unfold speed; split <;> upar

@[upar_def] def radiusCost : Hy ℝ := 0.86*δ
@[upar_def] def poleCost : Hy ℝ := -(1.1*δ)

variable [Device]

def span : Hy (ℤ → Fin 4 → ℝ) := fun k i => h k ^ speed i

lemma span_pos [UIdx] (k : ℤ) (i : Fin 4) : 0 < span k i :=
  Real.rpow_pos_of_pos (h_pos k) _

lemma span_size [Scale] {k : Hy ℤ} {l : Hy Lane} (J : Job k l) (i : Fin 4) :
    ExactCost (speed i) (span k i) :=
  power J (speed_std i)

def overtone : Hy (ℤ → Fin 4 → V 2 → ℝ) :=
  fun k i ℓ => Hb.sign i * Quad.harm ℓ i / h k ^ (3*α)

variable [Angular]

def tone : Hy (ℤ → Lane → Fin 4 → V 2 → ℝ) :=
  fun k l i ℓ => 1 + (tilt k l ⬝ᵥ ℓ + overtone k i ℓ * h k)

/-- The nib arguments. `u` is the phase; `v` its inverse (possibly
approximate; only needed on slot zero). `s` for sliding the tag;
`t` for trimming the exterior factor. -/
def pack : Hy (ℤ → Lane → Fin 4 → V 2 → V 3 → ℝ → ℝ → ℝ → ℝ → Args) :=
  fun k l i ℓ y u v s t => fun
    | .side j => y j
    | .lag => g k / h k * u
    | .dif => -g k / z k
    | .det => (tone k l i ℓ - 1) / z k
    | .pole => h k / z k * v
    | .step => h k / z k / span k i
    | .chart => if i = 0 then h k ^ σE * v else (h k ^ σF)⁻¹ * u
    | .slide => s
    | .trim => t

section
variable [AngularOK] [Scale] [Fact Scale.Ok] {k : Hy ℤ} {l : Hy Lane} (J : Job k l)
include J

lemma ell_cost {n : Hy Harm} (hn : Ev (n ∈ harmonics k)) : Cost 0 (ell k l n) :=
  (Cost.of_bound ((ell_bound J hn).mono level_le_sub)).mono (by upar)

variable (i : Fin 4) {ℓ : Hy (V 2)} (hℓ : Cost 0 ℓ)
include hℓ

omit [Angular] [AngularOK] in
lemma overtone_cost : Cost (0-3*α) (overtone k i ℓ) :=
  ((Cost.const _).mul_right (cost_harm hℓ i)).div (power J (by upar))

lemma tone_cost : Cost 0.015 (tone k l i ℓ - 1) := by
  simp only [tone, add_sub_cancel_left]
  have a := Cost.of_bound ((tilt_bound J).mono level_le_sub)
  exact ((cost_dot a hℓ).mono (by upar)).add
    (((overtone_cost J i hℓ).mul (wave J).cost).mono (by upar))

lemma tone_unit : Cost 0 (tone k l i ℓ) :=
  (Cost.const 1).of_diff ((tone_cost J i hℓ).mono (by upar))

variable {r : Hy ℝ}

lemma typed_pack {x : Hy (V 4)} {p : Hy ℝ} {y : Hy (V 4 → V 3)} {u v : Hy (V 4 → ℝ)}
    {s t : Hy ℝ} (hr : Ev (r ≤ 2*ι)) (hy : Typed p r y x)
    (hu : Typed p radiusCost u x) (hv : Typed p poleCost v x)
    (hs : Cost r s) (ht : Cost r t) :
    Typed p r (fun a => pack k l i ℓ (y a) (u a) (v a) s t) x := by
  refine Typed.pi ?_
  intro a; cases a <;> simp only [pack]
  · exact hy.apply _
  · exact ((Typed.const ((pitch J).div (wave J)).cost).mul hu).mono_cost (by upar [hr])
  · exact Typed.const ((((pitch J).cost.neg).div (width J)).mono (by upar [hr]))
  · exact Typed.const (((tone_cost J i hℓ).div (width J)).mono (by upar [hr]))
  · exact ((Typed.const ((wave J).div (width J)).cost).mul hv).mono_cost (by upar [hr])
  · exact Typed.const ((((wave J).div (width J)).div (span_size J i)).cost.mono
      (by upar [hr, speed_low i]))
  · split
    · exact ((Typed.const (power J (by upar)).cost).mul hv).mono_cost (by upar [hr])
    · exact ((Typed.const (power J (by upar)).inv.cost).mul hu).mono_cost (by upar [hr])
  · exact Typed.const hs
  · exact Typed.const ht

lemma cost_pack {y : Hy (V 3)} {u v s t : Hy ℝ} (hr : Ev (r ≤ 2*ι))
    (hy : Cost r y) (hu : Cost radiusCost u) (hv : Cost poleCost v)
    (hs : Cost r s) (ht : Cost r t) :
    Cost r (pack k l i ℓ y u v s t) :=
  (typed_pack J i hℓ (x := 0) (p := 0) hr (.const hy) (.const hu) (.const hv) hs ht).val

omit hℓ [AngularOK] in
lemma diff_pack (y : Hy (V 3)) {u u' v v' : Hy ℝ}
    (hu : Cost (1+r) (u-u')) (hv : Cost r (v-v')) :
    Cost r (pack k l i ℓ y u v 0 0 - pack k l i ℓ y u' v' 0 0) := by
  refine cost_pi fun a => ?_
  cases a <;> simp only [Pi.sub_apply, pack, sub_self, ← mul_sub] <;> try exact Cost.zero
  · exact (((pitch J).div (wave J)).cost.mul hu).mono (by upar)
  · exact (((wave J).div (width J)).cost.mul hv).mono (by upar)
  · split <;> simp only [← mul_sub]
    · exact ((power J (by upar)).cost.mul hv).mono (by upar)
    · exact ((power J (by upar)).inv.cost.mul hu).mono (by upar)
end

section
variable [Session] {W : Work}

omit [Device] [Angular] in
lemma speed_power (i : Fin 4) : Power W (speed i) := by
  unfold speed
  split
  · exact .mul .ofNat .alpha
  · exact .mul .dec .delta

variable [DeviceOK] [RpowAPI] {k : Var ℤ}

omit [Angular] in
lemma comp_over (hk : PrintHere W k) {x : Var ℝ} (hx : Comp (plan .low) W x) :
    Comp (plan .low) W (x / h k) := by
  simpa only [Real.rpow_one] using Power.one.divide hk hx

omit [Angular] in
lemma comp_inv (hk : PrintHere W k) {a : Hy ℝ} (ha : Power W a) :
    Comp (plan .low) W (h k ^ a)⁻¹ := by
  simpa only [one_div] using ha.divide hk .one

variable [AngularOK] [AngularExec] {b : Hy Bool} {c : Hy ℕ} (hk : WriteHere W k b c)
variable {l : Hy Lane} (hl : Ev (l ∈ active)) (i : Fin 4)
  {ℓ : Var (V 2)} (hℓ : Comp (plan .low) W ℓ)
include hk hl hℓ

lemma tone_comp : Comp (plan .low) W (tone k l i ℓ) := by
  unfold tone overtone dotProduct
  refine Comp.one.add (.add ?_ (.mul ?_ (h_comp hk.toPrintHere)))
  · exact Comp.sum_univ _ fun j => ((tilt_comp hk hl).app j).mul (hℓ.app j)
  refine (Power.ofNat.mul Power.alpha).divide hk.toPrintHere (.mul ?_ ?_)
  · unfold Hb.sign; split
    · exact Comp.one
    · exact Comp.one.neg
  · fin_cases i
    · exact Comp.zero
    · exact hℓ.app 0
    · exact hℓ.app 1
    · exact Comp.zero

lemma pack_comp {y : Var (V 3)} {u v s t : Var ℝ} (hy : Comp (plan .low) W y)
    (hu : Comp (plan .low) W u) (hv : Comp (plan .low) W v)
    (hs : Comp (plan .low) W s) (ht : Comp (plan .low) W t) :
    Comp (plan .low) W (pack k l i ℓ y u v s t) := by
  have p := hk.toPrintHere
  have gC := Power.pitch.pow p
  have sC := Power.beta.divide p (h_comp p)
  refine Comp.pi_fixed fun a => ?_
  cases a <;> simp only [pack]
  · exact hy.app _
  · exact (comp_over p gC).mul hu
  · exact Power.beta.divide p gC.neg
  · exact Power.beta.divide p ((tone_comp hk hl i hℓ).sub .one)
  · exact sC.mul hv
  · exact (speed_power i).divide p sC
  · split
    · exact (Power.sigE.pow p).mul hv
    · exact (comp_inv p .sigF).mul hu
  · exact hs
  · exact ht
end

/-! ## Physical terminal row

Already incorporate calibrated normalization and the large power
in opposing directions. Define `line` as the planned temporal
signal for one harmonic and page. -/

open Filter Topology
open Micro (cis)
open scoped ContDiff

def reciprocal (i : Fin 4) (u : ℝ) : ℝ := if i = 0 then u⁻¹ else 0

def exactArgs : Hy (ℤ → Lane → Fin 4 → V 2 → V 3 → ℝ → Args) :=
  fun k l i ℓ y u => pack k l i ℓ y u (reciprocal i u) 0 0

structure Region [Scale] (i : Fin 4) (u : Hy ℝ) : Prop where
  radius : Cost radiusCost u
  safe : Ev (i = 0 → u ≠ 0)
  inv : Cost poleCost (reciprocal i u)

def lens : Hy (ℤ → Fin 4 → Spec1 → ℝ → ℕ → ℂ) :=
  fun k i τ u j => Stroke.D (span k i) j τ u

def rhythm : Hy (ℤ → Lane → Fin 4 → V 2 → ℝ → ℂ) :=
  fun k l i ℓ u => cis (tone k l i ℓ * u / h k)

def hem (i : Fin 4) (u : ℝ) : ℂ := if i = 0 then (u : ℂ)^2 else 1

def spike : Hy (ℤ → Fin 4 → ℝ) :=
  fun k i => if i = 0 then ((h k ^ σE)⁻¹) ^ depth i else 1

omit [Angular] in
lemma lens_zero [UIdx] (k i) {τ : Spec1} {u} (e : τ =ᶠ[𝓝 u] fun _ => 0) :
    lens k i τ u = fun _ => 0 := by
  funext j; rw [lens, Stroke.D, e.iteratedDeriv_eq]; simp

lemma bite_eq [UIdx] (k l i ℓ y r) {τ : Spec1} (ht : ContDiff ℝ ∞ τ) (u : ℝ)
    (hu : (i = 0 → u ≠ 0) ∨ (τ =ᶠ[𝓝 u] fun _ => 0)) :
    demod (h k) (z k) (g k) r (row (h k) (tone k l i ℓ) (weight i) τ) u =
      rhythm k l i ℓ u * (u : ℂ)^(weight i) *
      bite i r (exactArgs k l i ℓ y u) (lens k i τ u) := by
  rw [demod_row (h_pos k).ne' (span_pos k i).ne' _ _ _ _ _ ht _
    (-Complex.I * ↑(h k / z k * reciprocal i u))]
  · simp only [rhythm, bite, exactArgs, pack, X, Stroke.lag, step, Complex.ofReal_mul,
      Complex.ofReal_neg, div_eq_mul_inv, Complex.ofReal_inv, mul_assoc]
    rfl
  · rcases hu with hu | hu
    · left
      by_cases e : i = 0
      · exact Or.inr ⟨hu e, by simp [reciprocal, e, step, div_eq_mul_inv, mul_assoc]⟩
      exact Or.inl (ite_eq_right e)
    · right; exact hu

lemma spike_cancel [UIdx] (k l i ℓ y u) (hu : i = (0 : Fin 4) → u ≠ (0 : ℝ))
    {w : Mask} (hw : Fit (depth i) w) :
    w.1 (u / h k ^ sigma i) * spike k i * (u : ℂ)^(weight i) =
      hem i u * chart i w (exactArgs k l i ℓ y u .chart) := by
  simp only [sigma, ap, exactArgs, pack, spike, weight, hem, chart, reciprocal]
  split
  · rename_i h'
    have p : h k ^ σE ≠ 0 := (Real.rpow_pos_of_pos (h_pos k) _).ne'
    rw [show apσ .E = σE by rfl, hw.match_eq _ (div_ne_zero (hu h') p), inv_div,
      pow_add, LinearMap.snd_apply, ← div_eq_mul_inv]
    push_cast
    have := Complex.ofReal_ne_zero.mpr (hu h')
    have := Complex.ofReal_ne_zero.mpr p
    rw [div_pow, inv_pow]
    field_simp
  · rw [show apσ .F = σF by rfl]
    simp [div_eq_mul_inv, mul_comm]

omit [Device] [Angular] in
lemma bite_cost [Scale] [Fact Scale.Ok] (i : Fin 4) {r : Hy Key} (hr : Std driverLvl r)
    {x : Hy Args} (hx : Cost 0 x) (he : Ev (x .slide = 0))
    {a : Hy ℝ} {t : Hy (ℕ → ℂ)} (ht : ∀ n : Hy ℕ, Std driverLvl n → Cost a (t n)) :
    Cost a (bite i r x t) := by
  have ok : Scale.Ok := Fact.out
  have q := (good_bite (T := costTest ok levels)
    (fun n hn => cost_unit.mpr (Cost.std (hn.map Nat.cast)).bound_one) i r hr).quality
  have h := q.eval ok levels hx.bound_one (t := fun _ => t) (fun _ => a)
    (fun _ _ _ hn => ht _ hn)
  simp only [Finset.sum_singleton, zero_add] at h
  exact (Cost.of_bound h).congr (he.mono fun e => by rw [e, shift_zero])

omit [Device] [Angular] in
lemma cis_cost [Scale] (x : Hy ℝ) : Cost 0 (cis x) :=
  (Cost.const (1 : ℝ)).of_norm_eq (.of_forall (by intro; simp [Micro.cis]))

omit [Device] [Angular] in
lemma hem_cost [Scale] (i : Fin 4) {u : Hy ℝ} (hu : Cost 0 u) : Cost 0 (hem i u) := by
  unfold hem; split
  · exact hu.ofReal.pow_zero_cost (.const _)
  · exact Cost.const _

variable [Ink] [Shapes]

def ratioA : Hy (ℤ → Lane → Fin 4 → ℂ) :=
  fun k l i => gain k l i * (anchor i)⁻¹

def line : Hy (ℤ → Lane → Fin 4 → V 2 → ℝ → Spec1 → Spec1) :=
  fun k l i ℓ B τ u => (B * ratioA k l i * spike k i) *
    row (h k) (tone k l i ℓ) (weight i) τ u

lemma line_smooth [UIdx] (k l i ℓ B) {τ : Spec1} (ht : ContDiff ℝ ∞ τ) :
    ContDiff ℝ ∞ (line k l i ℓ B τ) :=
  contDiff_const.mul (row_smooth _ _ _ ht)

omit [Angular] in
lemma ratioA_cost [InkOK] [ShapesOK] [Scale] {k : Hy ℤ} {l : Hy Lane} (J : Job k l) (i) :
    Cost 0 (ratioA k l i) :=
  (gain_cost J i).mul_right (Cost.std ((std_anchor i).map Inv.inv))

lemma mask_hit [UIdx] (k l i ℓ B y u r) {τ : Spec1} (ht : ContDiff ℝ ∞ τ)
    (hu : (i = (0 : Fin 4) → u ≠ 0) ∨ (τ =ᶠ[𝓝 u] fun _ => 0))
    {w : Mask} (hw : Fit (depth i) w) :
    w.1 (u / h k ^ sigma i) *
      demod (h k) (z k) (g k) r (line k l i ℓ B τ) u =
    (B * rhythm k l i ℓ u * hem i u * ratioA k l i) *
      (chart i w (exactArgs k l i ℓ y u .chart) *
        bite i r (exactArgs k l i ℓ y u) (lens k i τ u)) := by
  unfold line
  rw [demod_smul, bite_eq k l i ℓ y r ht u hu]
  rcases hu with hu | hu
  · rw [mul_assoc (_ * hem _ _) _ _, mul_assoc (_ * rhythm ..), mul_left_comm (ratioA ..),
      ← mul_assoc (hem ..), ← spike_cancel k l i ℓ y u hu hw]
    ac_rfl
  · simp [lens_zero k i hu, bite, sig_zero]

variable [WriterMap] [Codec] [Cabinet]

def bandRow : Hy (ℤ → Lane → Fin 4 → V 2 → Fld → Chan → Spec1 → Spec1) :=
  fun k l i ℓ m c τ u =>
    rhythm k l i ℓ u * hem i u * ratioA k l i *
      vein k l i m c (exactArgs k l i ℓ 0 u) (lens k i τ u)

section
variable [Annual] [Pass.Paint] [Pilot] [Built] [Schedule] [Meter] [Scale]
variable [DeviceOK] [WriterOK] [BuiltOK] [ScheduleOK] [DialAPI]
variable [ShapesOK] [CabinetOK] [CodecOK] [SpecTheory] [AngularOK] [InkOK]

lemma strike_line {k : Hy ℤ} {l : Hy Lane} (J : Job k l) (i : Fin 4)
    {ℓ : Hy (V 2)} (hℓ : Cost 0 ℓ) {m : Hy Fld} (hm : ReadCost 0 m)
    {c : Hy Chan} (hc : Ev (c ∈ channels))
    {τ : Hy Spec1} (ht : Ev (ContDiff ℝ ∞ τ)) {u : Hy ℝ}
    (hτ : ∀ n : Hy ℕ, Std driverLvl n → Cost (-18) (lens k i τ u n))
    {B b : Hy ℝ}
    (hu : Ev (¬τ =ᶠ[𝓝 u] fun _ => 0) → Region i u ∧ Cost b B) :
    Cost (10 * (A : ℝ) + b)
      (strike k l i m c (line k l i ℓ B τ) u - B * bandRow k l i ℓ m c τ u) := by
  have : Fact Scale.Ok := ⟨J.year.ok⟩
  simp only [strike, bandRow, ← mul_assoc, vein, Finset.mul_sum]
  refine Cost.sum_diff (keysStd.mono levels) fun r hr => ?_
  have sr := fin_std keysStd hr
  have shell := tile_shell J i hm hc sr
  by_cases dead : Ev (τ =ᶠ[𝓝 u] fun _ => 0)
  · refine Cost.diff_of_eq ?_
    filter_upwards [dead, ht, shell.fit] with _ d h f
    rw [mask_hit k l i ℓ B 0 u r h (Or.inr d) f]
    simp [lens_zero k i d, bite, sig_zero]
  obtain ⟨reg,hB⟩ := hu (ev_not.mpr dead)
  have hx : Cost ι (exactArgs k l i ℓ 0 u) :=
    cost_pack J i hℓ (by upar) Cost.zero reg.radius reg.inv Cost.zero Cost.zero
  have sz : Cost b (B * rhythm k l i ℓ u * hem i u * ratioA k l i) :=
    ((hB.ofReal.mul_right (cis_cost _)).mul_right
      (hem_cost i (reg.radius.mono (by upar)))).mul_right (ratioA_cost J i)
  have err := fill_approx i shell (cost_fn hx .chart)
  have hit := bite_cost i sr (hx.mono (by upar)) (.of_forall rfl) hτ
  refine ((sz.mul (err.mul hit)).mono (by upar)).of_eq ?_
  filter_upwards [reg.safe, ht, shell.fit] with _ ne h f
  rw [mask_hit k l i ℓ B 0 u r h (Or.inl ne) f, sub_mul, mul_sub]
  simp only [mul_assoc]
end

/-! ## Signed replay form -/

/-- One normalized terminal row evaluated at the phase and
scaled side coordinates (patch cutoff not included). -/
def pane : Hy (ℤ → Lane → Fin 4 → V 2 → Fld → Spec1 → V 3 → ℝ → SymIx → ℂ) :=
  fun k l i ℓ m τ y u c =>
    turn i (rhythm k l i ℓ u) * hem i u *
      marking k l i m c (exactArgs k l i ℓ y u) (fun _ => lens k i τ u)

section
omit [Device] [Angular] [Ink] [Shapes] [WriterMap] [Codec] [Cabinet]

lemma turn_cis (i : Fin 4) (x : ℝ) : turn i (cis x) = cis (Hb.sign i * x) := by
  unfold turn Hb.sign; split
  · rw [one_mul]
  · simp [Micro.cis, ← Complex.exp_conj]

lemma turn_hem (i : Fin 4) (u : ℝ) : turn i (hem i u) = hem i u := by
  unfold turn hem
  split
  · rfl
  · split <;> simp

lemma turn_ofReal (i : Fin 4) (x : ℝ) : turn i x = x := by
  unfold turn; split
  · rfl
  · simp

lemma turn_sum {κ : Type*} (i : Fin 4) (s : Finset κ) (f : κ → ℂ) :
    turn i (∑ j ∈ s, f j) = ∑ j ∈ s, turn i (f j) := by
  unfold turn; split
  · rfl
  · exact map_sum _ _ _
end

variable [UIdx]

lemma pane_eq (k l i ℓ m τ y u c)
    (ht : ∀ j, turn i (lens k i τ u j) = lens k i τ u j) :
    pane k l i ℓ m τ y u c =
    turn i (∑ s ∈ Taylor.through (Fin 3) order,
      Taylor.powMon s y * bandRow k l i ℓ m (c,s) τ u) := by
  rw [pane, ← turn_hem, marking, ← turn_mul, ← turn_mul]
  refine congrArg _ ?_
  simp only [raw, exactArgs, pack, ht, Complex.ofReal_zero, add_zero, one_pow, mul_one, shift_zero]
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [mul_left_comm]
  rfl

lemma pane_zero (k l i ℓ m y c) {τ : Spec1} {u} (e : τ =ᶠ[𝓝 u] fun _ => 0) :
    pane k l i ℓ m τ y u c = 0 := by
  rw [pane_eq _ _ _ _ _ _ _ _ _ (by intro j; rw [lens_zero k i e]; unfold turn; simp)]
  simp [bandRow, vein, lens_zero k i e, bite, sig_zero, turn]

/-- Moving the tag argument in the first slot; others unchanged. -/
lemma marking_shift (k l i ℓ m c y u v s t) (Z Z' : Tags) (e : i ≠ 0 → s = 0 ∧ t = 0)
    (hz : Z' i = shift s (Z i)) :
    marking k l i m c (pack k l i ℓ y u v s t) Z =
    (1 + (t : ℂ))^2 * marking k l i m c (pack k l i ℓ y u v 0 0) Z' := by
  by_cases hi : i = 0
  · subst i
    change raw k l 0 m c _ Z = _ * raw k l 0 m c _ Z'
    simp only [raw, hz, pack, Complex.ofReal_zero, add_zero, one_pow, mul_one, shift_zero]
    rw [mul_comm _ ((1 + (t : ℂ))^2), mul_assoc]
    rfl
  obtain ⟨rfl,rfl⟩ := e hi
  simp only [Complex.ofReal_zero, add_zero, one_pow, one_mul]
  simp only [marking, raw, hz, shift_zero]

end Nib
end

/-!
# Brushwork

For Cr–Cs, driver inputs at writing gates, using the compiled
terminal response. Compose with polynomials in driver variables,
converting to scaled side and phase coordinates and allowing a
tag shift. For slot zero the source approximation uses a factored
phase argument T. This necessitates

* a small displacement in the tag argument;
* converting its reciprocal variable by a geometric series;
* a quadratic correction ("trim").

Prove symbolic bounds and execution. Physical comparison will be
with a replay field, using actual program tags.
-/

namespace Brushwork
open Ultra Param Cal Feas Nib Quill Spec Quad Tagged Low Stab EAlg
open Hb (Arm)

section
open scoped FilterAll
/-! ## Coordinates -/

variable [Device]

lemma label_write [UIdx] (k : ℤ) : cal.label (cal.write k) = cal.labelStack k := by
  rw [Calendar.label, Calendar.macroOfCycle, Calendar.stackOfCycle_write]
  rfl

variable [WriterMap]

def socket [Ribbons] : Hy (ℤ → Lane → Fin 4 → Face) :=
  fun k l => inFace (jobGate k l) (cal.write k)

variable [Built]

lemma in_mem [Scale] [WriterOK] {k : Hy ℤ} {l : Hy Lane} (J : Job k l) (i : Fin 4) :
    Ev (.into ⟨jobGate k l, i⟩ ∈ circuit.arms) :=
  J.gate_mem.mono fun hg => by simp [circuit.mem_terms]; exact hg

variable [Cal.Program] [Bench] [Stock] [Colors]

section
variable [ColorsOK]

/-- Side coordinates are just projections on fixed axes.
Include relative time here too. -/
def pick : Hy (Code.Gate → Fin 4 → Fin 3 → Fin 4) :=
  fun g i => Fin.cons 0 (fun j => (ColorsOK.axes.choose (.into ⟨g, i⟩) j).succ)

def transverse : Hy (ℤ → Lane → Fin 4 → V 4 → V 3) :=
  fun k l i X j => (h k ^ σ0)⁻¹ * X (pick (jobGate k l) i j)

lemma transverse_cost [Scale] [Fact Scale.Ok] {k : Hy ℤ} {l : Hy Lane} (J : Job k l)
    (i : Fin 4) {X : Hy (V 4)} {a : Hy ℝ} (hx : Cost a X) :
    Cost (-σ0+a) (transverse k l i X) :=
  cost_pi fun _ => (power J (by upar)).inv.cost.mul (cost_fn hx _)

lemma transverse_typed [Scale] [Fact Scale.Ok] {k : Hy ℤ} {l : Hy Lane} (J : Job k l)
    (i : Fin 4) {X : Hy (V 4)} (hx : Cost σ0 X) :
    Typed σ0 0 (transverse k l i) X := by
  refine Typed.pi fun j => ?_
  obtain ⟨a,ha⟩ := finite_eq (pick (jobGate k l) i j)
  refine (((Typed.const (power J (a := σ0) (by upar)).inv.cost).mul
    ((Typed.id hx).apply a)).mono_cost (by upar)).congr ?_
  exact ha.mono fun e => Filter.Eventually.of_forall fun _ => by simp [transverse,e]

lemma transverse_comp [Session] [DeviceOK] [RpowAPI]
    {W : Work} {k : Var ℤ} {b : Hy Bool} {s : Hy ℕ} (hk : WriteHere W k b s)
    (l : Hy Lane) (i : Fin 4) {X : Var (V 4)} (hx : Comp (plan .low) W X) :
    Comp (plan .low) W (transverse k l i X) :=
  Comp.pi_fixed fun j =>
    ((comp_inv hk.toPrintHere .sig0).mul (hx.app (pick (writeGate b (s,l)) i j))).congr
      ((hk.gate (l := l)).map (fun e => by rw [transverse,e]))
end

variable [Annual]

omit [Built] [Cal.Program] in
lemma jobCanvas_eq [UIdx] (k l) : jobCanvas k l = scene (jobGate k l) (cal.write k) := by
  rw [scene, label_write]; rfl

section
variable [Ribbons] [RibbonsOK] [Scale] [WriterOK] {k : Hy ℤ} {l : Hy Lane}
variable (J : Job k l) (i : Fin 4)
include J

lemma center : Ev ((socket k l i).center = gateMark k l) :=
  filter_all _ => (¡RibbonsOK.timing.center_arm) _ (¡(in_mem J i)) _

lemma phase_mark : Ev ((socket k l i).phase (gateMark k l) = 0) := by
  filter_upwards [center J i, (RibbonsOK.sharp (i := cal.write k) J.write).phase_arm,
    in_mem J i] with _ e h a
  rw [← e]; exact h _ a

lemma side_eq [ColorsOK] :
    Ev (∀ X, (h k ^ σ0)⁻¹ • sideCoord (socket k l i) (gateMark k l + X) =
      transverse k l i X) := by
  filter_upwards [center J i, ColorsOK.axes.choose_spec, RibbonsOK.clean_center,
    RibbonsOK.clean_side] with _ e ax cc cs X
  have sp_add (x y : V 4) : sp (x+y) = sp x + sp y := rfl
  rw [← e, sideCoord, socket, inFace, cc, cs, sp_add, ax, Pi.add_apply, add_sub_cancel_left]
  funext j
  rw [Pi.smul_apply, transverse, pick]
  cases j using Fin.cases <;> rfl

omit [Ribbons] [RibbonsOK] [Cal.Program] in
lemma writing : Ev (jobCanvas k l).write :=
  J.kind.mono fun e => decide_eq_true e

omit J [Scale] [WriterOK] in
lemma canvas_mark : Ev ((jobCanvas k l).mark = gateMark k l) := by
  simp only [jobCanvas_eq]
  exact RibbonsOK.clean_mark.mono fun h => (h _ _).symm

variable [CanvasOK]

omit [RibbonsOK] in
lemma canvas_limited : Canvas.Limited (jobCanvas k l) := by
  simp only [jobCanvas_eq]
  exact (CanvasOK.scene_ok J.write J.gate_mem).limited

omit [RibbonsOK] in
lemma canvas_match : Match (jobCanvas k l).mark ((jobCanvas k l).U i) (socket k l i).phase := by
  simp only [jobCanvas_eq]
  exact (CanvasOK.scene_ok J.write J.gate_mem).actual i

lemma U_zero : Ev ((jobCanvas k l).U i 0 = 0) := by
  filter_upwards [(canvas_match J i).exactAt, canvas_mark (k := k) (l := l),
    phase_mark J i] with _ e a b
  have g := norm_le_jnorm _ _ _ |>.trans_eq e
  simpa [a,b] using g

variable {X : Hy (V 4)}

lemma U_close (hx : Cost radiusCost X) :
    Cost (200 * (A : ℝ)) ((jobCanvas k l).U i X - (socket k l i).phase (gateMark k l + X)) := by
  have : Fact Scale.Ok := ⟨J.year.ok⟩
  have g := (canvas_match J i).gap X ((hx.mono (by upar)).bound)
  exact (Cost.of_bound g.val).congr ((canvas_mark (k := k) (l := l)).mono
    (congrArg fun m => _ - (socket k l i).phase (m + X)))

lemma U_cost (hx : Cost radiusCost X) : Cost radiusCost ((jobCanvas k l).U i X) := by
  have : Fact Scale.Ok := ⟨J.year.ok⟩
  have pb : PolyBound YY sub ((jobCanvas k l).U i) 1 :=
    PolyBound.of_coeff sub_powers (by upar)
      (.of_forall ((canvas_shape ..).U i))
      fun s _ => ((canvas_limited J).U i s).mono level_le_sub
  exact (pb.lip_zero (U_zero J i) (hx.mono (by upar)).bound_one).trans hx.bound

omit [RibbonsOK] in
lemma B_cost (hx : Cost radiusCost X) : Cost 0 ((jobCanvas k l).B X) := by
  have : Fact Scale.Ok := ⟨J.year.ok⟩
  have pb : PolyBound YY sub (jobCanvas k l).B 1 :=
    PolyBound.of_coeff sub_powers (by upar)
      (.of_forall ((canvas_shape ..).B))
      fun s _ => ((canvas_limited J).B s).mono level_le_sub
  exact Cost.of_one (pb.val (hx.mono (by upar)).bound_one)
end

lemma canvas_comp [Ribbons] [Session] [WriterOK] [AnnualExec] [CanvasOK]
    {W : Work} {k : Var ℤ} {b : Hy Bool} {s : Hy ℕ} (hk : WriteHere W k b s)
    {l : Hy Lane} (hl : Ev (l ∈ active)) {X : Var (V 4)} (hx : Comp (plan .low) W X)
    (i : Fin 4) :
    Comp (plan .low) W ((jobCanvas k l).U i X) ∧ Comp (plan .low) W ((jobCanvas k l).B X) := by
  have hg : Ev (writeGate b (s,l) ∈ circuit.gates) :=
    filter_all _ => (¡WriterOK.valid).mem _ (¡(hk.mem_pen hl))
  have ft : Trial.Feasible .low W (actual (cal.label (cal.write k))) := by
    simp only [label_write]
    exact AnnualExec.feasible hk.plate fun e => by cases e
  have g := CanvasOK.comp hg ft hx
  have e : Here W (scene (writeGate b (s,l)) (cal.write k) = jobCanvas k l) :=
    (hk.gate (l := l)).map fun e => by rw [jobCanvas_eq,e]
  exact ⟨(g.U i).congr (e.map fun e => by rw [e]), g.B.congr (e.map fun e => by rw [e])⟩
end

/-! ## Substitution -/
section
abbrev Sheet := Quad.Vars → ℝ

def angle (x : Sheet) : V 2 := fun j => x (.angle j)

/-- Reciprocal of `T - d`, via geometric expansion with
formal input `r` for the reciprocal of `T`. -/
def well : Hy (Fin 4 → ℝ → ℝ → ℝ) :=
  fun i d r => if i = 0 then r * ∑ j ∈ Finset.range (steps+1), (d*r)^j else 0

lemma well_cost [Scale] [Fact Scale.Ok] (i : Fin 4) {d r : Hy ℝ}
    (hd : Cost 0.06 d) (hr : Cost poleCost r) :
    Cost poleCost (well i d r) := by
  unfold well
  split
  · have st : Std YY (Finset.range (steps+1)) :=
      (stepsStd.mono levels).map (fun n => Finset.range (n+1))
    exact hr.mul_right (Cost.sum st fun j hj =>
      ((hd.mul hr).mono (by upar)).pow_zero_cost (Stroke.fin_std st hj))
  · exact Cost.zero

lemma well_comp [Session] (i : Fin 4) {W : Work} {d r : Var ℝ}
    (hd : Comp (plan .low) W d) (hr : Comp (plan .low) W r) :
    Comp (plan .low) W (well i d r) := by
  unfold well
  split
  · have st := (stepsStd.mono early).map (fun n => Finset.range (n+1))
    exact hr.mul (Comp.sum_std _ ((st.map Finset.card).mono (plan .low).early.le) _
      fun j hj => (hd.mul hr).pow_std (Stroke.fin_std st hj))
  · exact Comp.zero

@[upar_def] def stretch : Hy ℕ := (1 + quadOrder) + 1
@[upar_def] def boardDegree : Hy ℕ := (1 + steps * stretch) + stretch

open SmoothBranching.Taylor

lemma well_poly [UIdx] (i : Fin 4) {d r : Sheet → ℝ}
    (hd : IsPoly (1 + quadOrder) d) (hr : IsPoly 1 r) :
    IsPoly (1 + steps * stretch) (fun x => well i (d x) (r x)) := by
  unfold well; split
  · refine hr.mul (IsPoly.sum fun j hj => ((hd.mul hr).pow j).mono ?_)
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  · exact .zero

private lemma cmul {n} {f : Sheet → ℝ} (a : IsPoly n f) (x : ℝ) :
    IsPoly n (fun y => x * f y) :=
  a.const_smul x

private lemma mulc {n} {f : Sheet → ℝ} (a : IsPoly n f) (x : ℝ) :
    IsPoly n (fun y => f y * x) := by
  simp only [mul_comm _ x]
  exact cmul a _

private lemma divide {n} {f : Sheet → ℝ} (a : IsPoly n f) (x : ℝ) :
    IsPoly n (fun y => f y / x) := by
  simp only [div_eq_mul_inv]; exact mulc a _

variable [Device]

def coords : Hy (ℤ → Sheet → V 4) :=
  fun k x j => h k ^ radiusCost * x (.x j)

def invCoord : Hy (ℤ → Sheet → ℝ) :=
  fun k x => x .recip / h k ^ (1.1*δ)

lemma coords_poly [UIdx] (k : ℤ) : IsPoly 1 (coords k) :=
  IsPoly.pi fun _ => cmul (.proj _) _

lemma tone_poly [Angular] [UIdx] (k l i) : IsPoly 1 (fun x => tone k l i (angle x)) := by
  unfold tone dotProduct overtone
  refine (IsPoly.const _).add ((IsPoly.sum fun _ _ => cmul (.proj _) _).add
    (mulc (divide (cmul ?_ _) _) _))
  fin_cases i
  · exact .zero
  · exact .proj (Quad.Vars.angle 0)
  · exact .proj (Quad.Vars.angle 1)
  · exact .zero

variable [WriterMap] [Built] [Cal.Program] [Bench] [Stock] [Colors] [Annual]

def dip : Hy (ℤ → Lane → Fin 4 → V 4 → ℝ → ℝ) :=
  fun k l i X v => if i = 0 then v * (jobCanvas k l).B X else 0

def gap : Hy (ℤ → Lane → Fin 4 → Sheet → ℝ) :=
  fun k l i x => dip k l i (coords k x) (h k ^ (0.06:ℝ) * x .v)

variable [Angular] [ColorsOK]

/-- The adjusted nib arguments. `X` is relative, `d` a gap
(T minus U for slot zero; otherwise 0) and `r` a reciprocal. -/
def bend : Hy (ℤ → Lane → Fin 4 → V 4 → V 2 → ℝ → ℝ → Args) :=
  fun k l i X ℓ d r => pack k l i ℓ (transverse k l i X)
    ((jobCanvas k l).U i X) (well i d r)
    (-d / span k i) (-(d*r))

def taper : Hy (ℤ → Lane → Fin 4 → Sheet → Args) :=
  fun k l i x => bend k l i (coords k x) (angle x) (gap k l i x) (invCoord k x)

lemma taper_poly [UIdx] (k l i) : IsPoly boardDegree (taper k l i) := by
  have sh : (jobCanvas k l).Shape := canvas_shape ..
  have hook {f : V 4 → ℝ} (hf : IsPoly quadOrder f) :
      IsPoly quadOrder (fun x => f (coords k x)) := by
    simpa only [mul_one] using hf.comp (coords_poly k)
  have d : IsPoly (1 + quadOrder) (gap k l i) := by
    unfold gap dip; split
    · exact (cmul (.proj _) _).mul (hook sh.B)
    · exact .zero
  have r : IsPoly 1 (invCoord k) := divide (.proj _) _
  have v := (well_poly i d r).mono (Nat.le_add_right _ stretch)
  have db : 1+quadOrder ≤ boardDegree :=
    (Nat.le_add_right _ 1).trans (Nat.le_add_left ..)
  have low := (Nat.le_add_right _ _).trans db
  have u := (hook (sh.U i)).mono ((Nat.le_add_left _ _).trans db)
  refine IsPoly.pi fun a => ?_
  cases a <;> simp only [taper, bend, Nib.pack]
  · exact (cmul ((coords_poly k).apply _) _).mono low
  · exact cmul u _
  · exact IsPoly.const _
  · exact (divide ((tone_poly k l i).sub (.const _)) _).mono low
  · exact cmul v _
  · exact IsPoly.const _
  · split
    · exact cmul v _
    · exact cmul u _
  · exact (divide d.neg _).mono db
  · exact (d.mul r).neg.mono (Nat.le_add_left ..)

lemma taper_actual [UIdx] (k l i X ℓ) (hw : (jobCanvas k l).write) :
    taper k l i ((jobCanvas k l).vars (h k) ℓ X) =
    bend k l i X ℓ (dip k l i X ((jobCanvas k l).V X)) ((jobCanvas k l).T X)⁻¹ := by
  have p (a) : h k ^ (a : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (h_pos k) _).ne'
  have g : coords k ((jobCanvas k l).vars (h k) ℓ X) = X := by
    funext j
    simp [coords, radiusCost, Canvas.vars, Canvas.spread, hw, mul_div_cancel₀, p]
  rw [taper, gap, g, invCoord]
  simp only [Canvas.vars, hw, ↓reduceIte, mul_div_cancel₀ _ (p _)]
  rw [div_right_comm, div_self (p _), one_div]
  rfl

section
variable [Ribbons] [WriterOK] [CanvasOK] [AngularOK]

section
variable [Scale] {k : Hy ℤ} {l : Hy Lane} (J : Job k l) (i : Fin 4)
include J

omit [Angular] [AngularOK] [ColorsOK] in
lemma dip_cost {X : Hy (V 4)} (hx : Cost radiusCost X) {v : Hy ℝ} (hv : Cost 0.06 v) :
    Cost 0.06 (dip k l i X v) := by
  unfold dip; split
  · exact hv.mul_right (B_cost J hx)
  · exact Cost.zero

lemma taper_cost [RibbonsOK] {x : Hy Sheet} (hx : Cost 0 x) :
    Cost (2*ι) (taper k l i x) := by
  have : Fact Scale.Ok := ⟨J.year.ok⟩
  have xC : Cost radiusCost (coords k x) :=
    cost_pi fun _ => (power J (by upar)).cost.mul_right (cost_fn hx _)
  have d : Cost 0.06 (gap k l i x) :=
    dip_cost J i xC ((power J (.const _)).cost.mul_right (cost_fn hx _))
  have r : Cost poleCost (invCoord k x) :=
    ((cost_fn hx _).div (power J (by upar))).mono (by upar)
  exact cost_pack J i (cost_pi fun _ => cost_fn hx _) (.of_forall le_rfl)
    ((transverse_cost J i xC).mono (by upar)) (U_cost J i xC) (well_cost i d r)
    ((d.neg.div (span_size J i)).mono (by upar [speed_low i])) ((d.mul r).neg.mono (by upar))
end

variable [DeviceOK] [RpowAPI] [AnnualExec] [AngularExec]

lemma taper_comp [Session] {W : Work} {k : Var ℤ} {b : Hy Bool} {s : Hy ℕ}
    (hk : WriteHere W k b s) {l : Hy Lane} (hl : Ev (l ∈ active))
    (i : Fin 4) {x : Var Sheet} (hx : Comp (plan .low) W x) :
    Comp (plan .low) W (taper k l i x) := by
  have p := hk.toPrintHere
  have xC : Comp (plan .low) W (coords k x) := Comp.pi_fixed fun _ =>
    ((Power.dec.mul .delta).pow p).mul (hx.app _)
  obtain ⟨uC,bC⟩ := canvas_comp hk hl xC i
  have d : Comp (plan .low) W (gap k l i x) := by
    unfold gap dip; split
    · exact ((Power.dec.pow p).mul (hx.app _)).mul bC
    · exact Comp.zero
  have r : Comp (plan .low) W (invCoord k x) :=
    (Power.dec.mul .delta).divide p (hx.app _)
  exact pack_comp hk hl i (.pi_fixed fun _ => hx.app _)
    (transverse_comp hk l i xC) uC (well_comp i d r)
    ((speed_power i).divide p d.neg) (d.mul r).neg
end

/-! ## Brushes -/

variable [Codec] [Cabinet] [Ink] [Shapes]

def bendMap : Hy (ℤ → Lane → Fin 4 → Tagged.P Tip →ₗ[ℝ] Quad.P) :=
  fun k l i => {
    toFun := fun p x => p (taper k l i x)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def draft : Hy (ℤ → Lane → Fld → Fin 4 → Cell) :=
  fun k l m i c => bendMap k l i (marking k l i m c)

@[instance_reducible]
def makeBrushes : Brushes := ⟨draft⟩

variable [Schedule] [Pass.Paint] [Meter] [Pilot] [DeviceOK] [WriterOK] [ScheduleOK]
variable [DialAPI] [CabinetOK] [CodecOK]

lemma poly [Scale] {k : Hy ℤ} {l : Hy Lane} (J : Job k l) : ReadPoly (draft k l) := by
  intro m hm
  refine APoly.pi fun i => APoly.pi fun c => ?_
  obtain ⟨i', hi⟩ := finite_eq i
  obtain ⟨c', hc⟩ := finite_eq c
  have p : APoly (fun t => marking k l i' (m t) c') :=
    (marking_arc J i' hm c').aPoly
  refine (p.map (bendMap k l i')).congr fun _ _ => ?_
  filter_upwards [hi, hc] with _ hi hc
  rw [hi, hc]
  rfl

variable [BuiltOK] [ShapesOK] [InkOK] [SpecTheory] [Ribbons] [CanvasOK] [AngularOK]

section
variable [RibbonsOK]

lemma quality [Scale] {k : Hy ℤ} {l : Hy Lane} (J : Job k l)
    {m : Hy Fld} (hm : ReadCost 0 m) (i : Fin 4) (c : SymIx) :
    Quality driverLvl {i} 0 (draft k l m i c) := by
  have : Fact Scale.Ok := ⟨J.year.ok⟩
  have q := marking_quality J i hm c
  constructor
  · obtain ⟨d, hd, e⟩ := q.1
    have bd : Std driverLvl boardDegree := by upar
    exact ⟨_, hd.map₂ bd (fun x y => max x (x * y)), e.mono fun h => h.comp (taper_poly ..)⟩
  · exact fun hx ht => q.2 (((taper_cost J i (.of_one hx)).mono (by upar)).bound_one) ht

theorem makeBrushesOK [PilotOK] [CabinetSense] [ListenAPI] :
    @BrushesOK _ _ _ _ _ _ makeBrushes := by
  let := makeBrushes
  refine ⟨fun J => quality J, fun J => poly J, ?_⟩
  intros _ k l J m hm i c _
  change Quality driverLvl {i} (margin l i)
    (draft k l m i c - fun _ z => Nib.lead k l i m c * z i 0)
  have : Fact Scale.Ok := ⟨J.year.ok⟩
  constructor
  · obtain ⟨d, hd, e⟩ := (quality J (hm.mono J.year.ok (by upar)) i c).1
    refine ⟨_, hd.map (·+1), e.mono fun h => (h.mono (Nat.le_succ _)).sub ?_⟩
    simpa only [Finset.empty_union] using
      (Shape.const (d := d) (Nib.lead k l i m c)).mul (Shape.tag i 0) (by simp)
  · intro x z hx hz
    exact marking_approx J i hm c
      ((taper_cost J i (.of_one hx)).mono ((margin_bounds l i).mono fun h => h.2.2))
      (fun j n hn => .of_one (hz j n hn))
end

theorem makeBrushesExec [CodecExec] [CabinetExec] [ShapesExec] [RpowAPI] [AnnualExec] [AngularExec] :
    @BrushesExec _ makeBrushes := by
  let := makeBrushes
  constructor
  intro _ W k b s hk l hl m hm i c x t hx ht
  exact (marking_exec hk hl i hm c).runsP (taper_comp hk hl i hx) ht

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Write.Brushwork.makeBrushes
  SmoothBranching.CPU.Write.Brushwork.makeBrushesOK SmoothBranching.CPU.Write.Brushwork.makeBrushesExec
end

/-! ## Two displacement estimates -/

open Micro (cis)
open scoped ContDiff

section
variable [Device]

lemma slid [UIdx] (k i) {τ : Spec1} (ht : ContDiff ℝ ∞ τ) (u t : ℝ) (j n : ℕ) :
    ∃ v, ‖lens k i τ u j -
      series n (↑((u-t) / span k i)) (fun m => lens k i τ t (m+j))‖ ≤
      |(u-t) / span k i|^(n+1) * ‖lens k i τ v (n+1+j)‖ := by
  let f := fun x => τ (span k i * x)
  have e m x : iteratedDeriv m f x = lens k i τ (span k i * x) m := by
    rw [lens, Stroke.D]
    unfold f
    rw [iteratedDeriv_comp_const_smul (ht.of_le (WithTop.coe_le_coe.mpr le_top))]
    simp only [Complex.real_smul, Complex.ofReal_pow]
  have h (j : ℕ) : ContDiff ℝ ∞ (iteratedDeriv j f) := by
    induction j with
    | zero =>
      rw [iteratedDeriv_zero]
      exact ht.comp (contDiff_const.mul contDiff_id)
    | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv'
  obtain ⟨v, -, g⟩ := remainder (h j) n (t / span k i) (u / span k i)
  have add (m) : iteratedDeriv m (iteratedDeriv j f) = iteratedDeriv (m+j) f := by
    simp_rw [iteratedDeriv_eq_iterate]
    exact (Function.iterate_add_apply ..).symm
  simp only [add, e, mul_div_cancel₀ _ (span_pos k i).ne', ← sub_div] at g
  exact ⟨_,g⟩

structure TagOK [Scale] (k : Hy ℤ) (i : Fin 4) (τ : Hy Spec1) : Prop where
  smooth : Ev (ContDiff ℝ ∞ τ)
  cost (u : Hy ℝ) (n : Hy ℕ) : Std driverLvl n → Cost (-18) (lens k i τ u n)

variable [Scale] [Fact Scale.Ok] {k : Hy ℤ} {i : Fin 4} {τ : Hy Spec1}

lemma TagOK.bridge (q : TagOK k i τ) {u t a : Hy ℝ}
    (h : Cost a ((u-t) / span k i))
    {j n : Hy ℕ} (hj : Std driverLvl j) (hn : Std driverLvl n) :
    Cost (a * ↑(n+1 : ℕ) + -18) (lens k i τ u j -
      series n (↑((u-t) / span k i)) (fun m => lens k i τ t (m+j))) := by
  obtain ⟨v,e⟩ := ev_exists.mp (q.smooth.mono fun g => slid k i g u t j n)
  have hn' := hn.map (·+1)
  exact ((h.abs.pow (hn'.mono levels)).mul
    (q.cost v _ (hn'.map₂ hj (·+·))).norm).of_le e

lemma TagOK.shift (q : TagOK k i τ) {l : Hy Lane} (J : Job k l)
    {u t u' d : Hy ℝ} (hu : Cost (200 * (A : ℝ)) (u'-u))
    (hd : Cost 0.06 d) (ht : Ev (t = u + d)) {j : Hy ℕ} (hj : Std driverLvl j) :
    Cost (100 * (A : ℝ)) (lens k i τ u' j -
      Nib.shift (-d / span k i) (lens k i τ t) j) := by
  have hsmall : Cost 0.05 ((u-t) / span k i) :=
    ((hd.neg.of_eq (ht.mono fun e => by rw [e, sub_add_eq_sub_sub, sub_self, zero_sub])).div
      (span_size J i)).mono (by upar [speed_low i])
  refine Cost.tri (y := lens k i τ u j) ?_ ?_
  · refine ((q.bridge (hu.div (span_size J i)) hj (.const 0)).mono
      (by upar [speed_low i])).of_eq ?_
    exact .of_forall (by intro; simp [series])
  · refine ((q.bridge hsmall hj stepsStd).mono (by upar)).congr (ht.mono ?_)
    intro _ e
    rw [e, Nib.shift, sub_add_eq_sub_sub, sub_self, zero_sub]
end

section
open scoped Ultra.Grow
variable [Scale] [Fact Scale.Ok] {d r u u' : Hy ℝ}

lemma pole_reciprocal (h : hh ^ (1.1*δ) ≲[sub] u) :
    Cost poleCost u⁻¹ ∧ Ev (u ≠ 0) := by
  have h0 := h.nz ((Fact.out : Scale.Ok).rpow_pos _ |>.mono fun p => p.ne')
  refine ⟨Cost.of_real ?_, h0⟩
  unfold poleCost
  ugrow [h,h0,(Fact.out : Scale.Ok).pos]

lemma inverse_of_residual {v : Hy ℝ} (hv : Cost poleCost v)
    (e : Cost (110 * (A : ℝ)) (1 - u*v)) :
    Cost (100 * (A : ℝ)) (u⁻¹ - v) := by
  have h : Ev (1/2 < u*v) :=
    (e.lt (.const (by norm_num : (0:ℝ)<1/2)) (by upar) (by upar) (by upar)).mono
      fun g => by linarith only [g]
  have g : Cost 0 (u*v)⁻¹ := (Cost.const (2:ℝ)).of_le (h.mono fun p => by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos_of_pos (by linarith only [p]))]
    exact (inv_le_comm₀ (by linarith only [p]) (by norm_num)).mpr (by linarith only [p]))
  refine (((e.mul hv).mul_right g).mono (by upar)).of_eq (h.mono ?_)
  intro _ p
  have ne : u*v ≠ 0 := by linarith only [p]
  obtain ⟨_,_⟩ := mul_ne_zero_iff.mp ne
  field_simp

lemma reciprocal_close (i : Fin 4) (hd : Cost 0.06 d) (hr : Cost poleCost r)
    (hu : Cost (200 * (A : ℝ)) (u'-u))
    (ht : Ev (i = 0 → (u+d)*r = 1)) :
    Cost (100 * (A : ℝ)) (reciprocal i u' - well i d r) := by
  have v := well_cost i hd hr
  unfold reciprocal
  split
  · rename_i e
    apply inverse_of_residual v
    refine Cost.tri (y := u * well i d r) ?_ ?_
    · refine (((hd.mul hr).pow (n := steps+1) (by upar)).mono (by upar)).of_eq (ht.mono ?_)
      intro _ ht
      have f : u*r = 1-d*r := by rw [← ht e, add_mul, add_sub_cancel_right]
      rw [well, ite_eq_left e, ← mul_assoc, f, mul_neg_geom_sum, sub_sub_cancel]
    · exact ((hu.symm.mul v).mono (by upar)).congr (.of_forall (sub_mul ..))
  · exact Cost.diff_of_eq (.of_forall (ite_eq_right ‹i ≠ 0›).symm)
end

lemma hem_diff [Scale] [Fact Scale.Ok] (i : Fin 4) {u u' : Hy ℝ} (hu : Cost 0 u)
    (e : Cost (200 * (A : ℝ)) (u'-u)) :
    Cost (200 * (A : ℝ)) (hem i u' - hem i u) := by
  have h := hu.of_diff (e.mono (by upar))
  have d := e.ofReal.congr (.of_forall (Complex.ofReal_sub ..))
  unfold hem; split
  · simp only [sq]; exact Cost.mul_diff h.ofReal hu.ofReal d d
  · exact Cost.diff_of_eq (.of_forall rfl)

variable [Device] [Angular]

lemma rhythm_diff [Scale] [Fact Scale.Ok] [AngularOK]
    {k : Hy ℤ} {l : Hy Lane} (J : Job k l) (i : Fin 4)
    {ℓ : Hy (V 2)} (hℓ : Cost 0 ℓ)
    {u u' : Hy ℝ} (e : Cost (200 * (A : ℝ)) (u'-u)) :
    Cost (100 * (A : ℝ)) (rhythm k l i ℓ u' - rhythm k l i ℓ u) :=
  ((((tone_unit J i hℓ).mul_left e).div (wave J)).abs.mono (by upar)).of_le
    (.of_forall (by intro; rw [mul_sub, sub_div]; exact Micro.norm_cis_sub_le ..))

/-! ## The comparison -/

variable [WriterMap] [Codec] [Cabinet] [Shapes] [Ink]

/-- Physical formula, but with adjusted pole input and shifted tag. -/
def veiled : Hy (ℤ → Lane → Fin 4 → V 2 → Fld → SymIx →
    V 3 → ℝ → ℝ → ℝ → Tags → ℂ) :=
  fun k l i ℓ m c y u d r Z =>
    turn i (rhythm k l i ℓ u) * hem i u *
      marking k l i m c (Nib.pack k l i ℓ y u (well i d r) 0 0)
        (fun _ => Nib.shift (-d / span k i) (Z i))

section
variable [Scale] [Fact Scale.Ok] [AngularOK]
variable {k : Hy ℤ} {l : Hy Lane} (J : Job k l) (i : Fin 4)
include J

lemma pane_veiled {ℓ : Hy (V 2)} (hℓ : Cost 0 ℓ)
    {m : Hy Fld} (c : SymIx) (q : Quality driverLvl {i} 0 (marking k l i m c))
    {τ : Hy Spec1} (ht : TagOK k i τ)
    {y : Hy (V 3)} {u u' d r : Hy ℝ} {Z : Hy Tags} (hy : Cost 0 y)
    (hu : Cost radiusCost u) (e : Cost (200 * (A : ℝ)) (u'-u))
    (hd : Cost 0.06 d) (hr : Cost poleCost r) (he : Ev (i = 0 → (u+d)*r = 1))
    (hz : Ev (Z i = lens k i τ (u+d))) :
    Cost (80 * (A : ℝ)) (pane k l i ℓ m τ y u' c - veiled k l i ℓ m c y u d r Z) := by
  let x : Hy Args := exactArgs k l i ℓ y u'
  let z : Hy Args := Nib.pack k l i ℓ y u (well i d r) 0 0
  let t : Hy Tags := fun _ => lens k i τ u'
  let s : Hy Tags := fun _ => Nib.shift (-d / span k i) (Z i)
  have xz : Cost (100 * (A : ℝ)) (x-z) :=
    diff_pack J i y (e.mono (by upar)) (reciprocal_close i hd hr e he)
  have zC : Cost 0 z :=
    cost_pack J i hℓ (by upar) hy hu (well_cost i hd hr) Cost.zero Cost.zero
  have xC : Cost 0 x := zC.of_diff (xz.mono (by upar))

  have amp : Cost (-18) (marking k l i m c x t) := by
    have g := q.eval J.year.ok levels xC.bound_one (t := t) (fun _ => -18)
      (fun _ _ n hn => ht.cost u' n hn)
    simpa only [Finset.sum_singleton, zero_add] using Cost.of_bound g
  have ampDiff : Cost (80 * (A : ℝ)) (marking k l i m c x t - marking k l i m c z s) := by
    refine (Cost.of_bound (q.stable J.year.ok levels xC.bound_one zC.bound_one xz.bound
      (fun _ => -18) ?_)).mono ?_
    · intro j _ n hn
      have c' : Cost (-18) (t j n) := ht.cost u' n hn
      have d' : Cost (100 * (A : ℝ)) (t j n - s j n) :=
        (ht.shift J e hd (.of_forall rfl) hn).of_eq (hz.mono fun g => by dsimp [t,s]; rw [g])
      exact ⟨c', c'.of_diff (d'.symm.mono (by upar)), d'.mono (by upar)⟩
    · simp only [Finset.sum_singleton]; upar

  have uu : Cost 0 u := hu.mono (by upar)
  have front (u : Hy ℝ) : Cost 0 (turn i (rhythm k l i ℓ u)) := turn_cost (cis_cost _) i
  have diff := Cost.mul_diff (front u') (hem_cost i uu)
    (turn_diff (rhythm_diff J i hℓ e) i) ((hem_diff i uu e).mono (by upar))
  refine (((diff.mul amp).mono ?_).add
    (((front u).mul_right (hem_cost i uu)).mul_left ampDiff)).congr (.of_forall ?_)
  · upar
  · intro
    rw [sub_mul, mul_sub, sub_add_sub_cancel]
    rfl
end

omit [WriterMap] [Codec] [Cabinet] [Shapes] [Ink] in
lemma carrier_eq [UIdx] (w : Canvas) (k l i ℓ X) :
    cis (w.carrier (h k) (tilt k l) ℓ i X) = turn i (rhythm k l i ℓ (w.U i X)) := by
  rw [Canvas.carrier, rhythm, turn_cis, tone, overtone]
  apply congrArg
  have p := h_pos k
  have := Real.rpow_pos_of_pos p (3 * α)
  field_simp
  unfold Hb.sign
  split <;> ring

lemma veiled_eq [UIdx] (k l i ℓ m c y u d T Z)
    (hd : i ≠ 0 → d = 0) (ht : i = 0 → T = u + d) (hne : T ≠ 0) :
    turn i (rhythm k l i ℓ u) * hem i T *
      marking k l i m c
        (Nib.pack k l i ℓ y u (well i d T⁻¹) (-d / span k i) (-(d*T⁻¹))) Z =
    veiled k l i ℓ m c y u d T⁻¹ Z := by
  have e : hem i T * (1 + ↑(-(d*T⁻¹)))^2 = hem i u := by
    unfold hem; split
    · rename_i g
      rw [← mul_pow]
      apply congrArg (· ^ 2)
      norm_cast
      have : u = T - d := by rw [ht g]; simp
      rw [this, sub_eq_add_neg]; field_simp
    · simp [hd ‹_›]
  rw [marking_shift _ _ _ _ _ _ _ _ _ _ _ Z (fun _ => _) (fun g => by simp [hd g]) rfl,
    ← mul_assoc, mul_assoc _ (hem i T), e, veiled]

variable [Built] [Cal.Program] [Bench] [Stock] [Colors] [Annual] [ColorsOK] [Ribbons]
variable [Schedule] [Pass.Paint] [Meter] [Pilot] [DeviceOK] [WriterOK] [ScheduleOK]
variable [DialAPI] [CabinetOK] [CodecOK]
variable [BuiltOK] [ShapesOK] [InkOK] [SpecTheory] [CanvasOK] [AngularOK] [RibbonsOK]

/-- Physical row against the compiled brush. The tag argument is
the factored T on the first slot, surrogate phase otherwise. -/
lemma pane_draft [Scale] {k : Hy ℤ} {l : Hy Lane} (J : Job k l) (i : Fin 4)
    {ℓ : Hy (V 2)} (hℓ : Cost 0 ℓ) {m : Hy Fld} (hm : ReadCost 0 m)
    {τ : Hy Spec1} (ht : TagOK k i τ)
    {X : Hy (V 4)} (hx : Cost radiusCost X)
    (hv : Cost 0.06 ((jobCanvas k l).V X))
    (hT : hh ^ (1.1*δ) ≲[sub] (jobCanvas k l).T X)
    {Z : Hy Tags} (hz : Ev (let w := jobCanvas k l
      Z i = lens k i τ (if i = 0 then w.T X else w.U i X)))
    (c : SymIx) :
    let w : Hy Canvas := jobCanvas k l
    Cost (2 * (A : ℝ))
      (pane k l i ℓ m τ (transverse k l i X)
         ((socket k l i).phase (gateMark k l + X)) c -
       cis (w.carrier (h k) (tilt k l) ℓ i X) * hem i (w.T X) *
         draft k l m i c (w.vars (h k) ℓ X) Z) := by
  have : Fact Scale.Ok := ⟨J.year.ok⟩
  let d : Hy ℝ := dip k l i X ((jobCanvas k l).V X)
  have d0 : Ev (i ≠ 0 → d = 0) := .of_forall (fun g => ite_eq_right g)
  have e : Ev (i = 0 → (jobCanvas k l).T X = (jobCanvas k l).U i X + d) := by
    filter_upwards [writing J] with _ w hi
    simp [d, dip, Canvas.T, w, hi]
  obtain ⟨r,n⟩ := pole_reciprocal hT
  refine ((pane_veiled J i hℓ c (marking_quality J i hm c) ht
    ((transverse_cost J i hx).mono (by upar)) (U_cost J i hx) (U_close J i hx).symm
    (dip_cost J i hx hv) r ?_ (Z := Z) ?_).mono (by upar)).of_eq ?_
  · filter_upwards [n, e] with _ n e hi
    rw [← e hi, mul_inv_cancel₀ n]
  · filter_upwards [e, d0, hz] with _ e d0 hz
    dsimp only at hz
    rw [hz]; split
    · rw [e ‹_›]
    · dsimp [d] at d0
      rw [d0 ‹_›, add_zero]
  · filter_upwards [e, d0, n, writing J] with _ e d0 n w
    simp only [carrier_eq, draft, bendMap, LinearMap.coe_mk, AddHom.coe_mk,
      taper_actual _ _ _ _ _ w, bend]
    rw [veiled_eq _ _ _ _ _ _ _ _ _ _ _ d0 e n]

end Brushwork

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write
