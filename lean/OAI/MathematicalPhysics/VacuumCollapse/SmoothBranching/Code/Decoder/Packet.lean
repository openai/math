module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Decoder.Moment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Leading
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Decoder: compact model and superposition

Use compactly truncated kernels and slightly cut seeds.
Through the quartic steps, up to the final linear operation,
the propagation distances are shorter than even the gaps
between the cut seeds. Packets from separate tiles superpose
exactly in this model.

We verify bounds, high-cost comparison of compact and full decoder,
and packet germs. The comparison
is on ideal stamped inputs; separate stability arguments will allow
real inputs instead.

See Cp4–5.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Decoder

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Ultra.LocalTactic Ultra.UPar

section

open Ultra CPU CPU.Spec Param Finset Cal

/-! ## Propagating an invariant through a decoder

We consider a local additive predicate on spectra, possibly in families
(e.g. relating two spectra). It suffices to show it is preserved
by each individual normal form term.
-/

abbrev Quad := Fin 4 → Spec1
abbrev Rule := Op → Chan → Input → Powers → Quad → Spec1

def group (x : Slots) (i : Input) : Quad := fun s => x s (i s)

def Rule.eval [UIdx] (r : Rule) : Runner := fun op x c =>
  ∑ i ∈ inputs, ∑ p ∈ powers order, r op c i p (group x i)

def fullRule [UIdx] [Device] (d : Decoder) (y : ℕ) : Rule := fun op c i p =>
  (op.frame y).term p (d.table op c i p)

lemma act_eq [UIdx] [Device] (d : Decoder) (y : ℕ) :
    d.act y = (fullRule d y).eval := rfl

section

variable {Z : Hy Type}

/-- Additive locality on spectra in families parameterized by Z. -/
structure Closed (P : Family (Z → Spec1) → Prop) : Prop where
  loc : Local 1221 P
  zero : P (fun _ => 0)
  add {f g : Family (Z → Spec1)} : P f → P g → P (fun z => f z + g z)

namespace Closed
variable {P : Family (Z → Spec1) → Prop} (hp : Closed P)
include hp

theorem sum {ι : Type} [Nonempty ι] {s : Hy (Finset ι)} {f : Family (ι → Z → Spec1)}
    (hs : Std 1221 s) (hf : ∀ i : Hy ι, Ev (i ∈ s) → P (f i)) :
    P (fun z => ∑ i ∈ s, f i z) := by
  classical
  have h : Local 1221 (fun n : Hy ℕ => ∀ t : Hy (Finset ι),
      Ev (t ⊆ s ∧ t.card = n) → P (fun z => ∑ i ∈ t, f i z)) := by
    show_local [hp.loc]
  refine h.induction ?_ ?_ _ (hs.map card) s (.of_forall ⟨Subset.rfl, rfl⟩)
  · intro t ht
    refine (hp.loc.congr ?_).mpr hp.zero
    filter_upwards [ht] with j hj
    rw [card_eq_zero.mp hj.2]; simp
  · intro n _ ih t ht
    have hne : Ev (∃ i, i ∈ t) := by
      filter_upwards [ht] with j hj
      exact card_pos.mp (by rw [hj.2]; exact Nat.succ_pos _)
    obtain ⟨i,hi⟩ := ev_exists.mp hne
    have ht' : Ev (t.erase i ⊆ s ∧ (t.erase i).card = n) := by
      filter_upwards [hi,ht] with j hi ht
      exact ⟨Subset.trans (erase_subset ..) ht.1, by rw [card_erase_of_mem hi, ht.2, Nat.add_sub_cancel]⟩
    have hi' : Ev (i ∈ s) := by filter_upwards [hi,ht] with j hi ht using ht.1 hi
    refine (hp.loc.congr ?_).mpr (hp.add (hf i hi') (ih _ ht'))
    filter_upwards [hi] with j hi
    funext z
    exact (add_sum_erase _ (fun k => f k z) hi).symm

end Closed

variable (P : Family (Z → Spec1) → Prop)

def Channels (f : Family (Z → Signal)) : Prop :=
  ∀ c : Hy Chan, Ev (c ∈ channels) → P (fun z => f z c)

def All (f : Family (Z → Slots)) : Prop :=
  ∀ s : Hy (Fin 4), Channels P (fun z => f z s)

/-- A rule at a single op preserves P. -/
def Preserves (r : Family (Z → Rule)) (op : Hy Op) : Prop :=
  ∀ (c : Hy Chan), Ev (c ∈ channels) →
    ∀ (i : Hy Input), Ev (i ∈ inputs) →
    ∀ (p : Hy Powers), Ev (p ∈ powers order) →
    ∀ (f : Family (Z → Quad)), (∀ s : Hy (Fin 4), P (fun z => f z s)) →
    P (fun z => r z op c i p (f z))

lemma std_order' : Std 1221 order :=
  (std_giant (k := 1201) (by decide)).mono (by decide)

lemma std_inputs' : Std 1221 inputs := by
  unfold inputs channels
  ustd [std_order']

lemma std_modes' {j : Hy ℕ} (hj : Ev (j < cpOrder)) : Std 1221 (modes j) :=
  std_modes.map₂ (std_cpOrder.of_le (hj.mono le_of_lt)) (fun f j => f j)

variable {P}

lemma All.group {f : Family (Z → Slots)} (hf : All P f)
    {i : Hy Input} (hi : Ev (i ∈ inputs)) (s : Hy (Fin 4)) :
    P (fun z => group (f z) i s) :=
  hf s _ (hi.mono fun hi => (mem_inputs _).mp hi s)

namespace Closed
variable (hp : Closed P) {r : Family (Z → Rule)} {f : Family (Z → Slots)}
include hp

theorem eval {op : Hy Op} (h : Preserves P r op) (hf : All P f) :
    Channels P (fun z => (r z).eval op (f z)) :=
  fun c hc => hp.sum std_inputs' fun i hi => hp.sum (std_order'.map powers)
    fun p hp => h c hc i hi p hp _ (hf.group hi)

section

variable (h : ∀ op : Hy Op, Ev (op ∈ ops) → Ev (op ≠ .out) → Preserves P r op)
include h

theorem reset (hf : All P f) {j : Hy ℕ} (hj : Ev (j < cpOrder)) :
    All P (fun z => (r z).eval.reset j (f z)) := by
  have hh : All P (fun z => (r z).eval.halfway j (f z)) :=
    fun s => hp.eval (h (.rise j s) (hj.mono (rise_mem _ _).mpr)
      (.of_forall (by simp))) hf
  intro s c hc
  simp only [Runner.reset, Runner.bypass, Pi.add_apply, Finset.sum_apply]
  refine hp.add (hp.eval (h (.fall j s) (hj.mono (fall_mem _ _).mpr)
    (.of_forall (by simp))) hh c hc) (hp.sum (std_modes' hj) fun k hk => ?_)
  exact hp.eval (h (.direct j s k) ((hj.and hk).mono (direct_mem _ _ _).mpr)
    (.of_forall (by simp))) hf c hc

theorem stage (hf : All P f) : All P (fun z => (r z).eval.stage (f z) cpOrder) := by
  have l : Local 1221 (fun j : Hy ℕ =>
      Ev (j ≤ cpOrder) → All P (fun z => (r z).eval.stage (f z) j)) := by
    show_local [hp.loc]
  refine l.induction ?_ ?_ _ std_cpOrder (.of_forall le_rfl)
  · intro _
    simpa only [Runner.stage] using hf
  · intro j _ ih hj
    simp only [Runner.stage]
    exact hp.reset h (ih (hj.mono Nat.le_of_succ_le)) hj

end

theorem run (h : ∀ op : Hy Op, Ev (op ∈ ops) → Preserves P r op) (hf : All P f) :
    Channels P (fun z => (r z).eval.run (f z)) :=
  hp.eval (h _ (.of_forall out_mem)) (hp.stage (fun op ho _ => h op ho) hf)

end Closed
end

/-! ## Compact model -/

open MeasureTheory

/-- Convolution with integral extended by linearity, like `syn` and `proj`. -/
def blur (K : Spec1) : Spec1 →ₗ[ℂ] Spec1 where
  toFun f q := Micro.hintegral volume ((fun z => K (q-z)) * f)
  map_add' := by intros; funext q; simp only [mul_add, map_add, Pi.add_apply]
  map_smul' := by intros; funext q; simp only [mul_smul_comm, map_smul, RingHom.id_apply,
    Pi.smul_apply]

lemma blur_apply (K f : Spec1) (q : ℝ) :
    blur K f q = Micro.hintegral volume ((fun z => K (q-z)) * f) := rfl

attribute [irreducible] blur

section
variable [Device] [UIdx]

def strip (y : ℕ) : ℝ := cal.h y ^ ι
def fineAt (y : ℕ) (x q : ℝ) : ℝ := (q-x) / grid.width y

/-- Clamp with a gap of one strip. -/
def ramp (y : ℕ) (z : ℝ) : ℝ :=
  max 0 (min 1 (z / strip y - 1))

def tileCut (y : ℕ) (z : ℝ) : ℝ := ramp y (min z (1-z))
def bandCut (y : ℕ) (z : ℝ) : ℝ := ramp y (1-|z|)

/-- Cut packet seed for an artificial tile beginning at x. -/
def paint (y : ℕ) (x : ℝ) : Spec1 := fun q =>
  let t := grid.wide y q
  let z := fineAt y x q
  (stamp stampOrder t z * bandCut y t * tileCut y z : ℝ)

/-- Cut seed on actual tiles. -/
def atlas (y : ℕ) (bits : ℤ → Bool) : Spec1 := fun q =>
  let i := grid.index y q
  if bits i then paint y (grid.point y i) q else 0

/-- Shift tile-scale phases to tile beginning at x.
At x = first tile point, these are the warp factors from the delays. -/
def modulation (y : ℕ) (x : ℝ) : Op → Spec1
  | .out => fun q => hetero (fineAt y x q)
  | .direct _ _ k => fun q => mode k (grid.wide y q) (fineAt y x q)
  | _ => 1

def liftInput (y : ℕ) (op : Op) (s : Fin 4) (j : ℕ) : Spec1 →ₗ[ℂ] Spec1 :=
  blur (compactK y ((op.frame y).HIn s) (moment j))

def combine (y : ℕ) (op : Op) (p : Powers) (f : Quad) : Spec1 := fun q =>
  quad fun s => liftInput y op s (p.1 s) (f s) q

def raw (y : ℕ) (x : ℝ) (op : Op) (p : Powers) (f : Quad) : Spec1 :=
  modulation y x op * ((op.frame y).X ^ p.2 * combine y op p f)

def applyK (y : ℕ) (op : Op) (m : Mask) : Spec1 →ₗ[ℂ] Spec1 :=
  blur (compactK y (op.frame y).H m.1)

def cutRule (d : Decoder) (y : ℕ) (x : ℝ) : Rule := fun op c i p f =>
  applyK y op (d.table op c i p) (raw y x op p f)

/-- Compact run on an embedded seed. -/
def output (d : Decoder) (y : ℕ) (x : ℝ) (f : Spec1) : Signal :=
  (cutRule d y x).eval.run (d.atD 0 f)

/-- The final pre-mask pulses of such a run. -/
def feeds (d : Decoder) (y : ℕ) (x : ℝ) (f : Spec1)
    (i : Input) (p : Powers) : Spec1 :=
  raw y x .out p (group ((cutRule d y x).eval.stage (d.atD 0 f) cpOrder) i)

theorem output_eq (d : Decoder) (y : ℕ) (x : ℝ) (f : Spec1) (c : Chan) :
    output d y x f c =
      ∑ i ∈ inputs, ∑ p ∈ powers order,
        applyK y .out (d.table .out c i p) (feeds d y x f i p) := rfl

/-- The packet response. -/
def packet (d : Decoder) (y : ℕ) (c : Chan) : Packet :=
  fun q x => output d y x (paint y x) c q

end

/-- Compilation of differential coefficients. -/
@[instance_reducible] def makeData [Device] : DecoderData where
  decode := fun d y c => pCoeff y (packet d y c)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Code.Decoder.makeData

/-! ## Modulation and emissions -/

open Complex (I)

section
variable [UIdx]

lemma fine_point_add (y : ℕ) (n : ℤ) (q : ℝ) :
    grid.fine y q = fineAt y (grid.point y n) q + n := by
  rw [Grid.fine, fineAt, ← grid.fine_point y n, Grid.fine]
  rw [← add_div, sub_add_sub_cancel]

omit [UIdx] in
lemma mode_int (k : Mode) (t z : ℝ) (n : ℤ) :
    mode k t (z+n) = mode k t z := by
  unfold mode
  rw [show Real.pi * (k.1*t + 2*k.2*(z+n)) =
        Real.pi * (k.1*t + 2*k.2*z) + ↑(k.2 * n) * (2*Real.pi) by
      push_cast; ring]
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul ↑(k.2 * n),
    Complex.ofReal_intCast, Complex.ofReal_mul 2, Complex.ofReal_ofNat,
    mul_assoc (↑(k.2 * n) : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma modulation_int (y : ℕ) (n : ℤ) {op : Op} (ho : op ≠ .out) :
    modulation y (grid.point y 0) op = modulation y (grid.point y n) op := by
  cases op with
  | direct j s k =>
    funext q
    change mode k _ (grid.fine y q) = mode k _ _
    rw [fine_point_add y n, mode_int]
  | out => exact (ho rfl).elim
  | _ => rfl

lemma modulation_int_out (y : ℕ) (n : ℤ) :
    modulation y (grid.point y 0) .out =
      (I ^ n) • modulation y (grid.point y n) .out := by
  funext q
  change hetero (grid.fine y q) = _ * hetero _
  rw [fine_point_add y n, hetero_add_int, mul_comm]

lemma Runner.stage_eq {r t : Runner} (h : ∀ op, op ≠ .out → r op = t op)
    (f : Slots) (j : ℕ) : r.stage f j = t.stage f j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Runner.stage, Runner.stage, ih]
    funext s
    unfold Runner.reset Runner.halfway Runner.bypass
    simp only [h (.fall j s) (by simp), h (.rise j _) (by simp), h (.direct j s _) (by simp)]

lemma Runner.stage_zero (r : Runner) (h : ∀ op, r op 0 = 0) (j : ℕ) :
    r.stage 0 j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : r.halfway j 0 = 0 := funext fun s => h _
    rw [Runner.stage, ih]
    funext s
    simp only [Runner.reset, Runner.bypass, e, h, sum_const_zero, add_zero, Pi.zero_apply]

variable [Device]
lemma feeds_int (d : Decoder) (y : ℕ) (n : ℤ) (f : Spec1) (i : Input) (p : Powers) :
    feeds d y (grid.point y 0) f i p =
      (I ^ n) • feeds d y (grid.point y n) f i p := by
  have h : ∀ op, op ≠ .out →
      (cutRule d y (grid.point y 0)).eval op = (cutRule d y (grid.point y n)).eval op := by
    intro op ho
    funext g c
    simp only [Rule.eval, cutRule, raw, modulation_int y n ho]
  rw [feeds, feeds, Runner.stage_eq h, raw, raw, modulation_int_out y n, smul_mul_assoc]

lemma raw_zero (y x op p) : raw y x op p 0 = 0 := by
  have h : combine y op p 0 = 0 := by
    funext q
    simp only [combine, quad, Pi.zero_apply, map_zero, mul_zero]
  rw [raw, h, mul_zero, mul_zero]

lemma feeds_zero (d : Decoder) (y : ℕ) (x : ℝ) (i : Input) (p : Powers) :
    feeds d y x 0 i p = 0 := by
  have hg (i) : group 0 i = 0 := rfl
  have hz (op) : (cutRule d y x).eval op 0 = 0 := by
    funext c
    simp only [Rule.eval, hg, cutRule, raw_zero, map_zero, sum_const_zero, Pi.zero_apply]
  have e : d.atD 0 0 = 0 := by
    funext s c
    exact smul_zero _
  rw [feeds, e, Runner.stage_zero _ hz, hg, raw_zero]

end

/-! ## Propagation

Equality near q propagates through the packets: "near" means
difference of cost `pre`, a distance small even compared to the strip gap.
-/

lemma blur_congr {K f g : Spec1} {q : ℝ}
    (h : ∀ z, K (q-z) ≠ 0 → f z = g z) :
    blur K f q = blur K g q := by
  rw [blur_apply, blur_apply]
  congr 1
  funext z
  simp only [Pi.mul_apply]
  by_cases e : K (q-z) = 0
  · simp [e]
  rw [h z e]

lemma compact_radius [Device] [UIdx] {y : ℕ} {H : ℝ} {m : Spec1} {q : ℝ}
    (hH : 0 < H) (h : compactK y H m q ≠ 0) :
    ‖q‖ ≤ 2 * cal.h y ^ (-ι) * (cal.h y / H) := by
  have hp := cal.h_pos y
  have hp' := div_pos hp hH
  rw [Real.norm_eq_abs]
  by_contra! e
  have e' : 2 * cal.h y ^ (-ι) ≤ |q / (cal.h y / H)| := by
    rw [abs_div, abs_of_pos hp']
    exact (le_div_iff₀ hp').mpr e.le
  exact h (by rw [compactK, widen, cut_zero (Real.rpow_pos_of_pos hp _) e', mul_zero])

@[upar_def] def pre : Hy ℝ := 1 - σT + 2*ι

@[upar_def] def post : Hy ℝ := -ι + (1 - σF)

variable [Scale]

def Agree (q : Hy ℝ) (f g : Hy Spec1) : Prop :=
  ∀ z : Hy ℝ, Cost pre (q-z) → Ev (f z = g z)

section
variable [Device] [Fact Scale.Ok] {y : Hy ℕ} (hy : AliveYear y)
include hy

lemma compact_support {a b : Hy ℝ} (ha : Std YY a) (hb : Ev (b ≤ a))
    {m : Hy Spec1} {q : Hy ℝ}
    (h : Ev (compactK y (cal.h y ^ b) m q ≠ 0)) :
    Cost (-ι + (1-a)) q := by
  have h1 : Cost 1 (cal.h y) := by simpa only [Real.rpow_one] using (exactH hy (.const 1)).cost
  refine (((Cost.const 2).mul_left (exactH hy (by upar)).cost).mul
    (h1.div (exactH hy ha))).of_le ?_
  have hs := h1.lt (.const one_pos) (by upar) (.const _) (.const _)
  filter_upwards [h,hb,hs] with j h hb hs
  have hp := cal.h_pos y
  refine (compact_radius (Real.rpow_pos_of_pos hp _) h).trans ?_
  gcongr 2
  exact Real.rpow_le_rpow_of_exponent_ge hp hs.le hb

lemma compact_supp_pre {a : Hy ℝ} (ha : Ev (a ≤ σS))
    {m : Hy Spec1} {q : Hy ℝ}
    (h : Ev (compactK y (cal.h y ^ a) m q ≠ 0)) :
    Cost pre q :=
  (compact_support hy (by upar) ha h).mono (by upar)

lemma compact_supp_post {m : Hy Spec1} {q : Hy ℝ}
    (h : Ev (compactK y (cal.h y ^ σF) m q ≠ 0)) :
    Cost post q :=
  compact_support hy (by upar) (.of_forall le_rfl) h

end

namespace Agree

lemma here {q : Hy ℝ} {f g : Hy Spec1} (h : Agree q f g) :
    Ev (f q = g q) :=
  h _ (Cost.diff_of_eq (.of_forall rfl))

lemma closed (q : Hy ℝ) :
    Closed (fun f : Hy (Bool → Spec1) => Agree q (f false) (f true)) := by
  refine ⟨?_, fun _ _ => .of_forall rfl, fun hf hg z hz => ?_⟩
  · show_local <;> decide
  · filter_upwards [hf z hz, hg z hz] with _ h k using congrArg₂ (·+·) h k

omit [Scale] in
lemma in_ap (ap : Hy Aperture) : Ev (liftσ ap ≤ σS) := by
  have h : Ev ((σW + σI)/2 ≤ σS) := by upar
  have k : Ev ((σI + σR)/2 ≤ σS) := by upar
  filter_upwards [h,k] with _ a b
  unfold liftσ
  split <;> assumption

omit [Scale] in
lemma out_ap {op : Hy Op} (ho : Ev (op ≠ .out)) :
    Ev (apσ (portAp op.dst) ≤ σS) := by
  have h : Ev (σI ≤ σS) := by upar
  filter_upwards [h, ho] with i h ho
  generalize op = op' at *
  cases op' with
  | rise => exact h
  | out => exact (ho rfl).elim
  | _ => exact le_rfl

variable [Device] [Fact Scale.Ok] {y : Hy ℕ} (hy : AliveYear y) {q : Hy ℝ}
include hy

lemma compact {f g : Hy Spec1} (h : Agree q f g) {a : Hy ℝ} (ha : Ev (a ≤ σS))
    (m : Hy Spec1) :
    Agree q (blur (compactK y (cal.h y ^ a) m) f) (blur (compactK y (cal.h y ^ a) m) g) := by
  intro z hz
  have hh : Ev (∀ w, compactK y (cal.h y ^ a) m (z-w) ≠ 0 → f w = g w) :=
    ev_forall.mpr fun w => ev_imp.mpr fun hw =>
      h w (hz.tri (compact_supp_pre hy ha hw))
  exact hh.mono blur_congr

lemma on_raw {f g : Hy Quad} (h : ∀ s : Hy (Fin 4), Agree q (f s) (g s))
    (x : Hy ℝ) (op : Hy Op) (p : Hy Powers) :
    Agree q (raw y x op p f) (raw y x op p g) := by
  intro z hz
  have hh : Ev (∀ s, liftInput y op s (p.1 s) (f s) z = liftInput y op s (p.1 s) (g s) z) :=
    ev_forall.mpr fun s => compact hy (h s) (in_ap op.src.ap) _ z hz
  filter_upwards [hh] with _ hh
  simp only [raw, Pi.mul_apply, combine, hh]

lemma cut (d : Hy Decoder) (x : Hy ℝ) (op : Hy Op) (ho : Ev (op ≠ .out)) :
    Preserves (fun f : Hy (Bool → Spec1) => Agree q (f false) (f true))
      (fun _ => cutRule d y x) op :=
  fun _ _ _ _ _ _ _ h => compact hy (on_raw hy h x op _) (out_ap ho) _

lemma feeds_agree (d : Hy Decoder) (x : Hy ℝ) {f g : Hy Spec1} (h : Agree q f g)
    {i : Hy Input} (hi : Ev (i ∈ inputs)) (p : Hy Powers) :
    Ev (feeds d y x f i p q = feeds d y x g i p q) := by
  let a : Hy (Bool → Slots) := fun b => d.atD 0 (cond b g f)
  have hh := (closed q).stage (fun op _ => cut hy d x op)
    (f := a) (fun s c _ z hz => (h z hz).mono (congrArg (fun w => d.tag (some (.d 0,s)) c • w)))
  exact (on_raw hy (hh.group hi) x .out p).here

lemma feeds_off (d : Hy Decoder) (x : Hy ℝ) {f : Hy Spec1} (h : Agree q f 0)
    {i : Hy Input} (hi : Ev (i ∈ inputs)) (p : Hy Powers) :
    Ev (feeds d y x f i p q = 0) := by
  simpa only [feeds_zero, Pi.zero_apply] using feeds_agree hy d x h hi p

end Agree

/-! ## Cuts -/

section
omit [Scale]

variable [Device] [UIdx] {y : ℕ}

lemma strip_pos (y : ℕ) : 0 < strip y := Real.rpow_pos_of_pos (cal.h_pos _) _

lemma ramp_abs (y z) : |ramp y z| ≤ 1 := by
  rw [ramp, abs_of_nonneg (le_max_left ..)]
  exact max_le zero_le_one (min_le_left ..)

lemma ramp_supp {z} (h : ramp y z ≠ 0) : strip y < z := by
  by_contra! e
  exact h (max_eq_left ((min_le_right ..).trans
    (sub_nonpos.mpr ((div_le_one (strip_pos y)).mpr e))))

lemma ramp_one {z} (h : 2*strip y ≤ z) : ramp y z = 1 := by
  have ha : 1 ≤ z / strip y - 1 := by
    rwa [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ (strip_pos y)]
  rw [ramp, min_eq_left ha, max_eq_right zero_le_one]

lemma paint_supp {x q} (h : paint y x q ≠ 0) :
    strip y < 1 - |grid.wide y q| ∧
    strip y * grid.width y < q - x ∧
    q - x + strip y * grid.width y < grid.width y := by
  change Complex.ofReal _ ≠ 0 at h
  rw [Ne, Complex.ofReal_eq_zero] at h
  have hs := ramp_supp (right_ne_zero_of_mul (left_ne_zero_of_mul h))
  have ht := ramp_supp (right_ne_zero_of_mul h)
  rw [lt_min_iff, fineAt] at ht
  refine ⟨hs, (lt_div_iff₀ (grid.width_pos y)).mp ht.1, ?_⟩
  have hz := ht.2
  rwa [lt_sub_comm, div_lt_iff₀ (grid.width_pos y), sub_mul, one_mul, lt_sub_iff_add_lt] at hz

lemma paint_tile {x q} (h : paint y x q ≠ 0) : ‖q-x‖ ≤ grid.width y := by
  have hp := mul_pos (strip_pos y) (grid.width_pos y)
  obtain ⟨-,a,b⟩ := paint_supp h
  rw [Real.norm_of_nonneg (hp.trans a).le]
  exact (le_add_of_nonneg_right hp.le).trans b.le

lemma index_paint {n q z} (h : paint y (grid.point y n) z ≠ 0)
    (hz : ‖q-z‖ ≤ strip y * grid.width y) :
    grid.index y q = n := by
  obtain ⟨-,a,b⟩ := paint_supp h
  rw [Real.norm_eq_abs, abs_le] at hz
  rw [grid.index_eq_iff, grid.point_add_one]
  constructor <;> linarith only [a,b,hz]

lemma atlas_near (bits : ℤ → Bool) {q z}
    (hz : ‖q-z‖ ≤ strip y * grid.width y) :
    atlas y bits z =
      if bits (grid.index y q) then paint y (grid.point y (grid.index y q)) z else 0 := by
  by_cases e : grid.index y q = grid.index y z
  · rw [e]; rfl
  have h : paint y (grid.point y (grid.index y z)) z = 0 :=
    not_not.mp fun h => e (index_paint h hz)
  have h' : paint y (grid.point y (grid.index y q)) z = 0 :=
    not_not.mp fun h' => e (index_paint (q := z) h' (by
      rw [sub_self, norm_zero]; exact mul_nonneg (strip_pos y).le (grid.width_pos y).le)).symm
  simp only [atlas, h, h', ite_self]

end

/-! ## Packet support -/

section
variable [Device] {y : Hy ℕ} (hy : AliveYear y)
include hy

lemma exactStrip : ExactCost ι (strip y) := exactH hy (by upar)

variable [Fact Scale.Ok] {q x : Hy ℝ}

lemma paint_inside (h : Ev (paint y x q ≠ 0)) :
    Ev (|x-1| < grid.radius y) := by
  have hs := (exactWidth hy).cost.lt ((exactStrip hy).mul (exactRadius hy))
    (by upar) (by upar) (by upar)
  filter_upwards [h, hs] with i h hs
  have hw := (paint_supp h).1
  have ht := paint_tile h
  rw [Grid.wide, abs_div, abs_of_pos (grid.radius_pos y), lt_sub_comm,
    div_lt_iff₀ (grid.radius_pos y), sub_mul, one_mul, lt_sub_iff_add_lt] at hw
  rw [Real.norm_eq_abs, abs_sub_comm] at ht
  refine (abs_sub_le x q 1).trans_lt ?_
  rw [add_comm]
  exact (add_le_add le_rfl (ht.trans hs.le)).trans_lt hw

variable {d : Hy Decoder}

lemma feeds_support {i : Hy Input} (hi : Ev (i ∈ inputs)) {p : Hy Powers}
    (h : Ev (feeds d y x (paint y x) i p q ≠ 0)) :
    Ev (|x-1| < grid.radius y) ∧ Cost (1-σT) (q-x) := by
  have hx : ¬ Agree q (paint y x) 0 :=
    fun he => ev_not.mp h (Agree.feeds_off hy d x he hi p)
  unfold Agree at hx
  push Not at hx
  obtain ⟨z,hz,hx⟩ := hx
  have hp : Ev (paint y x z ≠ 0) := ev_not.mpr hx
  exact ⟨paint_inside hy hp, (hz.mono (by upar)).tri
    ((exactWidth hy).cost.of_le (hp.mono paint_tile))⟩

omit [Scale] hy [Fact Scale.Ok] in
lemma packet_witness [UIdx] {d : Decoder} {y : ℕ} {c : Chan} {q x : ℝ}
    (h : packet d y c q x ≠ 0) :
    ∃ i ∈ inputs, ∃ p z,
      compactK y (cal.h y ^ σF) (d.table .out c i p).1 (q-z) ≠ 0 ∧
      feeds d y x (paint y x) i p z ≠ 0 := by
  contrapose! h
  rw [packet, output_eq, Finset.sum_apply]
  refine sum_eq_zero fun i hi => ?_
  rw [Finset.sum_apply]
  refine sum_eq_zero fun p _ => ?_
  exact (blur_congr (g := 0) (h i hi p)).trans (by rw [map_zero, Pi.zero_apply])

lemma packet_support {c : Hy Chan} (h : Ev (packet d y c q x ≠ 0)) :
    Ev (|x-1| < grid.radius y) ∧ Cost ι ((x-q) / Hg y) := by
  obtain ⟨i,hi⟩ := ev_exists.mp (h.mono packet_witness)
  obtain ⟨p,hp⟩ := ev_exists.mp hi.right
  obtain ⟨z,hz⟩ := ev_exists.mp hp
  have hw := compact_supp_post hy hz.left
  obtain ⟨hs,ht⟩ := feeds_support hy hi.left hz.right
  exact ⟨hs, ((hw.tri (ht.mono (by upar))).symm.div (exactHg hy)).mono (by upar)⟩

end

/-! ## Superposition -/

omit [Scale] in
private lemma single_tile [UIdx] [Device] {y : ℕ} {t : ℤ} (F : ℤ → ℂ)
    (ho : ∀ n, n ≠ t → F n = 0) (hm : ∀ u k, F (idx u k) ≠ 0 → k ∈ lattice y) :
    F t = ∑ u : Fin 4, ∑ k ∈ lattice y, F (idx u k) := by
  obtain ⟨u,k,e,h⟩ := idx_unique t
  rw [sum_eq_single_of_mem u (mem_univ _)]
  · rw [sum_eq_single k]
    · rw [e]
    · exact fun k' _ hk => ho _ (fun en => hk (h _ _ en).2)
    · exact not_imp_comm.mp (hm _ _)
  · exact fun u' _ hu => sum_eq_zero fun _ _ => ho _ (fun en => hu (h _ _ en).1)

def shard [Device] [UIdx] (d : Decoder) (y : ℕ) (bits : ℤ → Bool) (n : ℤ)
    (i : Input) (p : Powers) : Spec1 :=
  (I^n * (bits n).toNat) • feeds d y (grid.point y n) (paint y (grid.point y n)) i p
section

variable [Device] [Fact Scale.Ok] {y : Hy ℕ} (hy : AliveYear y)
    (d : Hy Decoder) {i : Hy Input} (hi : Ev (i ∈ inputs))
    (p : Hy Powers) (bits : Hy (ℤ → Bool))

include hy

lemma strip_gap {q z : Hy ℝ} (hz : Cost pre (q-z)) :
    Ev (‖q-z‖ ≤ strip y * grid.width y) :=
  (hz.norm_lt ((exactStrip hy).mul (exactWidth hy)) (by upar) (by upar) (by upar)).mono le_of_lt

include hi

lemma shard_at (q : Hy ℝ) :
    Ev (feeds d y (grid.point y 0) (atlas y bits) i p q =
      shard d y bits (grid.index y q) i p q) := by
  let n : Hy ℤ := grid.index y q
  let g : Hy Spec1 := if bits n then paint y (grid.point y n) else 0
  have h : Agree q (atlas y bits) g := by
    intro z hz
    filter_upwards [strip_gap hy hz] with j hz
    rw [atlas_near bits hz]
    dsimp only [g,n]
    split <;> rfl
  change Ev (feeds d y _ _ _ _ _ = shard d y bits n i p q)
  filter_upwards [Agree.feeds_agree hy d (grid.point y 0) h hi p] with _ e
  rw [e, feeds_int d y n, shard]
  dsimp only [g]
  cases bits n <;> simp [feeds_zero]

lemma shard_off {q : Hy ℝ} {n : Hy ℤ} (h : Ev (n ≠ grid.index y q)) :
    Ev (shard d y bits n i p q = 0) := by
  have hh : Agree q (paint y (grid.point y n)) 0 := by
    intro z hz
    filter_upwards [strip_gap hy hz,h] with j hz h
    exact not_not.mp fun e => h (index_paint e hz).symm
  filter_upwards [Agree.feeds_off hy d (grid.point y n) hh hi p] with _ e
  rw [shard, Pi.smul_apply, e, smul_zero]

lemma shard_mem {u : Hy (Fin 4)} {k : Hy ℤ} {q : Hy ℝ}
    (h : Ev (shard d y bits (idx u k) i p q ≠ 0)) :
    Ev (k ∈ lattice y) := by
  let x : Hy ℝ := grid.point y (idx u k)
  have hh : Ev (feeds d y x (paint y x) i p q ≠ 0) :=
    h.mono fun h e => h (by rw [shard, Pi.smul_apply, e, smul_zero])
  have hx : Cost 0 x :=
    (Cost.const 1).of_diff (((exactRadius hy).cost.mono (by upar)).of_le
      ((feeds_support hy hi hh).1.mono le_of_lt))
  exact lattice_mem hy ((hx.sub (point_u hy u)).congr (.of_forall
    (by intro; dsimp only [x]; rw [point_idx, add_sub_cancel_left])))

lemma feeds_atlas :
    Ev (feeds d y (grid.point y 0) (atlas y bits) i p =
      ∑ u : Fin 4, ∑ k ∈ lattice y, shard d y bits (idx u k) i p) := by
  refine (?_ : Ev (∀ q, feeds d y (grid.point y 0) (atlas y bits) i p q =
    (∑ u : Fin 4, ∑ k ∈ lattice y, shard d y bits (idx u k) i p) q)).mono funext
  refine ev_forall.mpr fun q => ?_
  let F : Hy (ℤ → ℂ) := fun n => shard d y bits n i p q
  have ho : Ev (∀ n, n ≠ grid.index y q → F n = 0) :=
    ev_forall.mpr fun _ => ev_imp.mpr (shard_off hy d hi p bits)
  have hm : Ev (∀ u k, F (idx u k) ≠ 0 → k ∈ lattice y) :=
    ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr (shard_mem hy d hi p bits)
  filter_upwards [shard_at hy d hi p bits q, ho, hm] with j h ho hm
  simp only [Finset.sum_apply]
  exact h.trans (single_tile F ho hm)

end

omit [Scale] in
private lemma sum_four {α β γ δ : Type} (a : Finset α) (b : Finset β)
    (c : Finset γ) (d : Finset δ) (f : α → β → γ → δ → ℂ) :
    ∑ i ∈ a, ∑ j ∈ b, ∑ k ∈ c, ∑ l ∈ d, f i j k l =
      ∑ k ∈ c, ∑ l ∈ d, ∑ i ∈ a, ∑ j ∈ b, f i j k l := by
  have h : (∑ x ∈ a ×ˢ b, ∑ y ∈ c ×ˢ d, f x.1 x.2 y.1 y.2) = _ := sum_comm
  simpa only [sum_product] using h

theorem output_atlas [Device] [Fact Scale.Ok] {y : Hy ℕ} (hy : AliveYear y)
    (d : Hy Decoder) (bits : Hy (ℤ → Bool)) (c : Hy Chan) (q : Hy ℝ) :
    Ev (output d y (grid.point y 0) (atlas y bits) c q =
      response y (packet d y c) bits q) := by
  have hf : Ev (∀ i ∈ inputs, ∀ p, feeds d y (grid.point y 0) (atlas y bits) i p =
      ∑ u : Fin 4, ∑ k ∈ lattice y, shard d y bits (idx u k) i p) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hi => ev_forall.mpr fun p => feeds_atlas hy d hi p bits
  filter_upwards [hf] with _ hf
  simp only [response, packet, output_eq, Finset.sum_apply, sum_mul, mul_sum]
  conv_rhs => rw [sum_four]
  refine sum_congr rfl fun i hi => sum_congr rfl fun p _ => ?_
  rw [hf i hi]
  simp only [map_sum, Finset.sum_apply]
  refine sum_congr rfl fun u _ => sum_congr rfl fun k _ => ?_
  rw [shard, phase_idx, map_smul, Pi.smul_apply, smul_eq_mul, mul_right_comm, mul_assoc]

/-! ## Cut seeds and stamping error -/

section
omit [Scale]

lemma stamp_one_band (t z) : |stamp 1 t z| ≤ 10 * |1 - abs t| := by
  have h := Stamps.stampLip 1 |t| 1 z z
  have e : stamp 1 1 z = 0 := by simp [stamp]
  have f : stamp 1 |t| z = stamp 1 t z := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, stamp_neg]
  rwa [e, f, sub_zero, sub_self, abs_zero, add_zero, Nat.cast_one, mul_one,
    abs_sub_comm] at h

lemma stamp_one_tile {t z : ℝ} (ha : 0 ≤ z) (hb : z ≤ 1) :
    |stamp 1 t z| ≤ 10 * min z (1-z) := by
  rcases le_total z (1-z) with h|h
  · have g := Stamps.stampLip 1 t t z 0
    have e : stamp 1 t 0 = 0 := by simp [stamp]
    rw [min_eq_left h]
    simpa only [e, sub_zero, sub_self, abs_zero, zero_add, abs_of_nonneg ha,
      Nat.cast_one, mul_one] using g
  · have g := Stamps.stampLip 1 t t z 1
    have e : stamp 1 t 1 = 0 := by simp [stamp]
    rw [min_eq_right h]
    rwa [e, sub_zero, sub_self, abs_zero, zero_add, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hb), Nat.cast_one, mul_one] at g

variable [Device] [UIdx]

lemma paint_cont (y) : Continuous (Function.uncurry (paint y)) := by
  unfold Function.uncurry paint bandCut tileCut ramp Grid.wide fineAt stamp
  fun_prop

lemma paint_unit (y x q) : ‖paint y x q‖ ≤ 1 := by
  rw [paint, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
  exact (mul_le_of_le_one_left
    (abs_nonneg _) ((mul_le_of_le_one_left (abs_nonneg _) (abs_stamp_le ..)).trans (ramp_abs ..))).trans (ramp_abs ..)

lemma paint_bound {y x q} (h : paint y x q ≠ 0) : |q-1| ≤ grid.radius y := by
  have he := (strip_pos y).trans (paint_supp h).1
  rw [Grid.wide, sub_pos, abs_div, abs_of_pos (grid.radius_pos y),
    div_lt_one (grid.radius_pos y)] at he
  exact he.le

omit [UIdx] [Device] in
private lemma join_meas (bits : ℤ → Bool) (pt : ℤ → ℝ)
    {p : ℝ → Spec1} (hp : Continuous (Function.uncurry p))
    {i : ℝ → ℤ} (hi : Measurable i) :
    Measurable (fun q => if bits (i q) then p (pt (i q)) q else 0) := by
  refine Measurable.ite ?_ (hp.measurable.comp
    (((measurable_of_countable (f := pt)).comp hi).prodMk measurable_id)) measurable_const
  exact hi (Set.to_countable {n | bits n = true}).measurableSet
lemma atlas_meas (y bits) : Measurable (atlas y bits) := by
  have hi : Measurable (grid.index y) :=
    Monotone.measurable (fun _ _ e => grid.le_index_iff.mpr ((grid.point_index_le ..).trans e))
  exact join_meas bits (grid.point y) (paint_cont y) hi

lemma atlas_unit (y bits q) : ‖atlas y bits q‖ ≤ 1 := by
  unfold atlas; dsimp only; split
  · exact paint_unit ..
  · simp

lemma atlas_bound {y bits q} (h : atlas y bits q ≠ 0) : |q-1| ≤ grid.radius y := by
  unfold atlas at h
  dsimp only at h
  split at h
  · exact paint_bound h
  · exact (h rfl).elim

lemma stamp_edge {t z : ℝ} {y : ℕ} (ht : |t| ≤ 1) (ha : 0 ≤ z) (hb : z ≤ 1)
    (h : bandCut y t * tileCut y z ≠ 1) :
    |stamp stampOrder t z| ≤ (10 * (2 * strip y)) ^ stampOrder := by
  have he := stamp_pow 1 stampOrder t z
  rw [one_mul] at he
  rw [← he, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  by_cases e : 2 * strip y ≤ 1 - |t|
  · have hz : ¬2 * strip y ≤ min z (1-z) := by
      intro g
      exact h (by rw [bandCut, tileCut, ramp_one e, ramp_one g, mul_one])
    refine (stamp_one_tile ha hb).trans ?_
    exact mul_le_mul_of_nonneg_left (not_le.mp hz).le (by norm_num)
  · refine (stamp_one_band t z).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    exact mul_le_mul_of_nonneg_left (not_le.mp e).le (by norm_num)

private lemma stamp_error {t z : ℝ} (y : ℕ) (ht : |t| ≤ 1) (ha : 0 ≤ z) (hb : z ≤ 1) :
    |stamp stampOrder t z * bandCut y t * tileCut y z - stamp stampOrder t z|
      ≤ (10 * (2 * strip y)) ^ stampOrder * 2 := by
  have hp := strip_pos y
  rw [mul_assoc, ← mul_sub_one, abs_mul]
  by_cases e : bandCut y t * tileCut y z = 1
  · rw [e, sub_self, abs_zero, mul_zero]
    positivity
  refine mul_le_mul (stamp_edge ht ha hb e) ?_ (abs_nonneg _) (by positivity)
  refine (abs_sub ..).trans ?_
  rw [abs_mul, abs_one, ← one_add_one_eq_two]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (ramp_abs ..)).trans (ramp_abs ..)) le_rfl

lemma atlas_error {y : ℕ} {bits} (hb : BitsFit y bits) (q : ℝ) :
    ‖atlas y bits q - stamped y stampOrder bits q‖ ≤
      (10 * (2 * strip y)) ^ stampOrder * 2 := by
  simp only [atlas, stamped, tileValue]
  split
  next h =>
    obtain ⟨l,r⟩ := hb _ h
    rw [Grid.le_index_iff, Grid.point_zero] at l
    rw [Grid.index_lt_iff, Grid.point_count] at r
    rw [mul_one, stampAt, fine_point_add y (grid.index y q), stamp_add_int]
    simp only [paint, ← Complex.ofReal_sub, Complex.norm_real]
    apply stamp_error
    · rw [Grid.wide, abs_div, abs_of_pos (grid.radius_pos y),
        div_le_one (grid.radius_pos y)]
      exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr r.le, sub_le_comm.mp l⟩
    · exact div_nonneg (sub_nonneg.mpr (grid.point_index_le ..)) (grid.width_pos y).le
    · rw [fineAt, div_le_one (grid.width_pos y), sub_le_iff_le_add', ← grid.point_add_one]
      exact (grid.lt_point_next ..).le
  · have hp := strip_pos y
    rw [mul_zero, sub_zero, norm_zero]
    positivity

end

section
variable [Device] [Fact Scale.Ok] {y : Hy ℕ} (hy : AliveYear y)
include hy

lemma seed_band {f : Hy Spec1}
    (hf : Ev (Measurable f ∧ (∀ q, ‖f q‖ ≤ 1) ∧
      ∀ q, f q ≠ 0 → |q-1| ≤ grid.radius y)) :
    Band 0 f := by
  refine ⟨hf.mono ?_,
    fun q => ((Cost.const 1).of_le (hf.mono fun h => h.2.1 q)).bound, ?_⟩
  · rintro _ ⟨hm,hu,hs⟩
    refine (show MB f from ⟨hm,1,hu⟩).rapid (grid.radius y+1) (fun q h => ?_)
    simpa only [sub_add_cancel, abs_one] using (abs_add_le (q-1) 1).trans
      (add_le_add (hs q h) le_rfl)
  · intro q hq j _ h
    have hz : Ev (‖f q‖ * (1 + |q|)^j ≠ 0) := h.nz (.of_forall one_ne_zero)
    refine hq (((exactRadius hy).cost.mono (by upar)).of_le ?_).real
    filter_upwards [hf,hz] with _ hf hz using
      hf.2.2 q (norm_ne_zero_iff.mp (left_ne_zero_of_mul hz))

lemma paint_band (x : Hy ℝ) : Band 0 (paint y x) :=
  seed_band hy (.of_forall ⟨((paint_cont y).comp
    (continuous_const.prodMk continuous_id)).measurable,
    paint_unit y x, fun _ => paint_bound⟩)

lemma atlas_band (bits : Hy (ℤ → Bool)) : Band 0 (atlas y bits) :=
  seed_band hy (.of_forall ⟨atlas_meas y bits, atlas_unit y bits, fun _ => atlas_bound⟩)

lemma stamped_band {bits : Hy (ℤ → Bool)} (hb : Ev (BitsFit y bits)) (m : Hy ℕ) :
    Band 0 (stamped y m bits) :=
  seed_band hy (hb.mono fun hb => ⟨(Stamps.stamped_mb ..).meas, Stamps.stamped_unit y m bits,
    fun _ => Stamps.stamped_supp m hb⟩)

lemma atlas_diff [SpecTheory] {bits : Hy (ℤ → Bool)} (hb : Ev (BitsFit y bits)) :
    Band (100*A) (atlas y bits - stamped y stampOrder bits) :=
  ((atlas_band hy _).sub (stamped_band hy hb _)).price fun q =>
    (((((Cost.const 10).mul_left ((Cost.const 2).mul_left (exactStrip hy).cost)).pow
      (by upar : Std YY stampOrder)).mul_right (Cost.const 2)).mono (by upar)).of_le
        (hb.mono fun hb => atlas_error hb q)

end

end

open scoped Ultra.LocalTools

open Ultra CPU CPU.Spec Param Cal MeasureTheory

/-! ## Elementary facts -/

lemma blur_eq {K f : Spec1} (hK : Integrable K) (hf : MB f) :
    blur K f = spread K f := by
  funext q
  rw [blur_apply]
  exact Micro.hintegral_eq _ (hf.integrable hK q)

section
variable [UIdx]

lemma modulation_cont (y x op) : Continuous (modulation y x op) := by
  cases op with
  | out =>
    exact continuous_hetero.comp ((continuous_id.sub continuous_const).div_const _)
  | direct j s k =>
    simp only [modulation, mode, Grid.wide, fineAt]
    fun_prop
  | _ => exact continuous_const

lemma modulation_abs (y x op q) : ‖modulation y x op q‖ = 1 := by
  cases op with
  | out => exact norm_hetero _
  | direct => exact Complex.norm_exp_ofReal_mul_I _
  | _ => exact norm_one

lemma modulation_mul (y x op) (f : Spec1) (q : ℝ) :
    ‖(modulation y x op * f) q‖ = ‖f q‖ := by
  rw [Pi.mul_apply, norm_mul, modulation_abs, one_mul]

variable [Device]

lemma modulation_delay {y : ℕ} (hy : 0 < y) (op : Op) (q : ℝ) :
    Micro.cis (q * op.delay y / cal.h y) = modulation y (grid.point y 0) op q := by
  have e (r) : q * (cal.h y * r) / cal.h y = q*r := by
    rw [mul_comm (cal.h y), ← mul_assoc, mul_div_cancel_right₀ _ (cal.h_pos y).ne']
  rw [Micro.cis, mul_comm Complex.I]
  cases op with
  | direct =>
    rw [Op.delay, e, grid.phase_stampRate hy]
    rfl
  | out =>
    rw [Op.delay, e, grid.phase_heteroRate hy]
    rfl
  | _ => simp only [Op.delay, mul_zero, zero_div, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, modulation, Pi.one_apply]

lemma modulate_full {y : ℕ} (hy : 0 < y) (op : Op) (f : Spec1) :
    modulation y (grid.point y 0) op * f =
      warp (op.frame y).h (op.frame y).d (op.frame y).ξ f := by
  funext q
  change _ = warp (cal.h y) 0 (op.delay y) f q
  rw [warp_apply, add_zero, Complex.ofReal_one, inv_one, one_mul, div_one,
    modulation_delay hy, Pi.mul_apply]

end

variable [Scale]

lemma modulation_band {a : Hy ℝ} {f : Hy Spec1} (hf : Band a f)
    (y : Hy ℕ) (x : Hy ℝ) (op : Hy Op) :
    Band a (modulation y x op * f) where
  rapid := hf.rapid.mono fun h => h.mono ((modulation_cont ..).measurable.mul h.meas)
    0 zero_le_one (fun q => by rw [modulation_mul, one_mul, pow_zero, mul_one])
  bound q := by simpa only [modulation_mul] using hf.bound q
  tails q h j hj := by simpa only [modulation_mul] using hf.tails q h j hj

/-! ## Valid masks -/

structure Legal (H : Hy ℝ) (k : Hy ℕ) (m : Hy Mask) : Prop where
  ap : ApertureOK H
  shell : Shell k 0 m
  std : Std YY k
  high : Ev (cpOrder + 2 ≤ k)

lemma Legal.two {H : Hy ℝ} {k : Hy ℕ} {m : Hy Mask} (hl : Legal H k m) :
    Ev (2 ≤ k) := hl.high.mono fun h => (Nat.le_add_left ..).trans h

lemma frame_ok [Device] {y : Hy ℕ} (hy : AliveYear y) (op : Hy Op) :
    FrameOK (op.frame y) :=
  Leading.frame_ok hy hy (fun _ => op.src.ap) (portAp op.dst) .zero (op.delay y)

section
variable [Device] {y : Hy ℕ} (hy : AliveYear y)
include hy

lemma OK.legal {d : Hy Decoder} (hd : OK d) {op : Hy Op} (ho : Ev (op ∈ ops))
    {c : Hy Chan} (hc : Ev (c ∈ channels)) {i : Hy Input} (hi : Ev (i ∈ inputs))
    {p : Hy Powers} (hp : Ev (p ∈ powers order)) :
    Legal (op.frame y).H (logicOrder (portAp op.dst)) (d.table op c i p) := by
  refine ⟨(frame_ok hy op).aper, hd.table op ho c hc i hi p hp,
    Leading.std_logicOrder _, ?_⟩
  filter_upwards [apM_large (portAp op.dst), show Ev (cpOrder+2 ≤ nLogic) from by upar]
    with _ ha hn
  exact hn.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.zero_lt_of_lt ha)))

end

omit [Scale] in
lemma std_left {p : Hy Powers} (hp : Std YY p) (s : Hy (Fin 4)) :
    Std YY (p.1 s) :=
  hp.map₂ ((Std.const Set.univ).of_mem_finite (.of_forall Set.finite_univ)
    (.of_forall (Set.mem_univ _))) (fun p s => p.1 s)

variable [SpecTheory] [Fact Scale.Ok]

section
variable [Device] {y : Hy ℕ} (hy : AliveYear y)
include hy

lemma input_legal (op : Hy Op) (s : Hy (Fin 4)) {j : Hy ℕ} (hj : Std YY j) :
    Legal ((op.frame y).HIn s) (cpOrder+2) (momentMask (cpOrder+2) j) :=
  ⟨(frame_ok hy op).aperIn s, Shell.momentMask (std_cp.map (·+2)) hj,
    std_cp.map (·+2), .of_forall le_rfl⟩

omit [SpecTheory] in
lemma cut_strict : 1 ≺[sub] cal.h y ^ (-ι) := by
  simpa only [norm_one] using (Cost.const (1:ℝ)).strict (exactH hy (a := -ι) (by upar))
    (by upar) (.const _) (by upar)

omit [SpecTheory] in
lemma cut_large : Ev (1 ≤ cal.h y ^ (-ι)) :=
  ((Cost.const (1:ℝ)).lt (exactH hy (by upar)) (by upar) (.const _) (by upar)).mono le_of_lt

namespace Legal

variable {H : Hy ℝ} {k : Hy ℕ} {m : Hy Mask} (hl : Legal H k m)
include hl

lemma wash : Wash (cal.h y / H) (k-2) 0 (compactK y H m.1) :=
  (((hl.shell.wash hl.std hl.two).cut (hl.std.map (·-2)) (cut_large hy)).widen
    (hl.ap.pos.mono fun h => div_pos (cal.h_pos _) h))

variable {f : Hy Spec1}

lemma eq (hf : Band 0 f) :
    Ev (blur (compactK y H m.1) f = spread (compactK y H m.1) f) := by
  filter_upwards [(hl.wash hy).rapid_self, hf.rapid] with _ h hf using blur_eq h.integrable hf.mb

lemma band (hf : Band 0 f) :
    Band 0 (blur (compactK y H m.1) f) := by
  have h := hf.cut_mask hl.shell hy.wave hl.ap hl.std hl.two (.const _) (.const _) (cut_large hy)
  simp only [add_zero] at h
  exact h.congr ((hl.eq hy hf).mono Eq.symm)

lemma full {a : Hy ℝ} (ha : Std YY a) (hf : Band a f) :
    Band a (mask (cal.h y) H m.1 f) := by
  simpa only [add_zero] using hf.mask hl.shell hy.wave hl.ap hl.std hl.two ha (.const _)

lemma diff {a : Hy ℝ} (ha : Std YY a) (hf : Band 0 f) :
    Band a (blur (compactK y H m.1) f - mask (cal.h y) H m.1 f) :=
  (hf.cut_mask_diff hl.shell hy.wave hl.ap hl.std hl.two (.const _) (.const _)
    ((cut_large hy).mono (lt_of_lt_of_le one_pos)) (cut_strict hy) ha).congr
    ((hl.eq hy hf).mono fun e => congrArg (· - mask (cal.h y) H m.1 f) e.symm)

end Legal
end

/-! ## Unit bounds -/

lemma band_mul_l {a : Hy ℝ} {f g : Hy Spec1} (hf : Band 0 f) (hg : Band a g) :
    Band a (f*g) := by
  simpa only [zero_add] using hf.mul hg

lemma band_mul_r {a : Hy ℝ} {f g : Hy Spec1} (hf : Band a f) (hg : Band 0 g) :
    Band a (f*g) := by
  simpa only [add_zero] using hf.mul hg

lemma band_quad {f : Hy Quad} (hf : ∀ s : Hy (Fin 4), Band 0 (f s)) :
    Band 0 (fun q => quad (fun s => f s q)) :=
  band_mul_l (band_mul_l (band_mul_l (hf 0) (hf 1)) (hf 2).star) (hf 3).star

section
variable [Device] {y : Hy ℕ} (hy : AliveYear y) (op : Hy Op)
    {p : Hy Powers} (hp : Std YY p) {f : Hy Quad}
include hy hp

lemma band_combine (hf : ∀ s : Hy (Fin 4), Band 0 (f s)) :
    Band 0 (combine y op p f) :=
  band_quad fun s => (input_legal hy op s (std_left hp s)).band hy (hf s)

lemma band_raw (hf : ∀ s : Hy (Fin 4), Band 0 (f s)) (x : Hy ℝ) :
    Band 0 (raw y x op p f) :=
  modulation_band ((frame_ok hy op).mul_X_pow (.const _) (hp.map Prod.snd)
    (band_combine hy op hp hf)) y x op

end

section
variable [Device] {y : Hy ℕ} (hy : AliveYear y) {d : Hy Decoder} (hd : OK d)
include hy hd

lemma packet_cost {c : Hy Chan} (hc : Ev (c ∈ channels)) (q x : Hy ℝ) :
    Cost 0 (packet d y c q x) := by
  let P (f : Hy (Unit → Spec1)) := Band 0 (f ())
  have h : Closed P := by
    unfold P
    exact ⟨by show_local; decide, Band.zero, fun hf hg => hf.add hg⟩
  have hs : All P (fun _ => d.atD 0 (paint y x)) :=
    fun s c hc => (paint_band hy x).smul₀ (hd.tag _ (.of_forall
      ((some_mem _).mpr ((d_mem _).mpr (Nat.zero_le _)))) c hc)
  have hp (op : Hy Op) (ho : Ev (op ∈ ops)) :
      Preserves P (fun _ => cutRule d y x) op :=
    fun _ hc _ hi _ hp _ hf =>
      (hd.legal hy ho hc hi hp).band hy (band_raw hy op (std_power hp) hf x)
  exact Band.bound (h.run hp hs c hc) q

end

/-! ## Compact vs full comparison -/

structure Pair (f g : Hy Spec1) : Prop where
  left : Band 0 f
  right : Band 0 g
  diff : Band (100*A) (f-g)

namespace Pair

variable {f g f' g' : Hy Spec1}

lemma closed : Closed (fun f : Hy (Bool → Spec1) => Pair (f false) (f true)) := by
  refine ⟨?_, ⟨Band.zero, Band.zero, by simp only [sub_zero]; exact Band.zero⟩, ?_⟩
  · local_fields; show_local <;> decide
  · intro _ _ h k
    exact ⟨h.left.add k.left, h.right.add k.right,
      (h.diff.add k.diff).congr (.of_forall (sub_add_sub_comm ..))⟩

omit [SpecTheory] [Fact Scale.Ok] in
lemma cong (h : Pair f g) (he : Ev (g = g')) : Pair f g' :=
  ⟨h.left, h.right.congr he, h.diff.congr (he.mono (congrArg _))⟩

omit [SpecTheory] [Fact Scale.Ok] in
lemma star (h : Pair f g) : Pair (star f) (star g) :=
  ⟨h.left.star, h.right.star, h.diff.star.congr (.of_forall (star_sub ..))⟩

lemma mul (h : Pair f g) (k : Pair f' g') : Pair (f*f') (g*g') :=
  ⟨band_mul_l h.left k.left, band_mul_l h.right k.right,
    ((band_mul_l h.left k.diff).add (band_mul_r h.diff k.right)).congr
      (.of_forall (by intro; rw [mul_sub, sub_mul, sub_add_sub_cancel]))⟩

lemma quad {f g : Hy Quad} (h : ∀ s : Hy (Fin 4), Pair (f s) (g s)) :
    Pair (fun q => quad (fun s => f s q)) (fun q => quad (fun s => g s q)) :=
  (((h 0).mul (h 1)).mul (h 2).star).mul (h 3).star

variable [Device] {y : Hy ℕ} (hy : AliveYear y)
include hy

lemma filter (h : Pair f g) {H : Hy ℝ} {k : Hy ℕ} {m : Hy Mask} (hl : Legal H k m) :
    Pair (blur (compactK y H m.1) f) (mask (cal.h y) H m.1 g) :=
  ⟨hl.band hy h.left, hl.full hy (.const _) h.right,
    ((hl.diff hy (by upar) h.left).add (hl.full hy (by upar) h.diff)).congr
      (.of_forall (by intro; rw [map_sub, sub_add_sub_cancel]))⟩

lemma x_pow (h : Pair f g) (op : Hy Op) {j : Hy ℕ} (hj : Std YY j) :
    Pair ((op.frame y).X^j * f) ((op.frame y).X^j * g) := by
  have ho := frame_ok hy op
  exact ⟨ho.mul_X_pow (.const _) hj h.left, ho.mul_X_pow (.const _) hj h.right,
    (ho.mul_X_pow (by upar) hj h.diff).congr (.of_forall (mul_sub ..))⟩

omit [SpecTheory] [Fact Scale.Ok] in
lemma modulate (h : Pair f g) (op : Hy Op) :
    Pair (modulation y (grid.point y 0) op * f)
      (warp (op.frame y).h (op.frame y).d (op.frame y).ξ g) := by
  refine cong ?_ (hy.pos.mono (fun hy => modulate_full hy op g))
  exact ⟨modulation_band h.left .., modulation_band h.right ..,
    (modulation_band h.diff _ _ _).congr (.of_forall (mul_sub ..))⟩

lemma pulse {f g : Hy Quad} (h : ∀ s : Hy (Fin 4), Pair (f s) (g s))
    (op : Hy Op) {p : Hy Powers} (hp : Std YY p) :
    Pair (raw y (grid.point y 0) op p f) ((op.frame y).pulse p g) :=
  ((quad (fun s => (h s).filter hy (input_legal hy op s (std_left hp s)))).x_pow
    hy op (hp.map Prod.snd)).modulate hy op

end Pair

/-- Full decoder on ideal stamped inputs. -/
def ideal [Device] [UIdx] (d : Decoder) (y : ℕ) (bits : ℤ → Bool) : Signal :=
  d.run y (d.atD 0 (stamped y stampOrder bits))

section
variable [Device] {y : Hy ℕ} (hy : AliveYear y) {d : Hy Decoder} (hd : OK d)
    {bits : Hy (ℤ → Bool)} (hb : Ev (BitsFit y bits))
    {c : Hy Chan} (hc : Ev (c ∈ channels))
include hy hd hb hc

lemma compare_output :
    Pair (output d y (grid.point y 0) (atlas y bits) c) (ideal d y bits c) := by
  let seed : Hy (Bool → Slots) := fun b =>
    d.atD 0 (if b then stamped y stampOrder bits else atlas y bits)
  let r : Hy (Bool → Rule) := fun b =>
    if b then fullRule d y else cutRule d y (grid.point y 0)
  refine Pair.closed.run (r := r) (f := seed) ?_ ?_ c hc
  · intro op ho c hc i hi p hp f hf
    exact (Pair.pulse hy hf op (std_power hp)).filter hy (hd.legal hy ho hc hi hp)
  · intro s c hc
    have ht := hd.tag (some (.d 0,s)) (.of_forall (by simp)) c hc
    exact ⟨(atlas_band hy bits).smul₀ ht, (stamped_band hy hb stampOrder).smul₀ ht,
      ((atlas_diff hy hb).smul₀ ht).congr (.of_forall (smul_sub ..))⟩

lemma response_cost (q : Hy ℝ) :
    Cost 0 (response y (packet d y c) bits q) :=
  (Cost.of_bound ((compare_output hy hd hb hc).left.bound q)).congr
    (output_atlas hy d bits c q)

lemma response_diff (q : Hy ℝ) :
    Cost (100*A) (response y (packet d y c) bits q - ideal d y bits c q) :=
  (Cost.of_bound ((compare_output hy hd hb hc).diff.bound q)).congr
    ((output_atlas hy d bits c q).mono (congrArg (· - ideal d y bits c q)))

end

/-! ## Germs: inputs

We consider shifts x ↦ x + b s where b costs β. Until the final
linear operation we evaluate at q ↦ q + b s, so the fine coordinate
is constant. All we need for modulation is the rate in the *wide*
coordinate.
-/

section
omit [SpecTheory]
open Micro (cis)

def wideKey : Op → ℤ
  | .direct _ _ k => k.1
  | _ => 0

section
omit [Scale] [Fact Scale.Ok]

lemma iter_cis (j : ℕ) (t : ℝ) :
    iteratedDeriv j cis t = Complex.I^j * cis t := by
  induction j generalizing t with
  | zero => rw [iteratedDeriv_zero, pow_zero, one_mul]
  | succ j ih =>
    rw [iteratedDeriv_succ, funext ih,
      ((Micro.hasDerivAt_cis _).const_mul _).deriv, pow_succ, mul_assoc]

lemma mode_shift (k : Mode) (t u z : ℝ) :
    mode k (t+u) z = mode k t z * cis (Real.pi * k.1 * u) := by
  rw [mode, mode, Micro.cis, ← Complex.exp_add, mul_comm Complex.I,
    ← add_mul, ← Complex.ofReal_add]
  congr 3
  ring

variable [UIdx]

lemma wide_shift (y : ℕ) (q b s : ℝ) :
    grid.wide y (q+b*s) = grid.wide y q + (b/grid.radius y)*s := by
  rw [Grid.wide, Grid.wide, add_sub_right_comm, add_div, mul_div_right_comm]

lemma fine_shift (y : ℕ) (x q d : ℝ) :
    fineAt y (x+d) (q+d) = fineAt y x q := by
  rw [fineAt, fineAt, add_sub_add_right_eq_sub]

lemma modulation_shift (y x q b s op) :
    modulation y (x+b*s) op (q+b*s) =
      modulation y x op q * cis (Real.pi * wideKey op * ((b/grid.radius y)*s)) := by
  cases op with
  | direct j u k =>
    simp only [modulation, wideKey, wide_shift, fine_shift, mode_shift]
  | _ => simp [modulation, wideKey, fine_shift]

end

omit [Fact Scale.Ok] in
lemma smooth_cis : Smooth 0 1 cis := by
  refine ⟨.of_forall one_pos, .of_forall Micro.contDiff_cis, fun j _ q => ?_⟩
  refine .of_one (.of_ev_eq (.of_forall ?_))
  intro
  simp [jet, iter_cis]

lemma mode_germ {n : Hy ℤ} (hn : Std YY n) {u : Hy ℝ} (hu : Cost ι u) :
    Germ 0 (fun s => cis (Real.pi * n * (u*s))) := by
  have h := ((Cost.const Real.pi).mul_left (Cost.std (hn.map Int.cast))).mul_left hu
  simpa only [zero_add, mul_assoc] using smooth_cis.germ 0 (d := Real.pi*n*u)
    (by simpa only [div_one] using h)

omit [Scale] [Fact Scale.Ok] in
lemma element_std {α : Type} {s : Hy (Finset α)} (hs : Std YY s)
    {i : Hy α} (hi : Ev (i ∈ s)) : Std YY i :=
  (hs.map (fun s => (s : Set α))).of_mem_finite (.of_forall (Finset.finite_toSet _)) hi

lemma stamp_germ {u : Hy ℝ} (hu : Cost ι u) (t z : Hy ℝ) :
    Germ 0 (fun s => (stamp stampOrder (t + u*s) z : ℂ)) := by
  have hm : Std YY stampOrder := by upar
  simp only [← sum_stampModes]
  refine Germ.sum (hm.map stampModes) fun k hk => ?_
  have hs := element_std (hm.map stampModes) hk
  simp only [mode_shift]
  exact (Germ.const (Cost.std (hm.map₂ hs stampCoeff))).mul_left
    ((Germ.const (.of_one (.of_ev_eq (.of_forall
      (Complex.norm_exp_ofReal_mul_I _))))).mul_left (mode_germ (hs.map Prod.fst) hu))

variable [Device]

omit [Scale] [Fact Scale.Ok] in
lemma cut_distance [UIdx] {y : ℕ} {t t' : ℝ} (h : bandCut y t ≠ bandCut y t') :
    |1 - abs t| ≤ 2*strip y + |t-t'| := by
  have he : |abs t - abs t'| ≤ |t-t'| := abs_abs_sub_abs_le_abs_sub ..
  have he' := abs_le.mp he
  have ha := abs_nonneg (t-t')
  rw [abs_le]
  constructor
  · have hp := strip_pos y
    by_contra! e
    have a : bandCut y t = 0 := not_not.mp fun g =>
      (not_lt.mpr (by linarith only [e,hp,ha])) (ramp_supp g)
    have b : bandCut y t' = 0 := not_not.mp fun g =>
      (not_lt.mpr (by linarith only [e,hp,he'])) (ramp_supp g)
    exact h (a.trans b.symm)
  · by_contra! e
    exact h ((ramp_one (by linarith only [e,ha])).trans
      (ramp_one (by linarith only [e,he'])).symm)

omit [Fact Scale.Ok] in
lemma ramp_cost (y : Hy ℕ) (z : Hy ℝ) : Cost 0 (ramp y z) :=
  (Cost.const 1).of_le (.of_forall (ramp_abs ..))

variable {y : Hy ℕ} (hy : AliveYear y)
include hy

lemma band_germ {u : Hy ℝ} (hu : Cost ι u) (t z : Hy ℝ) :
    Germ 0 (fun s => stamp stampOrder (t+u*s) z * (bandCut y (t+u*s) : ℂ)) := by
  have hc : Cost 0 (bandCut y t) := ramp_cost y _
  refine ((stamp_germ hu t z).mul_left (Germ.const hc.ofReal)).close fun s hs => ?_
  simp only [← mul_sub]
  let v : Hy ℝ := t + u*s
  by_cases e : Ev (bandCut y v = bandCut y t)
  · exact Cost.of_zero (e.mono fun e => by rw [e, sub_self, mul_zero])
  have hdist : Cost ι (1 - abs v) :=
    (((Cost.const 2).mul_left (exactStrip hy).cost).add (hu.mul_right hs).abs).of_le
      ((ev_not.mpr e).mono fun h => by
        simpa only [v, add_sub_cancel_left, Real.norm_eq_abs] using cut_distance h)
  have hs1 : Cost ι (stamp 1 v z) :=
    ((Cost.const 10).mul_left hdist.abs).of_le (.of_forall (stamp_one_band v z))
  have hs2 : Cost (ι * stampOrder) (stamp stampOrder v z) := by
    simpa only [stamp_pow, one_mul] using hs1.pow (by upar : Std YY stampOrder)
  exact (hs2.ofReal.mul_right ((ramp_cost y _).ofReal.sub hc.ofReal)).mono (by upar)

variable {b : Hy ℝ} (hb : Cost β b)
include hb

lemma wide_cost : Cost ι (b / grid.radius y) :=
  (hb.div (exactRadius hy)).mono (by upar)

lemma paint_germ (x q : Hy ℝ) :
    Germ 0 (fun s => paint y (x+b*s) (q+b*s)) := by
  simp only [paint, wide_shift, fine_shift, Complex.ofReal_mul]
  exact (band_germ hy (wide_cost hy hb) _ _).mul_left (Germ.const (ramp_cost y _).ofReal)

lemma modulation_germ {op : Hy Op} (ho : Ev (op ∈ ops)) (x q : Hy ℝ) :
    Germ 0 (fun s => modulation y (x+b*s) op (q+b*s)) := by
  simp only [modulation_shift]
  have hn := (element_std (std_ops.mono (by decide)) ho).map wideKey
  exact (Germ.const (.of_one (.of_ev_eq (.of_forall (modulation_abs ..))))).mul_left
    (mode_germ hn (wide_cost hy hb))

lemma x_germ (op : Hy Op) {q : Hy ℝ} (hq : Cost e (q-1)) :
    Germ 0 (fun s => (op.frame y).X (q+b*s)) := by
  have hs : ExactCost (e/2) (op.frame y).span := exactH hy (by upar)
  refine (Germ.affine ((hq.div hs).ofReal.mono (by upar))
    ((hb.div hs).ofReal.mono (by upar))).of_eq fun _ _ => .of_forall ?_
  intro
  rw [Frame.X, add_sub_right_comm, add_div, mul_div_right_comm,
    Complex.ofReal_add, Complex.ofReal_mul]

end

/-! ## Germs through the quartic steps -/

omit [Scale] [SpecTheory] [Fact Scale.Ok] in
lemma offset_formula {K f : Spec1} (hK : Integrable K) (hf : MB f) (z t : ℝ) :
    Integrable (fun x => K (x+t) * f (z-x)) ∧
    blur K f (z+t) = ∫ x, K (x+t) * f (z-x) := by
  let F (u) := K (z+t-u) * f u
  have e : (fun x => K (x+t) * f (z-x)) = (fun x => F (z-x)) := by
    funext x
    unfold F
    rw [show z+t-(z-x) = x+t by abel]
  rw [blur_eq hK hf, e, integral_sub_left_eq_self F]
  exact ⟨(hf.integrable hK (z+t)).comp_sub_left z, rfl⟩

structure Travels (b : Hy ℝ) (f : Hy (ℝ → Spec1)) : Prop where
  band (s : Hy ℝ) : Band 0 (f s)
  germ (q : Hy ℝ) : Germ 0 (fun s => f s (q+b*s))

namespace Travels

variable {b : Hy ℝ} {f : Hy (ℝ → Spec1)}

lemma closed : Closed (Travels b) := by
  refine ⟨?_, ⟨fun _ => Band.zero, fun _ => Germ.zero⟩,
    fun h g => ⟨fun s => (h.band s).add (g.band s), fun q => (h.germ q).add (g.germ q)⟩⟩
  local_fields; show_local <;> decide

lemma smul (h : Travels b f) {c : Hy ℂ} (hc : Cost 0 c) :
    Travels b (fun s => c • f s) :=
  ⟨fun s => (h.band s).smul₀ hc.bound_one, fun q => (Germ.const hc).mul_left (h.germ q)⟩

lemma quad {F : Hy (ℝ → Quad)}
    (h : ∀ i : Hy (Fin 4), Travels b (fun s => F s i)) :
    Travels b (fun s q => quad (fun i => F s i q)) :=
  ⟨fun s => band_quad (fun i => (h i).band s),
    fun q => ((((h 0).germ q).mul_left ((h 1).germ q)).mul_left ((h 2).germ q).conj).mul_left
      ((h 3).germ q).conj⟩

variable [Device] {y : Hy ℕ} (hy : AliveYear y)
include hy

lemma filter (h : Travels b f) {H : Hy ℝ} {k : Hy ℕ} {m : Hy Mask}
    (hl : Legal H k m) :
    Travels b (fun s => blur (compactK y H m.1) (f s)) := by
  refine ⟨fun s => hl.band hy (h.band s), fun q => ?_⟩
  let K : Hy Spec1 := compactK y H m.1
  have hw := hl.wash hy
  have hi : Ev (Integrable K) := hw.rapid_self.mono Rapid.integrable
  have he (s : Hy ℝ) : Ev (Integrable (fun x => K x * f s (q+b*s-x)) ∧
      blur K (f s) (q+b*s) = ∫ x, K x * f s (q+b*s-x)) := by
    filter_upwards [hi, (h.band s).rapid] with _ hi hr
    simpa only [add_zero] using offset_formula hi hr.mb (q+b*s) 0
  refine (Germ.integral (F := fun s x => f s (q+b*s-x))
    hi (.of_real hw.l1) (fun s _ => (he s).left) ?_).of_eq
    (fun s _ => (he s).right)
  intro x _
  simp only [add_sub_right_comm]
  exact h.germ _

variable (hb : Cost β b)
include hb

lemma factor (h : Travels b f) (op : Hy Op) {j : Hy ℕ} (hj : Std YY j) :
    Travels b (fun s => (op.frame y).X^j * f s) := by
  have hband (s : Hy ℝ) : Band 0 ((op.frame y).X^j * f s) :=
    (frame_ok hy op).mul_X_pow (.const _) hj (h.band s)
  refine ⟨hband, fun q => ?_⟩
  by_cases hq : Cost e (q-1)
  · exact ((x_germ hy hb op hq).pow hj).mul_left (h.germ q)
  refine Germ.of_small fun s hs => ?_
  have hoff : ¬ q+b*s-1 ≲[sub] hh ^ e := by
    intro hc
    exact hq (((Cost.of_real hc).sub ((hb.mul_right hs).mono (by upar))).of_eq
      (.of_forall (by intro; abel)))
  have ht := (hband s).tails _ hoff _ (.const 0)
  simp only [pow_zero, mul_one] at ht
  exact hy.ok.negl_iff.mp ht _ (by upar)

lemma raw_germ {F : Hy (ℝ → Quad)}
    (h : ∀ i : Hy (Fin 4), Travels b (fun s => F s i))
    {op : Hy Op} (ho : Ev (op ∈ ops))
    {p : Hy Powers} (hp : Std YY p) (x : Hy ℝ) :
    Travels b (fun s => raw y (x+b*s) op p (F s)) := by
  have g : Travels b (fun s => combine y op p (F s)) :=
    quad fun i => (h i).filter hy (input_legal hy op i (std_left hp i))
  have g' := g.factor hy hb op (hp.map Prod.snd)
  exact ⟨fun s => modulation_band (g'.band s) ..,
    fun q => (modulation_germ hy hb ho x q).mul_left (g'.germ q)⟩

lemma feeds_travel {d : Hy Decoder} (hd : OK d) (x : Hy ℝ)
    {i : Hy Input} (hi : Ev (i ∈ inputs))
    {p : Hy Powers} (hp : Ev (p ∈ powers order)) :
    Travels b (fun s => feeds d y (x+b*s) (paint y (x+b*s)) i p) := by
  have hpnt : Travels b (fun s => paint y (x+b*s)) :=
    ⟨fun _ => paint_band hy _, paint_germ hy hb x⟩
  have hseed : All (Travels b) (fun s => d.atD 0 (paint y (x+b*s))) :=
    fun _ c hc => hpnt.smul (.of_one (hd.tag _ (.of_forall (by simp)) c hc))
  have step (op : Hy Op) (ho : Ev (op ∈ ops)) :
      Preserves (Travels b) (fun s => cutRule d y (x+b*s)) op :=
    fun _ hc _ hi _ hp _ hf =>
      (raw_germ hy hb hf ho (std_power hp) x).filter hy (hd.legal hy ho hc hi hp)
  exact raw_germ hy hb ((closed.stage (fun op ho _ => step op ho) hseed).group hi)
    (.of_forall out_mem) (std_power hp) x

end Travels

/-! ## Germs through the final mask and packet certification -/

omit [SpecTheory] in
lemma Germ.integral_box {a : Hy ℝ} {F : Hy (ℝ → ℝ → ℂ)}
    (hi : ∀ s : Hy ℝ, Cost 0 s → Ev (Integrable (F s)))
    (hs : ∀ s : Hy ℝ, Cost 0 s → ∀ x : Hy ℝ, Ev (F s x ≠ 0) → Ev (|x| ≤ 1))
    (hg : ∀ x : Hy ℝ, Germ a (fun s => F s x)) :
    Germ a (fun s => ∫ x, F s x) := by
  let k := (Set.Icc (-1) 1).indicator (fun _ : ℝ => (1 : ℂ))
  have hk : Integrable k := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have e (s : Hy ℝ) (h : Cost 0 s) : Ev ((fun x => k x * F s x) = F s) := by
    refine (show Ev (∀ x, k x * F s x = F s x) from ev_forall.mpr (fun x => ?_)).mono funext
    by_cases g : Ev (F s x = 0)
    · filter_upwards [g] with _ g
      rw [g, mul_zero]
    filter_upwards [hs s h x (ev_not.mpr g)] with _ hx
    have hm : x ∈ Set.Icc (-1) 1 := abs_le.mp hx
    rw [show k x = 1 from Set.indicator_of_mem hm _, one_mul]
  refine (Germ.integral (F := F) (.of_forall hk) (Cost.const _) ?_ (fun x _ => hg x)).of_eq ?_
  · intro s h
    filter_upwards [e s h, hi s h] with _ he hi
    rwa [he]
  intro s h
  filter_upwards [e s h] with _ he
  rw [he]

omit [SpecTheory] in
lemma smooth_of_wash {μ : Hy ℝ} {k : Hy ℕ} {K : Hy Spec1}
    (hw : Wash μ k 0 K) (hk : Ev (cpOrder ≤ k)) (hμ : ExactCost (1-σF) μ) :
    Smooth (-2) μ K := by
  refine ⟨hw.pos, ?_, fun j hj x => ?_⟩
  · filter_upwards [hw.diff,hk] with _ hd hk
    exact hd.of_le (by exact_mod_cast hk)
  · have h : Cost 0 (μ^(j+1) * ‖iteratedDeriv j K x‖) := by
      have e : Ev (j ≤ k) := by filter_upwards [hj,hk] with _ a b using a.trans b
      simpa only [pow_zero, mul_one] using Cost.of_real (hw.weight _ e _ (.const 0) x)
    refine ((h.div hμ).mono (by upar)).of_le ?_
    filter_upwards [hw.pos] with _ hp
    rw [jet, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hp.le,
      pow_succ', mul_assoc, mul_div_cancel_left₀ _ hp.ne']

section
variable [Device] {y : Hy ℕ} (hy : AliveYear y)
    {a b : Hy ℝ} (ha : Cost (1-σT) (a-b))
include hy ha

lemma Travels.final {f : Hy (ℝ → Spec1)} (h : Travels b f)
    {k : Hy ℕ} {m : Hy Mask}
    (hl : Legal (cal.h y ^ σF) k m) (q : Hy ℝ) :
    Germ (-2) (fun s => blur (compactK y (cal.h y ^ σF) m.1) (f s) (q+a*s)) := by
  let μ : Hy ℝ := cal.h y / cal.h y ^ σF
  let K : Hy Spec1 := compactK y (cal.h y ^ σF) m.1
  have hμ : ExactCost (1-σF) μ := by
    simpa only [Real.rpow_one] using
      (exactH hy (.const 1)).div (exactH hy (a := σF) (by upar))
  have hw : Wash μ (k-2) 0 K := hl.wash hy
  have hs := smooth_of_wash hw (hl.high.mono Nat.le_sub_of_add_le) hμ
  let F : Hy (ℝ → ℝ → ℂ) := fun s x => K (x+(a-b)*s) * f s (q-x+b*s)
  have e (s : Hy ℝ) :
      Ev (Integrable (F s) ∧ blur K (f s) (q+a*s) = ∫ x, F s x) := by
    filter_upwards [hw.rapid_self,(h.band s).rapid] with _ hK hf
    rw [show q+a*s = q+b*s+(a-b)*s by ring]
    simpa only [F,add_sub_right_comm] using
      offset_formula hK.integrable hf.mb (q+b*s) ((a-b)*s)
  refine (Germ.integral_box (F := F) (fun s _ => (e s).left) ?_ ?_).of_eq
    (fun s _ => (e s).right)
  · intro s hs x hx
    have hn : Ev (K (x+(a-b)*s) ≠ 0) := hx.mono left_ne_zero_of_mul
    have hc : Cost post x := by
      simpa only [add_sub_cancel_right] using
        (compact_supp_post hy hn).sub ((ha.mul_right hs).mono (by upar))
    exact (hc.norm_lt (.const one_pos) (by upar) (by upar) (.const _)).mono le_of_lt
  · intro x
    exact (hs.germ x ((ha.div hμ).mono (by upar))).mul_right (h.germ (q-x))

variable {d : Hy Decoder} (hd : OK d)
    {c : Hy Chan} (hc : Ev (c ∈ channels))
include hd hc

lemma packet_germ (hb : Cost β b) (q x : Hy ℝ) :
    Germ (-2) (fun s => packet d y c (q+a*s) (x+b*s)) := by
  simp only [packet, output_eq, Finset.sum_apply]
  exact Germ.sum std_inputs fun i hi => Germ.sum std_powers fun p hp =>
    (Travels.feeds_travel hy hb hd x hi hp).final hy ha
      (hd.legal hy (.of_forall out_mem) hc hi hp) q

omit ha

lemma packet_ok : PacketOK y (packet d y c) where
  cost := packet_cost hy hd hc
  inside _ _ h := (packet_support hy h).1
  narrow _ _ h := (packet_support hy h).2
  local_germ q x := by
    have h := (exactPitch hy).cost
    simpa only [zero_mul, add_zero] using
      packet_germ hy (Cost.zero.sub h) hd hc (h.mono (by upar)) q x
  diag_germ x := packet_germ hy (.diff_of_eq (.of_forall rfl)) hd hc (exactRad hy).cost 1 x

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Decoder
