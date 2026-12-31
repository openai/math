module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRoundHeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral

/-!
# Cylinder calculus for diffraction

On the radial cylinder we use variables `(r, t, n)` for signed
radius, time, and direction respectively. Here are

* The basic differentiations `dz`, especially rotations and
  their second-order Casimir.
* Calculus per radial slice.
* Ultraproduct estimates on those slices (energy by parts).
* Cylinder vs Cartesian `Major`.

The integral estimates are phrased both with norms and with majorants.
Some detail in crossing this bridge pays off by considerably simplifying
the estimates in the core of L6.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix Ultra.Grow

open WJ Ultra
open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev N := V 3
abbrev Y := ℝ × N
abbrev Z := ℝ × Y

abbrev circle (n : N) := rad n = 1
abbrev roundY (y : Y) := circle y.2
abbrev round (z : Z) := roundY z.2

def ray (z : Z) : X := tx z.2.1 (z.1 • z.2.2)

def side : Measure Y := volume.prod (roundArea 3)
instance : IsLocallyFiniteMeasure side := by unfold side; infer_instance

def dz (v : Z → Z) (f : Z → E) (z : Z) := fderiv ℝ f z (v z)

abbrev sm (f : Z → E) (z : Z) := ContDiffAt ℝ ∞ f z
def Sm (f : Z → E) := ∀ ⦃z⦄, round z → sm f z

section

variable {f g : Z → E} {z : Z} {v w : Z → Z}

lemma sm.dz (h : sm f z) (hv : sm v z) : sm (dz v f) z :=
  (h.fderiv_right le_rfl).clm_apply hv

lemma sm.df (h : sm f z) : DifferentiableAt ℝ f z :=
  h.differentiableAt (by decide)

lemma dz_dz (h : sm f z) (hw : sm w z) :
    dz v (dz w f) z =
      fderiv ℝ (fderiv ℝ f) z (v z) (w z) + fderiv ℝ f z (dz v w z) := by
  unfold dz
  rw [fderiv_clm_apply ((h.fderiv_right (m := ∞) le_rfl).differentiableAt (by decide)) hw.df]
  simp [add_comm]

lemma dz_swap (h : sm f z) (hv : sm v z) (hw : sm w z) :
    dz v (dz w f) z = dz w (dz v f) z + fderiv ℝ f z (dz v w z - dz w v z) := by
  rw [dz_dz h hw, dz_dz h hv, h.isSymmSndFDerivAt (by simp) (v z) (w z), map_sub]; abel

lemma dz_congr (h : f =ᶠ[𝓝 z] g) : dz v f z = dz v g z := by
  unfold dz; rw [h.fderiv_eq]

lemma dz_add (h : sm f z) (k : sm g z) :
    dz v (fun z => f z + g z) z = dz v f z + dz v g z := by
  unfold dz; rw [fderiv_fun_add h.df k.df]; rfl

lemma dz_sub (h : sm f z) (k : sm g z) :
    dz v (fun z => f z - g z) z = dz v f z - dz v g z := by
  unfold dz; rw [fderiv_fun_sub h.df k.df]; rfl

lemma dz_smul {a : Z → ℝ} (h : sm a z) (k : sm f z) :
    dz v (fun z => a z • f z) z = dz v a z • f z + a z • dz v f z := by
  unfold dz
  rw [fderiv_fun_smul h.df k.df]
  simp [add_comm]

lemma dz_mul {a b : Z → ℝ} (h : sm a z) (k : sm b z) :
    dz v (fun z => a z * b z) z = dz v a z * b z + a z * dz v b z :=
  dz_smul h k

lemma dz_sum {ι : Type} [Fintype ι] {f : ι → Z → E}
    (h : ∀ i, sm (f i) z) :
    dz v (fun z => ∑ i, f i z) z = ∑ i, dz v (f i) z := by
  unfold dz
  rw [fderiv_fun_sum (fun i _ => (h i).df), sum_apply]

lemma dz_fst : dz v Prod.fst z = (v z).1 := by
  unfold dz; rw [fderiv_fst]; rfl
lemma dz_t : dz v (fun z => z.2.1) z = (v z).2.1 := by
  unfold dz
  rw [(hasFDerivAt_snd (𝕜 := ℝ) (p := z)).fst.fderiv]; rfl

lemma dz_const (e : E) : dz v (fun _ => e) z = 0 := by simp [dz]

end

/-! ## Vector fields -/

abbrev Idx := Fin 3
def nxt (i : Idx) := i + 1
def prv (i : Idx) := i + 2

def turn (i : Idx) : N →L[ℝ] N :=
  (ContinuousLinearMap.proj (R := ℝ) (nxt i)).smulRight (Pi.single (prv i) 1) -
    (ContinuousLinearMap.proj (prv i)).smulRight (Pi.single (nxt i) 1)

lemma turn_eq (i : Idx) (n : N) :
    turn i n = n (nxt i) • (Pi.single (prv i) 1 : N) - n (prv i) • (Pi.single (nxt i) 1 : N) :=
  rfl

lemma turn_dot (i : Idx) (n : N) : n ⬝ᵥ turn i n = 0 := by
  simp [turn_eq, dotProduct_sub, dotProduct_smul]
  ring

def vr (_ : Z) : Z := (1,0,0)
def vt (_ : Z) : Z := (0,1,0)
def vo (i : Idx) (z : Z) : Z := (0,0,turn i z.2.2)
abbrev Dr := dz (E := E) vr
abbrev Dt := dz (E := E) vt
abbrev O (i : Idx) := dz (E := E) (vo i)

section

variable {f g : Z → E} {z : Z}

lemma sr : sm vr z := contDiffAt_const
lemma st : sm vt z := contDiffAt_const
lemma so (i : Idx) : sm (vo i) z :=
  contDiffAt_const.prodMk (contDiffAt_const.prodMk
   ((turn i).contDiff.contDiffAt.comp z contDiffAt_snd.snd))

lemma sm.dr (h : sm f z) : sm (Dr f) z := h.dz sr
lemma sm.dt (h : sm f z) : sm (Dt f) z := h.dz st
lemma sm.o (h : sm f z) (i : Idx) : sm (O i f) z := h.dz (so i)

lemma dz_vo {v : Z → Z} (i : Idx) : dz v (vo i) z = vo i (v z) := by
  unfold dz vo
  let o : Z →L[ℝ] Z := .prod 0 (.prod 0
    ((turn i).comp ((ContinuousLinearMap.snd ..).comp (ContinuousLinearMap.snd ..))))
  change fderiv ℝ o z _ = o _
  rw [o.fderiv]

lemma dz_dt_dr (h : sm f z) :
    Dt (Dr f) z = Dr (Dt f) z := by
  unfold Dt Dr
  rw [dz_swap h st sr]; unfold vr vt; simp [dz_const]

lemma dz_dr_o (h : sm f z) (i : Idx) :
    Dr (O i f) z = O i (Dr f) z := by
  unfold Dr O
  rw [dz_swap h sr (so i), dz_vo]
  unfold vr
  simp [vo, dz_const, show ((0,0,0) : Z) = 0 from rfl]

lemma dz_dt_o (h : sm f z) (i : Idx) :
    Dt (O i f) z = O i (Dt f) z := by
  unfold Dt O
  rw [dz_swap h st (so i), dz_vo]
  unfold vt
  simp [vo, dz_const, show ((0,0,0) : Z) = 0 from rfl]

lemma nxt2 (i : Idx) : nxt (nxt i) = prv i := by revert i; decide
lemma prv2 (i : Idx) : prv (prv i) = nxt i := by revert i; decide
lemma nxt_prv (i : Idx) : nxt (prv i) = i := by revert i; decide
lemma prv_nxt (i : Idx) : prv (nxt i) = i := by revert i; decide
omit [NormedSpace ℝ E] in
lemma cycle_sum (i : Idx) (f : Idx → E) : ∑ j, f j = f i + f (nxt i) + f (prv i) := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp [nxt, prv] <;> abel

abbrev Tangent (v : Z → Z) (z : Z) := z.2.2 ⬝ᵥ (v z).2.2 = 0
lemma tr : Tangent vr z := dotProduct_zero _
lemma tt : Tangent vt z := dotProduct_zero _
lemma to_ (i : Idx) : Tangent (vo i) z := turn_dot ..

lemma circle.ne {n : N} (h : circle n) : n ≠ 0 := by
  rintro rfl
  simp [circle] at h

lemma circle.dir {n : N} (h : circle n) : dir n = n := by
  simpa only [h, one_smul] using rad_smul_dir n

lemma dz_on (hz : round z) (hf : sm f z) (hg : sm g z) {v : Z → Z} (hv : Tangent v z)
    (h : ∀ᶠ w in 𝓝 z, round w → f w = g w) :
    dz v f z = dz v g z := by
  let p (w : Z) := (w.1,w.2.1,dir w.2.2)
  have e : p z = z := by simp [p, circle.dir hz]
  have d := ((contDiffAt_dir (k := 1) (circle.ne hz)).differentiableAt one_ne_zero).hasFDerivAt
  have dp := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.fst.prodMk
    (d.comp z hasFDerivAt_snd.snd))
  change HasFDerivAt p _ _ at dp
  have t := dp.continuousAt.tendsto
  rw [e] at t
  have k : f ∘ p =ᶠ[𝓝 z] g ∘ p := by
    filter_upwards [t.eventually h, continuousAt_snd.snd.eventually_ne (circle.ne hz)]
      with w hw hn using hw (rad_dir hn)
  have df := hf.df
  have dg := hg.df
  rw [← e] at df dg
  have k' := k.fderiv_eq (𝕜 := ℝ)
  have fdp : fderiv ℝ p z (v z) = v z := by
    rw [dp.fderiv]
    change ((v z).1, (v z).2.1, fderiv ℝ dir z.2.2 (v z).2.2) = _
    rw [fderiv_dir (circle.ne hz), circle.dir hz, hv, hz, zero_smul, sub_zero, inv_one, one_smul]
  rw [fderiv_comp _ df dp.differentiableAt, fderiv_comp _ dg dp.differentiableAt, e] at k'
  unfold dz
  rw [← fdp, ← ContinuousLinearMap.comp_apply, k']
  rfl

lemma adj (i : Idx) (n : N) :
    turn (nxt i) (turn i n) - turn i (turn (nxt i) n) = - turn (prv i) n := by
  have a : nxt i ≠ prv i := by revert i; decide
  have b : i ≠ prv i := by revert i; decide
  have c : i ≠ nxt i := by revert i; decide
  simp [turn_eq, nxt2, prv_nxt, nxt_prv, prv2, Pi.single_eq_of_ne c,
    Pi.single_eq_of_ne b, Pi.single_eq_of_ne c.symm, Pi.single_eq_of_ne b.symm,
    Pi.single_eq_of_ne a, Pi.single_eq_of_ne a.symm]

lemma o_swap (h : sm f z) (i : Idx) :
    O i (O (nxt i) f) z = O (nxt i) (O i f) z - O (prv i) f z := by
  unfold O
  rw [dz_swap h (so _) (so _), dz_vo, dz_vo,
    show vo (nxt i) (vo i z) - vo i (vo (nxt i) z) = -vo (prv i) z by
      simp [vo, adj],
    map_neg, ← sub_eq_add_neg]
  rfl

def lap (f : Z → E) (z : Z) := ∑ i, O i (O i f) z

lemma sm.lap (h : sm f z) : sm (lap f) z :=
  ContDiffAt.sum fun i _ => (h.o i).o i

lemma o_lap (h : Sm f) (hz : round z) (i : Idx) : O i (lap f) z = lap (O i f) z := by
  have aux (i j : Idx) :
      O j (O i (O (nxt i) f)) z =
        O j (O (nxt i) (O i f)) z - O j (O (prv i) f) z := by
    have a := h hz
    unfold O
    rw [← dz_sub ((a.o i).o _) (a.o _)]
    refine dz_on hz ((a.o _).o _) (((a.o i).o _).sub (a.o _)) (to_ _) ?_
    exact .of_forall fun w hw => o_swap (h hw) i
  have s := o_swap ((h hz).o (nxt i)) i
  have t := o_swap ((h hz).o (prv i)) (prv i)
  have a := aux i (nxt i)
  have b := aux (prv i) (prv i)
  rw [nxt_prv, prv2] at t b
  have e : O i (lap f) z = ∑ j, O i (O j (O j f)) z :=
    dz_sum fun j => ((h hz).o j).o j
  rw [e, lap, cycle_sum i, cycle_sum i, s, a, b, t]
  abel

end

/-! ## Slices -/

lemma side_ae : ∀ᵐ y ∂side, roundY y :=
  Measure.quasiMeasurePreserving_snd.ae Round.ae_unit

def block (d : ℝ) := Icc (-d) d ×ˢ {n : N | circle n}

lemma compact_block (d : ℝ) : IsCompact (block d) :=
  isCompact_Icc.prod (isCompact_rad_eq _)

structure Field (f : Z → E) : Prop where
  sm : Sm f
  tail (r : ℝ) : ∃ d : ℝ, ∀ᶠ s in 𝓝 r, ∀ y, roundY y → y ∉ block d → f =ᶠ[𝓝 (s,y)] 0

namespace Field
variable {f g : Z → E}

lemma add (h : Field f) (k : Field g) : Field (fun z => f z + g z) where
  sm _ hz := (h.sm hz).add (k.sm hz)
  tail r := by
    obtain ⟨d,a⟩ := h.tail r
    obtain ⟨d',b⟩ := k.tail r
    use max d d'
    filter_upwards [a,b] with s a b y hy hne
    have p {x : ℝ} (l : x ≤ max d d') : y ∉ block x := fun e =>
      hne ⟨⟨(neg_le_neg l).trans e.1.1,e.1.2.trans l⟩, e.2⟩
    simpa using! (a y hy (p (le_max_left ..))).add (b y hy (p (le_max_right ..)))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma derive {g : Z → F} (h : Field f) (k : Sm g)
    (h0 : ∀ z, f =ᶠ[𝓝 z] 0 → g z = 0) : Field g where
  sm := k
  tail r := by
    obtain ⟨d,p⟩ := h.tail r
    exact ⟨d,p.mono fun s a y u v => (a y u v).eventually_nhds.mono fun z hz => h0 z hz⟩

lemma dz {v : Z → Z} (h : Field f) (k : Sm v) : Field (Drum.dz v f) :=
  h.derive (fun _ hz => (h.sm hz).dz (k hz)) fun _ e => (dz_congr e).trans (dz_const _)

lemma dr (h : Field f) : Field (Dr f) := h.dz fun _ _ => sr
lemma dt (h : Field f) : Field (Dt f) := h.dz fun _ _ => st
lemma o (h : Field f) (i : Idx) : Field (O i f) := h.dz fun _ _ => so i

lemma smul (h : Field f) {a : Z → ℝ} (k : Sm a) : Field (fun z => a z • f z) :=
  h.derive (fun _ hz => (k hz).smul (h.sm hz))
    fun _ e => by simp [e.self_of_nhds]

lemma neg (h : Field f) : Field (fun z => - f z) :=
  h.derive (fun _ hz => (h.sm hz).neg) fun _ e => by simp [e.self_of_nhds]
lemma sub (h : Field f) (k : Field g) : Field (fun z => f z - g z) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

lemma zero : Field (fun _ => (0 : E)) :=
  ⟨fun _ _ => contDiffAt_const, fun _ => ⟨0, .of_forall fun _ _ _ _ => .rfl⟩⟩

lemma sum {ι : Type} {f : ι → Z → E} (h : ∀ i, Field (f i)) {s : Finset ι} :
    Field (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i _ e ih => simp only [Finset.sum_insert e]; exact (h i).add ih

lemma lap (h : Field f) : Field (lap f) := sum fun i => (h.o i).o i

lemma mul {f g : Z → ℝ} (h : Field f) (k : Field g) : Field (fun z => f z * g z) :=
  k.smul h.sm

lemma mul_right {f g : Z → ℝ} (h : Field f) (k : Sm g) : Field (fun z => f z * g z) := by
  simpa only [smul_eq_mul, mul_comm] using h.smul k

lemma sq {f : Z → ℝ} (h : Field f) : Field (fun z => f z ^ 2) := by
  simpa only [pow_two] using h.mul h

lemma integrable (h : Field f) (r : ℝ) : Integrable (fun y => f (r,y)) side := by
  obtain ⟨d,p⟩ := h.tail r
  have c : ContinuousOn (fun y => f (r,y)) (block d) := fun y e =>
    ((h.sm (z := (r,y)) e.2).continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  refine ((c.integrableOn_compact (compact_block d)).integrable_indicator
    (compact_block d).measurableSet).congr ?_
  filter_upwards [side_ae] with y u
  by_cases e : y ∈ block d
  · rw [indicator_of_mem e]
  · exact (indicator_of_notMem e _).trans (p.self_of_nhds y u e).self_of_nhds.symm

end Field

def avg (r : ℝ) (f : Z → ℝ) : ℝ := ∫ y, f (r,y) ∂side

section
variable {r : ℝ} {f g : Z → ℝ}

lemma avg_eq (h : ∀ y, roundY y → f (r,y) = g (r,y)) : avg r f = avg r g :=
  integral_congr_ae (side_ae.mono h)

lemma avg_add (h : Field f) (k : Field g) :
    avg r (fun z => f z + g z) = avg r f + avg r g :=
  integral_add (h.integrable r) (k.integrable r)

lemma avg_sub (h : Field f) (k : Field g) :
    avg r (fun z => f z - g z) = avg r f - avg r g :=
  integral_sub (h.integrable r) (k.integrable r)

lemma avg_sum {ι : Type} [Fintype ι] {f : ι → Z → ℝ} (h : ∀ i, Field (f i)) :
    avg r (fun z => ∑ i, f i z) = ∑ i, avg r (f i) :=
  integral_finsetSum _ fun i _ => (h i).integrable _

lemma Field.deriv (h : Field f) (r : ℝ) :
    HasDerivAt (fun s => avg s f) (avg r (Dr f)) r := by
  obtain ⟨d,p⟩ := h.tail r
  have m := (compact_block d).measurableSet
  have a := hasDerivAt_setIntegral_compact (μ := side)
    (f := fun s y => f (s,y)) (x := r) (compact_block d)
    (fun y hy => (h.sm (z := (r,y)) hy.2).of_le (by decide))
  rw [← integral_indicator m] at a
  refine (a.congr_of_eventuallyEq ?_).congr_deriv (integral_congr_ae ?_)
  · filter_upwards [p] with s a
    rw [← integral_indicator m]
    apply integral_congr_ae
    filter_upwards [side_ae] with y u
    by_cases e : y ∈ block d
    · rw [indicator_of_mem e]
    · rw [indicator_of_notMem e]; exact (a y u e).self_of_nhds
  · filter_upwards [side_ae] with y u
    by_cases e : y ∈ block d
    · rw [indicator_of_mem e]
      exact ((h.sm (z := (r,y)) u).df.hasFDerivAt.comp_hasDerivAt r
        ((hasFDerivAt_id r).prodMk (hasFDerivAt_const y r)).hasDerivAt).deriv
    · rw [indicator_of_notMem e]
      symm
      exact (dz_congr (p.self_of_nhds y u e)).trans (dz_const _)

lemma Field.o_avg (h : Field f) (i : Idx) : avg r (O i f) = 0 := by
  refine (integral_prod _ ((h.o i).integrable _)).trans ?_
  refine (integral_congr_ae (g := fun _ => (0 : ℝ)) (.of_forall fun t => ?_)).trans (integral_zero ..)
  let j (n : N) : Z := (r,t,n)
  have a := Round.integral_skew (turn i).toLinearMap (turn_dot i)
    (f := f ∘ j) fun n e =>
      ((h.sm (z := j n) e).of_le (by decide)).comp n (by unfold j; fun_prop)
  refine (integral_congr_ae ?_).trans a
  filter_upwards [Round.ae_unit] with n e
  rw [((h.sm (z := j n) e).df.hasFDerivAt.comp n
    ((hasFDerivAt_const r n).prodMk ((hasFDerivAt_const t n).prodMk (hasFDerivAt_id n)))).fderiv]
  rfl

lemma Field.dt_avg (h : Field f) : avg r (Dt f) = 0 := by
  obtain ⟨d,p⟩ := h.tail r
  have i := h.dt.integrable r
  refine (integral_prod_symm _ i).trans ?_
  refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero ..)
  filter_upwards [Round.ae_unit, i.prod_left_ae] with n hn hi
  let g (t : ℝ) := f (r,t,n)
  have z (t : ℝ) (ht : t ∉ Icc (-d) d) : 0 = g t :=
    (p.self_of_nhds (t,n) hn (fun e => ht e.1)).self_of_nhds.symm
  refine (integral_of_hasDerivAt_of_tendsto (f := g) (n := 0) (m := 0)
    (fun t => ?_) hi (tendsto_const_nhds.congr' ?_) (tendsto_const_nhds.congr' ?_)).trans (sub_self _)
  · exact ((h.sm (z := (r,t,n)) hn).df.hasFDerivAt.comp t
      ((hasFDerivAt_const (𝕜 := ℝ) r t).prodMk
        ((hasFDerivAt_id t).prodMk (hasFDerivAt_const n t)))).hasDerivAt
  · exact (eventually_lt_atBot (-d)).mono fun t ht => z t (fun e => ht.not_ge e.1)
  · exact (eventually_gt_atTop d).mono fun t ht => z t (fun e => ht.not_ge e.2)

/-! ### Ellipticity -/

lemma o_parts (h : Field f) (k : Field g) (i : Idx) :
    avg r (fun z => O i f z * g z) = - avg r (fun z => f z * O i g z) := by
  rw [eq_neg_iff_add_eq_zero, ← avg_add ((h.o i).mul k) (h.mul (k.o i))]
  refine (avg_eq ?_).trans ((h.mul k).o_avg i)
  intro y hy; exact (dz_mul (h.sm hy) (k.sm hy)).symm

lemma dt_parts (h : Field f) (k : Field g) :
    avg r (fun z => Dt f z * g z) = - avg r (fun z => f z * Dt g z) := by
  rw [eq_neg_iff_add_eq_zero, ← avg_add (h.dt.mul k) (h.mul k.dt)]
  refine (avg_eq ?_).trans (h.mul k).dt_avg
  intro y hy; exact (dz_mul (h.sm hy) (k.sm hy)).symm

lemma lap_parts (h : Field f) (k : Field g) :
    avg r (fun z => lap f z * g z) = -∑ i, avg r (fun z => O i f z * O i g z) := by
  unfold lap
  simp only [Finset.sum_mul]
  rw [avg_sum (fun i => ((h.o i).o i).mul k), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => o_parts (h.o i) k i

def energy (f : Z → ℝ) (r : ℝ) := avg r (fun z => f z ^ 2)

lemma enn : 0 ≤ energy f r := integral_nonneg fun _ => sq_nonneg _

lemma lap_energy (h : Field f) :
    energy (lap f) r = ∑ i, ∑ j, energy (O j (O i f)) r := by
  simp only [energy, pow_two]
  rw [lap_parts h h.lap, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← neg_neg (∑ _, _), ← lap_parts (h.o i) (h.o i)]
  refine congrArg Neg.neg (avg_eq fun y hy => ?_)
  rw [o_lap h.sm (z := (r,y)) hy, mul_comm]

end

/-! ## Slice estimates -/

open Gauge
abbrev Slice := Major side

lemma slice_round : Slice (fun y _ => Ev (roundY y)) := Major.ae (.of_forall side_ae)

variable {f : Hy (Z → ℝ)} {r A B : Hy ℝ} {b : Budget}

section
variable {b : Budget} {R : Hy ℝ → Hy ℝ → Prop} [rel : GRel R b]
include rel

lemma avg_price (h : Slice fun y C => R (f (r,y)) (A*C^2)) : R (avg r f) A := by
  refine (gbound_major_one.mpr ?_).lintegral_real
  refine h.mono fun y C a => GRel.pre (b.of_bound ?_) a
  ugrow []

lemma slice_price (h : Ev (Field f)) :
    R (energy f r) (A^2) ↔ Slice (fun y C => R (f (r,y)) (A*C)) := by
  constructor
  · intro k
    have g : GBound R (L2 side) (fun y => f (r,y)) A := by
      refine GBound.lof_integral_sq ?_ ?_ <;> simp only [Real.norm_eq_abs, sq_abs]
      · exact h.mono fun h => h.sq.integrable _
      · exact k
    refine g.major.mono fun y C a => GRel.pre (b.of_bound ?_) a
    ugrow []
  · intro k
    refine avg_price (k.mono fun y C a => ?_)
    rcases rel.either with rfl|rfl <;> ugrow [a]

end

lemma slice_all {ι : Sort*} [Countable ι] {P : Hy Y → Hy ℝ → ι → Prop}
    (h : ∀ i, Slice fun y C => P y C i) :
    Slice (fun y C => ∀ i, P @y @C i) := Major.all h

lemma lap_second (h : Ev (Field f)) (k : energy (lap f) r ≲[b] A^2) :
    Slice (fun y C => ∀ i j, O i (O j f) (r,y) ≲[b] A*C) := by
  apply slice_all; intro i; apply slice_all; intro j
  refine (slice_price (h.mono fun h => (h.o j).o i)).mp ?_
  refine Budget.Bound.trans (b.of_bound ?_) k
  have e : Ev (0 ≤ energy (O i (O j f)) r ∧ energy (O i (O j f)) r ≤ energy (lap f) r) := by
    filter_upwards [h] with t h
    rw [lap_energy h]
    exact ⟨enn, (Finset.single_le_sum (f := fun i => energy (O i (O j f)) r)
      (fun _ _ => enn) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun j => ∑ i, energy (O i (O j f)) r)
        (fun _ _ => Finset.sum_nonneg fun _ _ => enn) (Finset.mem_univ j))⟩
  ugrow [e]

lemma lap_elliptic {err : Hy (Z → ℝ)}
    (h : Ev (Field f)) (k : Slice fun y C => (lap f (r,y) - err (r,y) ≲[b] A*C) ∧
      ∀ D : Hy ℝ, (∀ i j, O i (O j f) (r,y) ≲ D) → err (r,y) ≺₀ D) :
    energy (lap f) r ≲[b] A^2 := by
  by_contra e
  let d : Hy ℝ := √(energy (lap f) r)
  have d0 : Ev (d^2 = energy (lap f) r) := .of_forall (Real.sq_sqrt enn)
  have a := lap_second (b := Budget.base) h (r := r) (A := d) (by ugrow [d0])
  have bad : energy (lap f) r ≺₀[Budget.base] d^2 := by
    refine (slice_price (h.mono fun h => h.lap)).mpr ?_
    majorize [k,a] with y C p q
    have l : lap f (r,y) - err (r,y) ≺₀[b] d*C := by ugrow [d0, e, p.1]
    ugrow [l,p.2 (d*C) (fun i j => by ugrow [q i j])]
  exact e (by ugrow [d0,bad])

lemma lap_first {D : Hy ℝ} (h : Ev (Field f))
    (a : Slice (fun y C => f (r,y) ≲[b] A*C))
    (k : Slice (fun y C => lap f (r,y) ≲[b] B*C))
    (d : A*B ≲[b] D^2) :
    Slice (fun y C => ∀ i, O i f (r,y) ≲[b] D*C) := by
  have u : avg r (fun z => lap f z * f z) ≲[b] D^2 := by
    apply avg_price
    majorize [a,k] with y C p q
    ugrow [p,q,d]
  apply slice_all
  intro i; refine (slice_price (h.mono fun h => h.o i)).mp ?_
  have e : Ev (0 ≤ energy (O i f) r ∧
      energy (O i f) r ≤ -avg r (fun z => lap f z * f z)) := by
    filter_upwards [h] with t h
    rw [lap_parts h h, neg_neg]
    simp only [← pow_two]
    exact ⟨enn, Finset.single_le_sum (f := fun i => energy (O i f) r)
      (fun _ _ => enn) (Finset.mem_univ i)⟩
  ugrow [e,u]

def dtN : ℕ → (Z → E) → Z → E
| 0, f => f
| n+1, f => Dt (dtN n f)

lemma Field.tN {f : Z → E} (h : Field f) (n : ℕ) : Field (dtN n f) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact ih.dt

lemma slice_hom (h : Ev (Field f)) (r : Hy ℝ) (b : Budget) :
    Slice (fun y C => f (r,y) ≲[b] √(energy f r)*C) :=
  (slice_price h).mp (by
    have k : Ev (0 ≤ energy f r) := .of_forall enn
    ugrow [k])

lemma time_interp {K : Hy ℝ} (h : Ev (Field f))
    (a : Slice (fun y C => f (r,y) ≲[b] A*C))
    (tail : ∀ᶠ n in atTop, Slice (fun y C => dtN n f (r,y) ≲[b] A*K^n*C)) (n : ℕ) :
    Slice (fun y C => dtN n f (r,y) ≲[b] A*K^n*C) := by
  let v (n : ℕ) : Hy ℝ := energy (dtN n f) r
  have hh (n : ℕ) : Ev (Field (dtN n f)) := h.mono fun h => h.tN _
  have pos (n : ℕ) : Ev (0 ≤ v n) := .of_forall enn
  have step (n : ℕ) : v (n+1) ≲[b] √(v n) * √(v (n+2)) := by
    have z : avg r (fun z => dtN n f z * dtN (n+2) f z) ≲[b] √(v n) * √(v (n+2)) := by
      apply avg_price
      majorize [slice_hom (hh n) r b, slice_hom (hh (n+2)) r b] with y C p q
      unfold v
      ugrow [p,q]
    have e : Ev (v (n+1) = -avg r (fun z => dtN n f z * dtN (n+2) f z)) := by
      filter_upwards [hh n] with t k
      simpa only [v, energy, dtN, pow_two] using dt_parts (r := r) k k.dt
    ugrow [z,e]
  refine (slice_price (hh n)).mp ?_
  change v n ≲[b] _
  induction n with
  | zero =>
    simp only [pow_zero,mul_one]; exact (slice_price h).mpr a
  | succ n ih =>
    by_contra e
    have w (j : ℕ) (hj : n ≤ j) :
        (v j * K^2 ≺[b] v (j+1)) ∧ ((A*K^(j+1))^2 ≺[b] v (j+1)) := by
      induction j, hj using Nat.le_induction with
      | base =>
        simp only [pow_succ] at e ⊢
        ugrow [e,ih]
      | succ j _ ih =>
        simp only [pow_succ] at ih ⊢
        ugrow [ih,step j,pos j,pos (j+2)]
    obtain ⟨m,hm⟩ := eventually_atTop.1 tail
    let k := max n m
    exact ((w k (le_max_left ..)).2) ((slice_price (hh _)).mpr
      (hm _ ((le_max_right ..).trans (Nat.le_succ _))))

/-! ## Iterated ring quantifier -/

def R (W : Scale) : Hy (ℝ → ℝ) := fun r => W.K⁻¹ + |r|

abbrev Radii (W : Scale) (P : Hy ℝ → Hy ℝ → Prop) :=
  Major volume fun r C => P r (√(R W r) * C)

abbrev Disk (W : Scale) (P : Hy Z → Hy ℝ → Prop) :=
  Radii W fun r B => Slice fun y C => P (r,y) (B*C)

variable {W : Scale}
namespace Disk
variable {P Q : Hy Z → Hy ℝ → Prop}

lemma of_forall (h : ∀ z M, P z M) : Disk W P :=
  Major.of_forall fun _ _ => Major.of_forall fun _ _ => h _ _
lemma mp (p : Disk W P) (q : Disk W fun z M => P @z @M → Q @z @M) : Disk W Q := by
  majorize [p,q] with r B a b
  exact Major.mp a b

lemma all {ι : Sort*} [Countable ι] {p : Hy Z → Hy ℝ → ι → Prop}
    (h : ∀ i, Disk W fun z M => p z M i) : Disk W fun z M => ∀ i, p @z @M i := by
  refine (Major.all h).mono ?_
  exact fun _ _ hs => Major.all hs

end Disk

scoped syntax "drum" "[" term,* "]" " with" (ppSpace colGt term:max)+ : tactic
macro_rules
  | `(tactic| drum [$hs,*] with $[$xs:term]*) => do
    let mut proof ← `(Disk.of_forall ?_)
    for h in hs.getElems do proof ← `(Disk.mp $h $proof)
    `(tactic| (refine $proof; intro $[$xs:term]*))

lemma disk_round : Disk W (fun z _ => Ev (round z)) :=
  Major.of_forall fun _ _ => slice_round

/-- A radius for reading off radiation data. Superpolynomial. -/
def far (W : Scale) : Hy ℝ := W.K ^ Real.log W.K - W.K⁻¹

lemma far_huge (W : Scale) : Ev (0 < far W) ∧ 1 ≺[W.poly] far W := by
  have h : 1 ≺[W.poly] W.K ^ Real.log W.K := by
    apply W.negl_iff.mpr
    intro n
    filter_upwards [W.huge.one_lt, W.huge.log _ (.const (n:ℝ))] with i a b
    rw [abs_one,mul_one,← Real.rpow_natCast]
    exact (Real.rpow_lt_rpow_of_exponent_lt a b).trans_le (le_abs_self _)
  unfold far
  constructor
  · filter_upwards [W.huge.one_lt, W.log_pos] with i a b
    exact sub_pos.mpr ((inv_lt_one_of_one_lt₀ a).trans (Real.one_lt_rpow a b))
  · ugrow [h,W.K_poly]

lemma far_all (W : Scale) (r : Hy ℝ) (h : r ≲[W.poly] 1) : Ev (|r| ≤ far W) := by
  have k : r ≺[W.poly] far W := by ugrow [h,far_huge W]
  filter_upwards [(far_huge W).1, W.negl_iff.mp k 0] with i p e
  simpa only [pow_zero,one_mul,abs_of_pos p] using e.le

lemma Rprops (W : Scale) (r : Hy ℝ) :
    Ev (0 < R W r) ∧ R W r ≐ W.K⁻¹ + |r| := by
  unfold R
  exact ⟨W.K_pos.mono (fun p => add_pos_of_pos_of_nonneg (inv_pos.mpr p) (abs_nonneg _)), by ugrow []⟩

private lemma radial_log {d x : ℝ} (d0 : 0 < d) (h : 0 ≤ x) :
    (∫ r in Icc (-x) x, ‖(d + |r|)⁻¹‖) = 2 * (Real.log (d+x) - Real.log d) := by
  have i : Continuous (fun r => ‖(d + |r|)⁻¹‖) := by
    fun_prop (disch := intro; positivity)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    ((neg_nonpos.mpr h).trans h), ← intervalIntegral.integral_add_adjacent_intervals
    (i.intervalIntegrable _ 0) (i.intervalIntegrable _ _)]
  have e := intervalIntegral.integral_comp_neg (fun r => ‖(d + |r|)⁻¹‖) (a := 0) (b := x)
  simp only [neg_zero, abs_neg] at e
  rw [← e, ← two_mul]
  have k : ∀ t ∈ uIcc 0 x, HasDerivAt (fun s => Real.log (d+s)) ‖(d+|t|)⁻¹‖ t := by
    rw [uIcc_of_le h]
    intro t ht
    have q := add_pos_of_pos_of_nonneg d0 ht.1
    rw [abs_of_nonneg ht.1, Real.norm_of_nonneg (inv_pos.mpr q).le]
    simpa using ((hasDerivAt_id' t).const_add d).log q.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt k (i.intervalIntegrable ..), add_zero]

lemma radii_far (W : Scale) :
    Radii W (fun r B => Ev (|r| ≤ far W) → 1 ≲[W.sub] B) := by
  have h : (fun r => (R W r)⁻¹) ≲g[W.sub, L1 (volume.restrict (Icc (-(far W)) (far W)))] 1 := by
    refine GBound.lof_integral ?_ ?_
    · filter_upwards [W.K_pos] with i k
      unfold R
      exact (show Continuous _ from by
        fun_prop (disch := intro; positivity)).continuousOn.integrableOn_compact isCompact_Icc
    · have e : Ev ((∫ r in Icc (-(far W)) (far W), ‖(R W r)⁻¹‖) =
          2*(Real.log W.K * Real.log W.K - -Real.log W.K)) := by
        filter_upwards [W.K_pos,(far_huge W).1] with i k p
        unfold R
        rw [radial_log (inv_pos.mpr k) p.le, far, add_sub_cancel,
          Real.log_rpow k, Real.log_inv]
      ugrow [W.huge.log_subpow,e]
  refine ((Major.restrict_iff (.of_forall measurableSet_Icc)).mp h.major1).mono ?_
  intro r B p e
  ugrow [p (e.mono fun v => abs_le.mp v),Rprops W r]

lemma radii_tiny (W : Scale) {d : Hy ℝ} (e : d ≺ 1) :
    Radii W (fun r B => Ev (|r| ≤ |d|) → R W r + W.a ≺ B^2) := by
  have h : (fun _ => (1:ℝ)) ≺₀g[L1 (volume.restrict (Icc (-|d|) |d|))] 1 := by
    refine GBound.lof_integral (.of_forall (integrable_const _)) ?_
    simp only [norm_one, setIntegral_const, Real.volume_real_Icc, smul_eq_mul, mul_one]
    simp only [sub_neg_eq_add, (show ∀ x : ℝ, max (|x|+|x|) 0 = |x|+|x| from fun x => max_eq_left (by positivity))]
    ugrow [e]
  majorize [(Major.restrict_iff (.of_forall measurableSet_Icc)).mp h.major1, radii_far W]
    with r B p q hr
  have u := q (far_all W r (by ugrow [e,hr]))
  have k : W.a ≺[W.sub] (√(R W r)*B)^2 := by ugrow [u,W.a_sub]
  ugrow [p (hr.mono fun v => abs_le.mp v),k,Rprops W r]

namespace Radii
variable {P Q : Hy ℝ → Hy ℝ → Prop}
lemma of_forall (h : ∀ r B, P r B) : Radii W P := Major.of_forall fun _ _ => h _ _
lemma mp (p : Radii W P) (q : Radii W fun r B => P @r @B → Q @r @B) : Radii W Q := Major.mp p q

end Radii

scoped syntax "rings" "[" term,* "]" " with" (ppSpace colGt term:max)+ : tactic
macro_rules
  | `(tactic| rings [$hs,*] with $[$xs:term]*) => do
    let mut proof ← `(Radii.of_forall ?_)
    for h in hs.getElems do proof ← `(Radii.mp $h $proof)
    `(tactic| (refine $proof; intro $[$xs:term]*))

lemma radii_pos (W : Scale) : Radii W (fun r B => Ev (r ≠ 0 ∧ 0 < B)) := by
  majorize [Major.pos (.of_forall (by infer_instance)),
    Major.ae (.of_forall (show ∀ᵐ x : ℝ, x ≠ 0 from by simp [ae_iff]))] with r C pos ne
  filter_upwards [pos, ne, (Rprops W r).1] with i p n h
  exact ⟨n,mul_pos (Real.sqrt_pos_of_pos h) p⟩

lemma major_pull {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Hy (Measure α)} {ν : Hy (Measure β)} {g : Hy (α → β)}
    {P : Hy β → Hy ℝ → Prop}
    (e : Ev (MeasurePreserving g μ ν)) (h : Major ν P) : Major μ (fun x C => P (g x) C) := by
  obtain ⟨s,w,k,l,p⟩ := h
  refine ⟨fun x => s (g x), fun x => w (g x), ?_, ?_, fun _ => p _⟩
  · filter_upwards [k,e] with i k e using e.quasiMeasurePreserving.ae k
  · filter_upwards [l,e] with i l e using l.lmp e

lemma slice_shift {P : Hy Y → Hy ℝ → Prop} (h : Slice P) (s : Hy ℝ) :
    Slice (fun y C => P (y.1+s, y.2) C) :=
  major_pull (.of_forall ((measurePreserving_add_right volume s).prod (.id _))) h

def mirror (z : Z) : Z := (-z.1,z.2.1,-z.2.2)

lemma Disk.reflect {P : Hy Z → Hy ℝ → Prop} (h : Disk W P) :
    Disk W (fun z M => P (mirror z) M) := by
  have a := major_pull (.of_forall (Measure.measurePreserving_neg _)) h
  majorize [a] with r B p
  simp only [R, abs_neg] at p
  exact major_pull (.of_forall ((MeasurePreserving.id _).prod
    (Round.orthogonal (-LinearMap.id) (fun n => rad_neg n)))) p

/-! ## Transport energy -/

def run (c : Idx → Z → ℝ) (f : Z → ℝ) (z : Z) :=
  Dr f z - Dt f z + ∑ i, c i z * O i f z

def twist (c : Idx → Z → ℝ) (z : Z) := ∑ i, O i (c i) z

private lemma drift {c : Idx → Z → ℝ} {f : Z → ℝ} (h : Field f)
    (k : ∀ i, Sm (c i)) (r : ℝ) :
    deriv (energy f) r = avg r (fun z => f z * (2 * run c f z + twist c z * f z)) := by
  let F (z : Z) := f z ^ 2
  let g (i : Idx) (z : Z) := c i z * F z
  have a : Field F := h.sq
  have d (i : Idx) : Field (g i) := a.smul (k i)
  refine (a.deriv r).deriv.trans ?_
  have e : avg r (Dr F) = avg r (fun z => Dr F z - Dt F z + ∑ i, O i (g i) z) := by
    have q (i : Idx) := (d i).o i
    rw [avg_add (a.dr.sub a.dt) (Field.sum q), avg_sub a.dr a.dt, avg_sum q]
    simp only [a.dt_avg, (d _).o_avg, Finset.sum_const_zero, sub_zero, add_zero]
  refine e.trans (avg_eq fun y hy => ?_)
  let z : Z := (r,y)
  have hz : round z := hy
  have b (i : Idx) : O i (g i) z = O i (c i) z * F z + c i z * O i F z :=
    dz_mul (k i hz) (a.sm hz)
  have s (v : Z → Z) : dz v F z = dz v f z * (2 * f z) := by
    unfold F
    simp only [pow_two]
    rw [dz_mul (h.sm hz) (h.sm hz)]
    ring
  simp only [← show z = (r,y) from rfl, b]
  unfold run twist Dr Dt O
  simp only [s]
  simp only [← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul]
  unfold F
  ring

lemma Field.avg_continuous {f : Z → ℝ} (h : Field f) :
    Continuous (fun r => avg r f) :=
  continuous_iff_continuousAt.mpr fun r => (h.deriv r).continuousAt

lemma Field.energy_cd {f : Z → ℝ} (h : Field f) : ContDiff ℝ 1 (energy f) := by
  let F (z : Z) := f z ^ 2
  have a : Field F := h.sq
  have d (r : ℝ) : HasDerivAt (energy f) (avg r (Dr F)) r := a.deriv r
  refine contDiff_one_iff_deriv.mpr ⟨fun r => (d r).differentiableAt, ?_⟩
  rw [show _root_.deriv (energy f) = _ from funext fun r => (d r).deriv]
  exact a.dr.avg_continuous

lemma uI_diff {f : ℝ → ℝ} (h : ContDiff ℝ 1 f) (r s : ℝ) :
    |f s - f r| = |∫ x in uIcc r s, deriv f x| := by
  have e {a b} (l : a ≤ b) : f b - f a = ∫ x in uIcc a b, deriv f x := by
    rw [uIcc_of_le l, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le l,
      intervalIntegral.integral_deriv_eq_sub' f rfl (fun x _ => h.differentiable one_ne_zero x)
        (contDiff_one_iff_deriv.mp h).2.continuousOn]
  obtain l | l := le_total r s
  · rw [e l]
  · rw [abs_sub_comm, e l, uIcc_comm]

lemma tiny_deriv (W : Scale) {u : Hy (ℝ → ℝ)} {r s : Hy ℝ} (h : Ev (ContDiff ℝ 1 u))
    (k : Radii W fun x d => Ev (x ∈ uIcc r s) → R W x * deriv u x ≺₀ A*d^2) :
    u s - u r ≺₀ A := by
  have a : deriv u ≺₀g[L1 (volume.restrict (uIcc r s))] A := by
    refine gbound_major_one.mpr
      ((Major.restrict_iff (.of_forall measurableSet_uIcc)).mpr (k.mono ?_))
    intro x C p hx
    ugrow [p hx,Rprops W x]
  have e : Ev (|u s - u r| = |∫ x in uIcc r s, deriv u x|) :=
    h.mono fun h => uI_diff h _ _
  ugrow [a.lintegral_real,e]

def SlowTurning (W : Scale) (c : Hy (Idx → Z → ℝ)) : Prop :=
  Ev (∀ i, Sm (c i)) ∧
  Radii W fun r d => ∀ y : Hy Y, Ev (roundY y) → R W r * twist c (r,y) ≺₀ d^2

variable {c : Hy (Idx → Z → ℝ)} {r s : Hy ℝ}

lemma carry
    (h : Ev (Field f)) (k : SlowTurning W c)
    (ini : Slice (fun y C => f (s,y) ≲[W.sub] A*C))
    (est : ∀ M : Hy ℝ, A ≺[W.sub] M →
      Radii W fun t d => Ev (t ∈ uIcc s r) →
        Slice (fun y C => f (t,y) ≲ M*C) →
        Slice (fun y C => R W t * run c f (t,y) ≺₀ M*d^2*C)) :
    Slice (fun y C => f (r,y) ≲[W.sub] A*C) := by
  have ex : Ev (∃ t ∈ uIcc s r, ∀ u ∈ uIcc s r, energy f u ≤ energy f t) :=
    h.mono fun h => isCompact_uIcc.exists_isMaxOn nonempty_uIcc h.energy_cd.continuous.continuousOn
  obtain ⟨t,ht⟩ := ev_exists.mp ex
  refine (slice_price h).mp ?_
  by_contra e
  let M : Hy ℝ := √(energy f t)
  have m : Ev (energy f t = M^2) := .of_forall (Real.sq_sqrt enn).symm
  have b (u : Hy ℝ) (hu : Ev (u ∈ uIcc s r)) : energy f u ≲[Budget.base] M^2 := by
    have l : Ev (0 ≤ energy f u ∧ energy f u ≤ energy f t) :=
      (ht.and hu).mono fun p => ⟨enn,p.1.2 u p.2⟩
    ugrow [l,m]
  have big : A ≺[W.sub] M := by ugrow [e,b r (.of_forall right_mem_uIcc)]
  have bad : energy f t - energy f s ≺₀ M^2 := by
    apply tiny_deriv W (h.mono fun h => h.energy_cd)
    rings [k.2,est M big] with u d twist_small rhs hu
    have hx : Ev (u ∈ uIcc s r) :=
      (ht.and hu).mono fun p => uIcc_subset_uIcc left_mem_uIcc p.1.1 p.2
    have l := (slice_price h).mp (b u hx)
    have a : avg u (fun z => f z * (2 * run c f z + twist c z * f z))
        ≺₀[Budget.base] M^2*d^2 / R W u := by
      apply avg_price
      majorize [l,rhs hx (l.mono fun _ _ h => by ugrow [h]),slice_round] with y C v w r
      ugrow [v,w,twist_small y r,Rprops W u]
    have eq : Ev (deriv (energy f) u = avg u (fun z => f z * (2 * run c f z + twist c z * f z))) :=
      (h.and k.1).mono fun p => drift p.1 p.2 u
    ugrow [eq,a,Rprops W u]
  exact big (by ugrow [m,bad,(slice_price h).mpr ini,big])

lemma transport
    (h : Ev (Field f)) (k : SlowTurning W c)
    (ini : Slice (fun y C => f (s,y) ≲[W.sub] A*C))
    (band : Ev (uIcc s r ⊆ Icc (-(far W)) (far W)))
    (rhs : Disk W fun z M => Ev (z.1 ∈ uIcc s r) →
      R W z.1 * run c f z ≲[W.sub] A*M) :
    Slice (fun y C => f (r,y) ≲[W.sub] A*C) := by
  refine carry h k ini ?_
  intro M big
  unfold Disk at rhs
  rings [rhs,radii_far W] with t d p q ht _
  have b := q ((band.and ht).mono fun p => abs_le.mpr (p.1 p.2))
  majorize [p] with y C p
  ugrow [p ht,b,big]

/-! ## Cartesian bridge -/

lemma rays_preserving :
    MeasurePreserving ray ((radialLaw 3).prod side) volume := by
  have txp : MeasurePreserving (fun y : Y => tx y.1 y.2) (volume.prod volume) volume := by
    rw [show (fun y : Y => tx y.1 y.2) = ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm : Y → X) from by funext y i; fin_cases i <;> rfl]
    exact (measurePreserving_piFinSuccAbove (fun _ : Fin 4 => (volume : Measure ℝ)) 0).symm
  have swap : MeasurePreserving Prod.swap ((radialLaw 3).prod (volume : Measure ℝ))
      (volume.prod (radialLaw 3)) := ⟨measurable_swap, Measure.prod_swap⟩
  exact txp.comp (((MeasurePreserving.id volume).prod Round.polar).comp
    ((measurePreserving_prodAssoc ..).comp ((swap.prod (.id _)).comp
      (measurePreserving_prodAssoc ..).symm)))

private abbrev tally (f : X → ℝ) (r : ℝ) := r^2 * avg r (fun z => f (ray z))

private lemma tally_mass {f : X → ℝ} (h : Integrable f) :
    IntegrableOn (tally f) (Ioi 0) ∧ (∫ x, f x) = ∫ r in Ioi (0:ℝ), tally f r := by
  have a := rays_preserving.integrable_comp_of_integrable h
  constructor
  · have i := a.integral_prod_left
    rw [radialLaw, integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (.of_forall (fun _ => ENNReal.ofReal_lt_top))] at i
    norm_num [ENNReal.toReal_ofReal (sq_nonneg _)] at i
    exact i
  · rw [← rays_preserving.map_eq, integral_map rays_preserving.measurable.aemeasurable
      (rays_preserving.map_eq.symm ▸ h.1), integral_prod (fun z => f (ray z)) a, Round.integral_radial]
    rfl

/-- The Lorentzian cylinder sees every Cartesian envelope. -/
private lemma envelope {s : X → Prop} {w : X → ℝ}
    (hs : ∀ᵐ x, s x) (hw : L1 volume w 1) :
    ∃ m, L1 (volume.restrict (Ioi (0:ℝ))) m 1 ∧
      ∀ᵐ r : ℝ, 0 < r → (∀ᵐ y ∂side, s (ray (r,y))) ∧
        L1 side (fun y => w (ray (r,y))) (m r / r^2) := by
  obtain ⟨_,f,i,d,l⟩ := hw
  let p (r : ℝ) := (∀ᵐ y ∂side, s (ray (r,y))) ∧
    L1 side (fun y => w (ray (r,y))) (avg r (fun z => f (ray z)))
  have a : ∀ᵐ r ∂radialLaw 3, p r := by
    filter_upwards [
      Measure.ae_ae_of_ae_prod (rays_preserving.quasiMeasurePreserving.ae hs),
      Measure.ae_ae_of_ae_prod (rays_preserving.quasiMeasurePreserving.ae d),
      (rays_preserving.integrable_comp_of_integrable i).prod_right_ae] with r sr dr ir
    have pos : 0 ≤ avg r (fun z => f (ray z)) :=
      integral_nonneg_of_ae (dr.mono fun _ e => (norm_nonneg _).trans e)
    exact ⟨sr,pos,_,ir,dr,le_refl _⟩
  have b : ∀ᵐ r ∂volume.restrict (Ioi 0), p r := by
    rw [radialLaw, ae_withDensity_iff (by fun_prop)] at a
    filter_upwards [a, ae_restrict_mem measurableSet_Ioi] with r ar hr
    have : 0 < r := hr
    exact ar (by positivity)
  obtain ⟨k, e⟩ := tally_mass i
  refine ⟨tally f, ⟨zero_le_one,_,k,?_,e ▸ l⟩, ?_⟩
  · exact b.mono fun r h => (Real.norm_of_nonneg
      (mul_nonneg (sq_nonneg r) h.2.1)).le
  · filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp b] with r br hr
    rw [tally, mul_div_cancel_left₀ _ (by positivity)]
    exact br hr

lemma see_positive {P : Hy X → Hy ℝ → Prop} (h : Major volume P) :
    Disk W (fun z M => Ev (0 < z.1) → P (ray z) (M / (√(R W z.1)*z.1))) := by
  obtain ⟨s,w,hs,hw,p⟩ := h
  obtain ⟨m,e⟩ := ev_exists.mp ((hs.and hw).mono fun h => envelope h.1 h.2)
  have a := (Major.restrict_iff (.of_forall measurableSet_Ioi)).mp (Major.weight (e.mono And.left))
  majorize [a, Major.nonneg, Major.ae (e.mono And.right)] with r b h b0 k
  by_cases u : Ev (0 < r)
  · have l := u.mp k
    have v : (fun y => w (ray (r,y))) ≲g[L1 side] m r / r^2 :=
      ⟨_,l.mono And.right,by ugrow []⟩
    majorize [Major.ae (l.mono And.left),Major.nonneg,v.major1] with y C g C0 vy _
    refine p _ _ g ?_ ?_
    · filter_upwards [u,b0,C0] with t _ _ _
      positivity
    · ugrow [vy,h u,Rprops W r]
  · exact Major.of_forall fun _ _ hu => (u hu).elim

lemma disk_ne : Disk W fun z _ => Ev (z.1 ≠ 0) :=
  (radii_pos W).mono fun _ _ h => Major.of_forall fun _ _ => h.mono And.left

lemma radius_ray {z : Z} (h : round z) : radius (ray z) = |z.1| := by
  simp [radius,ray,rad_smul,h]

lemma ray_mirror (z : Z) : ray (mirror z) = ray z := by simp [mirror, ray]

lemma RRprops (W : Scale) {z : Hy Z} (hz : Ev (round z)) :
    rr W.K (ray z) ≐ R W z.1 := by
  have e : Ev (radius (ray z) = |z.1|) := hz.mono fun h => radius_ray h
  ugrow [rr_size W (ray z),Rprops W z.1,e,W.K_pos]

lemma disk_pull {P : Hy X → Hy ℝ → Prop} (h : RingMajor W P) :
    Disk W (fun z M => ∃ L : Hy ℝ, (z.1*L ≐ R W z.1*M) ∧ P (ray z) L) := by
  have k := see_positive (W := W) h
  drum [disk_round,disk_ne,k,k.reflect] with z M hz ne p q
  by_cases a : Ev (0 < z.1)
  · refine ⟨_,?_,p a⟩
    ugrow [RRprops W hz,rr_size W (ray z),Rprops W z.1,a]
  · simp only [ray_mirror] at q
    simp only [mirror, R, abs_neg] at q
    refine ⟨_,?_,q ?_⟩
    · ugrow [RRprops W hz,rr_size W (ray z),Rprops W z.1,ne,W.K_pos]
    · exact ((ev_not.mpr a).and ne).mono fun h => neg_pos.mpr
        ((not_lt.mp h.1).lt_of_ne h.2)

/-- For a continuous diagnostic on a compact set.
An estimate in cylindrical majorants implies the Cartesian ring estimate. -/
lemma cart_out {f : Hy (X → ℝ)} {s : Hy (Set X)}
    (h : Ev (IsCompact s ∧ ContinuousOn f s))
    (k : Disk W fun z M => Ev (0 < z.1 ∧ ray z ∈ s) →
      z.1 * f (ray z) ≲[b] R W z.1*M*A) :
    RingMajor W fun x L => Ev (x ∈ s) → f x ≲[b] L*A := by
  let g : Hy (X → ℝ) := fun x => f x ^ 2 / rr W.K x ^ 3
  let F : Hy (X → ℝ) := s.indicator g
  have i : Ev (Integrable F ∧ ∀ x, 0 ≤ F x) := by
    filter_upwards [h,W.K_pos] with t h K
    have c := ((rr_info W.K).1.continuous).continuousOn (s := s)
    exact ⟨(((h.2.pow 2).div (c.pow 3) (fun x _ => pow_ne_zero _ (rr_pos K x).ne')).integrableOn_compact h.1)
      |>.integrable_indicator h.1.measurableSet, Set.indicator_nonneg (fun x _ =>
        div_nonneg (sq_nonneg _) (pow_nonneg (rr_pos K x).le _))⟩
  have on {x : Hy X} (e : Ev (x ∈ s)) : Ev (F x = f x ^ 2 / rr W.K x ^ 3) :=
    e.mono fun e => indicator_of_mem e g
  have j : tally F ≲g[b,L1 (volume.restrict (Ioi 0))] A^2 := by
    refine gbound_major_one.mpr
      ((Major.restrict_iff (.of_forall measurableSet_Ioi)).mpr ?_)
    majorize [k] with r d a hr
    have pos : Ev (0 < r) := hr
    have v : avg r (fun z => F (ray z)) ≲[b] A^2*d^2/r^2 := by
      apply avg_price
      majorize [a,slice_round] with y C p hy
      simp only at p
      by_cases e : Ev (ray (r,y) ∈ s)
      · have l := RRprops W (z := (r,y)) hy
        dsimp only at l
        ugrow [p (pos.and e),pos,on e,rr_size W (ray (r,y)),Rprops W r,l]
      · have t : Ev (F (ray (r,y)) = 0) :=
          (ev_not.mpr e).mono fun h => indicator_of_notMem h _
        ugrow [t]
    unfold tally
    ugrow [v]
  have e : Ev ((∫ x, ‖F x‖) = ∫ r in Ioi 0, tally F r) := by
    filter_upwards [i] with t i
    simpa only [Real.norm_of_nonneg (i.2 _)] using (tally_mass i.1).2
  have q : F ≲g[b, L1 volume] A^2 :=
    GBound.lof_integral (i.mono fun i => i.1.norm) (by ugrow [e,j.lintegral_real])
  majorize [q.major1] with x L p e
  ugrow [p,on e,rr_size W x]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum
