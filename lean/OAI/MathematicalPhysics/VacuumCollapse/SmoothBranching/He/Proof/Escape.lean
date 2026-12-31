module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Proof.Renewal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignEgPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierOperator
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.WaveEscape
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignUnitGrade
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.WC.SignWaveRegion
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Squeezing the test

The key one-step symbol inequality, using the escape function to
spend a tiny amount of room for angular tests. Includes the detuned
comparison.

* `Screen` gives tests with the endpoint squeeze specification
  from `Renewal`, and a bound on the energy flux symbol across
  the slab. `Screen.ride`: a consequence for actual rays; the
  operator-energy argument is separate.
* We build the test from a transported target times a scalar cutoff.
  Use a smooth ramp rectifying toward the interior of the tag;
  the slope from the escape correction to its argument suffices
  to pay both for motion of the cylinder and for the matrix rate.
* Wave comparisons via coefficient drift: Lemmas `screen_speed`
(normal comparison) and `screen_full` (high, fully damped comparison).
* Finally the quantization lemmas for these and related tests
(`Motor` interface; includes quantization of the local intertwiner).

Then we do the energy method itself:
* Prove `CostAPI` (rough application with sources).
* One-step energy between squeezed endpoints (`charge`).
* `Motor.upgrade` bootstraps a WP price, using a coercive squeezed test.
* `Ferry`: sign WP in a range of regularities.
`boat`: propagation based at the lowest of these.
We prove the renewable properties:
  * `Trip` for the boat and its shifts given tests,
  * `Push` (intertwining near the bridges) via a price estimate
    gaining regularity.
* `Valve` for transferring WP and flow through frames.

Cf. He (especially He3–4) of the manuscript.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Proof

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix FilterAll RealArith Ultra.Grow

open Set Filter Micro Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "Z" => PS 3
local notation "Mat " I:arg => Matrix I I ℂ
local notation "Vec " I:arg => (I → ℂ)

local notation "Shape " X:arg => (ℝ → Z → X)

variable {P : ℝ} {b : Budget}

section Symbols
open Function

section Escape

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Test (b : Budget) (P : ℝ) (F : Hy (Shape X)) : Prop where
  path : Ev (∃ T, Icc 0 P ⊆ T ∧ IsOpen T ∧ HPath T 20000 0 F)
  rim : Rim b P 20000 F

lemma Test.mono {F : Hy (Shape X)} (h : Test b P F) {b' : Budget} (hb : b ≤ b') :
    Test b' P F :=
  ⟨h.path, fun t ht y hy => (h.rim t ht y hy).mono_budget hb⟩

def along (p : Shape ℝ) (F : Shape X) : Shape X :=
  fun t z => hTime F t z + hamApply (p t) (F t) z

end

variable {I : Type} [Fintype I]

def burn (q : Shape ℝ) (a J : Shape (Mat I)) : Shape (Mat I) :=
  fun t z => hTime J t z + hamFlux (q t) (a t) (J t) z

/-- Energy flux bound. Normally H=0 suffices; for detuned comparison
H is an explicit cost growing with the damping frequency. -/
def Light (P : ℝ) (q : Hy (Shape ℝ)) (a J : Hy (Shape (Mat I))) (H : Hy ℝ) :=
  ∀ (s : Hy ℝ), Ev (s ∈ Icc 0 P) → ∀ z : Hy Z, Ev (z.2 ≠ 0) → ∀ v : Hy (Vec I),
    max 0 (quad (burn q a J s z) v) ≲ H * brk z.2 ^ (-(4/5) : ℝ) * ‖v‖^2

section
variable [DecidableEq I]

def Thick (P : ℝ) (J : Hy (Shape (Mat I))) :=
  ∃ c : ℝ, 0 < c ∧ Ev (∀ s ∈ Icc 0 P, ∀ z : Z, z.2 ≠ 0 →
    ∀ v, c * quad 1 v ≤ quad (J s z) v)

def Screen (b : Budget) (P : ℝ)
    (p : Shape ℝ) (l : Shape (Mat I))
    (q : Hy (Shape ℝ)) (a : Hy (Shape (Mat I))) (H : Hy ℝ) : Prop :=
  ∀ ⦃A⦄, Target A → ∀ {f}, Tag f → ∀ {t}, 1 < t →
    ∃ J : Hy (Shape (Mat I)), Test b P J ∧
      Ev (Squeeze P p l A f t (J 0) (J P)) ∧
      Light P q a J H ∧ ((∀ y, f y = 1) → Thick P J)

end

variable {p : Shape ℝ} {l : Shape (Mat I)}
  {q : Hy (Shape ℝ)} {a J : Hy (Shape (Mat I))} {H : Hy ℝ}

lemma Screen.mono [DecidableEq I] (h : Screen b P p l q a H)
    {b' : Budget} (hb : b ≤ b') : Screen b' P p l q a H :=
  fun _ ha _ hf _ ht =>
    let ⟨_, test, rest⟩ := h ha hf ht
    ⟨_, test.mono hb, rest⟩

lemma Light.zero (h : Light P q a J 0) :
    Ev (∀ s ∈ Icc 0 P, ∀ z : Z, z.2 ≠ 0 → ∀ v, quad (burn q a J s z) v ≤ 0) := by
  refine ev_forall.mpr fun s => ev_imp.mpr fun hs => ev_forall.mpr fun z =>
    ev_imp.mpr fun hz => ev_forall.mpr fun v => ?_
  have e := h s hs z hz v
  simp only [zero_mul] at e
  exact (bound_zero_iff.mp e).mono fun h => max_eq_left_iff.mp h

/-! ## On actual rays -/

private lemma descend {F : ℝ → ℝ} (hp : 0 < P)
    (h : ∀ s ∈ Icc 0 P, ∃ d ≤ 0, HasDerivAt F d s) : F P ≤ F 0 := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 P)
    (fun x hx => (h x hx).choose_spec.2.continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).choose_spec.2.differentiableAt.differentiableWithinAt)
    ?_ ⟨le_rfl, hp.le⟩ ⟨hp.le, le_rfl⟩ hp.le
  intro x hx
  obtain ⟨_, hd, d⟩ := h x (interior_subset hx)
  exact d.deriv.trans_le hd

private def qmap (v : Vec I) : Mat I →L[ℝ] ℝ where
  toFun A := quad A v
  map_add' A B := quad_add A B v
  map_smul' c A := quad_smul c A v
  cont := continuous_quad.comp (continuous_id.prodMk continuous_const)

lemma Screen.ride [DecidableEq I] (h : Screen b P p l q a 0)
    (hq : Ev (∃ T, Play T P q a)) :
    Ride P p l q a := by
  intro D z hz hm v A ha g hg f hf hf' t ht
  obtain ⟨J, test, e, light, -⟩ := h ha hf ht
  unfold point
  filter_upwards [hq, test.path, e, light.zero, hz, hm] with i h r e light hz hm
  obtain ⟨T, h⟩ := h
  obtain ⟨_, sub, -, path⟩ := r
  refine (e.end_le ha hg (h.nz hz) (hf' _ (h.nz hz) hm) _).trans
    (le_trans ?_ (e.start hz _))
  let F (s : ℝ) := (rayAmp q a 0 z s)ᴴ * J s (ray q 0 z s) * rayAmp q a 0 z s
  suffices quad (F P) v ≤ quad (F 0) v by
    simpa only [F, quad_cong, rayAmp_self, ray_self, Matrix.one_mulVec] using! this
  apply descend (F := qmap v ∘ F) h.pos
  intro s hs
  have nz := h.ham.ray_ne h.start hz (h.sub hs)
  have d := h.ham.deriv_flux h.path h.path h.start hz (h.sub hs)
    (path.diff (by decide) (sub hs) nz)
  refine ⟨_, ?_, (qmap v).hasFDerivAt.comp_hasDerivAt s d⟩
  change quad _ _ ≤ 0
  rw [quad_cong]
  exact light _ hs _ nz _

/-! ## The rectifier -/

private def ramp (x : ℝ) := Real.smoothTransition x * x

private lemma ramp_pos (x : ℝ) : 0 ≤ ramp x := by
  unfold ramp
  rcases le_total 0 x with h|h
  · exact mul_nonneg (Real.smoothTransition.nonneg _) h
  · rw [Real.smoothTransition.zero_of_nonpos h, zero_mul]

private lemma ramp_le {x t : ℝ} (h : x ≤ t) (ht : 0 ≤ t) : ramp x ≤ t :=
  (mul_le_mul_of_nonneg_left h (Real.smoothTransition.nonneg _)).trans
    (mul_le_of_le_one_left ht (Real.smoothTransition.le_one _))

private lemma ramp_one {x : ℝ} (h : 1 ≤ x) : 1 ≤ ramp x := by
  rwa [ramp, Real.smoothTransition.one_of_one_le h, one_mul]

private lemma ramp_diff (x : ℝ) : DifferentiableAt ℝ ramp x :=
  (Real.smoothTransition.contDiff.differentiable one_ne_zero x).mul differentiableAt_id

private lemma ramp_slope (x : ℝ) : Real.smoothTransition x ≤ deriv ramp x := by
  rcases le_or_gt 0 x with h|h
  · have d := ((Real.smoothTransition.contDiff.differentiable one_ne_zero x).hasDerivAt.mul
      (hasDerivAt_id' x)).deriv
    rw [mul_one] at d
    exact (le_add_of_nonneg_left
      (mul_nonneg (Real.smoothTransition.monotone.deriv_nonneg) h)).trans_eq d.symm
  · rw [Real.smoothTransition.zero_of_nonpos h.le,
      IsLocalMin.deriv_eq_zero (.of_forall fun y => by
        rw [ramp, Real.smoothTransition.zero_of_nonpos h.le, zero_mul]
        exact ramp_pos _)]

private def knob (t M v e : ℝ) := t * v + M * e - (t - 1)/2

private lemma knob_range {t M v e : ℝ}
    (he : |M * e| ≤ (t - 1)/2) :
    knob t M v e ≤ t * v ∧ (v = 1 → 1 ≤ knob t M v e) := by
  rw [abs_le] at he
  unfold knob
  constructor
  · linarith only [he.2]
  · rintro rfl; linarith only [he.1]

/-- Scalar absorption: A positive measured cost; u the reference cutoff drift;
v nonpositive exit drift; B the matrix drift net of a scalar correction. -/
private lemma absorb {t M x u v A B : ℝ}
    (ht : 0 < t) (hx : x ≤ t) (ha : 0 ≤ A)
    (h : t * u + M * v ≤ 0)
    (h' : t * B ≤ -(t*u+M*v) * A) :
    ramp x * B + deriv ramp x * (t*u+M*v) * A ≤ 0 := by
  have nn := Real.smoothTransition.nonneg x
  have dn := nn.trans (ramp_slope x)
  rcases le_total B 0 with hb|hb
  · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (ramp_pos _) hb)
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos dn h) ha)
  rw [← le_sub_iff_add_le, zero_sub]
  have le : ramp x ≤ deriv ramp x * t :=
    (mul_le_mul_of_nonneg_left hx nn).trans (mul_le_mul_of_nonneg_right (ramp_slope x) ht.le)
  apply (mul_le_mul_of_nonneg_right le hb).trans
  rw [mul_assoc, ← neg_mul, ← mul_neg, mul_assoc]
  exact mul_le_mul_of_nonneg_left h' dn

lemma burn_eq (q : Shape ℝ) (a J : Shape (Mat I)) (s : ℝ) (z : Z) :
    burn q a J s z =
      along q J s z + J s z * a s z + (a s z)ᴴ * J s z := by
  rw [burn, hamFlux, ← add_assoc, ← add_assoc]
  rfl

section
variable (F : Shape ℝ) (Y : Shape (Mat I)) (t M : ℝ) (g : Shape ℝ)

private def shield : Shape (Mat I) :=
  fun s z => ramp (knob t M (F s z) (g s z)) • Y s z

private lemma burn_shield (q : Shape ℝ) (a : Shape (Mat I))
    {s : ℝ} {z : Z}
    (hf : DifferentiableAt ℝ (uncurry F) (s,z))
    (hy : DifferentiableAt ℝ (uncurry Y) (s,z))
    (hg : DifferentiableAt ℝ (uncurry g) (s,z)) :
    burn q a (shield F Y t M g) s z =
      let x := knob t M (F s z) (g s z)
      ramp x • burn q a Y s z +
        (deriv ramp x * (t * along q F s z + M * along q g s z)) • Y s z := by
  let x := knob t M (F s z) (g s z)
  have d := ((hf.hasFDerivAt.const_mul t).add
    (hg.hasFDerivAt.const_mul M)).sub_const ((t-1)/2)
  have d := ((ramp_diff x).hasDerivAt.comp_hasFDerivAt (s,z) d).smul hy.hasFDerivAt
  change HasFDerivAt (uncurry (shield F Y t M g)) _ _ at d
  dsimp only
  rw [burn_eq, burn_eq]
  simp only [along, hamApply]
  rw [← fderiv_hTime hy, ← fderiv_hTime hf, ← fderiv_hTime hg,
    ← fderiv_hTime d.differentiableAt, d.fderiv, shield,
    smul_mul_assoc, mul_smul_comm, smul_add (ramp _), smul_add (ramp _), add_apply]
  -- (a+b)+c+d=a+c+d+b
  have rotate (a b c d : Mat I) : a+b+c+d=a+c+d+b := by ac_rfl
  exact rotate ..

end

variable {T : Set ℝ} {t : ℝ}

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {G : Shape X} {s : Hy ℝ} {z : Hy Z}

lemma Test.fixed (ho : IsOpen T) (hs : Icc 0 P ⊆ T) (h : HPath T 20000 0 G) :
    Test b P G := by
  have path := show Ev (∃ T, Icc 0 P ⊆ T ∧ IsOpen T ∧ HPath T 20000 0 G)
    from .of_forall ⟨_, hs, ho, h⟩
  refine ⟨path, rim_of_reps path (fun s h₁ z h₂ => ?_)⟩
  exact JetAt.of_compact (isCompact_Icc.prod (compact_reps ..))
    (fun _ hz => h.cd (hs hz.1) (nz_reps zero_lt_one hz.2)) (h₁.and h₂)

/-- Bound away from unit radii. -/
private lemma Test.base_val {G : Hy (Shape X)} (h : Test .base P G)
    (hs : Ev (s ∈ Icc 0 P)) (hz : Ev (z.2 ≠ 0)) : ‖G s z‖ ≲ 1 := by
  let y : Hy Z := (z.1, dir z.2)
  have b := Budget.bound_base.mp (h.rim s hs y (hz.mono rad_dir)).val
  have e : Ev (‖uncurry G (s,y)‖ = ‖G s z‖) := by
    filter_upwards [hs,hz,h.path] with i hs hz h
    obtain ⟨_, sub, -, h⟩ := h
    have eq := h.dil (sub hs) hz (inv_pos.mpr (rad_pos_iff.mpr hz))
    rw [Real.rpow_zero, one_smul] at eq
    exact congrArg norm eq
  exact (Bound.of_ev_eq (e.mono Eq.symm)).trans b

end

variable {F : Shape ℝ} {Y : Shape (Mat I)} {g : Hy (Shape ℝ)}

private lemma Test.shield (hf : Test b P F) (hy : Test b P Y)
    (hg : Test b P g) (t M : ℝ) :
    Test b P (shield F Y t M g) where
  path := by
    filter_upwards [hf.path, hy.path, hg.path] with i hf hy hg
    obtain ⟨_, hs, ho, hf⟩ := hf
    obtain ⟨_, us, uo, hy⟩ := hy
    obtain ⟨_, vs, vo, hg⟩ := hg
    refine ⟨_, subset_inter (subset_inter hs vs) us, (ho.inter vo).inter uo, ?_⟩
    have x := (((hf.const_smul t).restrict inter_subset_left).add
      ((hg.const_smul M).restrict inter_subset_right)).sub (.const ((t-1)/2))
    have r := x.op x (fun u _ => ramp u)
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_fst)
      (d := 0) (by simp)
    exact ((r.restrict inter_subset_left).smul (hy.restrict inter_subset_right)).order (zero_add _)
  rim s hs y hy' := by
    have r := (((hf.rim s hs y hy').map (ContinuousLinearMap.lsmul ℝ ℝ t)).add
      ((hg.rim s hs y hy').map (ContinuousLinearMap.lsmul ℝ ℝ M))).sub
      (.const (c := (t-1)/2) (.const _))
    have d := (r.comp_left (Grade.jet_smoothTransition _) (.const _)).mul r (.const _)
    rw [one_mul] at d
    exact (d.smul (hy.rim s hs y hy') (.const _)).mono (by rw [one_mul])

private lemma thick_path [DecidableEq I] (h : HPath (Icc 0 P) 40000 0 Y)
    (hb : ∀ s ∈ Icc 0 P, ∀ z : Z, z.2 ≠ 0 → Bright (Y s z)) :
    Thick P Y := by
  have compact := ((isCompact_Icc (a := 0) (b := P)).prod (compact_reps 0 1)).prod
    (isCompact_sphere (0 : Vec I) 1)
  let S := ((Icc 0 P ×ˢ reps 0 1) ×ˢ Metric.sphere (0 : Vec I) 1)
  have cont : ContinuousOn (uncurry Y ∘ Prod.fst) S := fun x hx =>
    ((h.cd hx.1.1 (nz_reps zero_lt_one hx.1.2)).continuousAt.comp
      (x := x) (f := Prod.fst) continuousAt_fst).continuousWithinAt
  have cont' : ContinuousOn (fun x => quad (uncurry Y x.1) x.2) S :=
    let e := continuous_quad.comp_continuousOn (cont.prodMk continuousOn_snd)
    e
  obtain ⟨c,hc,u⟩ := compact.exists_forall_le' cont'
    (a := 0) (fun x hx => (hb _ hx.1.1 _ (nz_reps zero_lt_one hx.1.2)).pos (by
      have : ‖x.2‖ = 1 := mem_sphere_zero_iff_norm.mp hx.2
      exact norm_pos_iff.mp (this.symm ▸ zero_lt_one)))
  refine ⟨c / dimCost I, div_pos hc dimCost_pos, .of_forall fun s hs z hz v => ?_⟩
  by_cases hv₀ : v = 0
  · rw [hv₀, quad_zero_right, quad_zero_right, mul_zero]
  obtain ⟨w, hv, r, -, rfl⟩ := unit_vector hv₀
  rw [quad_right, quad_right, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_left (quad_one_le w) (div_pos hc dimCost_pos).le).trans
  rw [hv, one_pow, mul_one, div_mul_cancel₀ _ dimCost_pos.ne']
  change c ≤ quad (Y s z) w
  rw [← (descends_hclass (h.slice hs)).val hz]
  exact u ((s,_),w) ⟨⟨hs, (liftSky_spec _ zero_lt_one (live hz)).1⟩,
    mem_sphere_zero_iff_norm.mpr hv⟩

/-! ## Escape input

`g` pays for trajectory drift on unit directions. Also pays for the
matrix rate defect, except for a scalar term whose positive part
costs a frequency-dependent error (the full-damping comparison at
frequencies not yet above the damping cutoff).
-/

section
variable [DecidableEq I] {α : Hy (Shape ℝ)}

def head (z : Z) : Z := (z.1, dir z.2)

structure Walk (b : Budget) (P : ℝ) (p : Shape ℝ) (l : Shape (Mat I))
    (q : Hy (Shape ℝ)) (a : Hy (Shape (Mat I))) (H : Hy ℝ)
    (g α : Hy (Shape ℝ)) : Prop where
  exit : Test b P g
  path : Ev (HPath (Icc 0 P) 2 1 q)
  cost {s : Hy ℝ} (hs : Ev (s ∈ Icc 0 P)) {z : Hy Z} (hz : Ev (z.2 ≠ 0)) :
    (g s z ≺ 1) ∧ Ev (along q g s z ≤ 0) ∧
    (‖hamVF (q s) (head z) - hamVF (p s) (head z)‖ ≲ along q g s z) ∧
    (‖a s z - α s z • 1 - l s z‖ ≲ along q g s z) ∧
    (max 0 (α s z) ≲ H * brk z.2 ^ (-(4/5) : ℝ))

section
variable (hp : Play T P p l) (h : Walk b P p l q a H g α)
include hp h

omit [DecidableEq I] h in
private lemma test_fixed {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : Shape X} (hG : HPath T 40000 0 G) :
    Test b P G :=
  Test.fixed hp.ham.isOpen hp.sub (hG.of_le (by decide))

variable {s : Hy ℝ} {z : Hy Z}

private lemma move {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : Shape X} (hG : HPath T 40000 0 G)
    (hs : Ev (s ∈ Icc 0 P)) (hz : Ev (z.2 ≠ 0)) :
    ‖along q G s z - along p G s z‖ ≲ along q g s z := by
  let y : Hy Z := head z
  let D : Hy ((ℝ × Z) →L[ℝ] X) := fderiv ℝ (uncurry G) (s,y)
  let v : Hy Z := hamVF (q s) y - hamVF (p s) y
  have hv : ‖v‖ ≲ along q g s z := (h.cost hs hz).2.2.1
  have jet := (test_fixed hp hG (b := .base)).rim _ hs y (hz.mono rad_dir)
  have hd : ‖D‖ ≲ 1 := Budget.bound_base.mp ((JetAt.fderiv (k := 19999) jet).val)
  have hv' : Ev (‖along q G s z - along p G s z‖ ≤ ‖D‖ * ‖v‖) := by
    filter_upwards [hs,hz,h.path] with i hs hz hq
    have r := inv_pos.mpr (rad_pos_iff.mpr hz)
    have nz : y.2 ≠ 0 := smul_ne_zero r.ne' hz
    have diff := hG.diff (by decide) (hp.sub hs) nz
    have hy (p : Shape ℝ) (h : HPath (Icc 0 P) 2 1 p) :
        hamApply (p s) (G s) z = hamApply (p s) (G s) y := by
      have e := (h.hamApply (k := 1)
        ((hG.restrict hp.sub).of_le (by decide))).dil hs hz r
      rw [add_zero, sub_self, Real.rpow_zero, one_smul] at e
      exact e.symm
    rw [along, along, hy _ hq,
      hy _ ((hp.ham.path.restrict hp.sub).of_le (by decide)),
      hamApply, hamApply, add_sub_add_left_eq_sub,
      ← add_sub_add_left_eq_sub _ _ (hTime G s y),
      ← fderiv_hTime diff, ← fderiv_hTime diff, ← map_sub, Prod.mk_sub_mk, sub_self]
    simpa using! D.le_opNorm (0,v)
  ugrow [hd,hv,hv']

omit hp h in
private def net (a : Shape (Mat I)) (α : Shape ℝ) : Shape (Mat I) :=
  fun s z => a s z - α s z • 1

omit hp h [DecidableEq I] in
private lemma coupling {Y e : Hy (Mat I)} {d : Hy ℝ}
    (hy : ‖Y‖ ≲ 1) (he : ‖e‖ ≲ d) :
    ‖Y * e + eᴴ * Y‖ ≲ d := by
  let L : Mat I →L[ℝ] Mat I →L[ℝ] Mat I := cmatMulL
  have le : Ev (‖Y * e + eᴴ * Y‖ ≤ ‖L‖ * ‖Y‖ * ‖e‖ + ‖L‖ * ‖e‖ * ‖Y‖) := by
    apply Ev.of_forall
    intro
    refine (norm_add_le ..).trans (add_le_add (L.le_opNorm₂ ..) ?_)
    simpa using! L.le_opNorm₂ (eᴴ) Y
  ugrow [le,hy,he]

private lemma net_bound (hy : HPath T 40000 0 Y)
    (hs : Ev (s ∈ Icc 0 P)) (hz : Ev (z.2 ≠ 0)) (h₀ : Ev (burn p l Y s z = 0)) :
    ‖burn q (net a α) Y s z‖ ≲ along q g s z := by
  let e : Hy (Mat I) := net a α s z - l s z
  have b := coupling (e := @e) ((test_fixed hp hy).base_val hs hz)
    (h.cost hs hz).2.2.2.1
  refine (Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans
    ((move hp h hy hs hz).add b)
  filter_upwards [h₀] with i hi
  rw [← sub_zero (burn _ _ _ _ _), ← hi, burn_eq, burn_eq]
  unfold e
  rw [Matrix.conjTranspose_sub, mul_sub, sub_mul, add_sub_add_comm, add_sub_add_comm,
      add_assoc]
  exact norm_add_le ..

omit hp h [DecidableEq I] in
private lemma quad_cost (A : Hy (Mat I)) (v : Hy (Vec I)) :
    quad A v ≲ ‖A‖ * ‖v‖^2 := by
  refine ⟨dimCost I ^ 2, ?_, .of_forall ?_⟩
  · positivity [dimCost_pos (I := I)]
  · intro
    rw [abs_of_nonneg (show 0 ≤ ‖A‖ * ‖v‖^2 by positivity), ← mul_assoc]
    exact quad_bound ..

omit hp h in
private lemma caps {M u v A B : Hy ℝ}
    (hm : Ev (0 < M)) (hm' : 1 ≺ M)
    (h : Ev (v ≤ 0)) (ha : Ev (0 ≤ A))
    (hu : u ≲ v) (hb : B ≲ v * A) (t : ℝ) :
    Ev (t*u + M*v ≤ 0 ∧ t*B ≤ -(t*u + M*v)*A) := by
  have exceed {x y : Hy ℝ} (hy : Ev (y ≤ 0)) (b : x ≲ y) : Ev (x ≤ -(M*y)) := by
    obtain ⟨c, -, hc⟩ := b
    have b : c ≺ M := by ugrow [hm']
    filter_upwards [hc,hy,b.lt,hm] with i hc hy hm' hm
    rw [abs_of_pos hm] at hm'
    rw [← mul_neg, ← abs_of_nonpos hy]
    exact ((le_abs_self _).trans hc).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans hm'.le) (abs_nonneg _))
  have g := exceed h (x := t*u) (by ugrow [hu])
  have d : Ev (v*A ≤ 0) := filter_all _ => mul_nonpos_of_nonpos_of_nonneg ¡h ¡ha
  have j := exceed d (x := t*B+t*u*A) (by ugrow [hu, hb])
  filter_upwards [g, j] with i g j
  constructor
  · linarith only [g]
  · linarith only [j]

private lemma reserve (hf : HPath T 40000 0 F) (hy : HPath T 40000 0 Y)
    (hz₀ : ∀ s ∈ Icc 0 P, ∀ z : Z, z.2 ≠ 0 →
      along p F s z = 0 ∧ burn p l Y s z = 0)
    (thick : Thick P Y) (t : ℝ) :
    ∃ M : ℝ, Ev (∀ s ∈ Icc 0 P, ∀ z : Z, z.2 ≠ 0 → ∀ v,
      let c := t * along q F s z + M * along q g s z
      c ≤ 0 ∧ t * quad (burn q (net a α) Y s z) v ≤ -c * quad (Y s z) v) := by
  let ok : Hy (ℝ → Prop) := fun M => ∀ s ∈ Icc 0 P, ∀ z : Z, z.2 ≠ 0 → ∀ v,
      let c := t * along q F s z + M * along q g s z
      c ≤ 0 ∧ t * quad (burn q (net a α) Y s z) v ≤ -c * quad (Y s z) v
  suffices ∀ M : Hy ℝ, Ev (0 < M) → 1 ≺ M → Ev (ok M) by
    obtain ⟨M, -, h⟩ := threshold_std ok this
    exact ⟨M, h.mono fun h => h M le_rfl⟩
  intro M hm hm'
  refine ev_forall.mpr fun s => ev_imp.mpr fun hs => ev_forall.mpr fun z =>
    ev_imp.mpr fun hz => ev_forall.mpr fun v => ?_
  have d : Ev (along p F s z = 0 ∧ burn p l Y s z = 0) :=
    filter_all _ => hz₀ _ ¡hs _ ¡hz
  obtain ⟨c,hc,j⟩ := thick
  have j' : Ev (c * ‖v‖^2 ≤ quad (Y s z) v) := filter_all _ =>
    (mul_le_mul_of_nonneg_left (sq_le_quad _) hc.le).trans ((¡j) _ ¡hs _ ¡hz _)
  apply caps hm hm' (h.cost hs hz).2.1 (j'.mono fun h => le_trans (by positivity) h)
  · have b := move hp h hf hs hz
    simp only [Real.norm_eq_abs] at b
    ugrow [b, d.mono And.left]
  · apply (quad_cost ..).trans
    refine Bound.mul (net_bound hp h hy hs hz (d.mono And.right)) ?_
    ugrow [hc, j']

omit hp h in
private lemma compensate (q : Shape ℝ) (a J : Shape (Mat I)) (α : Shape ℝ) (s z) :
    burn q (net a α) J s z =
      burn q a J s z - (2 * α s z) • J s z := by
  rw [burn_eq, burn_eq, net, mul_sub, Matrix.conjTranspose_sub, sub_mul,
    Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one,
    mul_smul_comm, smul_mul_assoc, mul_one, one_mul, two_mul, add_smul]
  abel

omit hp in
private lemma light
    (cheap : ∀ (s : Hy ℝ), Ev (s ∈ Icc 0 P) → ∀ z : Hy Z, Ev (z.2 ≠ 0) → ‖J s z‖ ≲ 1)
    (paid : Ev (∀ s ∈ Icc 0 P, ∀ z : Z, z.2 ≠ 0 → ∀ v,
      0 ≤ quad (J s z) v ∧ quad (burn q (net a α) J s z) v ≤ 0)) :
    Light P q a J H := by
  intro s hs z hz v
  have d : Ev (max 0 (quad (burn q a J s z) v) ≤
      2 * max 0 (α s z) * quad (J s z) v) := by
    filter_upwards [paid, hs, hz] with i h hs hz
    obtain ⟨hj,h⟩ := h _ hs _ hz v
    rw [compensate, quad_sub, quad_smul, sub_nonpos] at h
    exact max_le (by positivity) (h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right ..) zero_le_two) hj))
  refine (Bound.of_le (.of_forall (le_max_left ..)) d).trans
    (Bound.mul ?_ ((quad_cost ..).trans ?_))
  · ugrow [(h.cost hs hz).2.2.2.2]
  · ugrow [cheap s hs z hz]

lemma Walk.screen : Screen b P p l q a H := by
  intro A ha f hf t ht
  have ht' := zero_lt_one.trans ht
  let F := rayPull p P f
  let Y := rayCong p l P A
  have hF : HPath T 40000 0 F := hp.ham.path_pull hp.stop hf.smooth
  have hY : HPath T 40000 0 Y := hp.ham.path_cong hp.path hp.stop ha.smooth
  have bright : ∀ s ∈ Icc 0 P, ∀ z : Z, z.2 ≠ 0 → Bright (Y s z) :=
    fun _ hs _ => hp.bright ha (hp.sub hs)
  have range : ∀ s ∈ Icc 0 P, ∀ z : Z, z.2 ≠ 0 → F s z ∈ Icc 0 1 :=
    fun _ hs _ hz =>
      let n := hp.ham.ray_ne (hp.sub hs) hz hp.stop
      ⟨hf.nonneg n, hf.le n⟩
  have thick := thick_path (hY.restrict hp.sub) bright
  obtain ⟨M,hM⟩ := reserve hp h hF hY (fun _ hs _ hz =>
    ⟨hp.ham.pull_eqn hp.stop hf.smooth (hp.sub hs) hz,
      hp.ham.cong_eqn hp.path hp.stop ha.smooth (hp.sub hs) hz⟩) thick t
  have tiny : Ev (∀ s ∈ Icc 0 P, ∀ z : Z, z.2 ≠ 0 → |M * g s z| ≤ (t-1)/2) := by
    refine ev_forall.mpr fun s => ev_imp.mpr fun hs =>
      ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    have pos : 0 < (t-1)/2 := by linarith only [ht]
    have b : M * g s z ≺ (t-1)/2 := by ugrow [pos, (h.cost hs hz).1]
    exact b.lt.mono fun h => h.le.trans_eq (abs_of_pos pos)
  have upper : Ev (∀ s ∈ Icc 0 P, ∀ z : Z, z.2 ≠ 0 →
      knob t M (F s z) (g s z) ≤ t) :=
    tiny.mono fun h s hs z hz => (knob_range (h s hs z hz)).1.trans
      (mul_le_of_le_one_right ht'.le (range _ hs _ hz).2)
  refine ⟨shield F Y t M g, (test_fixed hp hF).shield (test_fixed hp hY) h.exit t M,
    ?_, light h ?_ ?_, ?_⟩
  · filter_upwards [tiny] with i tiny
    have start : 0 ∈ Icc 0 P := ⟨le_rfl,hp.pos.le⟩
    have stop : P ∈ Icc 0 P := ⟨hp.pos.le,le_rfl⟩
    constructor
    · intro z hz v
      rw [shield, initial, bill, one_pow, mul_one, smul_smul, quad_smul, quad_smul,
        mul_comm _ t]
      exact mul_le_mul_of_nonneg_right
        (ramp_le (knob_range (tiny _ start _ hz)).1
          (mul_nonneg ht'.le (range _ start _ hz).1))
        ((bright _ start _ hz).nonneg _)
    · intro z hz v
      rw [shield, quad_smul]
      exact mul_nonneg (ramp_pos _) ((bright _ stop _ hz).nonneg _)
    · intro z hz hf v
      rw [shield, quad_smul, show Y P = A from rayCong_self _,
        show F P = f from rayPull_self _]
      exact le_mul_of_one_le_left ((ha.bright hz).nonneg _)
        (ramp_one ((knob_range (tiny _ stop _ hz)).2 hf))
  · intro s hs z hz
    have e : Ev (‖shield F Y t M g s z‖ ≤ t * ‖Y s z‖) := by
      filter_upwards [upper,hs,hz] with i hi hs hz
      rw [shield, norm_smul, Real.norm_of_nonneg (ramp_pos _)]
      exact mul_le_mul_of_nonneg_right (ramp_le (hi _ hs _ hz) ht'.le) (norm_nonneg _)
    ugrow [e, (test_fixed hp hY).base_val hs hz]
  · filter_upwards [upper,hM,h.exit.path] with i upper hM path s hs z hz v
    obtain ⟨_,sub,-,path⟩ := path
    rw [burn_shield _ _ _ _ _ _ _
      (hF.diff (by decide) (hp.sub hs) hz) (hY.diff (by decide) (hp.sub hs) hz)
      (path.diff (by decide) (sub hs) hz), shield, quad_smul, quad_add, quad_smul, quad_smul]
    obtain ⟨u,w⟩ := hM _ hs _ hz v
    have pos := (bright _ hs _ hz).nonneg v
    exact ⟨mul_nonneg (ramp_pos _) pos, absorb ht' (upper _ hs _ hz) pos u w⟩
  · intro he
    obtain ⟨c,hc,j⟩ := thick
    refine ⟨_, hc, ?_⟩
    filter_upwards [j,tiny] with i j tiny s hs z hz v
    rw [shield, quad_smul]
    exact (j _ hs _ hz v).trans (le_mul_of_one_le_left ((bright _ hs _ hz).nonneg _)
      (ramp_one ((knob_range (tiny _ hs _ hz)).2 (he _))))

end

lemma Play.screen_exact (hp : Play T P p l) (b : Budget) :
    Screen b P p l p l 0 := by
  apply Walk.screen hp (g := fun _ _ => 0) (α := fun _ _ => 0)
  refine ⟨test_fixed hp .zero, .of_forall
    ((hp.ham.path.restrict hp.sub).of_le (by decide)), ?_⟩
  intro s _ z _
  simp only [along, hamApply, hTime, deriv_const, fderiv_fun_const, Pi.zero_apply, zero_apply,
    add_zero, sub_self, zero_smul, norm_zero, sub_zero, max_self, zero_mul]
  exact ⟨by ugrow [], .of_forall le_rfl, Bound.zero, Bound.zero, Bound.zero⟩

end

/-! ## Waves -/

local notation "Fields " ι:arg => (ℝ → WC 3 ι)

variable {w : Fields I} {v : Hy (Fields I)} {d : Damp} {k : Hy ℝ}

private lemma delta_lead (w v : Fields I) (s : ℝ) (x : V 3) :
    ‖(v s).a x - (w s).a x‖ ≤ delta w v s x :=
  le_trans (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_right (norm_nonneg _))

private lemma neg_path : HPath univ 50000 0 (fun s (_ : Z) => -s) :=
  HPath.mkSlice (fun _ _ _ _ => contDiffAt_fst.neg) (fun _ _ => .const _)

lemma minorant_close (h : Close P w v) (b : Budget) :
    ∃ g : Hy (Shape ℝ), Minorant b P w v g := by
  obtain ⟨c,hc, -, d⟩ := Budget.uniform_little .base (fun x : ℝ × V 3 => x.1 ∈ Icc 0 P)
    (uncurry (delta w v)) (fun _ => 1) (fun x hx => by
      change delta w v x.1 x.2 ≺₀[.base] 1
      ugrow [h _ hx (x.2)])
  have bd {s : Hy ℝ} (hs : Ev (s ∈ Icc 0 P)) : s ≲ 1 :=
    (Bound.of_le (hs.mono And.left) (hs.mono And.right)).trans (.const _)
  refine ⟨fun s _ => c * -s, ?_, .of_forall ⟨_, subset_univ _, isOpen_univ,
    neg_path.const_smul c⟩, ?_, ?_, ?_⟩
  · intro s hs x
    have e : Ev (‖(v s).a x - (w s).a x‖ ≤ delta w v s x) := .of_forall (delta_lead ..)
    ugrow [e, h s hs x]
  · intro s hs z hz
    let L : ℝ × Z →L[ℝ] ℝ := ContinuousLinearMap.fst ..
    have j : JetAt b 50000 1 L (s,z) :=
      .of_clm (.const _) (b.of_bound (by
        change ‖s‖ ≲ 1; simp only [Real.norm_eq_abs]; ugrow [bd hs]))
    have hb : c ≲[b] 1 := b.of_bound (by ugrow [hc])
    simpa only [one_mul] using! j.neg.const_smul hb
  · intro s hs z _
    ugrow [bd hs, hc]
  · simp only [abs_one, mul_one] at d
    filter_upwards [d] with i d s hs z _
    have deriv : deriv (fun s => c * -s) s = c * -1 :=
      ((hasDerivAt_id' s).neg.const_mul c).deriv
    rw [hTime, deriv, hamApply, fderiv_fun_const,
      Pi.zero_apply, zero_apply, add_zero, mul_neg_one, neg_neg]
    exact (le_abs_self _).trans (d (s,z.1) hs)

structure Area (T : Set ℝ) (P : ℝ) (w : Fields I) : Prop where
  period : 1 ≤ P
  sub : Icc 0 P ⊆ T
  reg : WC.Region T 200000 w

lemma area (hp : 1 ≤ P) (h : Regular P w) : ∃ T, Area T P w :=
  let ⟨_, hs, hr⟩ := h
  ⟨_, hp, hs, hr⟩

namespace Area

lemma hamilton (h : Area T P w) : Hamilton T 100000 (ham w) :=
  WC.Region.hamilton (h.reg.of_le (by decide)) (by decide) false

end Area

lemma stationary [SignStaticAPI] (hw : Regular P w) (b : Budget) :
    Medium b P w w := by
  refine ⟨.of_forall hw, ?_, .inl (.self _)⟩
  obtain ⟨_, sub, reg⟩ := hw
  exact reg.limited isCompact_Icc sub b

variable [DecidableEq I]

lemma Area.play (h : Area T P w) (j : ℝ) :
    Play T P (ham w) (rate w j) where
  period := h.period
  sub := h.sub
  ham := h.hamilton.of_le (by decide) (by decide)
  path := WC.Region.path_rate (h.reg.of_le (by decide)) j false

lemma Area.full (h : Area T P w) (hd : d.Good P) (j : ℝ) :
    Play T P (ham w) (d.full w j) :=
  { h.play j with
    path := (h.play j).path.sub
      ((((hd.eta_path h.reg).of_le (by decide)).smul (.const 1)).order (zero_add _)) }

def speed (w : Fields I) (j : ℝ) (d : Damp) (k : ℝ) : Shape (Mat I) :=
  fun s z => rate w j s z - (d.eta w s z * Damp.hp k z.2) • 1

lemma tilt_rate_add (w : Fields I) (j s : ℝ) :
    tilt (ham w) (rate w j) s = rate w (j+s) := by
  rw [add_comm]
  exact funext fun _ => (WC.rate_add ..).symm

private lemma rate_head (hw : Area T P w) (j : ℝ)
    {s : ℝ} (hs : s ∈ Icc 0 P) {z : Z} (hz : z.2 ≠ 0) :
    rate w j s (head z) = rate w j s z := by
  have d := (hw.play j).path.dil (hw.sub hs) hz (inv_pos.mpr (rad_pos_iff.mpr hz))
  rw [Real.rpow_zero, one_smul] at d
  exact d

private lemma unit {z : Hy Z} (hz : Ev (z.2 ≠ 0)) :
    ‖(head z).2‖ ≐[.base] 1 := by
  have h : Ev (rad (head z).2 = 1) := hz.mono rad_dir
  have r : Ev (‖(head z).2‖ ≤ rad (head z).2) := .of_forall (norm_le_rad _)
  have j : Ev (rad (head z).2 ≤ √(3 : ℝ) * ‖(head z).2‖) :=
    .of_forall (by intro; simpa using rad_le (head z).2)
  constructor <;> ugrow [h,r,j]

variable [SignStaticAPI]

private lemma symbol_difference (hw : Area T P w) (hv : Ev (Regular P v))
    (j : ℝ) {s : Hy ℝ} (hs : Ev (s ∈ Icc 0 P)) {z : Hy Z} (hz : Ev (z.2 ≠ 0))
    (near : ‖(v s).a z.1 - (w s).a z.1‖ ≺ 1) :
    (‖hamVF (ham v s) (head z) - hamVF (ham w s) (head z)‖ ≲ delta w v s z.1) ∧
    (‖rate v j s z - rate w j s z‖ ≲ delta w v s z.1) := by
  have hw₁ := (hw.reg.limited isCompact_Icc hw.sub .base).of_le
    (k' := 1) (by decide)
  have cv : Ev (ContDiffAt ℝ 1 (Ground.uncurry v) (tx s z.1)) := by
    filter_upwards [hv,hs] with i hv hs
    obtain ⟨_,sub,reg⟩ := hv
    exact (reg.cd (sub hs) _).of_le (by norm_num)
  obtain ⟨-,-,-,dp,dr⟩ := hw₁.symbol_diff (w := @v) hs (unit hz) cv
    (Budget.strict_base.mpr near) j false
  refine ⟨(Budget.bound_base.mp dp).trans
      (.of_le (.of_forall (add_nonneg (norm_nonneg _) (norm_nonneg _)))
        (.of_forall (le_add_of_nonneg_right (norm_nonneg _)))),
    (Bound.of_ev_eq ?_).trans (Budget.bound_base.mp dr)⟩
  filter_upwards [hv,hs,hz] with i hv hs hz
  obtain ⟨_, hv⟩ := area hw.period hv
  rw [← rate_head hw j hs hz, ← rate_head hv j hs hz]
  rfl

private lemma screen (hw : Area T P w) (hv : Ev (Regular P v))
    (escape : ∃ g : Hy (Shape ℝ), Minorant b P w v g)
    (j : ℝ) (hd : d.Good P) (play : Play T P (ham w) l)
    (β : Shape ℝ) (eq : ∀ s z, l s z = rate w j s z - β s z • 1)
    (fee : ∀ s : Hy ℝ, Ev (s ∈ Icc 0 P) → ∀ z : Hy Z, Ev (z.2 ≠ 0) →
      max 0 (β s z - d.eta w s z * Damp.hp k z.2)
        ≲ H * brk z.2 ^ (-(4/5) : ℝ)) :
    Screen b P (ham w) l (ham v) (speed v j d k) H := by
  obtain ⟨g,hg⟩ := escape
  let α : Hy (Shape ℝ) := fun s z => β s z - d.eta w s z * Damp.hp k z.2
  apply Walk.screen play (g := @g) (α := @α)
  constructor
  · refine ⟨hg.path.mono ?_, fun s hs z hz => (hg.jet hs hz).of_le (.of_forall (by intro; decide))⟩
    rintro _ ⟨_,sub,ho,path⟩
    exact ⟨_,sub,ho,path.of_le (by decide)⟩
  · filter_upwards [hv] with i hv
    obtain ⟨_, hv⟩ := area hw.period hv
    exact (hv.hamilton.path.restrict hv.sub).of_le (by decide)
  · intro s hs z hz
    have near := hg.closeA hs z.1
    obtain ⟨dp,dr⟩ := symbol_difference hw hv j hs hz near
    obtain ⟨-,de⟩ := hd.eta_bound ⟨T,hw.sub,hw.reg⟩ v hs z hz near
    have slope : Ev (delta w v s z.1 ≤ -along (ham v) g s z) :=
      filter_all _ => (¡hg.slope) _ ¡hs _ ¡hz
    have lead : Ev (‖(v s).a z.1 - (w s).a z.1‖ ≤ delta w v s z.1) :=
      .of_forall (delta_lead ..)
    have le : delta w v s z.1 ≲ along (ham v) g s z := by ugrow [lead, slope]
    refine ⟨hg.small hs hz, filter_all _ =>
        neg_nonneg.mp (((norm_nonneg _).trans ¡lead).trans ¡slope),
      dp.trans le, Bound.trans ?_ le, fee _ hs _ hz⟩
    have bp : Damp.hp k z.2 ≲ 1 :=
      .of_le (.of_forall (Real.smoothTransition.nonneg _))
        (.of_forall (Real.smoothTransition.le_one _))
    let x : Hy ℝ := (d.eta v s z - d.eta w s z) * Damp.hp k z.2
    have e : Ev (‖speed v j d k s z - α s z • 1 - l s z‖ ≤
        ‖rate v j s z - rate w j s z‖ + |x| * ‖(1 : Mat I)‖) := by
      apply Ev.of_forall
      intro
      rw [← Real.norm_eq_abs x, ← norm_smul]
      apply le_trans _ (norm_sub_le ..)
      rw [speed, eq]
      unfold α x
      rw [sub_mul, sub_smul, sub_smul]
      apply le_of_eq
      congr 1
      abel
    refine (Bound.of_le (.of_forall (norm_nonneg _)) e).trans (dr.add ?_)
    unfold x
    ugrow [de,bp,lead]

lemma screen_speed (hw : Area T P w) (hv : Ev (Regular P v))
    (escape : ∃ g : Hy (Shape ℝ), Minorant b P w v g)
    (j : ℝ) (hd : Law P w d k) :
    Screen b P (ham w) (rate w j) (ham v) (speed v j d k) 0 := by
  refine screen hw hv escape j hd.1 (hw.play j) (fun _ _ => 0) (by simp) ?_
  intro s hs z hz
  simp only [zero_mul, bound_zero_iff]
  rcases hd.2 with off|⟨_,active⟩
  · filter_upwards [off] with _ h
    rw [h, Damp.hp_off, mul_zero, sub_zero, max_self]
  · exact filter_all _ => max_eq_left (sub_nonpos.mpr
      (mul_nonneg (active _ ¡hs _ ¡hz) (Real.smoothTransition.nonneg _)))

omit [SignStaticAPI] in
private lemma hp_diff {k : Hy ℝ} (hk : Ev (1 ≤ k)) (ξ : Hy (V 3)) :
    1 - Damp.hp k ξ ≲ k ^ (4/5 : ℝ) * brk ξ ^ (-(4/5) : ℝ) := by
  rcases em (Ev (brk ξ ≤ 2 * k)) with h|h
  · have b : 1 - Damp.hp k ξ ≲ 1 :=
      .of_le (.of_forall (sub_nonneg.mpr (Real.smoothTransition.le_one _)))
        (.of_forall (sub_le_self _ (Real.smoothTransition.nonneg _)))
    ugrow [b,h,hk,(show Ev (0 < brk ξ) from .of_forall (brk_pos _))]
  · refine (Bound.of_ev_eq (y := 0) ?_).trans Bound.zero
    filter_upwards [ev_not.mpr h,hk] with i h hk
    have p := (le_div_iff₀ (zero_lt_one.trans_le hk)).mpr (not_le.mp h).le
    rw [Damp.hp, Real.smoothTransition.one_of_one_le (by linarith only [p]), sub_self]

lemma screen_full (hw : Area T P w) (hv : Ev (Regular P v))
    (escape : ∃ g : Hy (Shape ℝ), Minorant b P w v g)
    (j : ℝ) (hd : d.Good P) (hk : Ev (1 ≤ k)) :
    Screen b P (ham w) (d.full w j) (ham v) (speed v j d k) (k ^ (4/5 : ℝ)) := by
  refine screen hw hv escape j hd (hw.full hd j) (d.eta w) (fun _ _ => rfl) ?_
  intro s hs z hz
  obtain ⟨b,_⟩ := hd.eta_bound ⟨T,hw.sub,hw.reg⟩ w hs z hz (by
    simp only [sub_self, norm_zero]
    ugrow [])
  have e : Ev (d.eta w s z - d.eta w s z * Damp.hp k z.2
      = d.eta w s z * (1 - Damp.hp k z.2)) := .of_forall (by intro; rw [mul_sub, mul_one])
  refine (Bound.of_le (.of_forall (le_max_left ..)) (.of_forall
    (max_le (abs_nonneg _) (le_abs_self _)))).trans ?_
  ugrow [e, b, hp_diff hk z.2]

lemma persist {j r : ℝ} {E : Set Sky} (hP : 1 ≤ P) (hw : Regular P w) (hc : Cold P w j E r) :
    ∃ r' < r, ∃ V : Set Sky, IsOpen V ∧ E ⊆ V ∧
      ∀ v : Hy (Fields I), Close P w v → Ev (Regular P v) →
        Ev (Cold P v j (closure V) r') := by
  obtain ⟨_, hw⟩ := area hP hw
  have hp := hw.play j
  obtain ⟨V,c,h,f⟩ := hp.frost hc
  obtain ⟨_, hr, f⟩ := f.strict
  refine ⟨_, hr, _, isOpen_interior, h, fun v close reg => ?_⟩
  have g := screen_speed hw reg (minorant_close close .base) j (Law.no_damp w)
  have eq : (speed v j 0 0 : Hy (Shape (Mat I))) = (rate v j : Hy (Shape (Mat I))) := by
    funext i s z
    simp [speed, Damp.hp_off]
  rw [eq] at g
  have hv : Ev (∃ T, Play T P (ham v) (rate v j)) := reg.mono fun reg =>
    (area hP reg).imp fun _ h => h.play j
  have sub := closure_minimal interior_subset c.isClosed
  exact (g.ride hv).persist hp (f.subset sub) (c.of_isClosed_subset isClosed_closure sub) hv

end Escape

/-! ## Passing tests to slices -/

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {k : ℕ} {F : Hy (Shape X)} {s : Hy ℝ} {y : Hy Z}

private lemma slice_jet (h : JetAt b k 1 (uncurry F) (s,y)) :
    JetAt b k 1 (F s) y := by
  refine JetAt.comp_centered (f := fun z => (s,z)) h ?_ (.const _)
  simp only [Prod.mk_sub_mk, sub_self]
  apply JetAt.zero.prodMk
  have e : JetAt b k 1 (fun z => z) (-y+y) := .id (by
    simp only [neg_add_cancel,norm_zero]; ugrow [])
  simpa only [neg_add_eq_sub] using! e.comp_add_left (-y)

lemma Test.grade (h : Test b P F) (hs : Ev (s ∈ Icc 0 P)) :
    Grade b 20000 0 (F s) :=
  ⟨(h.path.and hs).mono (by
    rintro _ ⟨⟨_,sub,-,path⟩, hs⟩
    exact path.slice (sub hs)), fun _ hy => slice_jet (h.rim _ hs _ hy)⟩

lemma Test.gradeTime (h : Test b P F) (hs : Ev (s ∈ Icc 0 P)) :
    Grade b 19999 0 (hTime F s) := by
  constructor
  · filter_upwards [h.path,hs] with i h hs
    obtain ⟨_, sub,ho,path⟩ := h
    exact (path.hTime ho.uniqueDiffOn).slice (sub hs)
  intro y hy
  have j := slice_jet (F := curry (fderiv ℝ (uncurry F)))
    (JetAt.fderiv (k := 19999) (h.rim _ hs _ hy))
  refine (j.map (ContinuousLinearMap.apply ℝ X (1,0))).congr ?_
  filter_upwards [h.path,hs,hy] with i h hs hy
  obtain ⟨_, sub,-,path⟩ := h
  have n : y.2 ≠ 0 := rad_pos_iff.mp (hy.symm ▸ zero_lt_one)
  filter_upwards [continuousAt_snd.eventually_ne n] with z nz
  change hTime F s z = fderiv ℝ (uncurry F) (s,z) (1,0)
  rw [fderiv_hTime (path.diff (by decide) (sub hs) nz), map_zero, add_zero]

end

variable {B I : Type} [Fintype B] [Fintype I]
variable {τ : B → Bool} {J : Hy (Shape (Mat I))}

private lemma nz_freq {z : Z} (hz : z ∈ freqExterior 3) : z.2 ≠ 0 :=
  rad_pos_iff.mp (zero_lt_one.trans hz)

private lemma read_cont {k : ℕ} {F : Shape (Mat I)} (h : HPath (Icc 0 P) k 0 F) :
    ContinuousOn (uncurry (fun s => oriented τ (fun _ => F s)))
      (Icc 0 P ×ˢ freqExterior 3) := by
  intro x hx
  let G := fun y : ℝ × Z => fun i => F y.1 (turn (τ i) y.2)
  change ContinuousWithinAt (mdiagL ∘ G) _ x
  refine (mdiagL.continuous.continuousAt.comp
    (continuousAt_pi.mpr fun i => ?_)).continuousWithinAt
  exact (h.cd hx.1 (turn_nz (nz_freq hx.2) (τ i))).continuousAt.comp
    (x := x) (f := fun y : ℝ × Z => (y.1, turn (τ i) y.2))
    (continuousAt_fst.prodMk_nhds
      (((dilPhaseL (pol (τ i))).continuous.comp continuous_snd).continuousAt))

lemma Test.contTime [RequantAPI] (h : Test b P J) (τ : B → Bool) :
    Ev (EntryContinuousOn (Icc 0 P) (fun s => readOp τ (hTime J s))) := by
  filter_upwards [h.path] with i h
  obtain ⟨_, hs,ho,path⟩ := h
  unfold readOp pen
  exact entryContinuousOn_requant
    (read_cont (τ := τ) ((path.hTime (k := 19999) ho.uniqueDiffOn).restrict hs))

lemma Test.deriv [RequantAPI] (h : Test b P J) (τ : B → Bool) :
    Ev (EntryDerivOn (Icc 0 P) (fun s => readOp τ (J s))
      (fun s => readOp τ (hTime J s))) := by
  filter_upwards [h.path] with i h
  obtain ⟨_, hs,ho,path⟩ := h
  unfold readOp pen
  refine entryDerivOn_requant isPreconnected_Icc (read_cont (τ := τ) (path.restrict hs))
    (read_cont (τ := τ) ((path.hTime (k := 19999) ho.uniqueDiffOn).restrict hs)) ?_
  intro t ht z hz
  exact (mdiagL.hasFDerivAt.comp_hasDerivAt t
    (f := fun s i => J s (turn (τ i) z))
    ((hasDerivAt_pi (φ' := fun i => hTime J t (turn (τ i) z))).mpr (fun i =>
      path.deriv (by decide) (hs ht) (turn_nz (nz_freq hz) _)))).hasDerivWithinAt

lemma Test.quant [PenLaw] (h : Test b P J) (τ : B → Bool)
    {s : Hy ℝ} (hs : Ev (s ∈ Icc 0 P)) :
    Quant b 0 2 (sdiag fun i z => J s (turn (τ i) z)) (readOp τ (J s)) true :=
  PenLaw.quant (F := fun _ => J s) τ (fun _ => h.grade hs)

lemma Test.quantTime [PenLaw] (h : Test b P J) (τ : B → Bool)
    {s : Hy ℝ} (hs : Ev (s ∈ Icc 0 P)) :
    Quant b 0 2 (sdiag fun i z => hTime J s (turn (τ i) z)) (readOp τ (hTime J s)) true :=
  PenLaw.quant (F := fun _ => hTime J s) τ (fun _ => h.gradeTime hs)

private lemma test_jet (h : Test b P J) (σ : Bool) {s : Hy ℝ} (hs : Ev (s ∈ Icc 0 P)) :
    HighJet b 1 0 0 2 (fun z => J s (turn σ z)) :=
  UnitGrade.jet (k := 2) ((h.grade hs).turn_comp σ |>.of_le (by decide))

variable [DecidableEq I]

/-- Principal evolution laws for a system with signed branches. -/
def Motor (b : Budget) (P : ℝ) (τ : B → Bool) (q : Hy (Shape ℝ))
    (a : Hy (Shape (Mat I))) (G : Hy (ℝ → Oper B I)) : Prop :=
  ∀ s : Hy ℝ, Ev (s ∈ Icc 0 P) →
    MultiGen b (fun i z => pol (τ i) * q s (turn (τ i) z))
      (fun i z => a s (turn (τ i) z)) (G s)

omit [DecidableEq I] in
private lemma polar_flux (q : Z → ℝ) (a F : Z → Mat I) (σ : Bool) :
    hamFlux (fun z => pol σ * q (turn σ z)) (fun z => a (turn σ z))
        (fun z => F (turn σ z)) =
      (fun z => hamFlux q a F (turn σ z)) := by
  funext z
  rw [hamFlux, hamFlux, hamApply_pol]

variable {q : Hy (Shape ℝ)} {a : Hy (Shape (Mat I))} {G : Hy (ℝ → Oper B I)}

lemma Motor.mono [EgAPI] (h : Motor b P τ q a G) {b' : Budget} (hb : b ≤ b') :
    Motor b' P τ q a G :=
  fun s hs => (h s hs).mono hb

omit [DecidableEq I] in
def costOp (τ : B → Bool) (J : Shape (Mat I)) (G : ℝ → Oper B I) (s : ℝ) :=
  readOp τ (hTime J s) + energyFlux (G s) (readOp τ (J s))

lemma Motor.flux [QuantAPI] [EgAPI] [PenLaw] (h : Motor b P τ q a G) (hj : Test b P J)
    {s : Hy ℝ} (hs : Ev (s ∈ Icc 0 P)) :
    Probe b τ (fun _ => burn q a J s) (costOp τ J G s) := by
  have r := (h s hs).flux ((hj.quant τ hs).lite.gain _) (fun _ => test_jet hj _ hs)
  simp only [polar_flux] at r
  exact (((hj.quantTime τ hs).lite.gain _).add_diag r).gain _

omit [DecidableEq I] in
def gapOp (τ : B → Bool) (J : Shape (Mat I)) (G : ℝ → Oper B I) (s : ℝ) :=
  readOp τ (hTime J s) + interFlux (G s) (G s) (readOp τ (J s))

section
variable [QuantAPI] [EgAPI] [PenLaw]

private lemma motor_gap (h : Motor b P τ q a G) (hj : Test b P J)
    {s : Hy ℝ} (hs : Ev (s ∈ Icc 0 P))
    (hint : Ev (∀ z : Z, z.2 ≠ 0 →
      hTime J s z + hamInter (q s) (a s) (a s) (J s) z = 0)) :
    OrdOp b (-(94/100)) (gapOp τ J G s) := by
  have k := h s hs
  have r := k.inter k ((hj.quant τ hs).lite.gain _) (fun _ => test_jet hj _ hs)
  have q' := (((hj.quantTime τ hs).lite.gain _).add_diag r).gain (94/100)
  have k' : Quant b 0 (94/100) 0 (gapOp τ J G s) := by
    refine q'.congrHigh (fun z hz => ?_)
    filter_upwards [hint,nz_high hz] with i hi hz
    have e : mdiag (0 : B → Mat I) = 0 :=
      map_zero (mdiagL : (B → Mat I) →L[ℝ] Mat (B × I))
    change mdiag _ = 0
    refine (congrArg mdiag (funext ?_)).trans e
    intro j
    dsimp only
    rw [Pi.add_apply, hamInter, hamApply_pol]
    exact hi _ (turn_nz hz _)
  simpa only [zero_sub] using k'.ordZero

lemma Motor.carry (h : Motor b P τ q a G)
    (hq : Tracks P q) {U : Set Sky} (hu : Carries P q U)
    {f : Hy (Z → ℝ)} (hf : Grade b 20000 0 f)
    (hsupp : Ev (∀ z : Z, z.2 ≠ 0 → f z ≠ 0 → sky z ∈ U)) :
    Grade b 20000 0 (carry P q f) ∧
    ∃ J : Hy (Shape (Mat I)), Test b P J ∧
      Ev (readOp τ (J 0) = stamp τ (fun _ => f) ∧
        readOp τ (J P) = stamp τ (fun _ => carry P q f)) ∧
      ∀ s : Hy ℝ, Ev (s ∈ Icc 0 P) → OrdOp b (-(94/100)) (gapOp τ J G s) := by
  have hp : Ev (P ∈ Icc 0 P) :=
    hq.mono (by rintro _ ⟨_,h⟩; exact ⟨zero_le_one.trans h.period,le_rfl⟩)
  have test : Test b P (rayPull q 0 f) := by
    refine ⟨?_, hu hf hsupp⟩
    filter_upwards [hq,hf.1] with i hq hf
    obtain ⟨_,h⟩ := hq
    exact ⟨_,h.sub,h.ham.isOpen,h.ham20.path_pull h.start hf⟩
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : Mat I)
  let F : Hy (Z → Mat I) := L ∘ f
  let J : Hy (Shape (Mat I)) := rayPull q 0 F
  have j : Test b P J :=
    ⟨test.path.mono (by
      rintro _ ⟨_,h,o,p⟩; exact ⟨_,h,o,p.map L⟩), fun s hs y hy => (test.rim s hs y hy).map L⟩
  refine ⟨test.grade hp,J,j,.of_forall ?_,fun s hs => motor_gap h j hs ?_⟩
  · intro
    unfold J readOp stamp
    simp only [rayPull_self,Complex.coe_smul]
    exact ⟨rfl,rfl⟩
  · filter_upwards [hq,hf.1,hs] with i hq hf hs z hz
    obtain ⟨_,hq⟩ := hq
    have e : J s z * a s z = a s z * J s z := by
      rw [show J s z = rayPull q 0 f s z • 1 from rfl]
      rw [mul_smul_comm, smul_mul_assoc, one_mul,mul_one]
    rw [hamInter,e,add_sub_cancel_right]
    exact hq.ham20.pull_eqn hq.start (hf.map L) (hq.sub hs) hz

end
end Symbols

/-! ## One-step energy -/

variable {B I : Type} [Fintype B] [Fintype I]

private lemma slope {p q : ℝ} (h : p ≤ q) {f d : ℝ → ℝ}
    (hf : ∀ s ∈ Icc p q, HasDerivWithinAt f (d s) (Icc p q) s) :
    ∃ s ∈ Icc p q, f q - f p = (q-p) * d s := by
  rcases h.eq_or_lt with rfl | h
  · exact ⟨_,left_mem_Icc.mpr le_rfl,by simp⟩
  obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_slope f d h
    (fun _ hs => (hf _ hs).continuousWithinAt)
    (fun _ hs => (hf _ (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
  exact ⟨s,Ioo_subset_Icc_self hs,by rw [e,mul_div_cancel₀ _ (sub_pos.mpr h).ne']⟩

private lemma charge_slope (h : 0 ≤ P) {f d g : ℝ → ℝ}
    (hf : ∀ s ∈ Icc 0 P, HasDerivWithinAt f (d s + 2 * g s) (Icc 0 P) s)
    (hg : ContinuousOn g (Icc 0 P)) :
    ∃ s ∈ Icc 0 P, f P - f 0 = P * d s + 2 * ∫ t in 0..P, g t := by
  let G := IccExtend h ((Icc 0 P).domRestrict g)
  have c : Continuous G := hg.domRestrict.comp continuous_projIcc
  obtain ⟨s,hs,e⟩ := slope h (d := d) (f := fun t => f t - 2 * ∫ r in 0..t, G r) (by
    intro t ht
    have dt := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
      (c.stronglyMeasurableAtFilter ..) c.continuousAt
    rw [show G t = g t from IccExtend_of_mem _ _ ht] at dt
    exact ((hf t ht).sub (dt.const_mul 2).hasDerivWithinAt).congr_deriv
      (add_sub_cancel_right ..))
  have int : EqOn G g (uIcc 0 P) := by
    rw [uIcc_of_le h]
    exact fun _ ht => IccExtend_of_mem _ _ ht
  rw [intervalIntegral.integral_same, intervalIntegral.integral_congr int, sub_zero] at e
  exact ⟨s,hs, by rw [← e]; ring⟩

variable {q : Hy (Shape ℝ)} {a : Hy (Shape (Mat I))} {G : Hy (ℝ → Oper B I)}
variable {τ : B → Bool} {J : Hy (Shape (Mat I))}

section
variable [QuantBaseAPI] [PenLaw]

omit [PenLaw] in
lemma Motor.ord [DecidableEq I] (h : Motor b P τ q a G) :
    OrdOn b 1 (Icc 0 P) G := fun _ hs => (h _ hs).ord

lemma Test.ord (h : Test b P J) (τ : B → Bool) :
    OrdOn b 0 (Icc 0 P) (fun s => readOp τ (J s)) :=
  fun _ hs => (h.quant τ hs).ord

lemma Test.ord' (h : Test b P J) (τ : B → Bool) :
    OrdOn b 0 (Icc 0 P) (fun s => readOp τ (hTime J s)) :=
  fun _ hs => (h.quantTime τ hs).ord

end

/-! ## The cost estimate for reference evolution with sources -/

section

variable {H : Shape (Mat I)}

private lemma of_fixed {k : ℕ} (h : He.Test P k H) (hk : 20000 ≤ k := by decide) :
    Test .base P H :=
  let ⟨_,hs,ho,path⟩ := h.path
  Test.fixed ho hs (path.of_le hk)

variable [QuantAPI] [PenLaw]

private lemma work_cont (h : He.Test P 20000 H)
    {f y : ℝ → Signed Bool I}
    (hf : FitsOn (Icc 0 P) (vsob 2) f)
    (hy : FitsOn (Icc 0 P) (vsob 2) y)
    (cf : ContinuousOn f (Icc 0 P))
    (cy : ContinuousOn y (Icc 0 P)) :
    ContinuousOn (fun s => work (H s) (f s) (y s)) (Icc 0 P) := by
  have hj := of_fixed h
  obtain ⟨_,c⟩ := ((hj.ord id).ap_mem ((hj.deriv id).mono EntryDerivOn.cont)
    (.of_forall (hy.wpg_mem cy)) 2).exists
  exact Complex.continuous_re.comp_continuousOn (wpg_pair_cont_vsob (hf.wpg_mem cf) c)

omit [PenLaw] in
private lemma mirror (h : He.Test P 20000 H) {s : ℝ} (hs : s ∈ Icc 0 P)
    {x y : Signed Bool I} (hx : Fits 1 x) (hy : Fits 1 y)
    (hm : Maps 1 1 (meter (H s))) :
    work (H s) y x = work (H s) x y := by
  have had := hm.adj
  rw [inv_one] at had
  rw [work, hm.eq_of_mat had.byRows (fun i j => by
    rw [mat_adj]; exact pen_Hermitian (fun _ _ => h.herm hs) i j) hx,
    hm.pair_adj hy (by rwa [inv_one]), ← conj_pair]
  rfl

variable [DecidableEq I]
variable {w : ℝ → WC 3 I} {F : Hy (ℝ → Oper Bool I)}
    {f y : Hy (ℝ → Signed Bool I)}

omit [PenLaw] [QuantAPI] in
private lemma trialMotor (h : TrialSign P w F f y) :
    Motor .base P id (ham w) (rate w 1) F := by
  intro s hs
  have p (t) : (w t).p = fun σ z => pol σ * ham w t (turn σ z) :=
    funext fun _ => funext fun _ => WC.p_pol ..
  have r (t) : (w t).rate (Ground.dt w t) 1 = fun σ z => rate w 1 t (turn σ z) :=
    funext fun _ => funext fun _ => WC.rate_pol ..
  simpa only [p,r] using! h.gen hs

private lemma invoice (hP : 0 ≤ P) (h : TrialSign P w F f y) (hj : He.Test P 20000 H) :
    Ev (∃ s ∈ Icc 0 P,
      reading (H P) (y P) - reading (H 0) (y 0) =
        P * inspectOp (costOp id H F s) (y s) +
        2 * ∫ t in 0..P, work (H t) (f t) (y t)) := by
  have j := of_fixed hj
  have d := (j.ord id).deriv_energy (s := 1) (j.ord' id)
    (.of_forall (by intro; exact convex_Icc ..)) (j.deriv id) (trialMotor h).ord
    (by rw [one_add_one_eq_two]; exact h.fits)
    (h.force.mono fun g => g.wmono (vsob_mono (by norm_num))) h.deriv
  have m := (j.ord id).maps 0 0
  simp only [vsob_zero] at m
  filter_upwards [d,m,h.fits,h.force,h.cont,h.deriv] with i d m hy hf cf dy
  refine charge_slope (f := fun s => reading (H s) (y s))
    (d := fun s => inspectOp (costOp id H F s) (y s)) hP (fun s hs => ?_)
    (work_cont hj hf hy cf dy.continuousOn)
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s (d s hs)).congr_deriv ?_
  rw [map_add,map_add,add_assoc,two_mul]
  have le : (1 : Wt (Λ 3 × Bool × I)) ≤ vsob 2 := by
    rw [← vsob_zero]; exact vsob_mono (by norm_num)
  exact congrArg (_ + ·) (congrArg (_ + ·)
    (mirror hj hs ((hf.wmono le).fits hs) ((hy.wmono le).fits hs) (m.maps hs)))

omit [PenLaw] in
private lemma cost_le {x : Hy (Signed B I)} (hx : WeakSeq b 0 x)
    {C δ : ℝ} (hc : Ev ((wnorm 1 x)^2 ≤ C)) (hδ : 0 ≤ δ)
    {F : Hy (Z → Mat I)} {A : Hy (Oper B I)}
    (hf : Probe b τ (fun _ => F) A)
    (hlt : Ev (∀ z : Z, z.2 ≠ 0 → ‖F z‖ ≤ δ)) :
    Leak b (inspectOp A x) (dimCost I ^ 2 * δ * C) := by
  have hx' := hx.bound.fits
  rw [vsob_zero] at hx'
  refine (hf.le (Probe.id.scale (Budget.Bound.const (dimCost I ^ 2 * δ))) hx'
    (hx.tiny (by norm_num)) (fun _ z hz => ?_)).trans (.le ?_)
  · filter_upwards [hlt,nz_high hz] with i hlt hz v
    rw [Pi.smul_apply,Pi.smul_apply,quad_smul]
    refine le_trans (le_abs_self _) ((quad_bound ..).trans ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hlt _ hz) (sq_nonneg _)) (sq_le_quad v)
      (sq_nonneg _) (by positivity)
  · filter_upwards [hc,hx'] with i hc hx'
    rw [inspectOp, LinearMap.smul_apply,LinearMap.id_apply,pair_rsmul_right,
      hx'.pair_self, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_left hc (by positivity)

private lemma side {x : Hy (Signed Bool I)} (hx : WeakSeq b 0 x)
    {C δ : ℝ} (hc : Ev ((wnorm 1 x)^2 ≤ C)) (hδ : 0 ≤ δ)
    {K : Hy (Shape (Mat I))} (hj : Test b P J) (hk : Test b P K)
    {s : Hy ℝ} (hs : Ev (s ∈ Icc 0 P))
    (hlt : Ev (∀ z : Z, z.2 ≠ 0 → ‖J s z - K s z‖ ≤ δ)) :
    Leak b (reading (J s) x - reading (K s) x) (dimCost I ^ 2 * δ * C) := by
  have p : Probe b id (fun _ => J s - K s) (meter (J s) - meter (K s)) :=
    (read_probe id (hj.grade hs)).quant.sub_diag (read_probe id (hk.grade hs)).quant
  simpa only [inspectOp, LinearMap.sub_apply,pair_sub_right,Complex.sub_re]
    using! cost_le hx hc hδ p hlt

omit [QuantAPI] [PenLaw] in
private lemma standard (h : TrialSign P w F f y) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Hy ℝ, Ev (s ∈ Icc 0 P) → Ev ((wnorm 1 (y s))^2 ≤ C) := by
  obtain ⟨c,hc,-,hf⟩ := Budget.base.uniform (· ∈ Icc 0 P)
    (fun s => (wnorm 1 (y s))^2) (fun _ => 1) (by
      intro s hs
      have n := (h.weak hs).bound.norm
      rw [vsob_zero] at n
      ugrow [n])
  obtain ⟨C,hC,hc⟩ := (show c ≲ 1 from hc)
  simp only [abs_one,mul_one] at hc hf
  exact ⟨C,hC,fun _ hs => filter_all _ => le_trans (le_abs_self _) (((¡hf) _ ¡hs).trans
    ((le_abs_self c).trans ¡hc))⟩

end

theorem cost [QuantAPI] [PenLaw] [EgAPI] : CostAPI where
  quant h _ ht := (of_fixed h).quant id ht
  work_cont := work_cont
  sends := by
    intro I _ _ P w F f y hp _ h approx H ht
    have hP := zero_le_one.trans hp
    obtain ⟨C,hC,c⟩ := standard h
    suffices max 0 (reading (H P) (y P) - reading (H 0) (y 0)) ≺₀ 1 by ugrow [this]
    intro ε hε
    let D := (1 + P + 1) * dimCost I ^ 2 * C
    have hd : 0 < D := by
      have := dimCost_pos (I := I)
      unfold D; positivity
    let δ := (ε/2) / D
    have hδ : 0 < δ := by unfold δ; positivity
    obtain ⟨K,k,close,wk⟩ := approx H ht δ hδ
    obtain ⟨s,hs⟩ := ev_exists.mp (invoice hP h k)
    obtain ⟨hs,e⟩ := ev_and.mp hs
    have mid := cost_le (h.weak hs) (c s hs) hδ.le ((trialMotor h).flux (of_fixed k) hs)
      (hs.mono fun hs z hz => (close _ hs z hz).1)
    have bill : Leak .base (2 * ∫ t in 0..P, work (K t) (f t) (y t)) 0 :=
      .of_zero (Budget.little_base.mpr (by ugrow [wk]))
    have a : Ev (P ∈ Icc 0 P) := .of_forall ⟨hP,le_rfl⟩
    have b : Ev (0 ∈ Icc 0 P) := .of_forall ⟨le_rfl,hP⟩
    have u := side (h.weak a) (c P a) hδ.le (of_fixed ht.toTest) (of_fixed k) a
      (a.mono fun ha z hz => (close _ ha z hz).2)
    have v := side (h.weak b) (c 0 b) hδ.le (of_fixed k) (of_fixed ht.toTest) b
      (b.mono fun hb z hz => by rw [norm_sub_rev]; exact (close _ hb z hz).2)
    have g := mid.mul (.of_forall hP) (.const P)
    have g := ((u.add (g.add bill)).add v).lt (t := ε) (by
      refine lt_of_eq_of_lt (b := δ * D) (by unfold D; ring) ?_
      rw [show δ * D = ε/2 from div_mul_cancel₀ _ hd.ne']
      exact half_lt_self hε)
    filter_upwards [g,e] with i g e
    rw [← e,sub_add_sub_cancel,sub_add_sub_cancel] at g
    rw [abs_of_nonneg (le_max_left ..),abs_one,mul_one]
    exact max_le hε.le g

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.He.Proof.cost

/-! ## One-step charge without source -/

variable {p : Shape ℝ} {l : Shape (Mat I)}
    {m : Mode} {H : Hy ℝ}

/-- The low-norm tolerance can pay cost H. -/
def Pays (m : Mode) (H : Hy ℝ) :=
  ∃ c : Hy ℝ, Ev (1 ≤ c) ∧ H ≲[m.b] c^2 ∧ c * m.tol ≲[m.b] 1

lemma Pays.zero : Pays m 0 := ⟨1,.of_forall le_rfl,by ugrow [],by simpa using m.small⟩

lemma Pays.full (b : Budget) {d : Hy ℝ} (hd : Ev (1 ≤ d)) :
    Pays (.full b d) (d ^ (4/5 : ℝ)) :=
  ⟨d ^ (2/5 : ℝ), hd.mono (fun h => Real.one_le_rpow h (by norm_num)), by ugrow [hd],
    show d ^ (2/5 : ℝ) * max d 1 ^ (-(2/5) : ℝ) ≲[b] 1 from by
      have e : Ev (max d 1 = d) := hd.mono fun h => max_eq_left h
      ugrow [hd,e]⟩

section
variable [QuantAPI] [PenLaw] [EgAPI]
variable [DecidableEq I]

private lemma step_cost (h : Motor m.b P τ q a G)
    (hj : Test m.b P J) (hg : Light P q a J H) (pay : Pays m H)
    {s : Hy ℝ} (hs : Ev (s ∈ Icc 0 P))
    {x : Hy (Signed B I)} (hx : Neutral m x) :
    Leak m.b (inspectOp (costOp τ J G s) x) 0 := by
  obtain ⟨c,hc,ch,ct⟩ := pay
  refine (Leak.le ?_).trans (gard ((h.flux hj hs).scale
    (show (c^2)⁻¹ ≲[m.b] 1 by ugrow [hc])) ?_
    (hx.fits.mono fun h => h.rsmul c) ((hx.tiny.rsmul (.refl c)).trans ct))
  · filter_upwards [hc] with i hc
    rw [inspectOp,inspectOp,LinearMap.smul_apply,LinearMap.map_smul_of_tower,pair_rsmul_left,
      pair_rsmul_right,pair_rsmul_right,← mul_assoc,← mul_assoc,← Complex.ofReal_mul,
      ← Complex.ofReal_mul,mul_comm c, mul_assoc, ← sq,
      inv_mul_cancel₀ (pow_ne_zero _ (zero_lt_one.trans_le hc).ne'),Complex.ofReal_one,one_mul]
  · intro i z hz v
    have factor (c t : ℝ) : max 0 ((c^2)⁻¹ * t) = (c^2)⁻¹ * max 0 t := by
      rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr (sq_nonneg _)), mul_zero]
    simp only [Pi.smul_apply,quad_smul,factor]
    have e := hg _ hs _ (nz_high hz) v
    ugrow [hc,ch,e]

private lemma charge (h : Motor m.b P τ q a G)
    (hj : Test m.b P J) (hg : Light P q a J H) (pay : Pays m H)
    {r t : Hy ℝ} (hrt : Ev (r ≤ t)) (sub : Ev (Icc r t ⊆ Icc 0 P))
    {y : Hy (ℝ → Signed B I)} (hy : Ev (FitsOn (Icc r t) (vsob 1) y))
    (dy : Ev (PathDerivOn (Icc r t) y (fun s => G s (y s))))
    (neut : ∀ s : Hy ℝ, Ev (s ∈ Icc r t) → Neutral m (y s)) :
    Leak m.b (inspectOp (readOp τ (J t)) (y t)) (inspectOp (readOp τ (J r)) (y r)) := by
  have d := ((hj.ord τ).restrict sub).deriv_energy_hom (s := 0)
    ((hj.ord' τ).restrict sub) (.of_forall (by intro; exact convex_Icc ..))
    (filter_all _ => (¡(hj.deriv τ)).mono ¡sub) (h.ord.restrict sub) (by simpa) dy
  have e : Ev (∃ s ∈ Icc r t,
      inspectOp (readOp τ (J t)) (y t) - inspectOp (readOp τ (J r)) (y r) =
        (t-r) * inspectOp (costOp τ J G s) (y s)) :=
    filter_all _ => slope ¡hrt (f := fun s => inspectOp _ (y s))
      (d := fun s => inspectOp (costOp τ J G s) (y s)) (fun s hs =>
        Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s ((¡d) s hs))
  have hpos := hrt.mono sub_nonneg.mpr
  have hc : Ev (t-r ≤ P) := by
    filter_upwards [hrt,sub] with i hrt sub
    exact (sub_le_self _ (sub ⟨le_rfl,hrt⟩).1).trans (sub ⟨hrt,le_rfl⟩).2
  obtain ⟨s,e⟩ := ev_exists.mp e
  obtain ⟨hs,e⟩ := ev_and.mp e
  obtain ⟨d',hd',he⟩ := (step_cost h hj hg pay
    (filter_all _ => (¡sub) ¡hs) (neut _ hs)).mul hpos (by ugrow [hc,hpos])
  exact ⟨d',hd',by
    simp only [mul_zero, zero_add] at he
    exact filter_all _ => sub_le_iff_le_add'.mp ((¡e).trans_le ¡he)⟩

end

/-! ## Single-slab upgrade in a general budget -/

omit [Fintype B] [Fintype I] in
private lemma d_sol {u v : ℝ} {s : ℝ} {G : ℝ → Oper B I}
    {y : ℝ → Signed B I} {x : Signed B I}
    (h : TrajSol (fixedQ (vsob s)) u v (instant G) x 0 y) :
    PathDerivOn (Icc u v) y (fun t => G t (y t)) := by
  simpa only [add_zero] using! h.deriv

section
variable [DecidableEq I]

lemma Motor.skew [EgAPI] (h : Motor b P τ q a G) :
    SkewOn b (Icc 0 P) G := fun _ hs => (h _ hs).skew

variable [QuantAPI] [PenLaw] [EgAPI]

lemma Motor.upgrade (h : Motor b P τ q a G)
    (hc : Ev (EntryContinuousOn (Icc 0 P) G))
    (hs : Screen b P p l q a 0) {s : ℝ} (hle : s ≤ 0)
    (low : UWPOn b (fixedQ (vsob s)) (Icc 0 P) (instant G)) :
    UWPOn b (fixedQ (vsob 0)) (Icc 0 P) (instant G) := by
  have wp (r) : Ev (∃ C, WPOn (fixedQ (vsob r)) (Icc 0 P) (instant G) C) :=
    let ⟨_,_,d⟩ := h.skew.diagonal hc r
    d.mono fun h => ⟨_,h.wpOn⟩
  refine .of_test_fin (lo := vsob (-1)) (by
    have lt : (-1 : ℝ) < 0 := by norm_num
    exact filter_all _ => ⟨vsob_mono lt.le,compactWt_vsob lt, ¡hc,
      ¡(h.ord.maps 0 (-1)),¡(wp 0),¡(wp (-1))⟩) ?_
  intro r t x y ha hf
  have hr := ha.le.mono left_mem_Icc.mpr
  have ht := ha.le.mono right_mem_Icc.mpr
  have bound {u : Hy ℝ} (hu : Ev (u ∈ Icc r t)) :=
    (wpg_gbound_eval ha.path hu).mono (Budget.base_le b)
  have n : ∀ u : Hy ℝ, Ev (u ∈ Icc r t) → Neutral (.core b) (y u) := by
    intro u hu
    have w := QuantTestAPI.weakSeq_of_lower (bound hu)
      (wpg_gbound_eval (ha.tiny_below (.of_forall (vsob_mono hle)) low) hu)
    exact ⟨by simpa using w.bound.fits,w.tiny (by norm_num),False.elim⟩
  have good := ha.upgrade hf (.of_forall (vsob_mono zero_le_one)) (wp 1) (wp 0)
  obtain ⟨J,j,-,g,k⟩ := hs Target.one Tag.one (show (1:ℝ)<2 by norm_num)
  have e := charge (m := .core b) h j g .zero ha.le ha.sub
    (good.mono fun g => wpg_fitsOn g.mem) (good.mono d_sol) n
  have tiny := ha.tiny.congr (ha.sol.mono fun h => h.init.symm)
  have bd := bound hr
  have probe {u : Hy ℝ} (hu : Ev (u ∈ Icc r t)) :=
    read_probe τ (j.grade (filter_all _ => (¡ha.sub) ¡hu))
  rw [vsob_zero] at tiny bd
  have z := tiny.pair_one ((probe hr).bd.ap_one bd)
  obtain ⟨c,cpos,k⟩ := k (fun _ => rfl)
  have e' := (Probe.id.scale (Budget.Bound.const c)).le (probe ht)
    (n _ ht).fits (n _ ht).thin (fun _ z hz => by
      simp only [Pi.smul_apply,quad_smul]
      exact filter_all _ => (¡k) _ ((¡ha.sub) ¡ht) _ ¡(nz_high hz))
  have bad : Leak b c 0 := by
    refine (Leak.le ?_).trans ((e'.trans e).trans (.of_zero ?_))
    · have endp := ha.endpoint
      rw [vsob_zero] at endp
      filter_upwards [endp,(n _ ht).fits] with i he hf
      rw [inspectOp, LinearMap.smul_apply,LinearMap.id_apply,pair_rsmul_right,
        hf.pair_self,he,one_pow,Complex.ofReal_one,mul_one,Complex.ofReal_re]
    · have d : Ev (|inspectOp (readOp τ (J r)) (y r)| ≤
          ‖pair (y r) (readOp τ (J r) (y r))‖) := .of_forall (Complex.abs_re_le_norm _)
      ugrow [d,z]
  obtain ⟨_,hlt⟩ := (bad.lt (half_pos cpos)).exists
  exact (half_lt_self cpos).not_ge hlt

end

/-! ## Propagator on the slab -/

def boat (R : ℝ) (G : ℝ → Oper B I) (t : ℝ) :=
  wpFlow (fixedQ (vsob R)) 0 t (instant G)

structure Ferry (b : Budget) (P R : ℝ) (G : Hy (ℝ → Oper B I)) : Prop where
  pos : 0 ≤ P
  wp (s : ℝ) (hs : R ≤ s) : UWPOn b (fixedQ (vsob s)) (Icc 0 P) (instant G)

variable {R s : ℝ}

namespace Ferry

omit [Fintype B] [Fintype I]

lemma mono (h : Ferry b P R G) {b' : Budget} (hb : b ≤ b') :
    Ferry b' P R G :=
  ⟨h.pos,fun s hs => (h.wp s hs).mono hb⟩

lemma price (h : Ferry b P R G) (s : ℝ) (hs : R ≤ s) :
    UWP b (fixedQ (vsob s)) 0 P (instant G) :=
  (h.wp s hs).wp (.of_forall h.pos) (.of_forall (by intro; exact Subset.rfl))

lemma sol (h : Ferry b P R G) (hs : R ≤ s) {x : Hy (Signed B I)}
    (hx : Ev (Fits (vsob s) x)) :
    Ev (TrajSol (fixedQ (vsob s)) 0 P (instant G) x 0 (fun t => boat R G t x)) :=
  let ⟨_,_,low⟩ := h.wp R le_rfl
  let ⟨_,_,high⟩ := h.price s hs
  filter_all _ => ((¡low).flow_sol h.pos Subset.rfl ((¡hx).wmono (vsob_mono hs))).upgrade
    (vsob_mono hs) ¡high ((¡low).wp h.pos Subset.rfl) ¡hx (wpg_valid ..).zero_mem

lemma cost (h : Ferry b P R G) {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 P))
    (s : ℝ) (hs : R ≤ s) : OBd b (vsob s) (vsob s) (boat R G t) 1 := by
  have sub := ht.mono fun h => Icc_subset_Icc (le_refl (0 : ℝ)) h.2
  obtain ⟨_,_,l⟩ := (h.wp R le_rfl).wp ht.left sub
  obtain ⟨_,c,g⟩ := (h.wp s hs).wp ht.left sub
  exact ⟨_, filter_all _ => (¡g).flow_bd.congr
    (fun _ hx => ((¡g).flow_eq_of_le ¡l (vsob_mono hs) hx).symm), c⟩

lemma last (h : Ferry b P R G) (s : ℝ) (hs : R ≤ s) :
    OBd b (vsob s) (vsob s) (boat R G P) 1 :=
  h.cost (.of_forall ⟨h.pos,le_rfl⟩) s hs

lemma two (h : Ferry b P R G) (hle : R ≤ -2) : Two b (boat R G P) :=
  fun _ hs => h.last _ (hle.trans hs.1)

end Ferry

/-! Extending a leak by density. -/

lemma Leak.dense {ι : Type} [Nonempty ι] (l : Filter ι) [l.NeBot]
    (f g : Hy (ι → ℝ)) {x y : Hy ℝ}
    (hl : Ev (Tendsto f l (𝓝 x) ∧ Tendsto g l (𝓝 y)))
    (h : ∀ i : Hy ι, Leak b (f i) (g i)) :
    Leak b x y := by
  obtain ⟨c,hc,hpos⟩ := b.exists_eps
  have e : Ev (∃ i, x-y ≤ f i - g i + c) := by
    filter_upwards [hl,hpos] with _ hl hpos
    exact (((hl.1.sub hl.2).add_const c).eventually
      (le_mem_nhds (lt_add_of_pos_right _ hpos))).exists
  obtain ⟨i,e⟩ := ev_exists.mp e
  obtain ⟨d,hd,f⟩ := h i
  exact ⟨d+c,by ugrow [hc,hd],by
    filter_upwards [e,f]
    intros; linarith⟩

omit [Fintype B] [Fintype I] in
lemma tendsto_inspect {ι : Type} {l : Filter ι} {f : ι → Signed B I} {x : Signed B I}
    {A : Oper B I} (ha : Maps 1 1 A) (hx : Fits 1 x) (hf : WTendsto 1 f l x) :
    Tendsto (fun i => inspectOp A (f i)) l (𝓝 (inspectOp A x)) := by
  obtain ⟨_,bd⟩ := (hf.map ha).bound (ha.ap hx)
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (WTendsto.pair_weak (by rwa [inv_one]) (by rwa [inv_one]) (hf.map ha).tendsto bd)

/-! ## Trip on the boat and its shifts -/

variable [DecidableEq I]

lemma Motor.shift [EgAPI] (h : Motor b P τ q a G) (s : ℝ) :
    Motor b P τ q (tilt q a s) (fun t => liftSob s (G t)) := by
  intro t ht
  have e [UIdx] (i : B) :=
    funext (sobShift_pol (τ i) (q t) (a t) s)
  simpa only [turn,e] using! (h t ht).shift s

section
variable [QuantAPI] [PenLaw] [EgAPI]

lemma Ferry.trip_shift (hf : Ferry m.b P R G)
    (h : Motor m.b P τ q a G) (hle : R ≤ -(2/5) + s)
    (hs : Screen m.b P p l q (tilt q a s) H) (pay : Pays m H) :
    Trip P p l m τ (liftSob s (boat R G P)) := by
  let U : Hy (ℝ → Oper B I) := fun t => liftSob s (boat R G t)
  have left : Ev (0 ∈ Icc 0 P) := .of_forall ⟨le_rfl,hf.pos⟩
  have right : Ev (P ∈ Icc 0 P) := .of_forall ⟨hf.pos,le_rfl⟩
  have bd (t : Hy ℝ) (ht : Ev (t ∈ Icc 0 P)) : OBd m.b 1 1 (U t) 1 := by
    rw [← vsob_zero]
    exact raise (hf.cost ht _ (by rarith [hle]))
  have neut {x : Hy (Signed B I)} (hx : Neutral m x)
      (t : Hy ℝ) (ht : Ev (t ∈ Icc 0 P)) : Neutral m (U t x) :=
    hx.apply (bd _ ht) (raise (hf.cost ht _ hle))
  refine ⟨bd _ right, fun hx => neut hx _ right, ?_⟩
  intro A ha f ht d hd
  obtain ⟨J,j,e,g,-⟩ := hs ha ht hd
  have j₀ := read_probe τ (j.grade left)
  have j₁ := read_probe τ (j.grade right)
  refine ⟨_,_,e,j₀,j₁,fun x hx => ?_⟩
  let K := Λ 3 × B × I
  refine Leak.dense (ι := Finset K) atTop
    (fun i => inspectOp (readOp τ (J P)) (U P (projOp i x)))
    (fun i => inspectOp (readOp τ (J 0)) (projOp i x)) ?_ ?_
  · filter_upwards [hx.fits,(bd _ right).maps,j₀.bd.maps,j₁.bd.maps] with i hx m r t
    exact ⟨tendsto_inspect t (m.ap hx) (hx.tendsto_proj.map m),
      tendsto_inspect r hx hx.tendsto_proj⟩
  intro i
  let z : Hy (Signed B I) := projOp i x
  have hz (w) : Ev (Fits w z) := .of_forall ((FinSupp.proj_finset ..).fits _)
  have n : Neutral m z := ⟨hz _,hx.tiny.proj _,fun q => (hx.bound q).proj _⟩
  let y : Hy (ℝ → Signed B I) := fun t => U t z
  have sol := hf.sol (s := 1+s) (by rarith [hle]) (x := rung (-s) z)
    (filter_all _ => (¡(rung_down (b := m.b) s 1).maps).ap ¡(hz _))
  refine (charge (r := 0) (t := P) (y := y) (h.shift s) j g pay
    (.of_forall hf.pos) (.of_forall (by intro; exact Subset.rfl)) ?_ ?_
    (neut n)).trans (.le ?_)
  · exact filter_all _ => (MapsOn.const ¡(rung_up (b := m.b) s 1).maps).ap
      (wpg_fitsOn (¡sol).mem)
  · filter_upwards [sol] with _ sol
    simp only [y,U,raised,LinearMap.comp_apply,neg_rung]
    exact (d_sol sol).weight _
  · filter_upwards [sol] with _ sol
    simp only [y,U,raised,LinearMap.comp_apply,sol.init,rung_neg]
    exact le_rfl

lemma Ferry.trip (hf : Ferry m.b P R G)
    (h : Motor m.b P τ q a G) (hle : R ≤ -(2/5))
    (hs : Screen m.b P p l q a H) (pay : Pays m H) :
    Trip P p l m τ (boat R G P) := by
  have e := hf.trip_shift h (s := 0) (by simpa) (p := p) (l := l)
    (by simpa only [tilt_zero]) pay
  simpa [liftSob] using e

end

/-! ## Intertwining -/

section
local notation "g" => (94/100 : ℝ)
variable [QuantAPI] [PenLaw] [EgAPI]

lemma Ferry.push (hf : Ferry b P R G) (h : Motor b P τ q a G)
    (hc : Ev (EntryContinuousOn (Icc 0 P) G)) (hle : R ≤ -g)
    (hq : Tracks P q) {V : Set Sky} (hv : Carries P q V) :
    Push b P q V τ (boat R G P) := by
  intro f grade supp
  obtain ⟨cg,J,j,e,d⟩ := h.carry hq hv grade supp
  refine ⟨cg, ?_⟩
  rw [← vsob_zero]
  apply RBd.of_ap_one
  intro x hx
  have low := hf.price _ hle
  have high := hf.price 0 (hle.trans (by norm_num))
  let y : Hy (ℝ → Signed B I) := fun t => boat R G t x
  let A : Hy (ℝ → Oper B I) := fun t => readOp τ (J t)
  let rhs : Hy (ℝ → Signed B I) := fun t => gapOp τ J G t (y t)
  let z : Hy (ℝ → Signed B I) := fun t => A t (y t)
  have ao := j.ord τ
  have ad := j.deriv τ
  have ac := ad.mono EntryDerivOn.cont
  have sol := hf.sol hle hx.fits
  have bd := low.bound_zero sol hx
  change OrdOn b (-g) _ _ at d
  have c : Ev (EntryContinuousOn (Icc 0 P) (gapOp τ J G)) :=
    filter_all _ => (¡(j.contTime τ)).add
      ((¡(ao.comp_cont h.ord ac hc)).sub ¡(h.ord.comp_cont ao hc ac))
  have ok := d.ap_gbound c bd 0
  have sol' : Ev (TrajSol (fixedQ (vsob (-g))) 0 P (instant G) (A 0 x) rhs z) := by
    have dy := ao.deriv_inter (j.ord' τ) (.of_forall (by intro; exact convex_Icc ..))
      ad h.ord (s := -g-1) (y := y) (by rw [sub_add_cancel]; exact bd.mem.mono wpg_fitsOn)
      (.of_forall FitsOn.zero) (sol.mono TrajSol.deriv) G
    simp only [Pi.zero_apply,map_zero,add_zero] at dy
    exact filter_all _ => ⟨¡(ao.ap_mem ac bd.mem (-g)), congrArg _ (¡sol).init, ¡dy⟩
  have left := level (ao 0 (.of_forall ⟨le_rfl,hf.pos⟩)) (-g) (-g)
  have orig := hf.sol hle (left.ap_one hx).fits
  let w : Hy (ℝ → Signed B I) := fun t => z t - boat R G t (A 0 x)
  have dif : Ev (TrajSol (fixedQ (vsob 0)) 0 P (instant G) 0 rhs w) := by
    filter_upwards [low.ev,high.ev,sol',orig,ok.mem] with _ l u j i mem
    have d := TrajSol.sub (fixedQ_good ..) j i
    rw [sub_self,sub_zero] at d
    exact d.upgrade (vsob_mono (by norm_num)) u.choose_spec l.choose_spec Fits.zero mem
  have final := wpg_gbound_eval (high.bound (.const _) dif RBall.zero ok)
    (t := P) (.of_forall ⟨hf.pos,le_rfl⟩)
  refine final.neg.congr (e.mono fun e => ?_)
  unfold w z y A
  rw [neg_sub,e.1,e.2]
  rfl

end

/-! ## Frame valve for WP and flow -/

variable {K L : Type}

structure Valve (b : Budget) (P : ℝ) (u : ℝ → Wt K) (v : ℝ → Wt L)
    (N : Hy (ℝ → Op K K)) (S : Hy (ℝ → Op L L))
    (D D' : Hy (ℝ → Op K L)) (E : Hy (ℝ → Op L K)) : Prop where
  frame : Ev (IsFrame (Icc 0 P) D D' E)
  left : Ev (∀ t x, E t (D t x) = x)
  gen : Ev (S = inFrame N D D' E)
  um : Monotone u
  vm : Monotone v
  d {t : Hy ℝ} : Ev (t ∈ Icc 0 P) → ∀ s, OBd b (u s) (v s) (D t) 1
  dd {t : Hy ℝ} : Ev (t ∈ Icc 0 P) → ∀ s, OBd b (u s) (v s) (D' t) 1
  e {t : Hy ℝ} : Ev (t ∈ Icc 0 P) → ∀ s, OBd b (v s) (u s) (E t) 1
  speed (s : ℝ) : Ev (MapsOn (Icc 0 P) (v s) (v (s-1)) S)

namespace Valve

variable {u : ℝ → Wt K} {v : ℝ → Wt L}
variable {N : Hy (ℝ → Op K K)} {S : Hy (ℝ → Op L L)}
variable {D D' : Hy (ℝ → Op K L)} {E : Hy (ℝ → Op L K)}
variable (h : Valve b P u v N S D D' E)
include h

lemma rev : Ev (inFrame S E (invRate D' E) D = N) := by
  filter_upwards [h.gen,h.left] with i g e
  rw [g]
  funext t
  refine LinearMap.ext fun x => ?_
  simp only [inFrame,frameGen,invRate,LinearMap.comp_apply,LinearMap.add_apply,
    LinearMap.neg_apply,e,map_add]
  exact neg_add_cancel_left ..

lemma maps (s : ℝ) : Ev (FrameMaps (Icc 0 P) (u s) (v s) D D' E) :=
  let ⟨_,_,_,f⟩ := rbd_uniform (A := D) fun _ ht => h.d ht s
  let ⟨_,_,_,g⟩ := rbd_uniform (A := D') fun _ ht => h.dd ht s
  let ⟨_,_,_,k⟩ := rbd_uniform (A := E) fun _ ht => h.e ht s
  filter_all _ => ⟨(¡f).mapsOn,(¡g).mapsOn,(¡k).mapsOn⟩

lemma pace (s : ℝ) : Ev (MapsOn (Icc 0 P) (u s) (u (s-1)) N) := by
  filter_upwards [h.rev,h.speed s,h.maps s,h.maps (s-1)] with _ r c f g
  rw [← r]
  exact f.symm.gen g.symm (h.vm (by rarith)) c

lemma cont (hc : Ev (EntryContinuousOn (Icc 0 P) N)) :
    Ev (EntryContinuousOn (Icc 0 P) S) := by
  filter_upwards [hc,h.frame,h.gen,h.maps 0,h.maps (0-1),h.pace 0] with _ hc f e m l c
  rw [e]
  exact f.cont_gen (convex_Icc ..) m l (h.um (by rarith)) c hc

lemma wp (s : ℝ) :
    UWPOn b (fixedQ (u s)) (Icc 0 P) (instant N) ↔
    UWPOn b (fixedQ (v s)) (Icc 0 P) (instant S) := by
  obtain ⟨c,b1,c1,f1⟩ := rbd_uniform (A := D) fun _ ht => h.d ht s
  obtain ⟨d,b2,c2,f2⟩ := rbd_uniform (A := E) fun _ ht => h.e ht s
  have us := h.um (sub_le_self s zero_le_one)
  have vs := h.vm (sub_le_self s zero_le_one)
  constructor
  · rintro ⟨r,b3,p⟩
    refine ⟨d*c*r, by ugrow [b1,b2,b3], ?_⟩
    filter_upwards [c1,c2,f1,f2,p,h.frame,h.rev,h.maps s,h.maps (s-1),h.speed s]
      with i c1 c2 f1 f2 p f e m l g
    rw [← e] at p
    exact ⟨mul_nonneg (mul_nonneg c2 c1) p.nonneg, fun hab hs =>
      ((f.symm (convex_Icc ..) m).restrict hs).transfer
        (m.symm.restrict hs) (l.symm.restrict hs) vs us (g.restrict hs)
        (f2.restrict hs) (f1.restrict hs) (p.wp hab hs)⟩
  · rintro ⟨r,b3,p⟩
    refine ⟨c*d*r, by ugrow [b1,b2,b3], ?_⟩
    filter_upwards [c1,c2,f1,f2,p,h.frame,h.gen,h.maps s,h.maps (s-1),h.pace s]
      with i c1 c2 f1 f2 p f e m l g
    rw [e] at p
    exact ⟨mul_nonneg (mul_nonneg c1 c2) p.nonneg, fun hab hs =>
      (f.restrict hs).transfer (m.restrict hs) (l.restrict hs) us vs (g.restrict hs)
        (f1.restrict hs) (f2.restrict hs) (p.wp hab hs)⟩

lemma decode {x : Hy (Arr L)} {y : Hy (Traj L)}
    (hy : Ev (TrajSol (fixedQ (v s)) 0 P (instant S) x 0 y)) :
    Ev (TrajSol (fixedQ (u s)) 0 P (instant N) (E 0 x) 0 (instant E y)) := by
  filter_upwards [hy,h.rev,h.maps s,h.maps (s-1),h.speed s,h.frame] with _ y e m l g f
  have sol := (f.symm (convex_Icc ..) m).sol m.symm l.symm (h.vm (by rarith)) g y .zero
  rwa [e,map_zero] at sol

end Valve

omit [Fintype B] [Fintype I] [DecidableEq I] in
lemma Valve.sim {u : ℝ → Wt K} {N : Hy (ℝ → Op K K)}
    {D D' : Hy (ℝ → Op K (Λ 3 × B × I))} {E : Hy (ℝ → Op (Λ 3 × B × I) K)}
    (h : Valve b P u vsob N G D D' E) (hf : Ferry b P R G) (hle : R ≤ 0) :
    Sim 1 (E 0) (E P) (boat R G P) (wpFlow (fixedQ (u 0)) 0 P (instant N)) := by
  obtain ⟨_,_,p⟩ := (h.wp 0).mpr (hf.wp _ hle)
  rw [← vsob_zero]
  exact Sim.mk (hf.last 0 hle).maps (fun _ hx =>
    filter_all _ => ((¡p).wp hf.pos Subset.rfl |>.flow_eq ¡(h.decode (hf.sol hle hx))).symm)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Proof
