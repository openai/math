module

public import OAI.Analysis.AsymptoticField.VectorOps
public import OAI.Analysis.AsymptoticField.Tropical.Matrix
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.Diff
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Param

import OAI.Analysis.AsymptoticField.Material

/-!
# Additional tools for estimates on fields

Sharp vector estimates, frames, spatial cutoffs and frequency bounds, and
differentiating through the volume integral. For instance the packet argument
for damping uses all of these.
-/

open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.AsymptoticField.Tropical
open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.RankOneShear

open Analysis.AsymptoticField Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

variable [Scale]

/-! ## Sharp costs of vector operations -/

section

namespace VectorCost

attribute [scoped trop_rule] norm_axial_le norm_asymptoticUnitVec norm_dotProduct_self

end VectorCost
open scoped MatRules VectorCost

lemma dc_cost (x y : AsymptoticVector3) : ‖x‖ * ‖y‖ = max ‖x ⬝ᵥ y‖ ‖x ⨯₃ y‖ := by
  have h := congrArg norm (cross_cross_eq_smul_sub_smul' x x y)
  trop [h]

lemma outer_lower (a b : AsymptoticVector3) : ‖a‖ * ‖b‖ ≤ ‖Matrix.vecMulVec a b‖ := by
  trop [congrArg norm (outer_mulVec a b b)]

end

/-! ## Difference rules for vector operations -/

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

lemma Lin.lip {L : X → Y} (h : Lin L) (x y) : ‖L x - L y‖ ≤ ‖x - y‖ := by
  rw [← h.sub]
  exact h.bound _

lemma Bi.lip [IsUltrametricDist Z] {B : X → Y → Z} (h : Bi B) (x y a b) :
    ‖B x y - B a b‖ ≤ max (‖x - a‖ * ‖y‖) (‖a‖ * ‖y - b‖) := by
  rw [h.diff]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max (h.bound ..) (h.bound ..))

namespace VectorDiff

lemma cof_cost (x y : AsymptoticMatrix3) : ‖cof x y‖ ≤ ‖x‖ * ‖y‖ := Bi.cof.bound ..

lemma ax (x y : AsymptoticMatrix3) : ‖axial x - axial y‖ ≤ ‖x - y‖ := Lin.ax.lip ..

lemma cof_lip (x a : AsymptoticMatrix3) (y b : AsymptoticMatrix3) :
    ‖cof x y - cof a b‖ ≤ max (‖x - a‖ * ‖y‖) (‖a‖ * ‖y - b‖) := Bi.cof.lip ..

attribute [scoped trop_rule] cof_cost ax cof_lip

end VectorDiff

end

/-! ## Differentiating spatial integrals in time -/

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]

variable {I : Set 𝓡} {t : 𝓡} {f : Sheet3 X}

lemma within_spaceIntegral
    (hi : StarLocal I) (hu : UniqueDiffOn 𝓡 I)
    (hf : RegularOn (uncurry f) (I ×ˢ univ)) (hs : UniformSupportOn (uncurry f) I)
    (ht : t ∈ I) {d} (hd : ∀ x, HasDerivWithinAt (f · x) (d x) I t) :
    HasDerivWithinAt (fun t => spaceIntegral (f t)) (spaceIntegral d) I t := by
  have h : RegularOn (fun p => f p.1 p.2) (I ×ˢ univ) := hf
  have eq : derivWithin (fun t => spaceIntegral (f t)) I t = spaceIntegral d :=
    (RegOn.cds_spaceIntegral h hs hi hu ht [1]).trans (congrArg spaceIntegral
      (funext fun x => (hd x).derivWithin (hu _ ht)))
  rw [← eq]
  exact ((RegOn.spaceIntegral h hs hi hu).diff _ ht).hasDerivWithinAt

lemma Smooth.integral_through (hf : Smooth I f) (hc : CompactThrough I f) :
    ∀ t ∈ I, HasDerivAt (fun t => spaceIntegral (f t)) (spaceIntegral (RankOneShear.dt f t)) t := by
  obtain ⟨_, o, i, r, _, s⟩ := hf.common hc
  intro t ht
  exact (within_spaceIntegral (.of_isOpen o) o.uniqueDiffOn r s.uniform (i ht)
    (fun x => (hf.slope ht x).hasDerivWithinAt)).hasDerivAt (o.mem_nhds (i ht))

end

/-! ## Frame derivatives -/

section

namespace Frame

/-- Jacobian in a frame. Here the frame is frozen. -/
def J (T : AsymptoticMatrix3) (f : AsymptoticVector3 → AsymptoticVector3)
    (x) := jacobianWithin univ f x * T
def curl (T : AsymptoticMatrix3) (f : AsymptoticVector3 → AsymptoticVector3) (x) := axial (J T f x)

def lap (T : AsymptoticMatrix3) (f : AsymptoticVector3 → AsymptoticVector3) (x) :=
  ∑ i, dirDerivWithin univ (T *ᵥ asymptoticUnitVec i)
    (dirDerivWithin univ (T *ᵥ asymptoticUnitVec i) f) x

variable (T : AsymptoticMatrix3)

lemma apply (f x v) : J T f x *ᵥ v = dirDerivWithin univ (T *ᵥ v) f x := by
  rw [J, ← Matrix.mulVec_mulVec, jacobianWithin_mulVec]

variable {f g : AsymptoticVector3 → AsymptoticVector3} {x : AsymptoticVector3}

lemma regAngle (x : AsymptoticVector3) : Regular (fun z => x + T *ᵥ z) :=
  (RegularOn.const _).add ((RegularOn.const _).mulVec .id)

lemma jacAngle (x y : AsymptoticVector3) : jacobianWithin univ (fun z => x + T *ᵥ z) y = T := by
  rw [jacobianWithin_const_add, jacobianWithin_mulVec_id]

lemma curl_cross (hf : Regular f) (hg : Regular g)
    (df : (J T f x).trace = 0) (dg : (J T g x).trace = 0) :
    curl T (fun z => f z ⨯₃ g z) x = J T f x *ᵥ g x - J T g x *ᵥ f x := by
  let A := fun z => x + T *ᵥ z
  have az : A 0 = x := by simp [A]
  have ha : Regular A := regAngle T x
  have jm (v) (hv : Regular v) : jacobianWithin univ (v ∘ A) 0 = J T v x := by
    rw [jacobianWithin_comp (hv.regAt Filter.univ_mem).diff
      (ha.regAt Filter.univ_mem).diff, az, jacAngle]
    rfl
  rw [curl, ← jm _ (hf.cross hg), ← ccurl_eq_axial]
  have hf' : RegularAt (f ∘ A) 0 := (hf.after ha).regAt Filter.univ_mem
  have hg' : RegularAt (g ∘ A) 0 := (hg.after ha).regAt Filter.univ_mem
  refine (Material.curl_cross hf' hg').trans ?_
  rw [← jacobianWithin_mulVec, ← jacobianWithin_mulVec,
    ← trace_jacobianWithin, ← trace_jacobianWithin, jm _ hf, jm _ hg, df, dg]
  simp [az]

lemma curl_add (hf : Regular f) (hg : Regular g) : curl T (f + g) = curl T f + curl T g := by
  funext x
  simp only [Pi.add_apply, curl, J, jacobianWithin_add (hf.regAt Filter.univ_mem).diff
    (hg.regAt Filter.univ_mem).diff, add_mul, Lin.ax.add]

lemma J_sub (hf : Regular f) (hg : Regular g) (x) : J T (f - g) x = J T f x - J T g x := by
  simp only [J, jacobianWithin_sub (hf.regAt Filter.univ_mem).diff
    (hg.regAt Filter.univ_mem).diff, sub_mul]

lemma J_comp (hf : Regular f) {a} (ha : Regular a) {c : 𝓡}
    (h : jacobianWithin univ a x * T = c • 1) :
    J T (f ∘ a) x = c • jacobianWithin univ f (a x) := by
  rw [J, jacobianWithin_comp (hf.regAt Filter.univ_mem).diff (ha.regAt Filter.univ_mem).diff,
    mul_assoc, h, mul_smul_comm, mul_one]

lemma dirDerivWithin_comp (hf : Regular f) {a} (ha : Regular a) {c : 𝓡}
    (h : jacobianWithin univ a x * T = c • 1) (v) :
    dirDerivWithin univ (T *ᵥ v) (f ∘ a) x = c • dirDerivWithin univ v f (a x) := by
  rw [← apply, J_comp T hf ha h, Matrix.smul_mulVec, jacobianWithin_mulVec]

lemma J_scale (f : AsymptoticVector3 → AsymptoticVector3)
    (c : 𝓡) (x) : J T (c • f) x = c • J T f x := by
  rw [J, J, jacobianWithin_scale, smul_mul_assoc]

lemma J_sub_const (f : AsymptoticVector3 → AsymptoticVector3)
    (u x) : J T (fun y => f y - u) x = J T f x := by
  rw [J, J, jacobianWithin_sub_const]

lemma lap_sub_const (f : AsymptoticVector3 → AsymptoticVector3)
    (u) : lap T (fun y => f y - u) = lap T f := by
  have h (v) : dirDerivWithin univ v (fun y => f y - u) = dirDerivWithin univ v f :=
    funext fun _ => dirDerivWithin_sub_const ..
  funext x
  simp only [lap, h]

lemma lap_comp (hf : Regular f) {a} (ha : Regular a) {c : 𝓡}
    (h : ∀ x, jacobianWithin univ a x * T = c • 1) (x) :
    lap T (f ∘ a) x = c ^ 2 • clap univ f (a x) := by
  rw [lap, clap, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let g := dirDerivWithin univ (asymptoticUnitVec i) f
  have hg : Regular g := hf.cd uniqueDiffOn_univ _
  have e : dirDerivWithin univ (T *ᵥ asymptoticUnitVec i) (f ∘ a) = c • (g ∘ a) :=
    funext fun z => dirDerivWithin_comp T hf ha (h z) _
  rw [e, dirDerivWithin_scale, Pi.smul_apply, dirDerivWithin_comp T hg ha (h x), pow_two, mul_smul]

end Frame

end

/-! ## Fixed-time spatial rates and supports -/

section

open scoped VectorCost

variable {c : AsymptoticVector3} {r R A B : ℝ}

/-- Supported on a sharp ball. -/
def Holds (c : AsymptoticVector3) (r : ℝ) {X : Type} [Zero X] (f : AsymptoticVector3 → X) : Prop :=
  ∀ ⦃x⦄, r < ‖x - c‖ → f x = 0

namespace Holds
section

variable {X : Type} [Zero X] {f : AsymptoticVector3 → X}

lemma mono (h : Holds c r f) (he : r ≤ R) : Holds c R f :=
  fun _ hx => h (he.trans_lt hx)

lemma anti (h : Holds c r f) {Y : Type} [Zero Y] {g : AsymptoticVector3 → Y}
    (he : ∀ x, f x = 0 → g x = 0) : Holds c r g := fun x hx => he x (h hx)

lemma ball (h : Holds c r f) {x} (hx : f x ≠ 0) : ‖x - c‖ ≤ r :=
  le_of_not_gt (fun e => hx (h e))

lemma radius (h : Holds c r f) {x} (hx : max ‖c‖ r < ‖x‖) : f x = 0 :=
  h (by trop [hx])

lemma compact (h : Holds c r f) : BoundedSupport f :=
  ⟨_, fun _ => h.radius⟩

end

variable {X : Type} [NormedAddCommGroup X] {f : AsymptoticVector3 → X}

lemma sub (h : Holds c r f) {g} (k : Holds c r g) : Holds c r (f - g) := by
  intro x hx
  rw [Pi.sub_apply, h hx, k hx, sub_self]

lemma bound (h : Holds c r f) (hr : 0 < r) (k : ∀ x, ‖x - c‖ ≤ r → ‖f x‖ ≤ A) (x) :
    ‖f x‖ ≤ A := by
  rcases le_or_gt ‖x - c‖ r with l | l
  · exact k x l
  · rw [h l, norm_zero]
    exact (norm_nonneg _).trans (k c (by simpa using hr.le))

variable [NormedSpace 𝓡 X]

lemma smul_left (h : Holds c r f) (g : AsymptoticVector3 → 𝓡) :
    Holds c r (fun x => g x • f x) :=
  h.anti fun x hx => by rw [hx, smul_zero]

lemma smul_right {g : AsymptoticVector3 → 𝓡} (k : Holds c r g) (f : AsymptoticVector3 → X) :
    Holds c r (fun x => g x • f x) :=
  k.anti fun x hx => by rw [hx, zero_smul]

open Filter in
lemma derive (h : Holds c r f) (v) : Holds c r (dirDerivWithin univ v f) := by
  intro x hx
  apply cds_zero_near (vs := [v])
  filter_upwards [((continuous_id'.sub continuous_const).norm.continuousAt.eventually
    (lt_mem_nhds hx))] with y hy
  exact h hy

variable {X₀} [Model X X₀] [ModelVectorSpace X X₀]

lemma volume (h : Holds c r f) (hr : 0 < r) (hf : NearlyInternal f)
    (k : ∀ x, ‖x - c‖ ≤ r → ‖f x‖ ≤ A) :
    ‖spaceIntegral f‖ ≤ A * r ^ 3 :=
  norm_spaceIntegral_le_ball hf c hr.le (fun _ => h.ball) (h.bound hr k)

end Holds

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]

variable [ModelVectorSpace X X₀]

open Filter in
lemma symbol_spaceIntegral {F : AsymptoticVector3 → AsymptoticVector3 → X} (h : Regular (uncurry F))
    (hr : 0 < r) (sup : ∀ x, Holds c r (F x))
    (hz : ∀ y, ‖y - c‖ ≤ r → CSymbol R (F · y) A) :
    CSymbol R (fun x => spaceIntegral (F x)) (A * r ^ 3) := by
  have hf : RegularOn (fun p => F p.1 p.2) (univ ×ˢ univ) := h.mono (subset_univ _)
  have hb : UniformSupportOn (uncurry F) univ := ⟨_, fun x _ _ => (sup x).radius⟩
  have hg := RegOn.spaceIntegral_open hf hb isOpen_univ
  refine ⟨hg, fun x => ⟨hg.regAt univ_mem, fun vs hv => ?_⟩⟩
  rw [RegOn.cds_spaceIntegral_open hf hb isOpen_univ (mem_univ x)]
  refine Holds.volume ?_ hr ?_ (fun y hy => ((hz y hy).jetNorm x).bound vs hv)
  · intro y hy
    exact cds_zero_near (Eventually.of_forall (fun z => sup z hy)) vs
  · exact ((h.sliceCds_left_open isOpen_univ vs).after
      ((RegularOn.const x).prod .id)).ni

variable {f : AsymptoticVector3 → X} [FiniteDimensional 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
  [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀]

lemma Bi.symbol [FiniteDimensional 𝓡 Y] {D : X → Y → Z} (h : Bi D)
    {g} (hf : CSymbol R f A) (hg : CSymbol R g B) :
    CSymbol R (fun x => D (f x) (g x)) (A * B) :=
  ⟨h.reg hf.reg hg.reg, fun x => h.jet (hf.jetNorm x) (hg.jetNorm x)⟩

variable {φ : AsymptoticVector3 → 𝓡}

theorem _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.BallTest.holds
    (h : BallTest c r φ) :
    Holds c r φ := fun x => h.zero x

theorem _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.BallTest.symbol
    (h : BallTest c r φ) :
    CSymbol r φ 1 := ⟨h.reg, h.jetNorm⟩

def shade (c : AsymptoticVector3) (r : ℝ) : AsymptoticVector3 → 𝓡 := Classical.epsilon (BallMask c r)

lemma shade_spec (c : AsymptoticVector3) (hr : 0 < r) : BallMask c r (shade c r) :=
  Classical.epsilon_spec (exists_ballMask c hr)

end

end PressureFeedback.RankOneShear

end

end OAI.MathematicalPhysics.NavierStokes
