module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.Diff
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus

import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.LocalNewtonPotentials
import OAI.Analysis.AsymptoticField.Material

/-!
# Velocity potential estimates and heat
-/

open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.RankOneShear

open Analysis.AsymptoticField Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

variable [Scale]

/-! ## Velocity estimates via whole-space potentials -/

section

variable {I : Set 𝓡} {R A L : ℝ}

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {f : Sheet3 X}

variable {s : ℝ} {T : (AsymptoticVector3 → X) → AsymptoticVector3 → Y}

section
variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀]

lemma Smooth.op (hf : Smooth I f) (hc : CompactThrough I f) (h : NearlyInternal.COp s T) :
    Smooth I (fun t => T (f t)) := by
  obtain ⟨_, ho, hs, hr, _, k⟩ := hf.common hc
  exact ⟨_, ho, hs, h.regularOn_open ho hr k.uniform⟩

lemma Band.op (hb : Band I L f) (hf : Smooth I f) (hc : Home I R f)
    (h : NearlyInternal.COp s T) (hs : s ≤ 3) : Band I L (fun t => T (f t)) := by
  intro t ht
  obtain ⟨A, ha⟩ := hb ht
  replace hc := hc.mono (le_max_left _ 1)
  refine ⟨(max R 1) ^ s * A, fun x => ⟨(h.reg (hf.slice ht) (hc.compact ht)).regAt Filter.univ_mem,
    fun vs hv => ?_⟩⟩
  rw [h.cds (hf.slice ht) (hc.compact ht)]
  exact h.norm ((hf.slice ht).cds uniqueDiffOn_univ vs) (lt_max_of_lt_right zero_lt_one)
    ((subset_tsupport _).trans ((tsupport_cds_subset ..).trans
      (closure_minimal (hc.ball ht) Metric.isClosed_closedBall)))
    (fun y => (ha y).bound vs hv) _ (.inl hs)

end

lemma Small.op1 (ha : Small I f A) (hf : Smooth I f)
    (hc : Home I R f) (hr : 0 < R) (h : NearlyInternal.COp 1 T) :
    Small I (fun t => T (f t)) (R * A) := by
  intro t ht x
  simpa only [Real.rpow_one] using
    h.norm (hf.slice ht) hr (hc.ball ht) (ha ht) x (.inl (by norm_num))

end

variable [NearlyInternal.ColKernelTheory] {f g : Field3}

lemma Smooth.selfVel (hf : Smooth I f) (hc : CompactThrough I f) : Smooth I (selfVel f) :=
  hf.op hc NearlyInternal.cBs_op

lemma Band.selfVel (hb : Band I L f) (hf : Smooth I f) (hc : Home I R f) :
    Band I L (selfVel f) :=
  hb.op hf hc NearlyInternal.cBs_op (by norm_num)

lemma Small.selfVel (ha : Small I f A) (hf : Smooth I f) (hc : Home I R f) (hr : 0 < R) :
    Small I (selfVel f) (R * A) :=
  ha.op1 hf hc hr NearlyInternal.cBs_op

lemma jac_selfVel (hf : Smooth I f) (hc : Home I R f) {t} (ht : t ∈ I)
    (ha : ∀ x, ‖f t x‖ ≤ A) (x) : ‖jac (selfVel f) t x‖ ≤ A :=
  NearlyInternal.jacobianWithin_cBs_le (hf.slice ht) (hc.compact ht) ha x

lemma curl_selfVel (hf : Smooth I f) (hc : Home I R f) (hd : Sol I f) {t} (ht : t ∈ I) :
    ccurl univ (selfVel f t) = f t :=
  (NearlyInternal.ccurl_cBs (hf.slice ht) (hc.compact ht)).trans
    (NearlyInternal.cLeray_of_cdiv_zero (hf.slice ht) (hc.compact ht) (hd ht))

/-- A velocity given as an ambient solenoidal field plus whole-space BS. -/
structure Velocity (I : Set 𝓡) (R : ℝ) (u H ω : Field3) : Prop where
  smooth : Smooth I u
  ambient : Smooth I H
  source : Smooth I ω
  ambient_sol : Sol I H
  source_sol : Sol I ω
  home : Home I R ω
  repr : ∀ ⦃t⦄, t ∈ I → u t = H t + selfVel ω t

lemma Evolves.velocity {μ z} (h : Evolves I R μ z) : Velocity I R z.u z.H z.ω :=
  ⟨h.H.add (h.ω.selfVel h.ω_compact), h.H, h.ω, h.H_sol, h.ω_sol, h.ω_home, fun _ _ => rfl⟩

lemma Evolves.tanVel {μ z} (h : Evolves I R μ z) : Velocity I R z.v z.h z.η :=
  ⟨h.h.add (h.η.selfVel h.η_compact), h.h, h.η, h.h_sol, h.η_sol, h.η_home, fun _ _ => rfl⟩

namespace Velocity
variable {u H ω v G η : Field3}

lemma self {t} (h : Velocity I R u H ω) (ht : t ∈ I) (x) : RegularAt (selfVel ω t) x :=
  (NearlyInternal.cBs_op.reg (h.source.slice ht) (h.home.compact ht)).regAt Filter.univ_mem

lemma jac_repr (h : Velocity I R u H ω) {t} (ht : t ∈ I) (x) :
    jac u t x = jac H t x + jac (selfVel ω) t x := by
  unfold jac
  rw [h.repr ht]
  exact jacobianWithin_add (h.ambient.sliceAt ht x).diff (h.self ht x).diff

lemma sol (h : Velocity I R u H ω) : Sol I u := by
  intro t ht
  funext x
  rw [h.repr ht]
  refine ((h.ambient.sliceAt ht x).cdiv_add (h.self ht x)).trans ?_
  rw [h.ambient_sol ht, selfVel,
    NearlyInternal.cdiv_cBs (h.source.slice ht) (h.home.compact ht)]
  exact zero_add _

lemma trace (h : Velocity I R u H ω) {t} (ht : t ∈ I) (x) : (jac u t x).trace = 0 :=
  (trace_jacobianWithin ..).trans (congrFun (h.sol ht) x)

lemma ax (h : Velocity I R u H ω) {t} (ht : t ∈ I) (x) :
    axial (jac u t x) = axial (jac H t x) + ω t x := by
  rw [h.jac_repr ht, Lin.ax.add, ← curl_selfVel h.source h.home h.source_sol ht]
  rfl

lemma band (h : Velocity I R u H ω) (ha : Band I L H) (hb : Band I L ω) : Band I L u :=
  (ha.add (hb.selfVel h.source h.home)).congr fun _ ht => h.repr ht

omit [NearlyInternal.ColKernelTheory] in
lemma shrink (h : Velocity I R u H ω) {J} (hj : J ⊆ I) : Velocity J R u H ω :=
  ⟨h.smooth.mono hj, h.ambient.mono hj, h.source.mono hj, fun _ ht => h.ambient_sol (hj ht),
    fun _ ht => h.source_sol (hj ht), h.home.shrink hj, fun _ ht => h.repr (hj ht)⟩

lemma small (h : Velocity I R u H ω) (hr : 0 < R) {B}
    (ha : Small I H A) (hb : Small I ω B) : Small I u (max A (R * B)) :=
  (ha.add (hb.selfVel h.source h.home hr)).congr fun _ ht => h.repr ht

lemma jac_bound (h : Velocity I R u H ω) {t} (ht : t ∈ I) {B}
    (ha : ∀ x, ‖jac H t x‖ ≤ A) (hb : ∀ x, ‖ω t x‖ ≤ B) (x) :
    ‖jac u t x‖ ≤ max A B := by
  rw [h.jac_repr ht]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max (ha x)
    (jac_selfVel h.source h.home ht hb x))

lemma small_jac (h : Velocity I R u H ω) {B}
    (ha : Small I (jac H) A) (hb : Small I ω B) : Small I (jac u) (max A B) :=
  fun _ ht => h.jac_bound ht (ha ht) (hb ht)

end Velocity

omit [NearlyInternal.ColKernelTheory] in
lemma Sol.sub (h : Sol I f) (k : Sol I g) (hf : Smooth I f) (hg : Smooth I g) : Sol I (f - g) := by
  intro t ht
  funext x
  refine ((hf.sliceAt ht x).cdiv_sub (hg.sliceAt ht x)).trans ?_
  rw [h ht, k ht]
  exact sub_zero _

namespace Velocity
variable {u H ω v G η : Field3}

lemma sub (h : Velocity I R u H ω) (k : Velocity I R v G η) :
    Velocity I R (u - v) (H - G) (ω - η) := by
  refine ⟨h.smooth.sub k.smooth, h.ambient.sub k.ambient, h.source.sub k.source,
    h.ambient_sol.sub k.ambient_sol h.ambient k.ambient, h.source_sol.sub k.source_sol
      h.source k.source, h.home.sub k.home, ?_⟩
  intro t ht
  simp only [Pi.sub_apply, h.repr ht, k.repr ht, selfVel]
  rw [NearlyInternal.cBs_op.sub (h.source.slice ht)
    (k.source.slice ht) (h.home.compact ht) (k.home.compact ht)]
  exact add_sub_add_comm ..

end Velocity

end

/-! ## Exterior Biot–Savart tests -/

open Moments Filter in
/-- For each component there is a regular exterior test kernel of matching
spatial bandwidth. Works for every probe clearing the source by radius R.
Use Moments' trimmed tail of Newton: outside the source the Newton potential
is the negative tail potential; differentiate this identity. -/
lemma bs_test [NearlyInternal.ColKernelTheory] {R : ℝ} (i : Fin 3) (hr : 0 < R) :
    ∃ ψ : AsymptoticVector3 → AsymptoticVector3, CSymbol R ψ (R⁻¹ ^ 2) ∧
      ∀ ⦃f : AsymptoticVector3 → AsymptoticVector3⦄, Regular f → BoundedSupport f → ∀ x,
        (∀ y, ‖x - y‖ ≤ R → f y = 0) →
        NearlyInternal.cBs f x i = spaceIntegral (fun y => ψ (x - y) ⬝ᵥ f y) := by
  obtain ⟨w, hw⟩ := tail_exists hr
  have tail : CSymbol R w R⁻¹ := ⟨hw.reg, hw.jet⟩
  let k j := dirDerivWithin univ (asymptoticUnitVec j) w
  have test (j l : Fin 3) : CSymbol R (fun x => k j x • asymptoticUnitVec l) (R⁻¹ ^ 2) :=
    ((tail.cd' hr _).smul (.const _)).mono (by simp [norm_asymptoticUnitVec, div_eq_mul_inv, sq])
  refine ⟨_, ((test (i + 2) (i + 1)).sub (test (i + 1) (i + 2))).mono (max_le le_rfl le_rfl), ?_⟩
  intro f hf hc x hx
  have src l : Source (fun y => f y l) := ⟨hf.apply l, hc.apply l⟩
  have entry j l : NearlyInternal.cPDNewton j
    (fun y => f y l) x = -Tail.trim (k j) (fun y => f y l) x := by
    have z := dirDerivWithin_congr_near
      (hw.germ (src l) (fun y hy => congrFun (hx y hy) l)) (asymptoticUnitVec j)
    unfold Tail.potential at z
    rw [((Tail.newton_regular (src l)).regAt univ_mem).cdr.dirDerivWithin_add
        ((Tail.trim_regular hw.reg (src l)).regAt univ_mem).cdr,
      NearlyInternal.dirDerivWithin_cNewton (src l).reg (src l).bounded,
        Tail.trim_d hw.reg (src l), dirDerivWithin_const] at z
    exact add_eq_zero_iff_eq_neg.mp z
  have sp j l : Spaceable (fun y => f y l • k j (x - y)) :=
    (src l).weight ((tail.cd' hr _).reg.after ((RegularOn.const x).sub .id))
  rw [NearlyInternal.cBs_apply, entry, entry, neg_sub_neg, Tail.trim, Tail.trim,
    ← spaceIntegral_sub (sp ..) (sp ..)]
  refine congrArg spaceIntegral (funext fun y => ?_)
  rw [sub_dotProduct, smul_dotProduct, smul_dotProduct,
    asymptoticUnitVec_dotProduct, asymptoticUnitVec_dotProduct]
  exact congrArg₂ (· - ·) (mul_comm ..) (mul_comm ..)

/-! ## The advective heat equation -/

section

variable {I : Set 𝓡}

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Advective heat operator. -/
def parabolic (μ : 𝓡) (u : Field3) (f : Sheet3 X) : Sheet3 X :=
  fun t x => dt f t x + dx (u t x) f t x - μ • clap univ (f t) x

lemma curl_cross {u w : Field3} (hu : Smooth I u) (hw : Smooth I w)
    (su : Sol I u) (sw : Sol I w) {t} (ht : t ∈ I) (x) :
    ccurl univ (fun y => u t y ⨯₃ w t y) x =
      jac u t x *ᵥ w t x - jac w t x *ᵥ u t x := by
  rw [Material.curl_cross (hu.sliceAt ht x) (hw.sliceAt ht x), su ht, sw ht, Pi.zero_apply,
    zero_smul, zero_smul, sub_zero, sub_zero, jac_apply, jac_apply]
  rfl

namespace Evolves
variable [NearlyInternal.ColKernelTheory] {R μ z}

lemma heat (h : Evolves I R μ z) {t} (ht : t ∈ I) (x) :
    parabolic μ z.u z.ω t x = jac z.u t x *ᵥ z.ω t x := by
  rw [parabolic, h.eqn ht, Pi.add_apply, Pi.smul_apply,
    curl_cross h.velocity.smooth h.ω h.velocity.sol h.ω_sol ht, ← jac_apply]
  abel

lemma heat_tangent (h : Evolves I R μ z) {t} (ht : t ∈ I) (x) :
    parabolic μ z.u z.η t x =
      jac z.u t x *ᵥ z.η t x + jac z.v t x *ᵥ z.ω t x - jac z.ω t x *ᵥ z.v t x := by
  rw [parabolic, h.tangent ht, Pi.add_apply, Pi.smul_apply,
    ((h.velocity.smooth.sliceAt ht x).cross (h.η.sliceAt ht x)).ccurl_add
      ((h.tanVel.smooth.sliceAt ht x).cross (h.ω.sliceAt ht x)),
    curl_cross h.velocity.smooth h.η h.velocity.sol h.η_sol ht,
    curl_cross h.tanVel.smooth h.ω h.tanVel.sol h.ω_sol ht, ← jac_apply]
  abel

end Evolves

end

end PressureFeedback.RankOneShear

end

end OAI.MathematicalPhysics.NavierStokes
