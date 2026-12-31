module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.RecutAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Defs

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear

/-!
# Enclosing area

The frontier cost away from a reserved region implies the area bound
on any spacetime slice marked by data agreeing away from that region.
Differential strict contraction ⇒ local secant contraction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint

set_option autoImplicit false
public section
noncomputable section
open SmoothBranching

open Set Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise

private lemma cone {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 3 → E} {f' : V 3 →L[ℝ] E} {x : V 3} (hf : HasStrictFDerivAt f f' x)
    {q : E → ℝ} (hc : Continuous q) (hm : ∀ c : ℝ, ∀ v, q (c • v) = c ^ 2 * q v)
    (hp : ∀ v ≠ 0, 0 < q (f' v)) :
    ∀ᶠ p in 𝓝 (x,x), 0 ≤ q (f p.1 - f p.2) := by
  have h : ∀ᶠ e in 𝓝 (0 : E), ∀ v ∈ Metric.sphere (0 : V 3) 1, 0 < q (e + f' v) := by
    refine (isCompact_sphere ..).eventually_forall_of_forall_eventually fun v hv => ?_
    apply (isOpen_lt continuous_const (hc.comp (continuous_fst.add
      (f'.continuous.comp continuous_snd)))).eventually_mem
    change 0 < q (0 + f' v)
    rw [zero_add]
    exact hp v (by rintro rfl; simp at hv)
  filter_upwards [hf.isLittleO.norm_right.tendsto_inv_smul_nhds_zero.eventually h] with p hp'
  by_cases he : p.1 = p.2
  · have : q 0 = 0 := by simpa using hm 0 0
    rw [he, sub_self, this]
  have hn : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  specialize hp' (‖p.1 - p.2‖⁻¹ • (p.1 - p.2)) (by simp [norm_smul, hn.ne'])
  rw [map_smul, ← smul_add, sub_add_cancel, hm] at hp'
  exact nonneg_of_mul_nonneg_right hp'.le (by positivity)

private lemma secant {X : Mission} (hX : X.Valid) {f : V 3 → V 2} {x : V 3}
    (hf : ContDiffAt ℝ 1 f x)
    (hp : ∀ v ≠ 0, let w := fderiv ℝ f x v; w ⬝ᵥ w < bil (X.data.h x) v v) :
    let y := X.M.chart (X.σ x) ∘ X.σ
    ∀ᶠ p in 𝓝 (x,x),
      (f p.1 - f p.2) ⬝ᵥ (f p.1 - f p.2) ≤
        bil (X.g.mat (X.σ x)) (y p.1 - y p.2) (y p.1 - y p.2) := by
  intro y
  have hy : ContDiffAt ℝ ∞ y x :=
    (hX.cd x trivial).2 x _ ((flat 3).mem x) (X.M.mem _)
  let g := X.g.mat (X.σ x)
  let q := fun z : V 4 × V 2 => bil g z.1 z.1 - bil 1 z.2 z.2
  have qc : Continuous q := by unfold q bil; fun_prop
  have qm (c : ℝ) (v) : q (c • v) = c ^ 2 * q v := by
    simp [q, bil_smul_smul, mul_sub]
  have qp (v) (hv : v ≠ 0) : 0 < q (fderiv ℝ y x v, fderiv ℝ f x v) := by
    apply sub_pos.mpr
    rw [bil_one]
    have h := hp v hv
    change _ < bil (pull g (jac (flat 3) (flat 4) y x)) v v at h
    rwa [bil_pull, jac_flat_mulVec] at h
  have hd := (hy.hasStrictFDerivAt (by simp)).prodMk (hf.hasStrictFDerivAt (by simp))
  filter_upwards [cone hd qc qm qp] with p hp'
  rw [← bil_one]
  exact sub_nonneg.mp hp'

lemma Projects.large {X : Mission} (hX : X.Valid) {N : ℝ} {S}
    (hp : Projects X.data N S) :
    Physical.Area.Large X.g N (X.σ '' S) := by
  obtain ⟨D,hD,f,hv,hf⟩ := hp
  let g := f ∘ Function.invFun X.σ
  have he (x) : g (X.σ x) = f x :=
    congrArg f (Function.leftInverse_invFun hX.embedding.injective x)
  refine ⟨_, image_mono hD, g, ?_, ?_⟩
  · rwa [image_image, funext he]
  rintro _ ⟨x,hx,rfl⟩
  have hs := secant hX (hf x hx).1 (hf x hx).2
  rw [(hX.embedding.prodMap hX.embedding).isInducing.nhds_eq_comap] at hs
  obtain ⟨A,hA,hs⟩ := hs
  filter_upwards [hA]
  rintro ⟨_,_⟩ ha ⟨y,_,rfl⟩ ⟨z,_,rfl⟩
  dsimp only
  rw [he, he]
  exact hs (a := (y,z)) ha

/-- If `Q` encloses the frontier of a black set containing the anchors, fill
it in with the black set to apply the frontier cost. -/
lemma Cost.enclosure {d K R L} (hc : Cost d K R L)
    {X : Mission} (hX : X.Valid) (he : EqOn d X.data Rᶜ)
    {B : Set (V 3)} (hb : IsCompact B) (hk : K ⊆ B) :
    ∃ N, L < N ∧ ∀ Q, frontier B ⊆ Q → IsCompact Q →
      Physical.Area.Large X.g N (X.σ '' frontier Q) := by
  obtain ⟨N,hN,hc⟩ := hc
  refine ⟨N,hN,?_⟩
  intro Q hf hQ
  have hs : frontier (Q ∪ B) ⊆ frontier Q := by
    intro x hx
    rcases frontier_union_subset Q B hx with h|⟨h,h'⟩
    · exact h.1
    · rw [frontier_eq_closure_inter_closure]
      exact ⟨subset_closure (hf h'), h⟩
  obtain ⟨D,hD,f,hv,hf⟩ := hc _ (hk.trans subset_union_right) (hQ.union hb)
  refine Projects.large hX ⟨D, fun x hx => hs (hD hx).1, f, hv, ?_⟩
  intro x hx
  have he' : d.h x = X.data.h x := congrArg Prod.fst (he (hD hx).2)
  rw [← he']
  exact hf x hx

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint
