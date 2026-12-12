import OAI.Geometry.Manifold.CircleCharts
import OAI.Geometry.Skein.FramedFamily.DiffeomorphismStability
import OAI.Geometry.Skein.FramedFamily.OrientedIsomorphisms

/-!
A single hoop on a punctured plane can be shrunk by a motion avoiding the punctures.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Manifold.PlanarIsotopy
namespace HoopContraction

open Manifold.Surface

variable {s : Set ℂ}

private lemma buoy_pos (h : SmoothJordanCurve s) : ∃ a : Topology.Schoenflies.PlaneDiffeomorph,
    a '' s = unitCircle ∧ Manifold.Orientation.PreservesOrientationAt
      Manifold.Orientation.complexOrientation Manifold.Orientation.complexOrientation a
      (0 : ℂ) := by
  obtain ⟨a, m⟩ := h.straightensCurve
  have e : a '' s = unitCircle := m.trans unitCircle_eq.symm
  have d := localDiffeoAt_diffeo (A := smoothPlane) (B := smoothPlane) a (0 : ℂ)
  have k :
      Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.complexOrientation
        Manifold.Orientation.complexOrientation a (0 : ℂ) ∨
        Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.complexOrientation
        Manifold.Orientation.complexOrientation.neg a (0 : ℂ) := by
    rcases Orientation.eq_or_eq_neg (map (AtlasOrientation.derivativeEquiv d) _ (Manifold.Orientation.complexOrientation.field (0 : ℂ)))
      (Manifold.Orientation.complexOrientation.field (a 0)) (by simp [smoothPlane.atlas.dim]) with b|b
    · exact Or.inl ⟨d, b⟩
    · exact Or.inr ⟨d, b⟩
  rcases k with p|p
  · exact ⟨a, e, p⟩
  · refine ⟨a.trans Complex.conjCLE.toDiffeomorph, ?_,
        p.comp (Manifold.Orientation.negative_complex_conj.negL.pointwise _)⟩
    change (starRingEnd ℂ ∘ a) '' s = unitCircle
    rw [image_comp, e]
    have m : MapsTo (starRingEnd ℂ) unitCircle unitCircle :=
      fun _ m => (Complex.norm_conj _).trans m
    exact subset_antisymm m.image_subset (fun _ z => ⟨_, m z, Complex.conj_conj _⟩)

local instance : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)
local instance : SecondCountableTopology ComplexPlane.X := inferInstanceAs (SecondCountableTopology ℂ)

private abbrev orientation := Complex.basisOneI.orientation

private lemma warm {f : ℂ → ℂ} (hf : Manifold.Orientation.PreservesOrientationAt
      Manifold.Orientation.complexOrientation Manifold.Orientation.complexOrientation f (0 : ℂ)) :
    OrientedIso orientation orientation (fderiv ℝ f 0) := by
  rw [← mfderiv_eq_fderiv]
  exact ⟨AtlasOrientation.derivativeEquiv hf.regular, rfl, hf.preserves⟩

private lemma warm_blend {L M : ℂ →L[ℝ] ℂ}
    (h : OrientedIso orientation orientation L) (k : OrientedIso orientation orientation M)
    (e : M 1 = L 1) (t : ℝ) (ht : t ∈ seg) :
    Bijective ((1-t) • L + t • M) := by
  apply OrientedIso.bij
  refine OrientedIso.blend Complex.finrank_real_complex h k Complex.imCLM
    (M Complex.I - L Complex.I) ?_ _ _ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  intro y
  have d : y.re • (1 : ℂ) + y.im • Complex.I = y := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  change M y = L y + y.im • _
  conv_lhs => rw [← d]
  nth_rw 3 [← d]
  simp only [map_add, map_smul, e, smul_sub]
  abel

private lemma blend {f : ℂ → ℂ} (hf : Manifold.Orientation.PreservesOrientationAt
      Manifold.Orientation.complexOrientation Manifold.Orientation.complexOrientation f (0 : ℂ))
    (sm : ContDiff ℝ ∞ f) (wet0 : f 0 ∈ Manifold.PlanarIsotopy.openUnitDisk) :
    ∃ a : ℂ, a ≠ 0 ∧ IsotopicNear ComplexPlane Manifold.PlanarIsotopy.openUnitDisk (𝓝 (0 : ℂ)) f
      (fun z => a*z) := by
  let L := fderiv ℝ f 0
  let a := L 1
  have hL := warm hf
  have ha : a ≠ 0 := fun e =>
    one_ne_zero (hL.bij.1 (e.trans (map_zero L).symm))
  let M : ℂ →L[ℝ] ℂ := a • ContinuousLinearMap.id ℝ _
  have hM : OrientedIso orientation orientation M := by
    have p :
        Manifold.Orientation.PreservesOrientation Manifold.Orientation.complexOrientation
          Manifold.Orientation.complexOrientation M :=
      Manifold.Orientation.positive_complex_mul ha
    have k := warm (p.pointwise _)
    rwa [M.fderiv] at k
  let H : ℝ × ℂ → ℂ := fun z => (1-z.1) • f z.2 + z.1 • M z.2

  have hsm : ContDiff ℝ ∞ H := by unfold H; fun_prop
  have h : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ H :=
    hsm.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  refine ⟨a, ha, ?_⟩
  rw [← nhdsSet_singleton]
  have p(z : ℂ) : H (0,z) = f z := by simp [H]
  have q(z : ℂ) : H (1,z) = a*z := by change _ = M z; simp [H]
  rw [←funext p, ←funext q]
  refine isotopicNear_path (A := ComplexPlane) (B := ComplexPlane) (fun t z => H (t, z))
    isCompact_singleton isOpen_unitDisk
    isPreconnected_Icc ?_ (fun _ _ _ _ => smoothAt_of_global h _) ?_
    (fun _ _ => injOn_singleton ..) seg_zero seg_one
  · rintro t ht _ ⟨⟩
    have v : Convex ℝ openUnitDisk := openUnitDisk_eq.symm ▸ convex_ball _ _
    exact v wet0 (show M 0 ∈ Manifold.PlanarIsotopy.openUnitDisk by rw [map_zero]; simp [Manifold.PlanarIsotopy.openUnitDisk]) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  · rintro t ht _ ⟨⟩
    have gg : smoothPlane.atlas.SmoothMap smoothPlane.atlas (fun y => H (t, y)) :=
      ContMDiff.comp h (contMDiff_const.prodMk contMDiff_id)
    apply (smoothAt_of_global gg (A := smoothPlane) (B := smoothPlane) 0).localDiffeoAt
    have d : derivAt smoothPlane smoothPlane (fun y => H (t, y)) 0 = (1-t) • L + t • M :=
      mfderiv_eq_fderiv.trans
        (((sm.differentiable (by simp) 0).hasFDerivAt.const_smul (1-t)).add
          (M.hasFDerivAt.const_smul t)).fderiv
    rw [d]
    exact warm_blend hL hM (mul_one a) t ht

private lemma exists_normalization (a : Topology.Schoenflies.PlaneDiffeomorph)
    (k : a '' s = unitCircle)
    (p : Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.complexOrientation
        Manifold.Orientation.complexOrientation a (0 : ℂ)) (w : a 0 ∈
        Manifold.PlanarIsotopy.openUnitDisk) :
    ∃ b : Topology.Schoenflies.PlaneDiffeomorph, b '' s = unitCircle ∧ b 0 = 0 ∧
      ∃ z : ℂ, z ≠ 0 ∧ b =ᶠ[𝓝 (0 : ℂ)] (fun x => z*x) := by
  obtain ⟨z, n, r, u, e⟩ := blend p a.contMDiff.contDiff w
  refine ⟨a.trans (r.f 1), ?_, e.self_of_nhds.trans (mul_zero z), z, n, e⟩
  change (r.f 1 ∘ a) '' s = unitCircle
  rw [image_comp, k, EqOn.image_eq (f₂ := id) (fun _ h => u.fixed 1 (unitCircle_not h)), image_id]

abbrev puncturedPlane : Set ℂ := {0}ᶜ

def circle (r : ℝ) : Set ℂ := {z | ‖z‖ = r}

private lemma shrink (a : Topology.Schoenflies.PlaneDiffeomorph) (k : a '' s = unitCircle)
    (w : a 0 = 0 ∨ 1 < ‖a 0‖)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    IsotopicWithin ComplexPlane HoopContraction.puncturedPlane s (a.symm '' circle r) := by
  let f (t : ℝ) (z : ℂ) := a.symm ((t : ℂ)*z)
  have e {t : ℝ} (p : 0 < t) : (fun z : ℂ => (t : ℂ)*z) '' unitCircle = circle t := by
    have n : (t:ℂ) ≠ 0 := by exact_mod_cast p.ne'
    have l : ‖(t:ℂ)‖ = t := by simp [p.le]
    apply subset_antisymm

    · rintro _ ⟨z, m, rfl⟩
      change ‖(t : ℂ)*z‖ = t
      rw [norm_mul, l, m, mul_one]
    · intro z m
      refine ⟨_, ?_, mul_div_cancel₀ z n⟩
      change ‖z/(t : ℂ)‖ = 1
      rw [norm_div, m, l, div_self p.ne']
  have i : f 1 '' unitCircle = s := by
    rw [← k, ← image_comp]
    apply (EqOn.image_eq (f₂ := id) _).trans (image_id s)
    intro z _
    simp [f]
  rw [← i, ← e hr.1, ← image_comp]
  refine (isotopicNear_path (A := ComplexPlane) (B := ComplexPlane) f
      unitCircle_smoothJordanCurve.compact isClosed_singleton.isOpen_compl
    isPreconnected_Ioc ?_ ?_ ?_ ?_ ⟨zero_lt_one, le_rfl⟩ hr).isotopic_image
  · intro t h z m
    change ℂ at z
    change a.symm ((t : ℂ)*z) ≠ 0
    intro eq
    apply_fun a at eq
    rw [a.apply_symm_apply] at eq
    have n : a 0 ∈ circle t := e h.1 ▸ (show _ ∈ _ from ⟨z, m, eq⟩)
    change ‖a 0‖ = t at n
    rcases w with w|w
    · rw [w, norm_zero] at n; exact h.1.ne n
    · exact w.not_ge (n.le.trans h.2)
  · intro _ _ _ _
    exact (smoothAt_fst.smul smoothAt_snd).postSmoothAt (localDiffeoAt_diffeo (A := ComplexPlane)
        (B := ComplexPlane) a.symm _).smoothAt

  · intro t h z _
    have n : (t:ℂ) ≠ 0 := by exact_mod_cast h.1.ne'
    exact (localDiffeoAt_diffeo (A := ComplexPlane) (B := ComplexPlane) a.symm _).comp
      ((Manifold.Orientation.positive_complex_mul n).pointwise z).regular
  · intro t h
    have n : (t:ℂ) ≠ 0 := by exact_mod_cast h.1.ne'
    exact fun _ _ _ _ e => mul_left_cancel₀ n (a.symm.injective e) (M₀ := ℂ)

lemma contraction_or_fixed_germ (h : SmoothJordanCurve s) (m : (0 : ℂ) ∉ s) :
    (∃ r : ℝ, 0 < r ∧ IsotopicWithin ComplexPlane HoopContraction.puncturedPlane s (circle r)) ∨
    ∃ x : ℂ, x ≠ 0 ∧ ∀ u ∈ 𝓝 x, ∃ t ⊆ u, IsotopicWithin ComplexPlane HoopContraction.puncturedPlane
      s t := by
  obtain ⟨a, k, p⟩ := buoy_pos h
  rcases lt_trichotomy ‖a 0‖ 1 with w|w|w
  · left
    obtain ⟨b, l, j, z, n, e⟩ := exists_normalization a k p w
    obtain ⟨δ, d, f⟩ := Metric.mem_nhds_iff.mp e
    have nz := norm_pos_iff.mpr n
    obtain ⟨t, t0, small⟩ := exists_between (lt_min d (one_div_pos.mpr nz))
    obtain ⟨tδ, tz⟩ := lt_min_iff.mp small
    refine ⟨t, t0, ?_⟩
    have im : b '' circle t = circle (‖z‖*t) := by
      have eo : EqOn b (fun x => z*x) (circle t) :=
        fun _ h => f (mem_ball_zero_iff.mpr ((le_of_eq h).trans_lt tδ))
      rw [eo.image_eq]
      apply subset_antisymm
      · rintro _ ⟨x, m, rfl⟩
        exact (norm_mul z x).trans (congrArg (‖z‖ * ·) m)
      · intro y m
        refine ⟨_, ?_, mul_div_cancel₀ y n⟩
        change ‖y/z‖ = t
        rw [norm_div, m, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr n)]

    have r : ‖z‖*t ∈ Ioc (0 : ℝ) 1 :=
      ⟨by positivity, ((lt_div_iff₀' nz).mp tz).le⟩
    have v := shrink b l (.inl j) r
    have eq : b.symm ∘ b = id := funext b.symm_apply_apply
    rwa [←im, ←image_comp, eq, image_id] at v
  · have x : a 0 ∈ a '' s := k.symm ▸ w
    exact (m ((a.injective.mem_set_image).mp x)).elim
  · right
    refine ⟨a.symm 0, ?_, ?_⟩
    · intro e
      rw [← e, a.apply_symm_apply, norm_zero] at w
      exact zero_lt_one.asymm w
    intro u hu
    obtain ⟨δ, d, f⟩ := Metric.mem_nhds_iff.mp (a.symm.continuous.continuousAt hu)
    obtain ⟨t, t0, small⟩ := exists_between (lt_min d zero_lt_one)
    obtain ⟨tδ, t1⟩ := lt_min_iff.mp small
    exact ⟨_, image_subset_iff.mpr (fun _ m => f
      (mem_ball_zero_iff.mpr ((le_of_eq m).trans_lt tδ))),
      shrink a k (.inr w) ⟨t0, t1.le⟩⟩

end HoopContraction
end Diagram

end

end OAI.Geometry.ExoticSphere
