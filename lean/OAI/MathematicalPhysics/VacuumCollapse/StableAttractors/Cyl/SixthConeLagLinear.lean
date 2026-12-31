module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeLag
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthConeTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Linear algebra of Lagrangian planes; differential of ray flow

In particular the rank test for `Projects 2`: only the radial line has
vertical image. We also use the version with tangency to momentum level
instead of passing to the quotient. All `IsLag`s contain that axial line.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Set Function Filter Topology Ray Module

variable {z z' v w : Phase 3} {L : Plane}

/-- Euler vector for positive scaling of momenta. -/
def euler (z : Phase 3) : Phase 3 := (0, z.2)

/-- Radial line. -/
def axial (z : Phase 3) : Plane := Submodule.span ℝ {euler z}

/-- Tangent to sky cross-section. -/
def level (z : Phase 3) : Plane :=
  (LinearMap.ker ((dotProductBilin ℝ ℝ z.2).comp (LinearMap.snd ℝ (X 3) (X 3)))).copy
    {v | z.2 ⬝ᵥ v.2 = 0} rfl

lemma mem_level : v ∈ level z ↔ z.2 ⬝ᵥ v.2 = 0 := Iff.rfl

lemma euler_ne (hz : z.2 ≠ 0) : euler z ≠ 0 := fun h => hz (congrArg Prod.snd h)

lemma euler_mem (z : Phase 3) : euler z ∈ axial z := Submodule.subset_span rfl

lemma axial_le : axial z ≤ L ↔ euler z ∈ L := Submodule.span_singleton_le_iff_mem _ _

lemma IsLag.contains (h : IsLag z L) : axial z ≤ L := axial_le.mpr h.radial

lemma mem_axial : v ∈ axial z ↔ ∃ c : ℝ, c • euler z = v :=
  Submodule.mem_span_singleton

lemma axial_fst (hv : v ∈ axial z) : v.1 = 0 := by
  obtain ⟨c, rfl⟩ := mem_axial.mp hv
  exact smul_zero _

lemma axial_dim (hz : z.2 ≠ 0) : finrank ℝ (axial z) = 1 :=
  finrank_span_singleton (euler_ne hz)

lemma axial_zero (hv : v ∈ axial z) (ht : v ∈ level z) : v = 0 := by
  obtain ⟨c, rfl⟩ := mem_axial.mp hv
  refine Prod.ext (smul_zero _) ?_
  change c • z.2 = 0
  apply dotProduct_self_eq_zero.mp
  rw [smul_dotProduct, show z.2 ⬝ᵥ (c • z.2) = 0 from ht, smul_zero]

lemma exists_level (hz : z.2 ≠ 0) (v : Phase 3) :
    ∃ w ∈ level z, v - w ∈ axial z := by
  let c := (z.2 ⬝ᵥ v.2) / (z.2 ⬝ᵥ z.2)
  refine ⟨v - c • euler z, ?_, sub_sub_cancel v _ ▸ (axial z).smul_mem c (euler_mem z)⟩
  change z.2 ⬝ᵥ (v.2 - c • z.2) = 0
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul,
    div_mul_cancel₀ _ (dotProduct_self_eq_zero.not.mpr hz), sub_self]

/-! ## Dimension counts -/

section
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F]

lemma rank_sum (L : Submodule ℝ E) (f : E →ₗ[ℝ] F) :
    finrank ℝ (L.map f) + finrank ℝ ↥(L ⊓ f.ker) = finrank ℝ L := by
  have h := (f.domRestrict L).finrank_range_add_finrank_ker
  rwa [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← L.finrank_map_subtype_eq,
    L.map_comap_subtype] at h

lemma ker_hyperplane (f : E →ₗ[ℝ] ℝ) (hne : ∃ x, f x ≠ 0) :
    1 + finrank ℝ f.ker = finrank ℝ E := by
  obtain ⟨x, hx⟩ := hne
  rw [add_comm]
  exact Dual.finrank_ker_add_one_of_ne_zero fun e => hx (DFunLike.congr_fun e x)

end

def dotLin (p : X 3) : X 3 →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ p

lemma IsLag.level_dim (h : IsLag z L) (hz : z.2 ≠ 0) :
    finrank ℝ ↥(L ⊓ level z) = 2 := by
  let f := (dotLin z.2).comp (LinearMap.snd ℝ (X 3) (X 3))
  have d := ker_hyperplane (f.domRestrict L)
    ⟨⟨euler z, h.radial⟩, dotProduct_self_eq_zero.not.mpr hz⟩
  rw [LinearMap.ker_domRestrict, ← L.finrank_map_subtype_eq,
    L.map_comap_subtype, h.rank] at d
  exact Nat.add_left_cancel d

def ortho (p : X 3) : Submodule ℝ (X 3) := (dotLin p).ker

lemma mem_ortho {p x : X 3} : x ∈ ortho p ↔ p ⬝ᵥ x = 0 := Iff.rfl

lemma dim3 : finrank ℝ (X 3) = 3 := by simp [X]

lemma dim_phase : finrank ℝ (Phase 3) = 6 := by simp [Phase]

lemma ortho_dim {p : X 3} (hp : p ≠ 0) : finrank ℝ (ortho p) = 2 := by
  have h := ker_hyperplane (dotLin p) ⟨p, dotProduct_self_eq_zero.not.mpr hp⟩
  rw [dim3] at h
  exact Nat.add_left_cancel h

def baseSpace (L : Plane) := L.map (LinearMap.fst ℝ (X 3) (X 3))

lemma mem_baseSpace {x : X 3} : x ∈ baseSpace L ↔ ∃ p, (x, p) ∈ L :=
  ⟨by rintro ⟨⟨y, p⟩, h, rfl⟩; exact ⟨p, h⟩, by rintro ⟨p, h⟩; exact ⟨_, h, rfl⟩⟩

lemma base_sum (L : Plane) :
    finrank ℝ (baseSpace L) + finrank ℝ ↥(L ⊓ vertPlane) = finrank ℝ L :=
  rank_sum L _

lemma projects_iff {k : ℕ} : Projects k L ↔ k ≤ finrank ℝ (baseSpace L) := by
  constructor
  · rintro ⟨v, hv, hi⟩
    let x (i : Fin k) : baseSpace L := ⟨(v i).1, _, hv i, rfl⟩
    have hx : LinearIndependent ℝ x := .of_comp (baseSpace L).subtype hi
    simpa only [Fintype.card_fin] using hx.fintype_card_le_finrank
  · intro h
    let b := finBasis ℝ (baseSpace L)
    let x := b ∘ Fin.castLEEmb h
    have hx : LinearIndependent ℝ x := b.linearIndependent.comp _ (Fin.castLEEmb h).injective
    choose p hp using fun i => mem_baseSpace.mp (x i).property
    exact ⟨_, hp, hx.map' (baseSpace L).subtype (baseSpace L).ker_subtype⟩

lemma IsLag.proj_iff (h : IsLag z L) (hz : z.2 ≠ 0) :
    Projects 2 L ↔ L ⊓ vertPlane ≤ axial z := by
  rw [projects_iff]
  have h₀ := axial_dim hz
  have h₁ := (base_sum L).trans h.rank
  constructor
  · intro hb
    exact (Submodule.eq_of_le_of_finrank_le
      (le_inf h.contains (show axial z ≤ vertPlane from fun _ => axial_fst)) (by omega)).ge
  · intro hv
    have := Submodule.finrank_mono hv
    omega

lemma IsLag.baseSpace_eq (h : IsLag z L) (hz : z.2 ≠ 0) (hp : Projects 2 L) :
    baseSpace L = ortho z.2 :=
  Submodule.eq_of_le_of_finrank_le (by rintro _ ⟨v, hv, rfl⟩; exact h.contact v hv)
    ((ortho_dim hz).trans_le (projects_iff.mp hp))

lemma lag_vert (z : Phase 3) : IsLag z vertPlane := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro v hv
    rw [taut, show v.1 = 0 from hv, dotProduct_zero]
  · intro v hv w hw
    rw [omega, taut, taut, show v.1 = 0 from hv, show w.1 = 0 from hw,
      dotProduct_zero, dotProduct_zero, sub_self]
  · have hd := (LinearMap.fst ℝ (X 3) (X 3)).finrank_range_add_finrank_ker
    rw [Submodule.range_fst, finrank_top, dim3, dim_phase] at hd
    exact Nat.add_left_cancel hd

/-! ## Canonical linear transformations -/

structure Canonical (z z' : Phase 3) (M : Phase 3 →L[ℝ] Phase 3) : Prop where
  omega (v w : Phase 3) : Ray.omega (M v) (M w) = Ray.omega v w
  taut (v : Phase 3) : Ray.taut z' (M v) = Ray.taut z v

lemma omega_euler (z v : Phase 3) : omega (euler z) v = taut z v := omega_radial ..

namespace Canonical

variable {M : Phase 3 →L[ℝ] Phase 3} (h : Canonical z z' M)
include h

lemma inj : Injective M := (bijective_of_symplectic h.omega).1
lemma surj : Surjective M := (bijective_of_symplectic h.omega).2

lemma euler_eq : M (euler z) = euler z' := by
  refine omega_ext_left fun u => ?_
  obtain ⟨v, rfl⟩ := h.surj u
  rw [h.omega, omega_euler, omega_euler, h.taut]

lemma axial_iff : M v ∈ axial z' ↔ v ∈ axial z := by
  simp only [mem_axial, ← h.euler_eq, ← map_smul, h.inj.eq_iff]

lemma nonzero (hz : z.2 ≠ 0) : z'.2 ≠ 0 :=
  fun he => euler_ne hz (h.inj (by rw [h.euler_eq, map_zero]; exact Prod.ext rfl he))

lemma lag (hL : IsLag z L) : IsLag z' (L.map M.toLinearMap) := by
  refine ⟨⟨_, hL.radial, h.euler_eq⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (h.taut v).trans (hL.contact v hv)
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    exact (h.omega v w).trans (hL.isotropic v hv w hw)
  · have hd := rank_sum L M.toLinearMap
    rwa [LinearMap.ker_eq_bot.mpr h.inj, inf_bot_eq, finrank_bot, add_zero, hL.rank] at hd

lemma projects (hL : IsLag z L) (hz : z.2 ≠ 0) :
    Projects 2 (L.map M.toLinearMap) ↔ ∀ v ∈ L, (M v).1 = 0 → v ∈ axial z := by
  rw [(h.lag hL).proj_iff (h.nonzero hz)]
  constructor
  · exact fun hp v hv he => h.axial_iff.mp (hp ⟨⟨_, hv, rfl⟩, he⟩)
  · rintro hp _ ⟨⟨v, hv, rfl⟩, he⟩
    exact h.axial_iff.mpr (hp v hv he)

/-- A normalized vertical-crossing witness. -/
lemma witness (hL : IsLag z L) (hz : z.2 ≠ 0) (hp : ¬ Projects 2 (L.map M.toLinearMap)) :
    ∃ v ∈ L, v ∈ level z ∧ ‖v‖ = 1 ∧ (M v).1 = 0 := by
  rw [h.projects hL hz] at hp
  push Not at hp
  obtain ⟨v, hv, he, hn⟩ := hp
  obtain ⟨w, hw, hx⟩ := exists_level hz v
  have hw0 : w ≠ 0 := fun e => hn (by rwa [e, sub_zero] at hx)
  have hwL := (L.sub_mem_iff_right hv).mp (hL.contains hx)
  have hwM := axial_fst (h.axial_iff.mpr hx)
  rw [map_sub, Prod.fst_sub, he, zero_sub, neg_eq_zero] at hwM
  refine ⟨‖w‖⁻¹ • w, L.smul_mem _ hwL, (level z).smul_mem _ hw, ?_, ?_⟩
  · exact norm_smul_inv_norm (𝕜 := ℝ) hw0
  · rw [map_smul, Prod.smul_fst, hwM, smul_zero]

end Canonical

lemma fst_slice {f : Phase 3 → Phase 3} (df : DifferentiableAt ℝ f z) (v : X 3) :
    fderiv ℝ (fun p => (f (z.1, p)).1) z.2 v = (fderiv ℝ f z (0, v)).1 :=
  (((Moves.const z.2 v z.1).pair (.id _ _)).trans (.of_diff df)).fst.velocity

lemma slice_rank {f : Phase 3 → X 3} (df : DifferentiableAt ℝ f z) :
    SkyRank (fun p => f (z.1, p)) z.2 ↔
      ∀ v, v.1 = 0 → v ∈ level z → fderiv ℝ f z v = 0 → v = 0 := by
  have h (w) := (((Moves.const z.2 w z.1).pair (.id _ _)).trans (.of_diff df)).velocity
  simp only [SkyRank, h]
  constructor
  · rintro hs ⟨x, w⟩ (he : x = 0)
    subst x
    exact fun hw hd => Prod.ext rfl (hs _ hw hd)
  · exact fun hs w hw hd => congrArg Prod.snd (hs (0, w) rfl hw hd)

lemma Canonical.rank {f : Phase 3 → Phase 3}
    (h : Canonical z z' (fderiv ℝ f z)) (df : DifferentiableAt ℝ f z) (hz : z.2 ≠ 0) :
    Projects 2 (vertPlane.map (fderiv ℝ f z).toLinearMap) ↔
      SkyRank (fun p => (f (z.1, p)).1) z.2 := by
  rw [slice_rank df.fst]
  simp only [(Moves.of_diff df).fst.velocity]
  constructor
  · exact fun hp v hv ht he =>
      axial_zero ((h.projects (lag_vert z) hz).mp hp v hv he) ht
  · intro hs
    by_contra hp
    obtain ⟨v, hv, ht, hn, he⟩ := h.witness (lag_vert z) hz hp
    rw [hs v hv ht he, norm_zero] at hn
    exact zero_ne_one hn

/-! ## Propagator along a ray -/

abbrev rayJac (g : GField) (a b : ℝ) (z : Phase 3) := fderiv ℝ (flow g 0 a b) z

variable {g : GField} {a b c : ℝ}

lemma rayJac_self : rayJac g a a z = .id .. := by
  rw [rayJac, show flow g 0 a a = id by funext; exact flow_self, fderiv_id]

lemma rayJac_self_apply (v) : rayJac g a a z v = v := by rw [rayJac_self]; rfl

lemma rayJac_can (seg : Flows g 0 a b z) :
    Canonical z (flow g 0 a b z) (rayJac g a b z) := ⟨seg.symplectic, seg.contact⟩

lemma prop_iff (seg : Flows g 0 a b z) (h : IsLag z L) :
    Projects 2 (prop g a b z L) ↔ ∀ v ∈ L, (rayJac g a b z v).1 = 0 → v ∈ axial z :=
  (rayJac_can seg).projects h seg.start.snd_ne

lemma flows_near (seg : Flows g 0 a b z) :
    ∀ᶠ w in 𝓝 z, Flows g 0 a b w :=
  (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually
    seg.eventually

lemma rayJac_change (seg : Flows g 0 a b z) (seg' : Flows g 0 a c z) :
    (rayJac g b c (flow g 0 a b z)).comp (rayJac g a b z) = rayJac g a c z := by
  have h : (flow g 0 b c ∘ flow g 0 a b) =ᶠ[𝓝 z] flow g 0 a c := by
    filter_upwards [flows_near seg, flows_near seg'] with w h h' using h.flow_change h'
  exact (fderiv_comp _ (seg.change seg').differentiableAt seg.differentiableAt).symm.trans
    h.fderiv_eq

lemma rayJac_back (seg : Flows g 0 a b z) (v) :
    rayJac g a b z (rayJac g b a (flow g 0 a b z) v) = v := by
  have h := rayJac_change seg.symm seg.good.flows
  rw [seg.flow_symm, rayJac_self] at h
  exact DFunLike.congr_fun h v

lemma lag_prop (seg : Flows g 0 a b z) (h : IsLag z L) :
    IsLag (flow g 0 a b z) (prop g a b z L) :=
  (rayJac_can seg).lag h

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
