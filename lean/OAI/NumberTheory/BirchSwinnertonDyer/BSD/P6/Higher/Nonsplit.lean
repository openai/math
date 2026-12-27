module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Extension.Center
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.See
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.PoGeoResult

/-!
# Fixed-vector rationality; nonsplitting criterion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Plate.ExtQ Plate.Rzn TensorProduct Filter Module
open scoped Topology

variable {V : Type} [AddCommGroup V] [Module ℚ V] {X : Rzn V} (u : Extension X)

/-- Companion criterion for rational lines, in the chosen embedding. -/
theorem lineC (hx : X.Eligible) (v : V)
    (hs : ∀ᶠ g in 𝓝 1, X.rhoC g (emb ℂ v) ∈ ℂ ∙ emb ℂ v) :
    ∃ i : ℤ, emb ℂ v ∈ X.F i ∧
      ∀ᶠ g in 𝓝 1, X.rhoC g (emb ℂ v) = cycC g ^ (-i) • emb ℂ v := by
  have le : ℂ ∙ emb ℂ v ≤ changeS dy (ℚ_[2] ∙ emb ℚ_[2] v) := by
    rw [Submodule.span_singleton_le_iff_mem, ←changeV_emb dy,changeV_mem]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨i,hi,h⟩ := (PoGeo.periodOrbit X hx).2 v (by
    filter_upwards [hs] with g hg
    replace hg := le hg
    rw [←changeV_emb dy,rhoC_changeV,changeV_mem] at hg
    exact hg)
  refine ⟨i,hi,?_⟩
  filter_upwards [h] with g hg
  rw [←changeV_emb dy,rhoC_changeV,hg]
  simp [cycC_apply]

theorem cycC_zpow_eq_one {i : ℤ}
    (h : ∀ᶠ g in 𝓝 1, cycC g ^ i = 1) : i = 0 := by
  apply cycl₂_zpow_eq_one
  filter_upwards [h] with g hg
  apply dy.injective
  simpa [cycC_apply] using hg

theorem mem_F_fixed (hx : X.Eligible) (v : V)
    (hs : ∀ᶠ g in 𝓝 1, X.rhoC g (emb ℂ v) = emb ℂ v) :
    emb ℂ v ∈ X.F 0 := by
  by_cases hn : emb ℂ v = 0
  · simp [hn]
  obtain ⟨i,hi,h⟩ := lineC hx v (by
    filter_upwards [hs] with g hg
    rw [hg]; exact Submodule.mem_span_singleton_self _)
  have e : -i = 0 := by
    apply cycC_zpow_eq_one
    filter_upwards [hs,h] with g hg he
    apply smul_left_injective ℂ hn
    dsimp only; rw [←he,hg,one_smul]
  exact (neg_eq_zero.mp e) ▸ hi

theorem orbitC_fixed (hx : X.Eligible) (e : V →ₗ[ℚ] ℚ) :
    ∃ p : Submodule ℚ V, ∀ x, x ∈ p.baseChange ℂ ↔
      ∀ᶠ g in 𝓝 1, BC.row e (X.rhoC g x) = BC.row e x := by
  let a := LinearMap.fst ℚ V ℚ
  let b := LinearMap.snd ℚ V ℚ
  let r := e ∘ₗ a - b
  have er (y : ℂ ⊗[ℚ] (V × ℚ)) :
      BC.row r y = BC.row e (a.baseChange ℂ y) - aug ℂ (b.baseChange ℂ y) := by
    simp [r,BC.row,LinearMap.baseChange_comp]
  obtain ⟨p,hp,_⟩ := orbitC (hx.prod unit_eligible) r
  let f : V →ₗ[ℚ] V × ℚ := LinearMap.id.prod e
  refine ⟨p.comap f,fun x => ?_⟩
  have ea : a.baseChange ℂ (f.baseChange ℂ x) = x := by
    rw [←LinearMap.comp_apply,←LinearMap.baseChange_comp,show a ∘ₗ f = LinearMap.id from rfl]
    simp
  have eb : b.baseChange ℂ (f.baseChange ℂ x) = e.baseChange ℂ x := by
    rw [←LinearMap.comp_apply,←LinearMap.baseChange_comp]
    rfl
  rw [BC.bc_comap,Submodule.mem_comap,hp]
  apply eventually_congr
  filter_upwards [(X.hom_fst unit).galC,(X.hom_snd unit).galC] with g ha hb
  rw [er,ha,hb,ea,eb,show unit.rhoC g = 1 by simp [rhoC],End.one_apply, sub_eq_zero]
  rfl

theorem fixed_rational (hx : X.Eligible) :
    ∃ p : Submodule ℚ V, (∀ x, x ∈ p.baseChange ℂ ↔ ∀ᶠ g in 𝓝 1, X.rhoC g x = x) ∧
      p.baseChange ℂ ≤ X.F 0 := by
  have := X.finite
  let b := finBasis ℚ V
  choose p hp using (fun i => orbitC_fixed hx (b.coord i))
  have he (x) : x ∈ (⨅ i, p i).baseChange ℂ ↔ ∀ᶠ g in 𝓝 1, X.rhoC g x = x := by
    rw [BC.bc_iInf,Submodule.mem_iInf]
    simp_rw [hp]
    rw [←eventually_all]
    refine eventually_congr (Eventually.of_forall (fun g => ⟨fun h => ?_,fun h i => ?_⟩))
    · exact (b.baseChange ℂ).ext_elem (fun i => by rw [repr_row,repr_row,h i])
    · rw [h]
  exact ⟨_,he,BC.bc_le.mpr (fun v hv => mem_F_fixed hx v ((he _).mp ((emb_mem _).mpr hv)))⟩

namespace Extension

/-- No Galois-equivariant splitting, over ℂ. -/
def Nonsplit : Prop :=
  ∀ x, u.p x = 1 → ∃ g, u.M.X.rhoC g x ≠ x

variable {u}

/-- Testing nonsplitting over dyadics suffices. -/
theorem nonsplit_iff :
    u.Nonsplit ↔
    ∀ x, BC.row u.proj x = 1 → ∃ g, u.M.X.ρ g x ≠ x := by
  constructor
  · intro h x hx
    obtain ⟨g,hg⟩ := h (changeV dy x) (by simp [p,hx])
    exact ⟨g,fun e => hg (by simp [e])⟩
  intro h x hx
  by_contra! hn
  let r (g) := u.M.X.ρ g + (-1 : ℚ_[2]) • LinearMap.id
  have le : (⨅ g, (r g).ker) ≤ u.proj.ker.baseChange ℚ_[2] := by
    intro y hy
    rw [←BC.row_eq_zero]
    by_contra ne
    obtain ⟨g,hg⟩ := h ((BC.row u.proj y)⁻¹ • y) (by simp [ne])
    have e : r g y = 0 := (Submodule.mem_iInf ..).mp hy g
    have ey : u.M.X.ρ g y = y := by
      simpa [r,←sub_eq_add_neg,sub_eq_zero] using e
    exact hg (by rw [map_smul,ey])
  apply (one_ne_zero (α := ℂ))
  rw [←hx,p,BC.row_eq_zero,←changeS_baseChange dy]
  apply (changeS_le_changeS dy _ _).mpr le
  rw [changeS_iInf,Submodule.mem_iInf]
  intro g
  rw [changeS_ker,LinearMap.mem_ker]
  simp only [r,changeL_add,changeL_smul,changeL_id]
  change u.M.X.rhoC g x + _ = 0
  simp [hn]

end Extension

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
