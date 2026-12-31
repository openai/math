module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorMatrixTopology
public import Mathlib.Algebra.Order.Star.Real

/-!
# Openness of signatures

Positive definiteness, Lorentzian signature, finite speed: open conditions
(relative to the space of symmetric matrices where appropriate).
For conditions tested in every direction, use compactness of the unit sphere.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section
open Extensions

open _root_.Filter Set _root_.Matrix
open scoped Topology

variable {m n : ℕ} {X : Type*} {l : Filter X}

section Sphere

lemma eventually_forall_compact {Y : Type*} [TopologicalSpace Y] {P : X → Y → Prop}
    {K : Set Y} (hK : IsCompact K)
    (h : ∀ y ∈ K, ∀ᶠ z in l ×ˢ 𝓝 y, P z.1 z.2) :
    ∀ᶠ x in l, ∀ y ∈ K, P x y := by
  have hs : {z | P z.1 z.2} ∈ l ×ˢ 𝓟 K :=
    Filter.prod_mono le_rfl principal_le_nhdsSet (hK.mem_prod_nhdsSet_of_forall h)
  exact mem_prod_principal.mp hs

lemma eventually_forall_unit {E : Type*} [NormedAddGroup E] [ProperSpace E] {P : X → E → Prop}
    (h : ∀ v, ‖v‖ = 1 → ∀ᶠ z in l ×ˢ 𝓝 v, P z.1 z.2) :
    ∀ᶠ x in l, ∀ v, ‖v‖ = 1 → P x v := by
  simp only [← mem_sphere_zero_iff_norm] at *
  exact eventually_forall_compact (isCompact_sphere ..) h

lemma ne_zero_of_norm_one {E : Type*} [NormedAddGroup E] {v : E} (h : ‖v‖ = 1) :
    v ≠ 0 := norm_pos_iff.mp (h.symm ▸ one_pos)

lemma exists_pos_smul_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : v ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ‖r • v‖ = 1 := by
  have h := norm_pos_iff.mpr hv
  exact ⟨_, inv_pos.mpr h,
    (norm_smul_of_nonneg (inv_nonneg.mpr h.le) _).trans (inv_mul_cancel₀ h.ne')⟩

/-- Obtain a positive threshold by proving a condition holds near zero. -/
lemma exists_threshold {P : ℝ → X → Prop}
    (h : ∀ᶠ z in 𝓝 (0 : ℝ) ×ˢ l, P z.1 z.2) : ∃ t, 0 < t ∧ ∀ᶠ x in l, P t x := by
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  exact (hp.and (h.curry.filter_mono nhdsWithin_le_nhds)).exists

lemma norm_le_mul_of_unit {P : V n → Prop} {f : V n → ℝ}
    (hP : ∀ r : ℝ, 0 < r → ∀ v, P v → P (r • v))
    (hf : ∀ r : ℝ, 0 ≤ r → ∀ v, f (r • v) = r * f v)
    {t : ℝ} (ht : 0 < t) (h : ∀ v, P v → ‖v‖ = 1 → t ≤ f v) :
    ∀ v, P v → ‖v‖ ≤ t⁻¹ * f v := by
  intro v hv
  rw [le_inv_mul_iff₀ ht]
  obtain rfl | hv0 := eq_or_ne v 0
  · simpa only [zero_smul, norm_zero, mul_zero, zero_mul] using (hf 0 le_rfl 0).ge
  obtain ⟨r, hr, he⟩ := exists_pos_smul_unit hv0
  rw [← mul_le_mul_iff_right₀ hr, mul_left_comm r, ← hf r hr.le,
      ← norm_smul_of_nonneg hr.le, he, mul_one]
  exact h _ (hP r hr _ hv) he

end Sphere

variable {g : Mat n n} {G : X → Mat n n} {p : V n}

lemma eventually_forall_bil_unit {P : X → V n → Prop} (hG : Tendsto G l (𝓝 g))
    (h : ∀ v, bil g v v ≤ 0 → ‖v‖ = 1 → ∀ᶠ z in l ×ˢ 𝓝 v, P z.1 z.2) :
    ∀ᶠ x in l, ∀ v, bil (G x) v v ≤ 0 → ‖v‖ = 1 → P x v := by
  have : ∀ᶠ x in l, ∀ v, ‖v‖ = 1 → bil (G x) v v ≤ 0 → P x v := by
    refine eventually_forall_unit fun v hv => ?_
    obtain h0|h0 := le_or_gt (bil g v v) 0
    · exact (h v h0 hv).mono fun _ hp _ => hp
    · have ht : Tendsto (fun z => bil (G z.1) z.2 z.2) (l ×ˢ 𝓝 v) (𝓝 (bil g v v)) :=
        (hG.comp tendsto_fst).bil tendsto_snd tendsto_snd
      exact (tendsto_const_nhds.eventually_lt ht h0).mono fun _ hz hle => (hz.not_ge hle).elim
  exact this.mono fun _ hx v h0 hv => hx v hv h0

lemma SpacelikeKer.eventually_speed (h : SpacelikeKer g p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (g, p), ∀ v, bil z.1 v v ≤ 0 → ‖v‖ ≤ C * |z.2 ⬝ᵥ v| := by
  suffices ∃ t : ℝ, 0 < t ∧
      ∀ᶠ z in 𝓝 (g, p), ∀ v, bil z.1 v v ≤ 0 → ‖v‖ = 1 → t ≤ |z.2 ⬝ᵥ v| by
    obtain ⟨t, ht, he⟩ := this
    refine ⟨_, inv_pos.mpr ht, he.mono fun z hz =>
      norm_le_mul_of_unit (P := fun v => bil z.1 v v ≤ 0) (f := fun v => |z.2 ⬝ᵥ v|)
        (fun r _ v hv => bil_smul_nonpos hv r) ?_ ht hz⟩
    intro r hr v
    rw [dotProduct_smul, smul_eq_mul, abs_mul, abs_of_nonneg hr]
  apply exists_threshold
  have h₂ : Tendsto Prod.snd (𝓝 (0 : ℝ) ×ˢ 𝓝 (g, p)) (𝓝 (g, p)) := tendsto_snd
  refine eventually_forall_bil_unit h₂.fst_nhds fun v h0 hv => ?_
  have hd : 0 < |p ⬝ᵥ v| := abs_pos.mpr (h.dot_ne h0 (ne_zero_of_norm_one hv))
  have ht : Tendsto (fun z => |z.1.2.2 ⬝ᵥ z.2|)
      ((𝓝 (0 : ℝ) ×ˢ 𝓝 (g, p)) ×ˢ 𝓝 v) (𝓝 |p ⬝ᵥ v|) :=
    ((h₂.snd_nhds.comp tendsto_fst).dotProduct tendsto_snd).abs
  exact ((tendsto_fst.comp tendsto_fst).eventually_lt ht hd).mono fun _ hz => hz.le

lemma spacelikeKer_iff_speed : SpacelikeKer g p ↔
    ∃ C : ℝ, 0 < C ∧ ∀ v, bil g v v ≤ 0 → ‖v‖ ≤ C * |p ⬝ᵥ v| := by
  constructor
  · intro h
    obtain ⟨C, hC, he⟩ := h.eventually_speed
    exact ⟨C, hC, he.self_of_nhds⟩
  · rintro ⟨C, _, h⟩ v hv hv0
    refine lt_of_not_ge fun h0 => (norm_pos_iff.mpr hv0).not_ge ?_
    simpa only [hv, abs_zero, mul_zero] using h v h0

lemma SpacelikeKer.eventually (h : SpacelikeKer g p) :
    ∀ᶠ z in 𝓝 (g, p), SpacelikeKer z.1 z.2 := by
  obtain ⟨C, hC, he⟩ := h.eventually_speed
  exact he.mono fun _ hz => spacelikeKer_iff_speed.mpr ⟨C, hC, hz⟩

lemma isOpen_spacelikeKer : IsOpen {z : Mat n n × V n | SpacelikeKer z.1 z.2} :=
  isOpen_iff_mem_nhds.mpr fun _ h => SpacelikeKer.eventually h

lemma isClosed_isSymm : IsClosed {g : Mat n n | g.IsSymm} :=
  isClosed_eq continuous_id'.matrix_transpose continuous_id'

lemma isOpen_symm_imp {P : Mat n n → Prop}
    (h : ∀ g, P g → ∀ᶠ g' in 𝓝 g, g'.IsSymm → P g') :
    IsOpen {g | g.IsSymm → P g} := by
  refine isOpen_iff_mem_nhds.mpr fun g hg => ?_
  by_cases hs : g.IsSymm
  · exact h g (hg hs)
  · exact mem_of_superset (isClosed_isSymm.isOpen_compl.mem_nhds hs) (fun _ hn hs => (hn hs).elim)

lemma Lorentz.eventually_symm (h : Lorentz g) :
    ∀ᶠ g' in 𝓝 g, g'.IsSymm → Lorentz g' := by
  obtain ⟨v, hv⟩ := h.exists_neg
  have he : ∀ᶠ g' in 𝓝 g, SpacelikeKer g' (g *ᵥ v) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (h.spacelikeKer hv).eventually
  have hv' : ∀ᶠ g' in 𝓝 g, bil g' v v < 0 :=
    (tendsto_id.bil tendsto_const_nhds tendsto_const_nhds).eventually_lt tendsto_const_nhds hv
  exact (he.and hv').mono fun _ hg hs => hg.1.lorentz hs ⟨v, hg.2⟩

lemma isOpen_lorentz : IsOpen {g : Mat n n | g.IsSymm → Lorentz g} :=
  isOpen_symm_imp fun _ => Lorentz.eventually_symm

lemma posDef_iff_spacelikeKer : g.PosDef ↔ g.IsSymm ∧ SpacelikeKer g 0 := by
  simp only [posDef_iff_bil, SpacelikeKer, zero_dotProduct, true_implies]

protected lemma Extensions.Matrix.PosDef.eventually_symm (h : g.PosDef) :
    ∀ᶠ g' in 𝓝 g, g'.IsSymm → g'.PosDef := by
  have he : ∀ᶠ g' in 𝓝 g, SpacelikeKer g' 0 :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (posDef_iff_spacelikeKer.mp h).2.eventually
  exact he.mono fun _ hg hs => posDef_iff_spacelikeKer.mpr ⟨hs, hg⟩

lemma isOpen_posDef : IsOpen {g : Mat n n | g.IsSymm → g.PosDef} :=
  isOpen_symm_imp fun _ => Matrix.PosDef.eventually_symm

protected lemma Extensions.Filter.Tendsto.eventually_lorentz (hG : Tendsto G l (𝓝 g))
    (h : Lorentz g) (hs : ∀ᶠ x in l, (G x).IsSymm) : ∀ᶠ x in l, Lorentz (G x) :=
  (hs.and (hG.eventually h.eventually_symm)).mono fun _ hx => hx.2 hx.1

protected lemma Extensions.Filter.Tendsto.eventually_posDef (hG : Tendsto G l (𝓝 g))
    (h : g.PosDef) (hs : ∀ᶠ x in l, (G x).IsSymm) : ∀ᶠ x in l, (G x).PosDef :=
  (hs.and (hG.eventually h.eventually_symm)).mono fun _ hx => hx.2 hx.1

lemma isOpen_mulVec_injective :
    IsOpen {A : Mat n m | Function.Injective A.mulVec} := by
  refine isOpen_iff_mem_nhds.mpr fun A hA => ?_
  have he : ∀ᶠ B in 𝓝 A, (pull 1 B).det ≠ 0 :=
    (tendsto_const_nhds.pull tendsto_id).eventually_det_ne (PosDef.one.pull hA).det_ne
  exact he.mono fun _ => injective_of_pull_det_ne

/-- Coercivity, uniform near a compact set of positive forms. -/
lemma exists_coercivity {K : Set (Mat n n)} (hK : IsCompact K)
    (h : ∀ g ∈ K, g.PosDef) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ g in 𝓝ˢ K, ∀ v, t * ‖v‖ ^ 2 ≤ bil g v v := by
  apply exists_threshold
  apply hK.mem_prod_nhdsSet_of_forall
  intro g hg
  have he : ∀ᶠ z in 𝓝 (0 : ℝ) ×ˢ 𝓝 g, ∀ v, ‖v‖ = 1 → z.1 < bil z.2 v v := by
    refine eventually_forall_unit fun v hv => ?_
    have h₁ : Tendsto Prod.fst ((𝓝 (0 : ℝ) ×ˢ 𝓝 g) ×ˢ 𝓝 v) (𝓝 0 ×ˢ 𝓝 g) := tendsto_fst
    exact h₁.fst.eventually_lt (h₁.snd.bil tendsto_snd tendsto_snd)
      ((h g hg).bil_pos (ne_zero_of_norm_one hv))
  refine he.mono fun z hz v => ?_
  obtain rfl | hv := eq_or_ne v 0
  · rw [norm_zero, sq, mul_zero, mul_zero, bil_zero_left]
  obtain ⟨r, hr, he⟩ := exists_pos_smul_unit hv
  rw [← mul_le_mul_iff_right₀ (sq_pos_of_pos hr), mul_left_comm, ← mul_pow,
      ← norm_smul_of_nonneg hr.le, he, one_pow, mul_one, ← bil_smul_smul]
  exact (hz _ he).le

protected lemma Extensions.Matrix.PosDef.eventually_coercive (h : g.PosDef) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ g' in 𝓝 g, ∀ v, t * ‖v‖ ^ 2 ≤ bil g' v v := by
  rw [← nhdsSet_singleton]
  exact exists_coercivity isCompact_singleton (by rintro _ rfl; exact h)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
