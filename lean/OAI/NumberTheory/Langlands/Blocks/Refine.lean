module

public import OAI.NumberTheory.Langlands.Blocks.ParabolicDefs
public import OAI.NumberTheory.Langlands.Blocks.Volume

/-!
# Refining parabolics

Characterizations of membership in the parabolic, unipotent etc.
Also the relation between delta characters.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Blocks

variable {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
variable {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)]
variable (t : ∀ i, Blocks (s.size i) (κ i))
variable {R : Type} [CommRing R]

open scoped Matrix

/-! ## Membership -/

theorem parabolic_refine_le : (s.refine t).parabolic R ≤ s.parabolic R := by
  intro g hg
  refine s.mem_parabolic.mpr fun i j hij =>
    (s.refine t).mem_parabolic.mp hg (RefIdx.lt_of_fst_lt ?_)
  rwa [fst_idx_refine, fst_idx_refine]

theorem mem_parabolic_refine_iff_proj (g : s.parabolic R) :
    g.1 ∈ (s.refine t).parabolic R ↔ ∀ i, s.proj g i ∈ (t i).parabolic R := by
  simp only [mem_parabolic, proj_apply]
  constructor
  · intro h i x y hxy
    exact h (by simpa only [idx_refine_coord, RefIdx.mk_lt_mk])
  · intro h a b hab
    obtain ⟨i,x,rfl⟩ := s.exists_coord a
    obtain ⟨j,y,rfl⟩ := s.exists_coord b
    rw [idx_refine_coord, idx_refine_coord] at hab
    have hji : j ≤ i := RefIdx.monotone_fst hab.le
    rcases hji.lt_or_eq with hji | rfl
    · exact s.mem_parabolic.mp g.2 (by simpa only [idx_coord])
    · exact h _ (RefIdx.mk_lt_mk.mp hab)

theorem mem_parabolic_refine {g : MGL n R} :
    g ∈ (s.refine t).parabolic R ↔
      ∃ h : g ∈ s.parabolic R, ∀ i, s.proj ⟨g,h⟩ i ∈ (t i).parabolic R := by
  constructor
  · intro h
    have hg := s.parabolic_refine_le t h
    exact ⟨hg, (s.mem_parabolic_refine_iff_proj t ⟨g,hg⟩).mp h⟩
  · rintro ⟨hg,h⟩
    exact (s.mem_parabolic_refine_iff_proj t ⟨g,hg⟩).mpr h

omit [CommRing R] in
theorem slice_refine (A : Matrix (Fin n) (Fin n) R) (i : ι) (k l : κ i) :
    (s.refine t).slice A ⟨i,k⟩ ⟨i,l⟩ = (t i).slice (s.slice A i i) k l := by
  ext
  simp only [slice_apply, coord_refine]

theorem mem_unipotent_refine_iff_proj (g : s.parabolic R) :
    g.1 ∈ (s.refine t).unipotent R ↔ ∀ i, s.proj g i ∈ (t i).unipotent R := by
  simp only [mem_unipotent_iff_slice, mem_parabolic_refine_iff_proj, forall_and, val_proj]
  refine and_congr_right' ?_
  constructor
  · intro h i k
    rw [← slice_refine, h]
  · rintro h ⟨i,k⟩
    rw [slice_refine]
    exact h i k

theorem mem_unipotent_refine {g : MGL n R} :
    g ∈ (s.refine t).unipotent R ↔
      ∃ h : g ∈ s.parabolic R, ∀ i, s.proj ⟨g,h⟩ i ∈ (t i).unipotent R := by
  constructor
  · intro h
    have hg := s.parabolic_refine_le t ((s.refine t).unipotent_le_parabolic h)
    exact ⟨hg, (s.mem_unipotent_refine_iff_proj t ⟨g,hg⟩).mp h⟩
  · rintro ⟨hg,h⟩
    exact (s.mem_unipotent_refine_iff_proj t ⟨g,hg⟩).mpr h

theorem le_unipotent_refine : s.unipotent R ≤ (s.refine t).unipotent R := by
  rintro g ⟨h,h'⟩
  rw [mem_unipotent_refine]
  exact ⟨h, fun i => by rw [h']; exact Subgroup.one_mem _⟩

theorem block_mem_parabolic_refine (d : ∀ i, MGL (s.size i) R) :
    s.block d ∈ (s.refine t).parabolic R ↔ ∀ i, d i ∈ (t i).parabolic R := by
  simpa using s.mem_parabolic_refine_iff_proj t (s.blockP d)

theorem block_mem_unipotent_refine (d : ∀ i, MGL (s.size i) R) :
    s.block d ∈ (s.refine t).unipotent R ↔ ∀ i, d i ∈ (t i).unipotent R := by
  simpa using s.mem_unipotent_refine_iff_proj t (s.blockP d)

/-- Outer block projection from refined parabolic. -/
def refineProj : (s.refine t).parabolic R →* (∀ i, (t i).parabolic R) :=
  MonoidHom.pi fun i =>
    (((Pi.evalMonoidHom _ i).comp s.proj).comp
      (Subgroup.inclusion (s.parabolic_refine_le t))).codRestrict _ fun g =>
      (s.mem_parabolic_refine_iff_proj t _).mp g.2 i

theorem coe_refineProj (g : (s.refine t).parabolic R) (i : ι) :
    (s.refineProj t g i).1 = s.proj ⟨g, s.parabolic_refine_le t g.2⟩ i := rfl

theorem proj_refine (g : (s.refine t).parabolic R) (i : ι) (k : κ i) :
    (s.refine t).proj g ⟨i,k⟩ = (t i).proj (s.refineProj t g i) k :=
  Units.ext (s.slice_refine t g.1.val i k k)

theorem block_refine (d : ∀ i, MGL ((s.refine t).size i) R) :
    (s.refine t).block d = s.block (fun i => (t i).block (fun j => d ⟨i, j⟩)) := by
  apply (s.refine t).mgl_ext
  rintro ⟨i,k⟩ ⟨j,l⟩
  by_cases h : i = j
  · subst j
    rw [eq_comm, slice_refine, slice_block]
    by_cases hk : k = l
    · subst l
      rw [slice_block, slice_block]
    · rw [slice_block_of_ne _ _ hk, slice_block_of_ne]
      exact fun e => hk ((RefIdx.strictMono_mk i).injective e)
  · rw [slice_block_of_ne _ _ (fun e => h (congrArg RefIdx.fst e))]
    symm
    ext
    rw [slice_apply, coord_refine, coord_refine, s.block_apply_of_ne _ h]
    rfl

/-! ## Moduli -/

/-- Twice the rho coefficient. -/
def deltaExponent (i : ι) : ℤ :=
  n - (s.size i : ℤ) - 2 * s.offset i

theorem offset_refine (i : ι) (k : κ i) :
    (s.refine t).offset ⟨i,k⟩ = s.offset i + (t i).offset k := by
  rw [offset, RefIdx.sum_eq, offset]
  have hk : (t i).offset k = ∑ j, if j = i then (t i).offset k else 0 := by simp
  rw [hk, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy j i with h | rfl | h
  · have h' (x : κ j) : RefIdx.mk j x < RefIdx.mk i k := RefIdx.lt_of_fst_lt h
    simpa only [h', ite_true, size_refine, h, h.ne, ite_false, add_zero] using (t j).total
  · simp [offset]
  · have h' (x : κ j) : ¬RefIdx.mk j x < RefIdx.mk i k :=
      (RefIdx.lt_of_fst_lt (x := ⟨i,k⟩) (y := ⟨j,x⟩) h).not_gt
    simp [h', h.not_gt, h.ne']

theorem deltaExponent_refine (i : ι) (k : κ i) :
    (s.refine t).deltaExponent ⟨i,k⟩ = s.deltaExponent i + (t i).deltaExponent k := by
  simp only [deltaExponent, offset_refine, Nat.cast_add]
  ring

theorem deltaExponent_eq (i : ι) :
    s.deltaExponent i =
      ((∑ j, if i < j then s.size j else 0 : ℕ) : ℤ) - s.offset i := by
  have : n = (s.offset i + s.size i) + ∑ j, if i < j then s.size j else 0 := by
    rw [offset_add_size, ← Finset.sum_add_distrib]
    refine s.total.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    rcases le_or_gt j i with h | h
    · simp [h, h.not_gt]
    · simp [h, h.not_ge]
  unfold deltaExponent
  omega

open Finset MGL
variable [TopologicalSpace R] [UnitVol R]

theorem delta_exponents (g : ∀ i, MGL (s.size i) R) :
    s.delta g = ∏ i, detNorm (g i) ^ s.deltaExponent i := by
  simp only [delta_apply, prod_div_distrib, prod_filter]
  conv_lhs => rhs; rw [prod_comm]
  rw [← prod_div_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [deltaExponent_eq, zpow_sub₀ (detNorm_pos _).ne', zpow_natCast, zpow_natCast,
    offset, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum]
  congr 1 <;> refine prod_congr rfl fun j _ => ?_ <;> split <;> simp

theorem delta_refine_of_det
    (d : ∀ i, MGL ((s.refine t).size i) R)
    (g : ∀ i, MGL (s.size i) R)
    (h : ∀ i, MGL.det (g i) = ∏ k, MGL.det (d ⟨i,k⟩)) :
    (s.refine t).delta d = s.delta g * ∏ i, (t i).delta (fun k => d ⟨i,k⟩) := by
  rw [delta_exponents, delta_exponents, RefIdx.prod_eq, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hi : detNorm (g i) = ∏ k, detNorm (d ⟨i,k⟩) := by
    simp only [detNorm, MonoidHom.coe_comp, Function.comp_apply, h, map_prod]
  rw [delta_exponents, hi, ← prod_zpow, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  rw [deltaExponent_refine, zpow_add₀ (detNorm_pos _).ne']

theorem delta_refine (d : ∀ i, MGL ((s.refine t).size i) R) :
    (s.refine t).delta d =
      s.delta (fun i => (t i).block (fun k => d ⟨i,k⟩)) *
      ∏ i, (t i).delta (fun k => d ⟨i,k⟩) :=
  s.delta_refine_of_det t d _ (fun i => (t i).det_block _)

theorem delta_proj_refine (g : (s.refine t).parabolic R) :
    (s.refine t).delta ((s.refine t).proj g) =
      s.delta (s.proj ⟨g.1, s.parabolic_refine_le t g.2⟩) *
      ∏ i, (t i).delta ((t i).proj (s.refineProj t g i)) := by
  rw [s.delta_refine_of_det t _ (s.proj ⟨g.1, s.parabolic_refine_le t g.2⟩)]
  · simp only [proj_refine]
  · intro i
    simp only [proj_refine]
    exact (t i).det_parabolic (s.refineProj t g i)

end OAI.NumberTheory.Langlands.Blocks
