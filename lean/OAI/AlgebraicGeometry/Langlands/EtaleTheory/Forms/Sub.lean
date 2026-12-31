module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Coords
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.BaseChange

/-! # Embedding forms by matching coordinates -/

public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms

variable {R A S B ι : Type} [CommRing R] [CommRing A] [CommRing S] [CommRing B]
    {f : R →+* A} {g : S →+* B} {σ : A →+* B}

lemma finite_proj (ω : Forms f) :
    ∃ s : Finset ℕ, ∀ t ⊇ s, ∑ n ∈ t, proj f n ω = ω := by
  induction ω using induction with
  | sym a l =>
    refine ⟨{l.length}, fun t ht => ?_⟩
    simp [proj_sym, ht (Finset.mem_singleton.mpr (Eq.refl l.length))]
  | add _ _ ih jh =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨s',hs'⟩ := jh
    refine ⟨s ∪ s', fun t ht => ?_⟩
    simp only [map_add, Finset.sum_add_distrib,
      hs t (Finset.subset_union_left.trans ht), hs' t (Finset.subset_union_right.trans ht)]

lemma map_proj (h : Allows f g σ) (n : ℕ) (ω) :
    map σ h (proj f n ω) = proj g n (map σ h ω) := by
  induction ω using induction with
  | sym => rw [proj_sym, map_sym, proj_sym, List.length_map]; split <;> simp [map_sym]
  | add _ _ ih jh => simp [ih, jh]

namespace Coords

variable [LinearOrder ι] {x : ι → A} {y : ι → B}
  (cx : Coords f x) (cy : Coords g y)
  (h : Allows f g σ) (hx : ∀ i, σ (x i) = y i)

include hx

lemma map_basis {n} (l : Rows ι n) :
    mapGrade h n (cx.basis n l) = cy.basis n l := by
  rw [basis_apply, basis_apply]
  apply Subtype.ext
  change map σ h (wedge f x _) = wedge g y _
  simp [wedge, map_sym, Function.comp_def, hx]

lemma map_repr {n} (a : grade f n) (l : Rows ι n) :
    (cy.basis n).repr (mapGrade h n a) l = σ ((cx.basis n).repr a l) := by
  classical
  let q : A →ₛₗ[σ] B := ⟨σ.toAddMonoidHom, map_mul σ⟩
  have e : ((cy.basis n).coord l).comp (mapGrade h n) = q.comp ((cx.basis n).coord l) := by
    apply (cx.basis n).ext
    intro i
    simp only [LinearMap.comp_apply, map_basis cx cy h hx,
      Module.Basis.coord_apply, Module.Basis.repr_self_apply]
    split
    · exact (map_one σ).symm
    · exact (map_zero σ).symm
  exact DFunLike.congr_fun e a

include cx cy in
lemma injective (hin : Function.Injective σ) :
    Function.Injective (map σ h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro ω hz
  obtain ⟨s,hs⟩ := finite_proj ω
  rw [← hs s le_rfl]
  apply Finset.sum_eq_zero
  intro n _
  have zm : mapGrade h n ⟨_,proj_mem ω⟩ = 0 :=
    Subtype.ext ((map_proj h n ω).trans (by rw [hz,map_zero]; rfl))
  have zv : (⟨_,proj_mem ω⟩ : grade f n) = 0 := by
    apply (cx.basis n).repr.injective
    ext l
    apply hin
    rw [← map_repr cx cy h hx, zm]
    simp
  exact congrArg Subtype.val zv

end Coords
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms
