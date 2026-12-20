module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Coord
/-!
# Extending tangent coordinates
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

open OAI.NumberTheory.Transcendence.AGp

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.Coord

variable {k R R' : Type} [CommRing k] [CommRing R] [CommRing R']
  {A : AGp (Sp k)} {U : A.UVE}
  (b : A.TanBasis (Fin U.n))
  (t : Fin U.n → U.E.Tan (Sp.pt (.id k)))
  (ht : ∀ i, U.p.tanPt _ (t i) = b.basis (.id k) i)

private def extend (s : k →+* R) : (Fin U.n ⊕ Fin U.n → R) →ₗ[R] U.E.Tan (Sp.pt s) where
  toFun x := (∑ i, x (.inl i) • U.E.tanMap s (by rw [Sp.pt_map, RingHom.comp_id]) (t i)) +
    U.tanI _ (x ∘ Sum.inr)
  map_add' x y := by
    rw [show (x+y) ∘ Sum.inr = x ∘ Sum.inr + y ∘ Sum.inr from rfl]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
    abel
  map_smul' r x := by
    rw [show (r • x) ∘ Sum.inr = r • (x ∘ Sum.inr) from rfl]
    simp [mul_smul, smul_add, Finset.smul_sum]

private lemma extend_nat {s : k →+* R} {s' : k →+* R'}
    (φ : R →+* R') (h : φ.comp s = s') (x : Fin U.n ⊕ Fin U.n → R) :
    U.E.tanMap φ (by rw [Sp.pt_map, h]) (extend t s x) = extend t s' (φ ∘ x) := by
  subst s'
  simp [extend, tanMap_tanMap]
  rfl

private lemma extend_snd (s : k →+* R) (v : Fin U.n → R) :
    extend t s (Sum.elim 0 v) = U.tanI _ v := by simp [extend]

include ht
private lemma coord_extend (s : k →+* R) (x : Fin U.n ⊕ Fin U.n → R) :
    b.coord s (U.p.tanPt _ (extend t s x)) = x ∘ Sum.inl := by
  apply (b.coord s).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  simp [extend, ht, b.tanMap_basis, b.coord_symm_eq_sum]

private lemma extend_injective (s : k →+* R) : Injective (extend t s) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x e
  have hl : x ∘ Sum.inl = 0 := by rw [← coord_extend b t ht s, e]; simp
  have hx : x = Sum.elim (0 : Fin U.n → R) (x ∘ Sum.inr) := by
    funext a
    cases a with
    | inl i => exact congrFun hl i
    | inr i => rfl
  rw [hx, extend_snd] at e
  have hr : x ∘ Sum.inr = 0 := U.tanI_injective _ (by rw [e,map_zero])
  rw [hx, hr]
  funext a; cases a <;> rfl

private lemma extend_surjective (s : k →+* R) : Surjective (extend t s) := by
  intro v
  let x : Fin U.n ⊕ Fin U.n → R := Sum.elim (b.coord s (U.p.tanPt _ v)) 0
  obtain ⟨w,hw⟩ := (U.tan_exact _ (v - extend t s x)).mp (by
    rw [map_sub, sub_eq_zero]
    apply (b.coord s).injective
    rw [coord_extend b t ht]; rfl)
  exact ⟨x + Sum.elim (0 : Fin U.n → R) w, by rw [map_add, extend_snd,hw]; abel⟩

private def coord (s : k →+* R) :=
  (LinearEquiv.ofBijective (extend t s)
    ⟨extend_injective b t ht s, extend_surjective b t ht s⟩).symm

private lemma coord_symm (s : k →+* R) (x) :
    (coord b t ht s).symm x = extend t s x :=
  rfl

private def eBasisAux : U.E.TanBasis (Fin U.n ⊕ Fin U.n) where
  coord := coord b t ht
  naturality := by
    intro _ _ _ _ s s' φ h v
    obtain ⟨x,rfl⟩ := (coord b t ht s).symm.surjective v
    apply (coord b t ht s').symm.injective
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply, coord_symm, coord_symm]
    exact extend_nat t φ h x

private def mkAux : Coord U where
  aBasis := b
  eBasis := eBasisAux b t ht
  fst_coord s x := by
    obtain ⟨v,rfl⟩ := (coord b t ht s).symm.surjective x
    change coord b t ht s _ ∘ _ = _
    rw [LinearEquiv.apply_symm_apply, coord_symm, coord_extend b t ht]
  coord_tanI s v := by
    apply (coord b t ht s).symm.injective
    change (coord b t ht s).symm (coord b t ht s _) = _
    rw [LinearEquiv.symm_apply_apply, coord_symm, extend_snd]

omit ht

lemma exists_of_aBasis (b : A.TanBasis (Fin U.n)) : ∃ c : Coord U, c.aBasis = b := by
  choose t ht using fun i => U.tan_surjective _ (b.basis (.id k) i)
  exact ⟨mkAux b t ht, rfl⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.Coord
