module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Gact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.PtCup

/-!
# Galois comparison is compatible with diagram cup product
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter

namespace BSD.Plate

/-- External product recipe from evaluation. -/
def Theory.Rule.external {C : Type*} [Category* C] [ProdCat C]
    (D E : Dia C) : Rule D E (D.tensor E) where
  op _ p x y := p.ev D E x y
  comm _ _ p q i h := (show p.CommSq q i i i from h).ev D E

namespace Dia

variable {R S : Type} [CommRing R] [CommRing S] (D E : Dia (QP R))

lemma gal_ptCup {k : Type} [Field k] [IsAlgClosed k] (r : R →+* k) (σ τ : k →+* ℂ) :
    ∀ (A : Type) [CommRing A] [GalTag A] x y,
      (D.tensor E).gal A r σ τ (D.ptCup E (σ.comp r) A x y) =
        D.ptCup E (τ.comp r) A (D.gal A r σ τ x) (E.gal A r σ τ y) := by
  refine adic_eq₂ (Et.ft _ _) (Et.ft _ _) (Et.ft _ _) ?_ ?_ ?_
  · exact fun A _ _ => gal_rule r σ τ (.external D E) A
  · simp only [extB_gal,extB_ptCup,implies_true]
  · simp only [map_nsmul, AddMonoidHom.smul_apply, implies_true]

lemma Close.ptHom_ptCup {a b : R →+* S}
    (h : D.Close a b) (k : E.Close a b) (u : (D.tensor E).Close a b)
    (w : u.hom = h.hom.tensor k.hom)
    (σ : S →+* ℂ) (A : Type) [CommRing A] :
    ∀ x y,
      (u.ptHom σ).B A (D.ptCup E (σ.comp b) A x y) =
        D.ptCup E (σ.comp a) A ((h.ptHom σ).B A x) ((k.ptHom σ).B A y) := by
  unfold Close.ptHom
  rw [w]
  have e := tensor_ptCup h.hom k.hom σ A
  rw [ptCup_bc,ptCup_bc] at e
  exact e

lemma eventually_gact_ptCup (b : R →+* Qbar) :
    ∀ᶠ g in seat b, ∀ (A : Type) [CommRing A] [GalTag A] x y,
      (D.tensor E).gact b A g (D.ptCup E (arch b) A x y) =
        D.ptCup E (arch b) A (D.gact b A g x) (E.gact b A g y) := by
  filter_upwards [D.eventually_mem_venue b, E.eventually_mem_venue b,
    (D.tensor E).eventually_mem_venue b,
    D.eventually_close_tensor E (seat_drift b)] with g h k u e
  rw [mem_venue] at h k u
  intro A _ _ x y
  rw [gact_eq _ _ _ u,gact_eq _ _ _ h,gact_eq _ _ _ k,gal_ptCup]
  exact Close.ptHom_ptCup D E h k u (e h k u) _ A _ _

end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
