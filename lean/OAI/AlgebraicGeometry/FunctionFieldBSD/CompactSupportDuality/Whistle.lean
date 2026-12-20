module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Shift

/-! # The pulse in logarithmic coordinates -/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence AGp OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat

open La Sel

variable {p : ℕ} [Fact p.Prime] {X Y X' Y' : AGp (Sp (G p))}
  {U : X.UVE} {B : Biext X Y} (P : Pulse p B U)

variable {R S : Type} [CommRing R] [CommRing S] {s : G p →+* R} {t : G p →+* S}
variable [IsLocalRing R] [IsLocalRing S]

variable (c : Cart (baseFr p) X' X) (d : Cart (baseFr p) Y' Y)

local notation "B'" => B.base c d

def whistle (h : Seed s) (x : U.E.atPt s) (y : Y'.atPt s) (a : Ink R) : R :=
  P.pulse h.char (fro_eq s) h.δ x (d.pt (twist_eq s) y) a

lemma whistle_move (h : Seed s) (k : Seed t) (φ : R →+* S) (e : φ.comp s = t)
    (x : U.E.atPt s) (y : Y'.atPt s) (a : Ink R) :
    whistle P d k (U.E.mapPt φ e x) (Y'.mapPt φ e y)
      (gap (B').L φ (c.fr.pt _ (U.p.pt _ x)) y + Ink.map φ a) =
      φ (whistle P d h x y a) := by
  rw [whistle,whistle,lower_move,Biext.base_L,gap_carry _ _ _ (twist_eq s),lower_fr]
  exact P.move _ (fro_eq s) _ (fro_eq t) φ e (twist_move φ e) (h.δ_map φ k (seed_move φ e)) ..

variable (h : Seed s)

lemma whistle_left (x x' : U.E.atPt s) (y : Y'.atPt s) (a a' : Ink R) :
    whistle P d h (x+x') y
      ((B').l (c.fr.pt _ (U.p.pt _ x)) (c.fr.pt _ (U.p.pt _ x')) y + a + a') =
      whistle P d h x y a + whistle P d h x' y a' := by
  rw [Biext.base_l _ _ _ (twist_eq s),lower_fr,lower_fr]
  exact P.left ..

lemma whistle_right (x : U.E.atPt s) (y y' : Y'.atPt s) (a a' : Ink R) :
    whistle P d h x (y+y') ((B').r (c.fr.pt _ (U.p.pt _ x)) y y' + a + a') =
      whistle P d h x y a + whistle P d h x y' a' := by
  rw [whistle,map_add,Biext.base_r _ _ _ (twist_eq s),lower_fr]
  exact P.right ..

lemma whistle_fro (x : U.E.atPt s) (y : Y.atPt s) (a : Ink R) :
    whistle P d h x (d.fr.pt _ y) (p • a) = 0 := by
  rw [whistle,lower_fr, ← ink_fro h.char]
  exact P.zero_fro ..

lemma whistle_zero_right (x : U.E.atPt s) (a : Ink R) :
    whistle P d h x 0 a = h.dlog₁ a := by
  have he := whistle_fro P d h x 0 0
  rw [map_zero,smul_zero,whistle] at he
  rw [whistle, ← zero_add a,P.ink,he,zero_add,zero_add]
  rfl


lemma whistle_vec (z : Fin U.n → R) (y : Y'.atPt s) (a : Ink R) :
    whistle P d h (U.i _ z) y a =
      h.dlog₁ a - dotProduct (fro p h.char ∘ z) (u P d h y) :=
  P.vec ..

lemma whistle_zero_left (y : Y'.atPt s) (a : Ink R) :
    whistle P d h 0 y a = h.dlog₁ a := by
  have he := whistle_vec P d h 0 y a
  rw [map_zero, show (fro p h.char ∘ (0 : Fin U.n → R)) = 0 from
      funext fun _ => map_zero _,zero_dotProduct,sub_zero] at he
  exact he

lemma whistle_wild (x : U.E.atPt s) (y : Y'.atPt s) (a : Ink R) :
    h.C₁ (whistle P d h x y a) = dotProduct (U.pc p h.char s x) (u P d h y) := by
  apply h.fro_injective
  rw [h.C₁_apply,map_sub,fro_apply,fro_apply,fro_apply]
  have e := P.cartier _ (fro_eq s) _ h.δ_iterate_p x (d.pt (twist_eq s) y) a
  rw [h.δ_iterate,sub_sub_cancel] at e
  exact e

variable {c d} (σ : SBend (B.base c d) B c.versch d.fr)

lemma whistle_shift (x : X'.atPt s) (y : Y'.atPt s) (a : Ink R) :
    whistle P d h (vup U c s x) y (shift σ x y a) = 0 := by
  rw [shift, ← ink_fro h.char]
  exact P.zero_vtil c d σ h.char (fro_eq s) h.δ (twist_eq s) x _ a

end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
