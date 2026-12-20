module

public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.OverX
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.DeckDefs
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Pad
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Const

/-! # Fields of definition and width operations

Unconditional functoriality under Galois action follows from the
raw definitions of width lines and from uniqueness of rigidified
isomorphisms.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM

open CategoryTheory AG AG.Space

namespace AG

variable {X Y : Space KB} [X.GalStable] [Y.GalStable]
variable (σ : Gal(KB/ℚ))

@[simp]
lemma Space.Hom.addOrderOf_twist [Space.Group Y] [Y.GalStableGroup] (f : X ⟶ Y) :
    addOrderOf (f.twist σ) = addOrderOf f :=
  addOrderOf_injective (twistAdd σ)
    (Function.LeftInverse.injective (g := twist σ⁻¹) (twist_inv_twist σ)) f

lemma Line.twist_shift [Space.Group X] [X.GalStableGroup] [X.ProperConnected]
    (L M : Line X) (t : pt KB ⟶ X) (s : X.Fn) :
    X.twist σ (L.shift M t s) =
      (twist σ L).shift (twist σ M) (t.twist σ) (X.twist σ s) := by
  simp only [shift_def', map_mul, twist_comap, twist_canon, Hom.twist_translate,
    map_sub, Hom.twist_zero]

end AG

namespace Curve

variable (E : Curve) (σ : Gal(KB/ℚ)) {F : NF}

lemma twist_thetaDeck (n : ℕ) (t : pt KB ⟶ E.X KB) (s : (E.X KB).Fn) :
    (E.X KB).twist σ (E.thetaDeck n t s) =
      E.thetaDeck n (t.twist σ) ((E.X KB).twist σ s) := by
  simp only [thetaDeck, Line.twist_shift, Line.twist_pull, map_nsmul,
    twist_theta, Hom.twist_nsmul, Hom.twist_id, Hom.addOrderOf_twist]

lemma over_thetaDeck (n : ℕ) {t : pt KB ⟶ E.X KB} {s : (E.X KB).Fn}
    (ht : t.Over F) (hs : s.Over F) :
    (E.thetaDeck n t s).Over F :=
  fun _ h => by rw [twist_thetaDeck, ht _ h, hs _ h]

variable (I : OptI KB) {ι κ : Type} (a : Color) (c : ι → Color) (d : κ → Color)

lemma twist_pad (f : κ → ι) :
    (E.pad KB c f).twist σ = E.pad KB c f :=
  E.base_pad c f σ.toRingHom

lemma over_pad (f : κ → ι) : (E.pad KB c f).Over F :=
  fun _ _ => E.twist_pad ..

lemma twist_lin (B : QMat ι κ) :
    (E.lin I c d B).twist σ = E.lin (I.map σ.toRingHom) c d B :=
  E.base_lin I c d B σ.toRingHom

lemma twist_row (v : QRow ι) :
    (E.row I a c v).twist σ = E.row (I.map σ.toRingHom) a c v :=
  E.base_row I a c v σ.toRingHom

lemma twist_width (W : HMat ι) :
    Line.twist σ (E.width I c W) = E.width (I.map σ.toRingHom) c W :=
  E.base_width I c W σ.toRingHom

lemma twist_widthPull (W : HMat ι) (B : QMat ι κ) (s : (E.powX KB c).Fn) :
    (E.powX KB d).twist σ (E.widthPull I c d W B s) =
      E.widthPull (I.map σ.toRingHom) c d W B ((E.powX KB c).twist σ s) := by
  simp only [widthPull, Line.twist_cpull, twist_width, twist_lin, Hom.twist_zero]

lemma twist_widthPullN (W : HMat ι) (n : ℕ) (s : (E.powX KB c).Fn) :
    (E.powX KB c).twist σ (E.widthPullN I c W n s) =
      E.widthPullN (I.map σ.toRingHom) c W n ((E.powX KB c).twist σ s) := by
  simp only [widthPullN, Line.twist_cpull, twist_width, Hom.twist_nsmul,
    Hom.twist_id, Hom.twist_zero]

lemma twist_deck (W : HMat ι) (t : pt KB ⟶ E.powX KB c) (s : (E.powX KB c).Fn) :
    (E.powX KB c).twist σ (E.deck I c W t s) =
      E.deck (I.map σ.toRingHom) c W (t.twist σ) ((E.powX KB c).twist σ s) := by
  simp only [deck, Line.twist_shift, Line.twist_pull, twist_width, Hom.twist_nsmul,
    Hom.twist_id, Hom.addOrderOf_twist]

variable (hi : I.isSome → iField ≤ F)
include hi

lemma over_lin (B : QMat ι κ) : (E.lin I c d B).Over F :=
  fun _ h => by rw [twist_lin, I.map_gal hi h]

lemma over_row (v : QRow ι) : (E.row I a c v).Over F :=
  fun _ h => by rw [twist_row, I.map_gal hi h]

lemma over_width (W : HMat ι) : (E.width I c W).Over F :=
  fun _ h => by rw [twist_width, I.map_gal hi h]

variable (W : HMat ι) {s : (E.powX KB c).Fn}

lemma over_widthPull (B : QMat ι κ) (hs : s.Over F) :
    (E.widthPull I c d W B s).Over F :=
  fun _ h => by rw [twist_widthPull, I.map_gal hi h, hs _ h]

lemma over_widthPullN (n : ℕ) (hs : s.Over F) :
    (E.widthPullN I c W n s).Over F :=
  fun _ h => by rw [twist_widthPullN, I.map_gal hi h, hs _ h]

lemma over_deck {t : pt KB ⟶ E.powX KB c} (ht : t.Over F) (hs : s.Over F) :
    (E.deck I c W t s).Over F :=
  fun _ h => by rw [twist_deck, I.map_gal hi h, ht _ h, hs _ h]

end Curve
end OAI.NumberTheory.BSD.RADCOM
