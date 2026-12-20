module
public import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Defs

/-!
# Comparison of pixels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Calibration

open Sheet Conservation
open scoped Quaternion

variable {T : Tower} {C : Sheet}

/-- Slice of a pixel after tensoring by spectator: more precisely a slice of
G compares with F tensored by S, with weakening of the constraint
according to the displayed inequality of **kernels** (quotient of G is
smaller). Compare on a cofinal set only. -/
structure Compare [C.Tensor] [C.Rectangle]
    (F : Pen T C) (X l r : HMat ℕ → C.Cut) (S : C.Ob)
    (G : Pen T C) (X' l' r' : HMat ℕ → C.Cut) (c : HMat ℕ)
    (D : Set (HMat ℕ)) (e : HMat ℕ → C.Arr) : Prop where
  subset : F.supp ⊆ G.supp
  shift : c.Width G.supp
  cofinal : Pen.Cofinal F.supp D
  mem {b} : b ∈ D → b ∈ F.dom ∧ b + c ∈ G.dom
  iso : (F.tensR S).IsoOn (G.slice F.supp c) e D
  cone {b} : b ∈ D → (e b).map (X b * S.full) ≤ X' (b+c)
  left {b} : b ∈ D → (e b).map (l b * S.full) = l' (b+c)
  right {b} : b ∈ D → (e b).map (r b * S.full) = r' (b+c)


/-- Rank Gram rules for the grades of F. -/
structure PixelRule [C.Linear KB] [C.Ab] [C.Tensor] [C.Rectangle] [C.Length]
    (F : Pen T C) (Y : Tests T C) (X l r : HMat ℕ → C.Cut) : Prop where
  diagonal {b i} : b ∈ F.dom → i ∈ F.supp →
    (gram F Y X l r b).diagonal i =
      rk X l r (b + HMat.diagId {i}) - rk X l r b
  quotient {b} : b ∈ F.dom → F.FlatCut (l ⊔ X) → F.FlatCut (r ⊔ X) →
    gram F Y X l r b =
      (F.quot (r ⊔ X)).gram Y Ob.rk b - (F.quot (l ⊔ X)).gram Y Ob.rk b
  compare {G X' l' r' S c D e} : Compare F X l r S G X' l' r' c D e →
    G.Fine → Pixel G X' l' r' →
    ∀ ⦃b⦄, b ∈ D → ∀ ⦃y z⦄, y ∈ F.supp → z ∈ F.supp →
    ∀ ⦃ε : ℝ⦄ ⦃q : ℍ⦄,
      deficit (gram F Y X l r b) y z q ≤ ε ^ 2 * (gram F Y X l r b).diagonal z →
      deficit (gram G Y X' l' r' (b+c)) y z q ≤ ε ^ 2 * (layer G Y l' r' (b+c)).diagonal z

class PixelService : Prop where
  rule {T : Tower} [T.Laws] {W : Coh} [W.Linear KB]
      {F : Pen T W.G} {Y : Tests T W.G} {X l r} :
    F.Fine → Y.Good → Pixel F X l r →
    PixelRule F Y X l r

end OAI.NumberTheory.BSD.RADCOM.C13.Calibration
