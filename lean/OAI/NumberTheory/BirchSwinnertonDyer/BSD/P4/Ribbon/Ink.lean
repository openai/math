module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Category
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Wide
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Impression

/-!
# Matrix profiles: detection
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon

abbrev arch (X : Ribbon) (C : Context) :=
  (X.wide C).band (.infinite ratInf)

variable {C : Context} {X Y Z : Ribbon}

/-- A band morphism with given matrix profile. -/
def BWrites (_m : X.arch C ⟶ Y.arch C) (_φ : Signal X Y) : Prop := by
  exact Imprint _m _φ

namespace BWrites

variable {m n : X.arch C ⟶ Y.arch C} {φ ψ : Signal X Y}

lemma src (h : BWrites m φ) : X.Valid C := by
  exact Imprint.src h

lemma tgt (h : BWrites m φ) : Y.Valid C := by
  exact Imprint.tgt h

lemma le (h : BWrites m φ) : X.star ≤ Y.star := by
  exact Imprint.le h

lemma congr (h : BWrites m φ)
    (e : ∀ ℓ t g, Y.star.Positive t g → φ ℓ g = ψ ℓ g) : BWrites m ψ := by
  exact Imprint.congr h e

lemma zero (hx : X.Valid C) (hy : Y.Valid C) (hxy : X.star ≤ Y.star) :
    BWrites (0 : X.arch C ⟶ Y.arch C) 0 := by
  exact Imprint.zero hx hy hxy

lemma add (h : BWrites m φ) (k : BWrites n ψ) : BWrites (m+n) (φ+ψ) := by
  exact Imprint.add h k

lemma neg (h : BWrites m φ) : BWrites (-m) (-φ) := by
  exact Imprint.neg h

lemma comp {p : Y.arch C ⟶ Z.arch C} {χ : Signal Y Z}
    (h : BWrites m φ) (k : BWrites p χ) :
    BWrites (m ≫ p) (fun ℓ g => χ ℓ g * φ ℓ g) := by
  exact Imprint.comp h k

lemma id (h : X.Valid C) : BWrites (𝟙 (X.arch C)) 1 := by
  exact Imprint.id h

lemma unique (h : BWrites m φ) (k : BWrites n φ) : m = n := by
  exact Imprint.unique h k

end BWrites

/-- A wide morphism with given matrix profile (on its arch band). -/
@[expose] def Writes (m : X.wide C ⟶ Y.wide C) (φ : Signal X Y) : Prop :=
  BWrites (m.localMap (.infinite ratInf)) φ

namespace Writes

variable {m n : X.wide C ⟶ Y.wide C} {φ ψ : Signal X Y}

lemma band (h : Writes m φ) : BWrites (m.localMap (.infinite ratInf)) φ := h

lemma src (h : Writes m φ) : X.Valid C :=
  h.band.src

lemma tgt (h : Writes m φ) : Y.Valid C :=
  h.band.tgt

lemma le (h : Writes m φ) : X.star ≤ Y.star :=
  h.band.le

lemma congr (h : Writes m φ)
    (e : ∀ ℓ t g, Y.star.Positive t g → φ ℓ g = ψ ℓ g) : Writes m ψ :=
  h.band.congr e

lemma zero (hx : X.Valid C) (hy : Y.Valid C) (hxy : X.star ≤ Y.star) :
    Writes (0 : X.wide C ⟶ Y.wide C) 0 :=
  BWrites.zero hx hy hxy

lemma add (h : Writes m φ) (k : Writes n ψ) : Writes (m+n) (φ+ψ) :=
  h.band.add k.band

lemma neg (h : Writes m φ) : Writes (-m) (-φ) :=
  h.band.neg

lemma comp {p : Y.wide C ⟶ Z.wide C} {χ : Signal Y Z}
    (h : Writes m φ) (k : Writes p χ) :
    Writes (m ≫ p) (fun ℓ g => χ ℓ g * φ ℓ g) :=
  h.band.comp k.band

lemma id (h : X.Valid C) : Writes (𝟙 (X.wide C)) 1 :=
  BWrites.id h

lemma unique (h : Writes m φ) (k : Writes n φ) : m = n :=
  Wide.Hom.ext_local m n (.infinite ratInf) (h.band.unique k.band)

end Writes

end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
