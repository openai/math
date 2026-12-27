module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Tidy

/-! Other efficient lens operations. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Tidy

open P2 Rect SharedCat Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ] [IsOrderedAddMonoid P]
variable {I : Type} {R : Type*} [Ring R]
variable {S : I → Subring R} {L : Plot R} {b : Budget I}
variable {W : ∀ i, P ⥤ RawOver (S i)} (hW : Tidy L b W)
include hW

variable {A B : I → Lens P} {p : I → P}

lemma readIso_inv (hp : WidthOK b p) (h : ∀ i, (A i).Matches (p i))
    (hw : ∀ i, mass (p i) = mass (A i).depth) :
    L.GoodOver b (fun i => (Lens.readIso (hW.binary i) (h i) (hw i)).inv) := by
  have ha : WidthOK b (fun i => (A i).top) :=
    hp.of_mass_le (fun i => by rw [(A i).mass_top, hw])
  exact hW.read (A := fun i => (A i).present (p i) (hw i)) ha hp (fun i => (h i).reverse)

lemma cover_inc (hp : WidthOK b p) (h : ∀ i, (A i).Cover (B i) (p i)) :
    L.GoodOver b (fun i => (h i).inc (W i)) := by
  have le (i) : p i - (B i).depth ≤ p i := sub_le_self _ (B i).nonneg
  exact (hW.readIso_inv (hp.of_le le) (fun i => (h i).matches_piece)
    (fun i => (h i).mass_eq)).comp (hW.go hp le)

end BSD.P3.Tidy

end OAI.NumberTheory.BirchSwinnertonDyer
