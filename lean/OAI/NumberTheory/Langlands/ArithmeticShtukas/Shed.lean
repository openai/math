module

public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainMail
public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal

/-!
D year coupon stock mirrored on positive generic fiber.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open LatticeModifications Supply EN Lab
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {K : LabelKit} {R : RateAtlas K}

variable [GenericKit.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [SemTensor C] [TailTensor C]

abbrev shed_bundle (S : FieldSetup F) (R : RateAtlas K) (ρ : KitRep K (FB C)) (w : Sigils) :=
  ρ.wire (address S R w)

abbrev shed_cut (S : FieldSetup F) (R : RateAtlas K) (ρ : KitRep K (FB C)) (w : Sigils) :=
  Sb (gen C (shed_bundle S R ρ w))

def shed_merge {u v w} (h : CatWords u v w) (ρ : KitRep K (FB C))
    (x : shed_cut S R ρ u) (y : shed_cut S R ρ v) : shed_cut S R ρ w :=
  ρ.fiber.sub.act (stack.merge _ h) (ρ.fiber.sub.mul x y)

structure Shed (l : S.Scope p) (y : ℕ → S.QuakeShape) (R : RateAtlas K) (ρ : KitRep K (FB C)) where
  t : Terrain l y
  Pose : Finset ℕ → Type
  restrict {Z Z'} : Z' ⊆ Z → Pose Z → Pose Z'
  Allows (w : Sigils) (n : ℕ) {Z} : Pose Z → Prop
  Moored (n : ℕ) {Z} : Pose Z → Prop
  rect (w : Sigils) {Z} : Pose Z → shed_cut S R ρ w

namespace Shed

variable {ρ : KitRep K (FB C)} (s : Shed l y R ρ)

structure Sound : Prop where
  restrict_refl {Z} (x : s.Pose Z) : s.restrict (show Z ⊆ Z from subset_rfl) x = x
  allows_mono {w w' n n' Z} {x : s.Pose Z} :
    s.Allows w n x → w' ⊆ w → n ≤ n' → s.Allows w' n' x
  moor_mono {n n' Z} {x : s.Pose Z} : s.Moored n x → n ≤ n' → s.Moored n' x
  allows_restrict {w n Z Z'} (h : Z' ⊆ Z) (x : s.Pose Z) :
    w.forget.slots ⊆ Z' → s.Allows w n x → s.Allows w n (s.restrict h x)
  moor_restrict {n Z Z'} (h : Z' ⊆ Z) (x : s.Pose Z) :
    s.Moored n x → s.Moored n (s.restrict h x)
  rect_restrict {Z Z'} (h : Z' ⊆ Z) (x : s.Pose Z) (w : Sigils) :
    w.forget.slots ⊆ Z' → s.rect w (s.restrict h x) = s.rect w x
  rect_merge {u v w : Sigils} (h : CatWords u v w) {Z} (x : s.Pose Z) :
    shed_merge h ρ (s.rect u x) (s.rect v x) = s.rect w x

end Shed
end OAI.NumberTheory.Langlands.ArithmeticShtukas
