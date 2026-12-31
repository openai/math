module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Shed.StockEra
public import OAI.NumberTheory.Langlands.LatticeModifications.WageMoor
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous

/-!
Actual physical shed and station capsule.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Shed

open CategoryTheory.Langlands

open LatticeModifications Supply EN Lab
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {K : LabelKit} {R : RateAtlas K}

variable [GenericKit.{0}]
variable [VelocityKit.{0}]

section
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [SemTensor C] [TailTensor C]

def actual (s : Vocalist R p C) (t : Terrain l y) : Shed l y R s.rep where
  t := t
  Pose := t.venue.Pose
  restrict h x := x.restrict h
  Allows := t.Allows
  Moored n _ x := x.Moored n
  rect := s.vox.rect t

lemma actual_sound (s : Vocalist R p C) (t : Terrain l y) :
    (actual s t).Sound where
  restrict_refl _ := rfl
  allows_mono := Terrain.Allows.mono
  moor_mono := Venue.Pose.Moored.mono
  allows_restrict h _ _ hp := ⟨hp.1.restrict h, hp.2⟩
  moor_restrict h _ hx := Venue.Pose.Moored.restrict hx h
  rect_restrict h x w hw :=
    t.rect_restrict _ w x h fun _ hi =>
      hw (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem Prod.fst hi))
  rect_merge h _ x := s.vox.panelCut_merge _ _ _ _ x h

end

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
variable [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]

variable (s : ∀ i, Vocalist R p (C i)) (T : I → Terrain l y)
variable (t : Terrain l y) (z : I → Badge → ℕ) (A : Badges)

lemma cap_actual (q : Gears) :
    cap q (fun i => actual (s i) (T i)) z A =
    (Terrain.land T t z).capsule (fun i => (s i).vox) q ⊤ A := rfl

lemma tier_actual :
    tier (fun i => actual (s i) (T i)) z A = (Terrain.land T t z).Allows A := by
  funext n i v
  exact propext (t.land_allows A T z i n v).symm

lemma moor_actual :
    moor (fun i => actual (s i) (T i)) z A = (Terrain.land T t z).Quay A := by
  funext n i v
  exact propext (and_congr (t.land_allows A T z i n v).symm Iff.rfl)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Shed
