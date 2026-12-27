module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Lamp

/-! # Triangular price principle -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
open _root_.CategoryTheory CategoryTheory Limits P2 P3 P4 SharedCat Log BSD.Bound
open scoped SharedCat.Cut

section
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z X' Y' Z' : C}
  {i : X ⟶ Y} {p : Y ⟶ Z} {j : X' ⟶ Y'} {q : Y' ⟶ Z'}
  {a : X ⟶ X'} {f : Y ⟶ Y'} {b : Z ⟶ Z'}

/-- One-minus-off-diagonal formula. -/
private lemma unit_diagonal (s : ExactPair i p) (h : Y ⟶ Y)
    (l : i ≫ h = i) (r : h ≫ p = p) : IsIso h := by
  let n := h - 𝟙 _
  have e : n ≫ n = 0 :=
    s.comp_eq_zero (by simp [n,Preadditive.sub_comp,r]) (by simp [n,Preadditive.comp_sub,l])
  rw [show h = n + 𝟙 _ from (sub_add_cancel ..).symm]
  exact ⟨𝟙 _ - n,
    by simp only [Preadditive.comp_sub,Preadditive.add_comp,Category.id_comp,
      Category.comp_id,e]; abel,
    by simp only [Preadditive.sub_comp,Preadditive.comp_add,Category.id_comp,
      Category.comp_id,e]; abel⟩

private lemma triangle (s : ExactPair i p) (t : ExactPair j q)
    (l : i ≫ f = a ≫ j) (r : f ≫ q = p ≫ b)
    (hs : IsSplitEpi p) (ht : IsSplitMono j)
    (da : IsIso a) (db : IsIso b) : IsIso f := by
  let g := (retraction j ≫ inv a ≫ i) + (q ≫ inv b ≫ section_ p)
  have gl : j ≫ g = inv a ≫ i := by
    simp [g,Preadditive.comp_add,t.zero_assoc]
  have gr : g ≫ p = q ≫ inv b := by
    simp [g,Preadditive.add_comp,s.zero]
  have : IsIso (f ≫ g) := unit_diagonal s _
    (by rw [← Category.assoc,l,Category.assoc,gl]; simp)
    (by rw [Category.assoc,gr, ← Category.assoc,r]; simp)
  have : IsIso (g ≫ f) := unit_diagonal t _
    (by rw [← Category.assoc,gl,Category.assoc,l]; simp)
    (by rw [Category.assoc,r, ← Category.assoc,gr]; simp)
  have := mono_of_mono f g
  have := epi_of_epi g f
  exact isIso_of_mono_of_epi _

end

variable {α : Type} {b : Budget α}
    {P Q : Type 1} [Category.{0} P] [Category.{0} Q]
    [Preadditive P] [Preadditive Q]
    {X Y : Sh Unit (OTb b Unit) (Obj P)} (g : X ⟶ Y)

open QSlot

private lemma ladder {ps qs d e}
    (l : Step X d ps e qs) (r : Step Y d ps e qs) :
    l.arrow ≫ (Γmap (QSlot.map qs g)).app e = (Γmap (QSlot.map ps g)).app d ≫ r.arrow := by
  have : l.hom ≫ (QSlot.map qs g).app e = (QSlot.map ps g).app d ≫ r.hom := by
    rw [← cancel_epi ((π X ps).app d),← Category.assoc,← Category.assoc ((π X ps).app d)
      ((QSlot.map ps g).app d),← NatTrans.comp_app,π_map,NatTrans.comp_app,Category.assoc (g.app d),
      l.π_hom,r.π_hom]
    simp
  exact (Functor.map_comp ..).symm.trans ((congrArg (sections _ _).map this).trans (Functor.map_comp ..))

variable [HasFiniteBiproducts P] [IsIdempotentComplete P]

abbrev Spin (F : P ⥤ Q) [F.Additive] (p : Cut (OTb b Unit)) : Prop :=
  ∀ d, IsIso ((Obj.change F).map ((Γmap (QSlot.map [p] g)).app d))

attribute [local instance_reducible] seat in
lemma spin_add (F : P ⥤ Q) [F.Additive]
    {x y} (l : Lamp b X x) (r : Lamp b Y y) {p q}
    (u : Spin g F p) (v : Spin g F q) : Spin g F (p+q) := by
  intro d
  have s : Stripe (d-q) d [p] [p+q] [q] := .tail (sub_add_cancel ..) rfl
  have L := s.arrow_ses (l.regular _) (l.pin ..)
  have R := s.arrow_ses (r.regular _) (r.pin ..)
  have := L.epi
  have := Obj.splitEpi (l.pin_repr ..) (s.snd.step (F := X)).arrow
  have := R.mono
  have := Obj.splitMono (r.pin_repr ..) (r.pin_repr ..) (s.fst.step (F := Y)).arrow
  exact triangle (L.toExactPair.map _) (R.toExactPair.map _)
    (by rw [← Functor.map_comp,ladder g _ (s.fst.step),Functor.map_comp])
    (by rw [← Functor.map_comp, ← ladder g s.snd.step,Functor.map_comp])
    inferInstance inferInstance (u _) (v _)

lemma spin_mul (F : P ⥤ Q) [F.Additive]
    {x y} (l : Lamp b X x) (r : Lamp b Y y) {p}
    (h : Spin g F p) (n : ℕ) :
    Spin g F ((n+1) • p) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [add_smul, one_smul]
    exact spin_add g F l r ih h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
