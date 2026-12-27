module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Travel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Growth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Usher
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEnd.Tower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot

/-! Automatic parameter detection in measured dramas. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat Log

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
  (M : Refinement R z p p) (n : ℕ)
  {I : Type} [Fintype I] [LinearOrder I] (B : Block z I)

local notation "A" => M.drama n

/-- In the measured absolute drama call a sheaf operator attuned
if it commutes with every slot scalar.
This entails commutation with all translations as well (`Hears.travel`).
-/
abbrev Attuned (η : End ((A).X B)) : Prop :=
  Hears (F := (A).cashier B) (M := M) (B := B) η

theorem attuned [Nontrivial I] (η : End ((A).X B)) :
    Attuned M n B η :=
  hears _

variable {M n B}
variable {η : End ((M.drama n).X B)}

open Common.Hodge _root_.MeasureTheory MeasureTheory

theorem Attuned.beam (h : Attuned M n B η) (i : I)
    (b : SimpleFunc (Phase p) (WInt p n)) (s : State p I)
    (lu : QSlot.Live ((A).mat B) [expPin p i 1] s.box.pins) :
    @Commute (End ((A).obj B s)) _ (((A).beam B η).app s)
      ((A).ush B s (TowerEnd.gamma _ lu s.tw ((M.phaseActions n B).act i b))) := by
  let a := TowerEnd.gamma _ lu s.tw ((M.phaseActions n B).act i b)
  let v := (seatΓ (onSlot (F := (A).cashier B) (X := (A).mat B) η.coeHom s.box.pins)).app s.tw
  have seat : v ≫ ((A).seat B s).hom =
      ((A).seat B s).hom ≫ (((A).beam B η).app s).hom :=
    seatΓ_under ..
  have sq : ((A).cashier B).map a ≫ v = v ≫ ((A).cashier B).map a :=
    (h i b).seatΓ_comm ..

  refine ObjectProperty.hom_ext _ ?_
  change ((A).ush B s a).hom ≫ _ = _ ≫ _
  erw [← cancel_epi ((A).seat B s).hom, (A).ush_hom_assoc, ← seat, ← Category.assoc,
    sq, Category.assoc, ← (A).ush_hom, ← Category.assoc, seat, Category.assoc]

/-- Transport commuting square along a change of comparison, testing
after the quotient arrow. -/
private lemma cross {C : Type*} [Category* C] {X X' Y Y' : C}
    {u : X ⟶ X} {u' : X' ⟶ X'} {v : Y ⟶ Y} {v' : Y' ⟶ Y'}
    {a : Y ⟶ Y} {a' : Y' ⟶ Y'}
    {q : X ⟶ Y} [Epi q] {q' : X' ⟶ Y'}
    (qu : q ≫ v = u ≫ q) (qu' : q' ≫ v' = u' ≫ q')
    {f : X ⟶ X'} {g : Y ⟶ Y'} [Mono g]
    (fu : u ≫ f = f ≫ u') (fq : q ≫ g = f ≫ q') (ga : a ≫ g = g ≫ a')
    (comm : a' ≫ v' = v' ≫ a') : a ≫ v = v ≫ a := by
  have gv : v ≫ g = g ≫ v' := by
    rw [← cancel_epi q, ← Category.assoc, qu, Category.assoc, fq, ← Category.assoc,
      fu, Category.assoc, ← qu', ← Category.assoc, ← fq, Category.assoc]
  rw [← cancel_mono g, Category.assoc, Category.assoc, gv, ga, ← Category.assoc, ga,
    Category.assoc, comm, ← Category.assoc, ← gv, Category.assoc]

private lemma above {C : Type*} [Category* C] {X X' Y Y' : C}
    (u : X' ⟶ X') (v : Y' ⟶ Y')
    (x : X ≅ X') (y : Y ≅ Y')
    (f : X ⟶ Y) (g : X' ⟶ Y')
    (sq : x.hom ≫ g = f ≫ y.hom)
    (h : u ≫ g = g ≫ v) :
    (x.hom ≫ u ≫ x.inv) ≫ f = f ≫ (y.hom ≫ v ≫ y.inv) := by
  rw [← cancel_mono y.hom]
  simp only [Category.assoc, ← sq, Iso.inv_hom_id_assoc, h, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, sq, Category.assoc]

variable {J : Type} [Fintype J] [LinearOrder J] {C : Block z J}
variable {η' : End ((M.drama n).X C)}
open QSlot Sh Absolute

private lemma regular (i : I) (k) :
    Regular ((A).mat B) (level [expPin p i 1] k) :=
  ((A).program.frame B).regular_single ((A).program.isSheaf B) _

theorem Attuned.pass {a : I ↪ J} (h : Attuned M n C η') (sub : B.Sub a C)
    (eq : ((A).pod B).code (Γmap η) = ((A).pod C).code (Γmap η')) :
    Attuned M n B η := by
  apply Hears.test
  intro i b k D _ he _
  let τ : TMap (T I p) (T J p) := Twist.inflateMap (ordinary _ R.ref) a
  let L := (A).program.grow a sub
  have cut : τ.cut (expPin p i 1) = expPin p (a i) 1 :=
    Subtype.ext (Twist.extend_unary a i _)
  obtain ⟨T', hT⟩ := L.descends (Twist.inflateMap_rays _ _ _)
    ((A).program.isSheaf B).toIsWeak ((A).program.isSheaf C).toIsWeak
    ((A).program.shoulder B).high (regular i k) (regular (a i) k)
    (by
      change ∀ _, _ ↔ _ ∈ List.map τ.cut _
      intro _
      simp only [level_singleton, List.map_cons, List.map_nil, map_nsmul, cut])
  have tower := (M.phase_grow n a sub).act i b (regular i k) (regular (a i) k)
    (.level _ _ _) (.level _ _ _) hT
  let t := (budget (((R.refining z p p).palettePlus n).mono sub.subset)).hom
  have fu :
      (seatΓ (F := (A).cashier B) (X := (A).mat B) η.coeHom).app D ≫
        sendCash t (L.app D).hom =
      sendCash t (L.app D).hom ≫
        (seatΓ (F := (A).cashier C) (X := (A).mat C) η'.coeHom).app (τ D) :=
    above _ _ _ _ _ _ (pay_step L D)
      (((A).growLink sub).match_code eq rfl)

  intro _ _ _ ht
  exact cross ht (seatΓ_onSlot_π ..) fu
    (sendCash_sq t _ _ _ _ (hT.comm D))
    (sendCash_sq t _ _ _ _ (tower.comm D))
    ((h (a i) b).seatΓ_comm ..)

/-- An operator at W extending to one measured block (normalized,
at least two axes): on any sub-block an extension is automatically
attuned, so commutes with scalar actions and translations
in the sense of `Attunes`, `Hears.travel`. There is exactly one
extension, by `Shows.back` and `Pod.unique`.
-/
theorem attuned_of_shows [Nontrivial J] {a : I ↪ J}
    (sub : B.Sub a C) (h : (A).Shows C (((A).pod B).code (Γmap η))) :
    Attuned M n B η := by
  obtain ⟨η', eq⟩ := h
  exact (attuned M n C η').pass sub (((A).pod C).decode.mp eq).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
