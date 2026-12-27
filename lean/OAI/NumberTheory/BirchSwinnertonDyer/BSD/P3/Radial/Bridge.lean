module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Grade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Display

/-!
# Bounded elements in a regular graded category model
-/

@[expose] public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Radial
open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits
open SharedCat FM Filter
open scoped ENNReal
open scoped Classical

variable {C : Type u} [Category.{v} C] [Abelian C] {L X : C}
variable {ι : Type}

namespace Cuts
variable (S : Cuts ι L)

/-- Additive group of elements supported in some bounded zone. -/
def short : AddSubgroup (El L) where
  carrier := {u | S.Bdd u}
  add_mem' := Bdd.add
  neg_mem' := Bdd.neg
  zero_mem' := S.bdd_zero

def onShort (m : L ⟶ L) (h : ∀ u, S.Bdd u → S.Bdd (ap m u)) : Op S.short where
  toFun x := ⟨_, h _ x.property⟩
  map_zero' := Subtype.ext (map_zero (ap m))
  map_add' _ _ := Subtype.ext (map_add (ap m) _ _)

lemma val_onShort (m h x) :
    (S.onShort m h x).val = ap m x.val := rfl

lemma short_injective {n : ℕ} (i : IsIso (n • 𝟙 L)) :
    Function.Injective (fun x : S.short => n • x) := by
  intro x y h
  apply Subtype.ext
  have a : (n:ℤ) • x.val = (n:ℤ) • y.val := by simpa using congrArg Subtype.val h
  have b : ap (n • 𝟙 L) x.val = ap (n • 𝟙 L) y.val := by
    rw [← natCast_zsmul, Rack.ap_z, Rack.ap_z, ap_id, ap_id]
    exact a
  simpa only [← ap_comp, IsIso.hom_inv_id, ap_id] using congrArg (ap (inv (n • 𝟙 L))) b

end Cuts

namespace Steps

variable [Fintype ι] [LengthInf C]
variable (R : Steps ι L) (hr : R.Regular) (g : R.Graded)

/-- On the bounded elements. -/
def garden (hr : R.Regular) (g : R.Graded) : Bed ι R.short where
  P s := R.onShort (R.P s) fun _ b => b.cut _
  W e I := R.onShort (R.W e I) fun _ b => g.bdd e I b
  top x := Subtype.ext (by rw [Cuts.val_onShort, R.top, ap_id])
  compl s x := Subtype.ext (R.ap_compl ..)
  comp s t x := Subtype.ext (by
    simp only [Cuts.val_onShort, ← ap_comp, R.comp]; rw [inf_comm])
  bounded x := by
    obtain ⟨s, b, h⟩ := x.property
    exact ⟨s, b, Subtype.ext (R.zone.mp h)⟩
  proj _ _ _ := Subtype.ext (by simp only [Cuts.val_onShort, ← ap_comp, R.proj])
  incl _ _ _ := Subtype.ext (by simp only [Cuts.val_onShort, ← ap_comp, R.incl])
  shrink _ _ _ _ h k _ := Subtype.ext (by
    simp only [Cuts.val_onShort, ← ap_comp]
    rw [R.shrink _ _ _ _ h k])
  leaf _ _ _ _ h _ := Subtype.ext (by
    simp only [Cuts.val_onShort, ← ap_comp, Category.assoc]
    rw [R.leaf _ _ _ _ h])
  triangle _ _ _ _ _ _ a b c w _ := Subtype.ext (by
    simp only [Cuts.val_onShort, ← ap_comp, Category.assoc]
    rw [R.triangle _ _ _ _ _ _ a b c w])
  level _ _ _ h _ x := Subtype.ext (g.level hr _ _ h x.property _)

def display : (R.garden hr g).Display R.toCuts where
  showIn := R.short.subtype
  inj := Subtype.val_injective
  cut _ _ := rfl
  fill b u := ⟨⟨_, R.bdd_cut b u⟩, rfl⟩
  fin b := hr.lt_top _ b
  wr e I := ⟨R.W e I, fun _ => rfl⟩

lemma garden_p (s x) :
    ((R.garden hr g).P s x).val = ap (R.P s) x.val := rfl

lemma garden_w (e I x) :
    ((R.garden hr g).W e I x).val = ap (R.W e I) x.val := rfl

universe v' u'
variable {D : Type u'} [Category.{v'} D] [Abelian D] [LengthInf D]

/-- Graded radial system from filtering. -/
def bed (A : Lens C D) (hr : R.Regular) :=
  (R.grade A).garden (R.grade_regular A hr) (R.grade_graded A)

def screen (A : Lens C D) (hr : R.Regular) :
    (R.bed A hr).Display (R.toCuts.grade A) :=
  (R.grade A).display (R.grade_regular A hr) (R.grade_graded A)

lemma screen_wr (A : Lens C D) (e I) :
    (R.screen A hr).Draws (R.diag A (R.W e I)) ((R.bed A hr).W e I) := fun _ => rfl

end Steps

end BSD.P3.Radial

/-!
# Fine grading commutes with finite powers
-/

namespace BSD.P3.Radial
open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits
open SharedCat FM Filter
open scoped ENNReal
open scoped Classical

namespace Rack

variable {C : Type u} [Category.{v} C] [Abelian C] {L X : C}
variable {κ : Type} [Fintype κ]
variable {ι : Type} [Fintype ι]
variable (r : Rack κ L X) (S : Cuts ι L)

lemma pinch_dia (l m) :
    (r.cuts S).pinch l (r.dia m) = r.dia (S.pinch l m) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [Cuts.pinch, Cuts.pinch, ih, Cuts.pinchOne, Cuts.pinchOne, cuts_P, cuts_P,
      dia_add, dia_comp, dia_comp]

lemma pinch_action (l M) :
    (r.cuts S).pinch l (r.action M) = r.action M := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [Cuts.pinch, ih]
    exact (r.cuts S).pinchOne_fixed _ (r.commute ..).symm

universe v' u'
variable {D : Type u'} [Category.{v'} D] [Abelian D] [LengthInf D]
variable [LengthInf C] (A : Lens C D)

def lift : Rack κ (A.obj L) (A.obj X) where
  get i := A.lift (r.get i)
  set i := A.lift (r.set i)
  self i := by rw [← A.lift_comp, r.self, A.lift_id]
  off h := by rw [← A.lift_comp, r.off h, map_zero]
  all := by simp only [← A.lift_comp, ← map_sum, r.all, A.lift_id]

lemma lift_get (i) : (r.lift A).get i = A.lift (r.get i) := rfl

lemma lift_set (i) : (r.lift A).set i = A.lift (r.set i) := rfl

lemma lift_action (M) :
    A.lift (r.action M) = (r.lift A).action M := by
  simp only [action, lift_get, lift_set, map_sum, A.lift_comp, map_zsmul]

lemma glass_dia (m) :
    A.glass (fun i => r.dia (m i)) = (r.lift A).dia (A.glass m) := by
  simp only [dia, lift_get, lift_set]
  change _ = ∑ j, A.glass (fun _ => r.get j) ≫ A.glass m ≫ A.glass (fun _ => r.set j)
  simp only [← A.comp, ← map_sum]
  apply congrArg
  funext i
  rw [Finset.sum_apply]

lemma diag_dia (m) :
    (r.cuts S).diag A (r.dia m) = (r.lift A).dia (S.diag A m) := by
  simp only [Cuts.diag, pinch_dia, glass_dia]

lemma diag_action (M) :
    (r.cuts S).diag A (r.action M) = (r.lift A).action M := by
  rw [← lift_action]
  simp only [Cuts.diag, pinch_action]
  rfl

lemma cuts_grade (s) :
    ((r.cuts S).grade A).P s = ((r.lift A).cuts (S.grade A)).P s := by
  rw [← Cuts.diag_P, cuts_P, diag_dia, Cuts.diag_P]
  rfl

end Rack
end BSD.P3.Radial

end OAI.NumberTheory.BirchSwinnertonDyer
