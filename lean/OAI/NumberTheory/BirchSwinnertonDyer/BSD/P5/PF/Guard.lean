module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic

/-!
# Section formulas for one guard
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P5.PF
open SharedCat P2

attribute [local instance] Abelian.hasFiniteBiproducts
-- keep uniform ambient instance hypotheses

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {I : Type*} [Finite I]
variable {C : Type*} [Category* C] [Abelian C] (X : Sh I T C)
variable {d e : T}

open QSlot

def Alcove (d) := (Γ X).obj d

/-- Increase. -/
@[instance_reducible] def up (h : d ≤ e) : Alcove X d ⟶ Alcove X e := (Γ X).map (homOfLE h)

/-- Evaluation at a cut. -/
@[instance_reducible] def atCut (p : Cut T) (d) : Alcove X d ⟶ Alcove (QSlot X [p]) d := (Γmap (π X [p])).app d

/-- Evaluation after increase. -/
def spread (p : Cut T) (h : d ≤ e) := up X h ≫ atCut X p _

@[reassoc] lemma up_up
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {I : Type*} [Finite I] {C : Type*} [Category* C] [Abelian C]
    (X : Sh I T C) {d e : T}
    {r} (h : d ≤ e) (j : e ≤ r) :
    up X h ≫ up X j = up X (h.trans j) :=
  ((Γ X).map_comp ..).symm

@[simp] lemma up_refl
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {I : Type*} [Finite I] {C : Type*} [Category* C] [Abelian C]
    (X : Sh I T C)
    (d) : up X (le_refl d) = 𝟙 _ :=
  (Γ X).map_id _

@[reassoc] lemma up_atCut (p : Cut T) (h : d ≤ e) :
    up X h ≫ atCut X p _ = atCut X p _ ≫ up (QSlot X [p]) h :=
  (Γmap (π X [p])).naturality _


@[reassoc] lemma up_spread (p : Cut T) {r} (h : d ≤ e) (j : e ≤ r) :
    up X h ≫ spread X p j = spread X p (h.trans j) :=
  (up_up_assoc ..)

@[reassoc] lemma spread_up (p : Cut T) {r} (h : d ≤ e) (j : e ≤ r) :
    spread X p h ≫ up (QSlot X [p]) j = spread X p (h.trans j) := by
  rw [spread, Category.assoc, ← up_atCut, up_up_assoc]
  rfl

@[simp] lemma spread_refl (p : Cut T) (d) : spread X p (le_refl d) = atCut X p _ := by
  simp [spread]

lemma up_iso
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {I : Type*} [Finite I] {C : Type*} [Category* C] [Abelian C]
    (X : Sh I T C) {d e : T}
    (h : d ≤ e) (i : IsIso (X.map (homOfLE h))) : IsIso (up X h) := by
  change IsIso ((sections I C).map (X.map _))
  infer_instance

variable {X} {p q g : Cut T}

lemma up_mono (r : Reg X p) (h : d ≤ e) (h' : e ≤ d + p.val) :
    Mono (up X h) := by
  apply r.sections.mono_map
  exact h'

lemma mono_sub (r : Reg X p) (d : T) :
    Mono (up X (sub_le_self d p.property)) := r.sections d

lemma iso_sub (i : IsIso (inc X p d)) :
    IsIso (up X (sub_le_self d p.property)) := up_iso X _ i

lemma up_zero (r : Killed X p) (h : d ≤ e) (h' : d + p.val ≤ e) :
    up X h = 0 := by
  change (sections I C).map (X.map _) = _
  rw [r.eq_zero _ h']
  exact (sections I C).map_zero _ _

variable {B : C}

lemma cut_eval_zero (h : d ≤ e) (h' : d + p.val ≤ e) :
    up X h ≫ atCut X p _ = 0 := by
  rw [up_atCut, up_zero (show Killed (QSlot X [p]) p from killed _ List.mem_cons_self) _ h', comp_zero]

variable [LinearOrder I]

lemma lift_section (r : Reg X p) (x : B ⟶ Alcove X d) (h : x ≫ atCut X p _ = 0) :
    ∃ y, y ≫ up X (show d - p.val ≤ d from sub_le_self _ p.property) = x := by
  have := r.sections d
  exact ⟨_, (r.exact_sections d).lift_f x h⟩

def Saves (X : Sh I T C) (q g : Cut T) : Prop :=
  ∀ {B d e} (x : B ⟶ Alcove X d) (h : d ≤ e) (_ : d + g.val ≤ e),
    ∃ y, y ≫ up X (sub_le_self e q.property) = x ≫ up X h

lemma Saves.single (s : Reg X q) (k : Killed (QSlot X [q]) g) : Saves X q g :=
  fun x _h h' => lift_section s _ (by
    rw [Category.assoc, up_atCut, up_zero k _ h', comp_zero, comp_zero])

omit [LinearOrder I] in
lemma Saves.add [LinearOrder I] {r f} (k : Saves X q g) (j : Saves X r f) :
    Saves X (q+r) (g+f) := by
  intro B d e x h h'
  let b := d + g.val
  have f₁ : d ≤ b := le_add_of_nonneg_right g.property
  have f₂ : b + f.val ≤ e := (add_assoc ..).le.trans h'
  have t := (le_add_of_nonneg_right f.property).trans f₂
  obtain ⟨y,hy⟩ := k x f₁ le_rfl
  obtain ⟨z,hz⟩ := j y (sub_le_sub t (le_refl q.val)) (by rw [sub_add_eq_add_sub]; gcongr)
  have eq : e - q.val - r.val = e - (q+r).val := sub_sub ..
  refine ⟨z ≫ up X eq.le,?_⟩
  trans y ≫ up X ((sub_le_self b q.property).trans t)
  · simpa only [Category.assoc,up_up] using congrArg (· ≫ up X (sub_le_self e q.property)) hz
  · simpa only [Category.assoc,up_up] using congrArg (· ≫ up X t) hy

/-- Lift a projection, retaining a center fee in the output. -/
lemma lift_guard (r : Reg X p) (k : Saves (QSlot X [p]) q g)
    (x : B ⟶ Alcove X d) (h : d ≤ e) (h' : d + g.val ≤ e)
    (a : IsIso (atCut X p (e - q.val))) :
    ∃ y z,
      y ≫ up X (sub_le_self e q.property) +
      z ≫ up X (sub_le_self e p.property) = x ≫ up X h := by
  let hq : e - q.val ≤ e := sub_le_self _ q.property
  obtain ⟨b,hb⟩ := k (x ≫ atCut X p _) h h'
  rw [Category.assoc] at hb
  let y := b ≫ inv (atCut X p (e - q.val))
  have yb : y ≫ atCut X p _ = b := by simp [y]
  obtain ⟨z,hz⟩ := lift_section r (x ≫ up X h - y ≫ up X hq) (by
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, up_atCut, up_atCut,
      ← Category.assoc y, yb, hb, sub_self])
  exact ⟨y,z,(congrArg (_ + ·) hz).trans (add_sub_cancel ..)⟩

lemma images_disjoint {d : T}
    (r : Reg X p)
    (m : Mono (up (QSlot X [p]) (sub_le_self d q.property)))
    (w : IsZero (Alcove X (d - q.val - p.val)))
    (x : B ⟶ Alcove X (d - p.val)) (y : B ⟶ Alcove X (d - q.val))
    (h : x ≫ up X (sub_le_self d p.property) = y ≫ up X (sub_le_self d q.property)) :
    y = 0 := by
  have eq := congrArg (· ≫ atCut X p d) h.symm
  rw [Category.assoc x, cut_eval_zero _ (sub_add_cancel ..).le, comp_zero,
      Category.assoc, up_atCut, ← Category.assoc] at eq
  obtain ⟨z,hz⟩ := lift_section r y (by
    rw [← cancel_mono (up (QSlot X [p]) (sub_le_self d q.property)),eq,zero_comp])
  rw [← hz, w.eq_of_tgt z 0, zero_comp]

end BSD.P5.PF

end OAI.NumberTheory.BirchSwinnertonDyer
