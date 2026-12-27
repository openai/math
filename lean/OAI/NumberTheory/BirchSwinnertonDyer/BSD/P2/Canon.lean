module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PushSlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Change

/-!
# Comparisons for definitionally or propositionally identified base changes

These wrappers facilitate comparisons through functor identities without
relying on definitional equality of composites (which can be computationally
expensive).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.CategoryTheory CategoryTheory Limits SharedCat

universe h

namespace Obj

variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]

theorem change_congr {F G : P ⥤ Q} [F.Additive] [G.Additive] (e : F = G) :
    change F = change G := by subst G; rfl

theorem change_id : change (𝟭 P) = 𝟭 (Obj P) := by rfl

theorem change_comp (F : P ⥤ Q) (G : Q ⥤ R) [F.Additive] [G.Additive] :
    change (F ⋙ G) = change F ⋙ change G := by rfl

theorem change_square {S : Type*} [Category.{h} S] [Preadditive S]
    {F : P ⥤ Q} {G : Q ⥤ S} {H : P ⥤ R} {K : R ⥤ S}
    [F.Additive] [G.Additive] [H.Additive] [K.Additive]
    (e : F ⋙ G = H ⋙ K) :
    change F ⋙ change G = change H ⋙ change K :=
  (change_comp ..).symm.trans ((change_congr e).trans (change_comp ..))

end Obj

namespace Sh

theorem push_id_obj {I : Type*} [Finite I] [LinearOrder I]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C : Type*} [Category* C] [Abelian C]
    {F : C ⥤ C} (e : F = 𝟭 C) (X : Sh I T C) :
    (push F).obj X = X := by subst F; rfl

theorem push_comp_obj {I : Type*} [Finite I] [LinearOrder I]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E]
    {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} (e : H = F ⋙ G)
    (X : Sh I T C) :
    (push H).obj X = (push G).obj ((push F).obj X) := by subst H; rfl

end Sh

variable {I : Type*} [Finite I] [LinearOrder I]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]


namespace Sh
variable {X : Sh I T C} {Y : Sh I T D} {Z : Sh I T E}

theorem push_comp_eq {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} (e : H = F ⋙ G)
    (p : (push F).obj X = Y) (q : (push G).obj Y = Z) :
    (push H).obj X = Z := by rw [push_comp_obj e,p,q]

end Sh


attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

namespace Txn

variable {X : Sh I T C} {Y : Sh I T D} {Z : Sh I T E}
variable (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Canonical transaction given identification with a pushforward. -/
def canon (p : (Sh.push F).obj X = Y) : Txn F (TMap.id T) X Y :=
  viaPush F (eqToIso p)

/-- Canonical induced transaction on slots. -/
def canonSlot (p : (Sh.push F).obj X = Y) (ps : List (Cut T)) :
    Txn F (TMap.id T) (QSlot X ps) (QSlot Y ps) :=
  viaPush F (Sh.pushSlot F X ps ≪≫ eqToIso (congrArg (fun A => QSlot A ps) p))

variable (ps : List (Cut T))

lemma canon_refl : canon F (X := X) rfl = push F X :=
  viaPush_refl _

lemma canonSlot_refl : canonSlot F (X := X) rfl ps = pushSlot F X ps := by
  simp [canonSlot,pushSlot]

lemma canonSlot_nil (p : (Sh.push F).obj X = Y) :
    canonSlot F p [] = canon F p := by
  subst Y; rw [canonSlot_refl,canon_refl]
  exact pushSlot_nil F X

lemma natRel_canon_π (p : (Sh.push F).obj X = Y) :
    (canon F p).NatRel (canonSlot F p ps) (QSlot.π X ps) (QSlot.π Y ps) := by
  subst Y; rw [canonSlot_refl,canon_refl]
  exact natRel_push_π F X ps

omit [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
private lemma changeF_refl {J U : Type*} [Finite J] [LinearOrder J] [AddCommGroup U]
    [Preorder U] [IsOrderedAddMonoid U] {τ : TMap T U} {Y : Sh J U D}
    (S : Txn F τ X Y) :
    S.changeF (Iso.refl _) = S := by
  ext d
  exact Category.id_comp _

lemma canon_id {F : C ⥤ C} [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (e : 𝟭 C = F) :
    canon F (Sh.push_id_obj e.symm X) = (id X).changeF (eqToIso e) := by
  subst F
  simp only [eqToIso_refl,changeF_refl]
  exact viaPush_id

lemma canonSlot_id {F : C ⥤ C} [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (e : 𝟭 C = F) :
    canonSlot F (Sh.push_id_obj e.symm X) ps =
      (id (QSlot X ps)).changeF (eqToIso e) := by
  subst F
  simp only [eqToIso_refl,changeF_refl]
  exact (canonSlot_refl (𝟭 C) ps (X := X)).trans (pushSlot_id ..)

variable {F} {G : D ⥤ E} [PreservesFiniteLimits G] [PreservesFiniteColimits G]
variable {H : C ⥤ E} [PreservesFiniteLimits H] [PreservesFiniteColimits H]

lemma canon_trans (e : F ⋙ G = H)
    (p : (Sh.push F).obj X = Y) (q : (Sh.push G).obj Y = Z) :
    canon H (Sh.push_comp_eq e.symm p q) =
      ((canon F p).trans (canon G q)).changeF (eqToIso e) := by
  subst H Y Z
  simp only [eqToIso_refl,changeF_refl]
  rw [canon_refl F, canon_refl G]
  exact (canon_refl (F ⋙ G) (X := X)).trans (push_trans F G)

lemma canonSlot_trans (e : F ⋙ G = H)
    (p : (Sh.push F).obj X = Y) (q : (Sh.push G).obj Y = Z) :
    canonSlot H (Sh.push_comp_eq e.symm p q) ps =
      ((canonSlot F p ps).trans (canonSlot G q ps)).changeF (eqToIso e) := by
  subst H Y Z
  simp only [eqToIso_refl,changeF_refl]
  rw [canonSlot_refl F, canonSlot_refl G]
  exact (canonSlot_refl _ ps (X := X)).trans (pushSlot_trans F G X ps)

end Txn
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
