module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Sat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Move

/-!
# Movements of sensor slots

`Sense.Step ps a qs b`, a word-independent movement. Heard operations
twine it; we include also a general interchange `QSlot.Step.square`
for operations which agree upon imposing all cuts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.SharedCat.QSlot

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] [Preadditive C] [Limits.HasCokernels C]
variable {F G : T ⥤ C} {a b c d e : T} {ps qs : List (Cut T)}

lemma restr_left : Restr F ps (ps ++ qs) :=
  killed_of_subset _ (List.subset_append_left ..)

lemma restr_right : Restr F qs (ps ++ qs) :=
  killed_of_subset _ (List.subset_append_right ..)

namespace Step

lemma thicken (h : Step F a ps b qs) :
    Step F a (ps ++ qs) b qs :=
  h.move.add_mem (show qs ⊆ qs from fun _ => id) (fun _ => id)

@[reassoc]
lemma square (h : Step F a ps b qs) (k : Step G c ps d qs)
    {f : Sat (QSlot F ps) (QSlot G ps) e} {g : Sat (QSlot F qs) (QSlot G qs) e}
    (z : f.descend restr_left restr_left = g.descend restr_right restr_right)
    (ac bd) :
    h.hom ≫ g.app b d bd = f.app a c ac ≫ k.hom := by
  have m := h.thicken.hom_descend k.thicken g
    restr_right restr_right (.refl _ _) (.refl _ _) bd ac
  rw [Sat.descend_self,← z] at m
  have l : Step F a ps a (ps ++ qs) := self.mpr restr_left
  have r : Step G c ps c (ps ++ qs) := self.mpr restr_left
  rw [← l.hom_trans_assoc h.thicken, m,
    l.hom_descend_assoc r f (.refl _ _) (.refl _ _) _ _ ac ac, hom_trans, Sat.descend_self]

end Step

end BSD.SharedCat.QSlot

namespace BSD.P4.Sense

open P2 SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}
    [Finite I] [LinearOrder I] (S : Sense R p I)
variable {ps qs rs : List (Cut (STw p I))} {a b c d : STw p I}

/-- Admissible movement, all words. -/
def Step (ps : List (Cut (STw p I))) (a : STw p I)
    (qs : List (Cut (STw p I))) (b : STw p I) : Prop :=
  ∀ x, QSlot.Step (S.X x) a ps b qs

/-- Sensor sections. -/
abbrev sec (x : Wrd I) (ps : List (Cut (STw p I))) (a : STw p I) :=
  (Γ (S.slot x ps)).obj a

lemma step (h : a ≤ b)
    (e : ∀ q ∈ ps, S.Killed qs (q + ⟨b-a,sub_nonneg.mpr h⟩)) :
    S.Step ps a qs b :=
  fun x => ⟨sub_nonneg.mpr h,fun q m => e q m x⟩

@[simp] lemma step_self : S.Step ps a qs a ↔ S.Restr ps qs := by
  simp only [Step,QSlot.Step.self,Restr]

lemma step_inc (h : a ≤ b) : S.Step ps a ps b :=
  fun _ => .inc h

lemma step_refl : S.Step ps a ps a :=
  S.step_inc le_rfl

variable {S}

lemma Step.trans (h : S.Step ps a qs b) (k : S.Step qs b rs c) :
    S.Step ps a rs c :=
  fun _ => (h _).trans (k _)

lemma Restr.step (h : S.Restr ps qs) (e : a ≤ b) : S.Step ps a qs b :=
  (S.step_self.mpr h).trans (S.step_inc e)

namespace Step

variable (h : S.Step ps a qs b)

include h in lemma le : a ≤ b :=
  (h 1).le

lemma kills {q} (e : S.Killed ps q) :
    S.Killed qs (q + ⟨b-a,sub_nonneg.mpr h.le⟩) :=
  fun _ => (h _).move.killed (e _)

include h in lemma append (rs) : S.Step (ps ++ rs) a (qs ++ rs) b :=
  fun _ => (h _).append rs

include h in lemma shift (e : b - a ≤ d - c) : S.Step ps c qs d :=
  fun _ => (h _).shift e

/-- Movement on chart components. -/
abbrev hom (x : Wrd I) : (S.slot x ps).obj a ⟶ (S.slot x qs).obj b :=
  (h x).hom

/-- Movement on sections. -/
abbrev sec (x : Wrd I) : S.sec x ps a ⟶ S.sec x qs b :=
  (sections I _).map (h.hom x)

variable (x : Wrd I)

lemma hom_id (h : S.Step ps a ps a) : h.hom x = 𝟙 _ := (h x).hom_id

lemma sec_id (h : S.Step ps a ps a) : h.sec x = 𝟙 _ := by
  unfold sec
  rw [hom_id,CategoryTheory.Functor.map_id]
  rfl

@[reassoc] lemma hom_comp (k : S.Step qs b rs c) :
    h.hom x ≫ k.hom x = (h.trans k).hom x := (h x).hom_trans (k x)

attribute [local instance_reducible] Γ

@[reassoc] lemma sec_comp (k : S.Step qs b rs c) :
    h.sec x ≫ k.sec x = (h.trans k).sec x := by
  unfold sec
  rw [← Functor.map_comp, hom_comp]

lemma hom_map (h : S.Step ps a ps b) :
    h.hom x = (S.slot x ps).map (homOfLE h.le) := (h x).hom_eq_map

lemma sec_map (h : S.Step ps a ps b) :
    h.sec x = (Γ (S.slot x ps)).map (homOfLE h.le) :=
  congrArg (sections I _).map (h.hom_map x)

lemma hom_res (h : S.Step ps a qs a) :
    h.hom x = (S.res x (S.step_self.mp h)).app a :=
  (h x).hom_eq_res

lemma sec_res (h : S.Step ps a qs a) :
    h.sec x = (Γmap (S.res x (S.step_self.mp h))).app a :=
  congrArg (sections I _).map (h.hom_res x)

variable {x} {y : Wrd I} {e : STw p I}

@[reassoc]
lemma square (k : S.Step ps c qs d)
    {f : Sat (S.slot x ps) (S.slot y ps) e} {g : Sat (S.slot x qs) (S.slot y qs) e}
    (z : f.descend QSlot.restr_left QSlot.restr_left =
      g.descend QSlot.restr_right QSlot.restr_right)
    (ac bd) :
    h.hom x ≫ g.app b d bd = f.app a c ac ≫ k.hom y :=
  (h x).square (k y) z ac bd

@[reassoc]
lemma square_sec (k : S.Step ps c qs d)
    {f : Sat (S.slot x ps) (S.slot y ps) e} {g : Sat (S.slot x qs) (S.slot y qs) e}
    (z : f.descend QSlot.restr_left QSlot.restr_left =
      g.descend QSlot.restr_right QSlot.restr_right)
    (ac bd) :
    h.sec x ≫ g.Γ.app b d bd = f.Γ.app a c ac ≫ k.sec y := by
  have := congrArg (sections I _).map (h.square k z ac bd)
  rw [Functor.map_comp,Functor.map_comp] at this
  exact this

variable {f : WOp x y} (u : f.Heard S ps) (q : f.Heard S qs)

include u q

lemma eval_square :
    (f.eval S ps).descend QSlot.restr_left QSlot.restr_left =
      (f.eval S qs).descend QSlot.restr_right QSlot.restr_right :=
  (u.descend (S.restr (List.subset_append_left ps qs))).trans
    (q.descend (S.restr (List.subset_append_right ps qs))).symm

@[reassoc] lemma hom_eval (k : S.Step ps c qs d) (ac bd) :
    h.hom x ≫ (f.eval S qs).app b d bd =
      (f.eval S ps).app a c ac ≫ k.hom y :=
  h.square k (eval_square u q) ac bd

@[reassoc] lemma sec_eval (k : S.Step ps c qs d) (ac bd) :
    h.sec x ≫ (f.eval S qs).Γ.app b d bd =
      (f.eval S ps).Γ.app a c ac ≫ k.sec y :=
  h.square_sec k (eval_square u q) ac bd

end Step
end BSD.P4.Sense

end OAI.NumberTheory.BirchSwinnertonDyer
