module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Basic

-- Generalizes lemmas from Sat.Commute, adapted here.

/-! Squares of saturated maps. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.SharedCat.Sat

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C]
variable {F G H F' G' H' : T ⥤ C} {d e d' e' : T}

/-- Square. `Sq f g u v`: horizontal pair f,g; vertical pair u,v. -/
def Sq (f : Sat F G d) (g : Sat F' G' d) (u : Sat F F' e) (v : Sat G G' e) : Prop :=
  f.comp v = (u.comp g).relax (add_comm ..).le

namespace Sq
variable {f : Sat F G d} {g : Sat F' G' d} {u : Sat F F' e} {v : Sat G G' e}

lemma eq (h : Sq f g u v) : f.comp v = (u.comp g).relax (add_comm ..).le := h

lemma flip (h : Sq f g u v) : Sq u v f g := by
  rw [Sq, h.eq]; rfl

@[reassoc] lemma app (h : Sq f g u v) {x a b y}
    (xa : x+d ≤ a) (ay : a+e ≤ y) (xb : x+e ≤ b) (by' : b+d ≤ y) :
    f.app x a xa ≫ v.app a y ay = u.app x b xb ≫ g.app b y by' := by
  have xy : x+(d+e) ≤ y := (add_assoc ..).ge.trans ((add_le_add_left xa _).trans ay)
  rw [← comp_app _ _ xa ay (h := xy), h.eq, relax_app, comp_app _ _ xb by']


lemma of_app (h : ∀ x, f.app x _ le_rfl ≫ v.app _ _ (add_assoc ..).le =
    u.app x _ le_rfl ≫ g.app _ _ ((add_right_comm ..).le.trans (add_assoc ..).le)) :
    Sq f g u v := ext' h

lemma id (u : Sat F F' e) : Sq (Sat.id F) (Sat.id F') u u := by
  rw [Sq, id_comp, comp_id]; rfl

lemma comp (h : Sq f g u v)
    {j : Sat G H d'} {k : Sat G' H' d'} {w : Sat H H' e} (h' : Sq j k v w) :
    Sq (f.comp j) (g.comp k) u w := by
  have a : f.comp (v.comp k) =
      ((f.comp v).comp k).relax (add_assoc ..).le := by rw [assoc]; rfl
  rw [Sq, assoc, h'.eq, relax_comp_right, a, h.eq, relax_comp_left, assoc]
  rfl

lemma relax (h : Sq f g u v) (p : d ≤ d') :
    Sq (f.relax p) (g.relax p) u v := by
  rw [Sq, relax_comp_left, relax_comp_right, h.eq]
  rfl

lemma ofNat_iff (a : F ⟶ F') (b : G ⟶ G') :
    Sq f g (Sat.ofNat a) (Sat.ofNat b) ↔ f.append b = g.prepend a := by
  constructor
  · intro h
    refine ext fun x y p => ?_
    simpa using h.app p (add_zero y).le (add_zero x).le p
  · intro h
    apply of_app
    intro x
    have hh := congrArg (fun b => b.app x _ le_rfl) h
    rw [append_app, prepend_app] at hh
    rw [ofNat_app, ofNat_app, ← Category.assoc, hh, Category.assoc, Category.assoc, post, pre]


lemma map (h : Sq f g u v) {D : Type*} [Category* D] (B : C ⥤ D) :
    Sq (f.map B) (g.map B) (u.map B) (v.map B) :=
  of_app fun x => (B.map_comp _ _).symm.trans
    ((congrArg B.map (h.app (x := x) le_rfl (add_assoc ..).le le_rfl
      ((add_right_comm ..).le.trans (add_assoc ..).le))).trans (B.map_comp _ _))

lemma reindex {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    {k l : U} (h : Sq f g u v) (i : U ⥤ T)
    (p : ∀ x, i.obj x + d ≤ i.obj (x+k))
    (q : ∀ x, i.obj x + e ≤ i.obj (x+l)) :
    Sq (f.reindex i p) (g.reindex i p) (u.reindex i q) (v.reindex i q) :=
  of_app fun _ => h.app ..

variable [Preadditive C]

lemma zero (u : Sat F F' e) (v : Sat G G' e) (d) :
    Sq (0 : Sat F G d) 0 u v := by
  rw [Sq, zero_comp, comp_zero]; rfl

lemma add (h : Sq f g u v) {f' : Sat F G d} {g' : Sat F' G' d} (k : Sq f' g' u v) :
    Sq (f+f') (g+g') u v := by
  rw [Sq, add_comp, comp_add, h.eq, k.eq]; rfl

lemma neg (h : Sq f g u v) : Sq (-f) (-g) u v := by
  apply of_app
  intro
  rw [neg_app, neg_app, Preadditive.neg_comp, Preadditive.comp_neg]
  exact congrArg Neg.neg (h.app ..)


lemma nsmul (h : Sq f g u v) (n : ℕ) : Sq (n • f) (n • g) u v := by
  induction n with
  | zero => simpa using zero u v d
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact ih.add h

lemma zsmul (h : Sq f g u v) (n : ℤ) : Sq (n • f) (n • g) u v := by
  cases n with
  | ofNat n => simpa using h.nsmul n
  | negSucc n => simpa using (h.nsmul (n+1)).neg

lemma sum {ι : Type*} {f : ι → Sat F G d} {g : ι → Sat F' G' d} {s : Finset ι}
    (h : ∀ i ∈ s, Sq (f i) (g i) u v) :
    Sq (∑ i ∈ s, f i) (∑ i ∈ s, g i) u v := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero ..
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hj =>
      h _ (Finset.mem_insert_of_mem hj))

end Sq
end BSD.SharedCat.Sat

end OAI.NumberTheory.BirchSwinnertonDyer
