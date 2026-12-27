module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic

/-! Commuting saturated operators. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat

open CategoryTheory Limits

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C]
variable {F : T ⥤ C} {d e d' e' : T}

/-- Exact commutation, without enlarging either operator's fee. -/
def Commutes (f : Sat F F d) (g : Sat F F e) : Prop :=
  f.comp g = (g.comp f).relax (add_comm ..).le

namespace Commutes

variable {f : Sat F F d} {g : Sat F F e}

lemma eq (h : f.Commutes g) : f.comp g = (g.comp f).relax (add_comm ..).le := h

lemma refl (f : Sat F F d) : f.Commutes f := rfl

lemma symm (h : f.Commutes g) : g.Commutes f := by
  rw [Commutes, h.eq]; rfl

lemma id_right (f : Sat F F d) : f.Commutes (Sat.id F) := by
  rw [Commutes, id_comp, comp_id]; rfl

lemma id_left (f : Sat F F d) : (Sat.id F).Commutes f :=
  (id_right f).symm

lemma relax (h : f.Commutes g) (p : d ≤ d') (q : e ≤ e') :
    (f.relax p).Commutes (g.relax q) := by
  rw [Commutes, relax_comp, relax_comp, h.eq]; rfl

lemma comp_left (h : f.Commutes g) {f' : Sat F F d'} (k : f'.Commutes g) :
    (f.comp f').Commutes g := by
  have a : f.comp (g.comp f') =
      ((f.comp g).comp f').relax (add_assoc ..).le := by rw [assoc]; rfl
  rw [Commutes, assoc, k.eq, relax_comp_right, a, h.eq, relax_comp_left, assoc]
  rfl

lemma comp_right (h : f.Commutes g) {g' : Sat F F e'} (k : f.Commutes g') :
    f.Commutes (g.comp g') :=
  (h.symm.comp_left k.symm).symm

@[reassoc]
lemma app (h : f.Commutes g) {x a b y : T}
    (xa : x+d ≤ a) (ay : a+e ≤ y) (xb : x+e ≤ b) (by' : b+d ≤ y) :
    f.app x a xa ≫ g.app a y ay = g.app x b xb ≫ f.app b y by' := by
  have xy : x+(d+e) ≤ y :=
    (add_assoc ..).ge.trans ((add_le_add_left xa e).trans ay)
  rw [← comp_app _ _ xa ay (h := xy), h.eq, relax_app, comp_app _ _ xb by']

lemma of_app (h : ∀ x, f.app x _ le_rfl ≫ g.app _ _ (add_assoc ..).le =
    g.app x _ le_rfl ≫ f.app _ _ ((add_right_comm ..).le.trans (add_assoc ..).le)) :
    f.Commutes g := ext' h

lemma ofNat_iff (a : F ⟶ F) :
    f.Commutes (Sat.ofNat a) ↔ f.append a = f.prepend a := by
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

set_option backward.isDefEq.respectTransparency false in
lemma map (h : f.Commutes g) {D : Type*} [Category* D] (B : C ⥤ D) :
    (f.map B).Commutes (g.map B) := of_app fun _ => by
  simp only [map_app, ← B.map_comp]
  exact congrArg B.map (h.app ..)

lemma qslot [HasZeroMorphisms C] [HasCokernels C]
    (h : f.Commutes g) (ps : List (Cut T)) :
    (f.qslot ps).Commutes (g.qslot ps) := by
  apply of_app
  intro x
  rw [← cancel_epi ((QSlot.π F ps).app x), π_qslot_assoc, π_qslot, π_qslot_assoc, π_qslot]
  exact h.app_assoc ..

lemma reindex {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    {c k : U} (h : f.Commutes g) (i : U ⥤ T)
    (p : ∀ x, i.obj x + d ≤ i.obj (x+c))
    (q : ∀ x, i.obj x + e ≤ i.obj (x+k)) :
    (f.reindex i p).Commutes (g.reindex i q) :=
  of_app fun _ => h.app ..

variable [Preadditive C]

lemma motion [IsDirectedOrder T] (h : f.Commutes g) :
    Commute f.motion g.motion := by
  exact (by simpa using congrArg Sat.motion h.eq :
    g.motion * f.motion = f.motion * g.motion).symm

lemma of_motion [IsDirectedOrder T] [Monic F] (h : Commute f.motion g.motion) :
    f.Commutes g :=
  motion_injective (by simp; exact h.symm.eq)

lemma transfer {U D : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    [Category* D] [Preadditive D] {τ : T → U} {G : U ⥤ D}
    (h : f.Commutes g) (Φ : Transfer τ F G) (le : τ (d+e) ≤ τ d + τ e) :
    (Φ.app f).Commutes (Φ.app g) := by
  have k := congrArg Φ.app h.eq
  rw [Φ.app_comp, Φ.app_relax, Φ.app_comp] at k
  exact congrArg (fun a => a.relax le) k

lemma zero_left (g : Sat F F e) :
    (0 : Sat F F d).Commutes g := by
  rw [Commutes, zero_comp, comp_zero]; rfl

lemma add_left {f' : Sat F F d} (h : f.Commutes g) (k : f'.Commutes g) :
    (f+f').Commutes g := by
  rw [Commutes, add_comp, comp_add, h.eq, k.eq]; rfl

lemma neg_left (h : f.Commutes g) : (-f).Commutes g := by
  apply of_app
  intro
  rw [neg_app, neg_app, Preadditive.neg_comp, Preadditive.comp_neg]
  exact congrArg Neg.neg (h.app ..)

lemma sub_left {f' : Sat F F d} (h : f.Commutes g) (k : f'.Commutes g) :
    (f-f').Commutes g := by
  rw [sub_eq_add_neg]
  exact h.add_left k.neg_left

lemma sum_left {ι : Type*} {a : ι → Sat F F d} {s : Finset ι}
    (h : ∀ i ∈ s, (a i).Commutes g) :
    (∑ i ∈ s, a i).Commutes g := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero_left g
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add_left (ih fun _ hj =>
      h _ (Finset.mem_insert_of_mem hj))

end Commutes
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat
