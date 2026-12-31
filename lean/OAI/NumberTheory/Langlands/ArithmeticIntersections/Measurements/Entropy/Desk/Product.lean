module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Invoice

/-!
# Past scheduling and simultaneous stages
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Desk

variable {lens : Unit} [Observer lens]

open Thin Filter _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal NumberField Multiset
open Real (log)
open scoped Topology

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {T : Teller V} {m : ℕ} {L M : Type}
  [Finite L] [Nonempty L] [Finite M] [Nonempty M]

abbrev Load.both (x y : Load T) : Load T where
  I := x.I ⊕ y.I
  u := Sum.elim x.u y.u
  legal := by rintro (i|i); exact x.legal i; exact y.legal i

lemma Load.both_cap (x y : Load T) : (x.both y).cap = x.cap + y.cap :=
  Fintype.sum_sum_type _

lemma Load.both_discount (x y : Load T) : (x.both y).discount = x.discount + y.discount :=
  Fintype.sum_sum_type _

variable {x y : Load T}

namespace Past

abbrev both (p : Past x m) (q : Past y m) : Past (x.both y) m where
  wire i := match i with
    | .inl i => p.wire i
    | .inr i => q.wire i
  real := by rintro (i|i); exact p.real i; exact q.real i
  early := by rintro (i|i); exact p.early i; exact q.early i

lemma split (r : Past (x.both y) m) : ∃ p q, both p q = r := by
  refine ⟨⟨fun i => r.wire (.inl i),fun i => r.real (.inl i),fun i => r.early (.inl i)⟩,
    ⟨fun i => r.wire (.inr i),fun i => r.real (.inr i),fun i => r.early (.inr i)⟩,?_⟩
  cases r; apply Past.mk.injEq .. |>.mpr; exact funext fun i => by cases i <;> rfl

lemma Complete.both {p : Past x m} (h : p.Complete) (q : Past y m)
    (empty : ∀ i, (y.u i).file.A.C → False) : (p.both q).Complete := by
  intro r k
  obtain ⟨g,e⟩ := h (fun a => r ⟨.inl a.1,a.2⟩)
    (by rintro _ _ ⟨_,l⟩; exact k _ _ (.earlier _ l))
  refine ⟨g,?_⟩
  rintro ⟨i|i,a⟩
  · rintro ⟨j|j,b⟩
    exact e ⟨i,a⟩ ⟨j,b⟩
    exact (empty j b).elim
  · exact (empty i a).elim

end Past

variable {p : Past x m} {q : Past y m}

namespace Root

abbrev both (R : Root p L) (S : Root q M) : Root (p.both q) (L × M) where
  proj := (R.proj.prodCongr S.proj).trans
    (Equiv.sumPiEquivProdPi (fun i => ((x.both y).u i).file.L)).symm
  pos := Sum.elim R.pos S.pos
  late := by rintro (i|i); exact R.late i; exact S.late i

omit [Finite L] [Nonempty L] [Finite M] [Nonempty M] in
lemma both_code (R : Root p L) (S : Root q M) :
    (R.both S).code = R.code.pull Prod.fst ⊔ S.code.pull Prod.snd := by
  unfold code
  rw [code_pull_iSup,code_pull_iSup]
  exact iSup_sum

omit [Nonempty L] [Nonempty M] in
lemma both_scene (R : Root p L) (S : Root q M) :
    (R.both S).scene = R.scene.pull Prod.fst ⊔ S.scene.pull Prod.snd := by
  funext σ
  simp only [scene,Raster.pull,Pi.sup_apply,pad_pull_iSup,pad_pull_comp]
  exact iSup_sum

end Root

variable {R : Root p L} {S : Root q M} {A : Stack V L} {B : Stack V M} {a b : ℝ}

omit [Nonempty L] [Nonempty M] in
lemma Made.both (h : Made R A a) (k : Made S B b) :
    Made (R.both S) (stacksBoth A B) (a+b) := by
  obtain ⟨s,_,_,_,i,e,l,c⟩ := h
  obtain ⟨t,_,_,_,j,f,r,d⟩ := k
  unfold Made
  rw [Load.both_discount,add_add_add_comm,Load.both_cap,Root.both_code,Root.both_scene]
  refine ⟨_,_,_,_, ((i.pull Prod.fst).reads le_sup_left).sup
    ((j.pull Prod.snd).reads le_sup_right), ?_,
    by rw [add_add_add_comm]; exact add_le_add l r, c.both d⟩
  change (plate A).pull Prod.fst ⊔ (plate B).pull Prod.snd = _
  rw [e,f]
  funext σ
  simp only [Raster.pull,Pi.sup_apply,Pad.pull_sup]
  ac_rfl

section
omit [Finite L] [Finite M] [Nonempty L] [Nonempty M]

lemma Usable.fst {U : Cast L} (h : Usable R U) :
    Usable (R.both S) (U.pull Prod.fst) := by
  intro _ k
  obtain ⟨_,i,rfl⟩ := mem_map.mp k
  exact ⟨(h _ i).1,by rw [Root.both_code]; exact (Code.pull_mono (h _ i).2 _).trans le_sup_left⟩

lemma Usable.snd {U : Cast M} (h : Usable S U) :
    Usable (R.both S) (U.pull Prod.snd) := by
  intro _ k
  obtain ⟨_,i,rfl⟩ := mem_map.mp k
  exact ⟨(h _ i).1,by rw [Root.both_code]; exact (Code.pull_mono (h _ i).2 _).trans le_sup_right⟩

end

omit [Nonempty L] [Nonempty M] in
lemma Paid.both (h : Paid R A a) (k : Made S B b)
    (empty : ∀ i, (y.u i).file.A.C → False) :
    Paid (R.both S) (stacksBoth A B) (a+b) :=
  ⟨h.made.both k,h.complete.both q empty⟩

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
