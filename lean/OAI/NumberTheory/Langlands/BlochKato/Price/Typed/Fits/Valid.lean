module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Typed.Support

/-!
# Validity from typed interpretation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Typed
open Filter
open scoped Classical

variable {O I K : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
namespace Fits

variable {C : Base O K s} {D : Panel K C.S} (R : Fits C D)

variable {X Y Z : Fmt C.S}

lemma fixed (x : D.T X) : Fixed C X (R.ink x) :=
  (R.image X _).2 ⟨x,rfl⟩

lemma slot {i a} (h : X.Holds i a) (x : D.T X) :
    R.ink (D.map (.slot h) x) = C.act i a (R.ink x) := by
  simpa using R.action (.slot h) {i} (fun j hj => Mor.slot_ne h (by simpa using hj)) x

lemma seat (v : C.V) (i a) : ∃ X, ∃ x : D.T X, R.ink x = v ∧ X.Holds i a := by
  obtain ⟨X,hx⟩ := R.total v
  obtain ⟨Y,hy,ha⟩ := ((eventually_ge_atTop X).and (Fmt.eventually_holds i a)).exists
  obtain ⟨x,e⟩ := (R.image Y v).1 (hx.mono hy)
  exact ⟨Y,x,e,ha⟩

include R

lemma natural (i a b v w) :
    C.act i ((C.S i).t a b) (C.t v w) = C.t (C.act i a v) (C.act i b w) := by
  obtain ⟨X,x,rfl,ha⟩ := R.seat v i a
  obtain ⟨Y,y,rfl,hb⟩ := R.seat w i b
  let m := (Mor.slot ha).tensor (.slot hb)
  have hs (j) (hj : j ∉ ({i} : Finset s)) : m j = (X * Y) j := by
    have : j ≠ i := by simpa using hj
    simp [m,this]
  have e := R.action m {i} hs (D.t x y)
  unfold m at e
  rw [D.nat, R.t, R.slot, R.slot, R.t,
    C.op_singleton, Mor.tensor_apply, Mor.slot_same, Mor.slot_same] at e
  exact e.symm

def Bare {S : s → Site O} (p : Finset s) (X : Fmt S) : Prop :=
  ∀ i ∉ p, X i = (S i).e

variable {p : Finset s}

lemma place {v} (hv : C.On p v) (a : C.Maps) :
    ∃ X, ∃ x : D.T X, R.ink x = v ∧ Bare p X ∧ ∀ i ∈ p, a i * X i = a i := by
  obtain ⟨Y,hy⟩ := R.total v
  obtain ⟨X,h,b⟩ := Fmt.widen Y p a
  have fx : Fixed C X v := by
    intro i
    by_cases hi : i ∈ p
    · rw [← hy i,C.act_act,(h i hi).1.1]
    · rw [b i hi]; exact hv i hi
  obtain ⟨x,e⟩ := (R.image X _).1 fx
  exact ⟨X,x,e,b,fun i hi => (h i hi).2.2⟩

lemma follow (f : Mor X Y) (x : D.T X) (a b : C.Maps)
    (h : ∀ i ∈ p, b i * f i = a i)
    (h' : ∀ i ∉ p, f i = X i) :
    C.op p a (R.ink x) = C.op p b (R.ink (D.map f x)) := by
  rw [R.action f p h', C.op_op, C.op_congr h]

lemma l (a : C.Maps) {v} (hv : C.On p v) :
    C.op p (fun i => (C.S i).L (a i)) (C.t C.u v) = C.op p a v := by
  obtain ⟨X,x,rfl,b,ha⟩ := R.place hv a
  rw [← R.u, ← R.t, R.follow (.left X) _ _ a, D.left]
  · intro i hi
    exact ((C.S i).left.fl _ _).trans (congrArg _ (ha i hi))
  · intro i hi
    simp [Mor.left,b i hi,(C.S i).Le,(C.S i).te]

lemma r (a : C.Maps) {v} (hv : C.On p v) :
    C.op p (fun i => (C.S i).Rho (a i)) (C.t v C.u) = C.op p a v := by
  obtain ⟨X,x,rfl,b,ha⟩ := R.place hv a
  rw [← R.u, ← R.t, R.follow (.right X) _ _ a, D.right]
  · intro i hi
    exact ((C.S i).right.fl _ _).trans (congrArg _ (ha i hi))
  · intro i hi
    simp [Mor.right,b i hi,(C.S i).Re,(C.S i).te]

lemma braid (a b : C.Maps) {v w} (hv : C.On p v) (hw : C.On p w) :
    C.op p (fun i => (C.S i).B (a i) (b i)) (C.t v w) =
    C.t (C.op p b w) (C.op p a v) := by
  obtain ⟨X,x,rfl,bx,ha⟩ := R.place hv a
  obtain ⟨Y,y,rfl,by',hb⟩ := R.place hw b
  rw [← R.t, R.follow (.braid X Y) _ _ (fun i => (C.S i).t (b i) (a i)),
    D.braid,R.t,C.op_nat R.natural]
  · intro i hi
    simpa [Mor.braid,ha i hi,hb i hi] using (C.S i).braid.fl (a i,b i) (X i,Y i)
  · intro i hi
    simp [Mor.braid,bx i hi,by' i hi,(C.S i).Be,(C.S i).te]

lemma valid : C.Valid where
  localize v := by
    obtain ⟨X,h⟩ := R.total v
    exact h.eventually_on.exists
  support i v := by
    obtain ⟨X,h⟩ := R.total v
    exact ⟨_,X.obj i,h i⟩
  eu i := by rw [← R.u]; exact R.fixed D.u i
  nat := R.natural
  left _ := R.l
  right _ := R.r
  braid _ := R.braid
  assoc p a b c _ _ _ hv hw hz := by
    obtain ⟨X,x,rfl,bx,ha⟩ := R.place hv a
    obtain ⟨Y,y,rfl,by',hb⟩ := R.place hw b
    obtain ⟨Z,z,rfl,bz,hc⟩ := R.place hz c
    rw [← R.t, ← R.t, R.follow (.assoc X Y Z) _ _
      (fun i => (C.S i).t (a i) ((C.S i).t (b i) (c i))),
      D.assoc,R.t,R.t,C.op_nat R.natural,C.op_nat R.natural]
    · intro i hi
      simpa [Mor.assoc,ha i hi,hb i hi,hc i hi] using (C.S i).assoc.fl (a i,b i,c i) (X i,Y i,Z i)
    · intro i hi
      simp [Mor.assoc,bx i hi,by' i hi,bz i hi,(C.S i).Ae,(C.S i).te]

end Fits

end Typed
end OAI.NumberTheory.Langlands.BlochKato.Price
