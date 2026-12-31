module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
public import OAI.NumberTheory.Langlands.TransformationBasic
public import OAI.NumberTheory.Langlands.AF.AFDefs

/-! # Panels, buses and tours -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cadence

open ArithmeticIntersections Arith
open scoped Ac

/-! ## Panels for coherence of tensor actions -/

section

variable {R S T : Arith}

abbrev Wire {R : Arith} (A B : R.B) := RelA (R.gen A) (R.gen B)
abbrev fork (A B C : R.B) := Mor (A ⊗ₒ B) C

def traceWire {A B : R.B} (f : Mor A B) : Wire A B := (R.gen.map f).asRel

structure Bus (R S : Arith) where
  F : TFun R.B S.B
  step (A B : R.B) : Wire A B → Wire (F A) (F B)
  graph {A B} (f : Mor A B) : step _ _ (traceWire f) = traceWire (F.map f)

namespace Bus

def id (R : Arith) : Bus R R where
  F := .id _
  step _ _ r := r
  graph _ := rfl

def seq (m : Bus R S) (n : Bus S T) : Bus R T where
  F := m.F.seq n.F
  step A B r := n.step _ _ (m.step _ _ r)
  graph f := by rw [m.graph, n.graph]; rfl

def join (m : Bus R S) (A B C : R.B) (f : fork A B C) :
    fork (m.F A) (m.F B) (m.F C) :=
  (m.F.mul ..).hom ≫ₐ m.F.map f

structure Link (m n : Bus R S) where
  iso : TI m.F n.F
  across (A B) (r : Wire A B) :
    m.step A B r ≫ᵣ traceWire (iso.app B).hom =
      traceWire (iso.app A).hom ≫ᵣ n.step A B r

lemma id_join (A B C : R.B) (f : fork A B C) :
    (id R).join A B C f = f := Mor.aid_seq f

lemma seq_join (m : Bus R S) (n : Bus S T) (A B C : R.B) (f : fork A B C) :
    (m.seq n).join A B C f = n.join _ _ _ (m.join A B C f) := by
  change ((n.F.mul ..).hom ≫ₐ n.F.map (m.F.mul ..).hom) ≫ₐ n.F.map (m.F.map f) = _
  rw [Mor.seq_assoc, ← n.F.map_seq]
  rfl

end Bus

variable {I : Type}

/-- Between a family of categories and a single category. Think of tickets
as presentations; we stock compatibility predicates for generic relations
and binary tensor arrows. These suffice to recognize tensor isomorphism.
We use both panels coming directly from arithmetic limits, and stacked
panels from iterated limits. -/
structure Panel (R : I → Arith) (T : Arith) where
  ticket (A : ∀ i, (R i).B) (X : T.B) : Type
  rel {A X B Y} : ticket A X → ticket B Y →
    (∀ i, Wire (A i) (B i)) → Wire X Y → Prop
  pair {A X B Y C Z} : ticket A X → ticket B Y → ticket C Z →
    (∀ i, fork (A i) (B i) (C i)) → fork X Y Z → Prop

section
variable {R S : I → Arith} {T T' : Arith}

structure Panel.Full (p : Panel R T) : Prop where
  cover (X) : ∃ A, Nonempty (p.ticket A X)
  lift {A X B Y} (x : p.ticket A X) (y : p.ticket B Y) (r) : ∃ s, p.rel x y s r
  tensor {A X B Y} (x : p.ticket A X) (y : p.ticket B Y) :
    ∃ z : p.ticket (fun i => A i ⊗ₒ B i) (X ⊗ₒ Y), p.pair x y z (fun _ => aid _) (aid _)

/-- A compatible family and single bus. -/
structure Tour (p : Panel R T) (q : Panel S T')
    (m : ∀ i, Bus (R i) (S i)) (n : Bus T T') where
  ride {A X} : p.ticket A X → q.ticket (fun i => (m i).F (A i)) (n.F X)
  rel {A X B Y} {x : p.ticket A X} {y : p.ticket B Y} {r s} (h : p.rel x y r s) :
    q.rel (ride x) (ride y) (fun i => (m i).step _ _ (r i)) (n.step _ _ s)
  pair {A X B Y C Z} {x : p.ticket A X} {y : p.ticket B Y} {z : p.ticket C Z}
      {f g} (h : p.pair x y z f g) :
    q.pair (ride x) (ride y) (ride z) (fun i => (m i).join _ _ _ (f i)) (n.join _ _ _ g)

def Tour.id (p : Panel R T) : Tour p p (fun _ => .id _) (.id _) where
  ride x := x
  rel h := h
  pair h := by
    simp only [Bus.id_join]
    exact h

def Tour.seq {W : I → Arith} {T'' : Arith}
    {p : Panel R T} {q : Panel S T'} {r : Panel W T''}
    {m m' n n'} (t : Tour p q m m') (u : Tour q r n n') :
    Tour p r (fun i => (m i).seq (n i)) (m'.seq n') where
  ride x := u.ride (t.ride x)
  rel h := u.rel (t.rel h)
  pair h := by
    simp only [Bus.seq_join]
    exact u.pair (t.pair h)

end

end

/-! ## Stacking panels -/

section

variable {I : Type} {J : I → Type}

abbrev rows {α : Type*} (f : ∀ i, J i → α) (ij : Σ i, J i) := f ij.1 ij.2

variable {R S : ∀ i, J i → Arith} {T T' : I → Arith} {V V' : Arith}
variable (p : ∀ i, Panel (R i) (T i)) (k : Panel T V)
variable (q : ∀ i, Panel (S i) (T' i)) (l : Panel T' V')

structure DoubleTicket (A : ∀ ij, (rows R ij).B) (X : V.B) where
  middle : ∀ i, (T i).B
  inr (i) : (p i).ticket (fun j => A ⟨i,j⟩) (middle i)
  outer : k.ticket middle X

def stack : Panel (rows R) V where
  ticket := DoubleTicket p k
  rel x y r s :=
    ∃ t, (∀ i, (p i).rel (x.inr i) (y.inr i) (fun j => r ⟨i,j⟩) (t i)) ∧
      k.rel x.outer y.outer t s
  pair x y z f g :=
    ∃ h, (∀ i, (p i).pair (x.inr i) (y.inr i) (z.inr i) (fun j => f ⟨i,j⟩) (h i)) ∧
      k.pair x.outer y.outer z.outer h g

lemma full_stack (hp : ∀ i, (p i).Full) (hk : k.Full) :
    (stack p k).Full where
  cover X := by
    obtain ⟨B,y⟩ := hk.cover X
    choose A x using fun i => (hp i).cover (B i)
    exact ⟨fun ij => A _ _, ⟨⟨B,fun i => (x i).some,y.some⟩⟩⟩
  lift x y s := by
    obtain ⟨t,k⟩ := hk.lift x.outer y.outer s
    choose r g using fun i => (hp i).lift (x.inr i) (y.inr i) (t i)
    exact ⟨fun ij => r _ _, t,g,k⟩
  tensor x y := by
    obtain ⟨w,k⟩ := hk.tensor x.outer y.outer
    choose z g using fun i => (hp i).tensor (x.inr i) (y.inr i)
    exact ⟨⟨_,z,w⟩,_,g,k⟩

variable {p k q l}

def stackTour {a : ∀ i j, Bus (R i j) (S i j)} {b : ∀ i, Bus (T i) (T' i)}
    {c : Bus V V'}
    (r : ∀ i, Tour (p i) (q i) (a i) (b i))
    (s : Tour k l b c) :
    Tour (stack p k) (stack q l) (fun ij => a ij.1 ij.2) c where
  ride x :=
    ⟨_, fun i => (r i).ride (x.inr i), s.ride x.outer⟩
  rel h :=
    let ⟨_,u,v⟩ := h
    ⟨_, fun i => (r i).rel (u i), s.rel v⟩
  pair h :=
    let ⟨_,u,v⟩ := h
    ⟨_, fun i => (r i).pair (u i), s.pair v⟩

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Cadence
