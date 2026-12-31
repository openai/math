module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mat.MatCoord
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Word

/-!
# Coordinate assignments in blocked word arrays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing

open Set
open scoped Ac

/-- Array over the product of the factor shapes carried by its word. -/
structure Layout where
  single : Tag → Mat
  ne (t) : Nonempty (Idx (single t))

namespace Layout

variable (L : Layout)

def matAt (s : Shape) (l : s.pos → Tag) : Mat :=
  s.fold Mat.one Mat.prod (L.single ∘ l)

/-- Product of factor shapes. Pairing gives Mat.prod. -/
def mat (X : Word) : Mat :=
  L.matAt X.shape X.lab

private theorem exists_idx (s : Shape) (l : s.pos → Tag) : Nonempty (Idx (L.matAt s l)) := by
  induction s with
  | one => exact ⟨()⟩
  | leaf => exact L.ne (l ())
  | pair s t p q => exact ⟨(p (l ∘ .inl)).some, (q (l ∘ .inr)).some⟩

instance (X : Word) : Nonempty (Idx (L.mat X)) := L.exists_idx ..

abbrev Label := Σ t, Idx (L.single t)

/-- Read a coordinate at a position as a tag-value pair. -/
def readAt (s : Shape) : (l : s.pos → Tag) → Idx (L.matAt s l) → s.pos → L.Label :=
  Shape.rec (fun _ _ => Empty.elim)
    (motive := fun s => (l : s.pos → Tag) → Idx (L.matAt s l) → s.pos → L.Label)
    (fun l x _ => ⟨l (), x⟩)
    (fun _ _ p q l x => Sum.elim (p (l ∘ .inl) x.1) (q (l ∘ .inr) x.2))
    s

variable {X Y Z : Word}

def read (x : Idx (L.mat X)) : X.pos → L.Label := L.readAt X.shape X.lab x

private theorem tagAt (s : Shape) (l : s.pos → Tag) (x : Idx (L.matAt s l)) (i) :
    (L.readAt s l x i).1 = l i := by
  induction s with
  | one => contradiction
  | leaf => rfl
  | pair s t p q =>
    cases i with
    | inl i => exact p (l ∘ .inl) x.1 i
    | inr i => exact q (l ∘ .inr) x.2 i

private theorem injAt (s : Shape) (l : s.pos → Tag) {x y : Idx (L.matAt s l)}
    (e : ∀ i, L.readAt s l x i = L.readAt s l y i) : x = y := by
  induction s with
  | one => rfl
  | leaf => exact eq_of_heq (Sigma.mk.inj (e ())).2
  | pair s t p q =>
      exact Prod.ext (p (l ∘ .inl) (fun i => e (.inl i))) (q (l ∘ .inr) (fun i => e (.inr i)))

private theorem surjAt (s : Shape) (l : s.pos → Tag) (v : s.pos → L.Label)
    (e : ∀ i, (v i).1 = l i) :
    ∃ x, ∀ i, L.readAt s l x i = v i := by
  induction s with
  | one => exact ⟨(), fun i => Empty.elim i⟩
  | leaf =>
    refine ⟨cast (congrArg (Idx ∘ L.single) (e ())) (v ()).2, fun _ =>
      Sigma.ext (e ()).symm (cast_heq ..)⟩
  | pair s t p q =>
    obtain ⟨x, hx⟩ := p (l ∘ .inl) (v ∘ .inl) (fun i => e (.inl i))
    obtain ⟨y, hy⟩ := q (l ∘ .inr) (v ∘ .inr) (fun i => e (.inr i))
    refine ⟨(x, y), ?_⟩
    rintro (i|i)
    · exact hx i
    · exact hy i

theorem tag (x : Idx (L.mat X)) (i) : (L.read x i).1 = X.lab i := L.tagAt ..

theorem inj {x y : Idx (L.mat X)} (e : ∀ i, L.read x i = L.read y i) : x = y :=
  L.injAt X.shape X.lab e

theorem surj (v : X.pos → L.Label) (e : ∀ i, (v i).1 = X.lab i) :
    ∃ x : Idx (L.mat X), ∀ i, L.read x i = v i :=
  L.surjAt X.shape X.lab v e

/-- A coordinate copy: hold all passive positions fixed, varying the active. -/
@[ext]
structure Copy (f : X.Ar Y) where
  run : Idx (L.mat X) → Idx (L.mat Y)
  hit (x) (i) : L.read (run x) (f i) = L.read x i
  miss (x y) (i) (h : i ∉ range f) : L.read (run x) i = L.read (run y) i

theorem exists_copy (f : X.Ar Y) (y : Idx (L.mat Y)) :
    ∃ u : L.Copy f, ∃ x, u.run x = y := by
  classical
  let v (x : Idx (L.mat X)) (i : Y.pos) :=
    if h : i ∈ range f then L.read x h.choose else L.read y i
  have e (x) (i) : (v x i).1 = Y.lab i := by
    unfold v; split
    · rename_i h; rw [L.tag, ← f.lab, h.choose_spec]
    · exact L.tag ..
  choose q hq using fun x => L.surj (v x) (e x)
  have hit (x i) : L.read (q x) (f i) = L.read x i := by
    let h := mem_range_self (f := f) i
    rw [hq]; unfold v; rw [dite_eq_left h, f.injective h.choose_spec]
  have miss (x i) (h : i ∉ range f) : L.read (q x) i = L.read y i := by
    rw [hq]; unfold v; rw [dite_eq_right h]
  obtain ⟨x, hx⟩ := L.surj (X := X) (fun i => L.read y (f i)) (fun i => (L.tag ..).trans (f.lab i))
  refine ⟨⟨q, hit, fun a b i h => (miss a i h).trans (miss b i h).symm⟩, x, L.inj fun i => ?_⟩
  change L.read (q x) i = _
  by_cases h : i ∈ range f
  · obtain ⟨i, rfl⟩ := h
    rw [hit, hx]
  · exact miss _ _ h

variable {L} {f : X.Ar Y}

theorem joint {u v : L.Copy f} {x y} (e : u.run x = v.run y) : u = v ∧ x = y := by
  constructor
  · ext z
    refine L.inj fun i => ?_
    by_cases h : i ∈ range f
    · obtain ⟨i, rfl⟩ := h
      rw [u.hit, v.hit]
    · rw [u.miss z x i h, e, v.miss y z i h]
  · refine L.inj fun i => ?_
    rw [← u.hit, e, v.hit]

instance : Fintype (L.Copy f) := Fintype.ofInjective Copy.run (fun _ _ => Copy.ext)

instance : Nonempty (L.Copy f) := by
  inhabit Idx (L.mat Y)
  obtain ⟨u, _⟩ := L.exists_copy f default
  exact ⟨u⟩

theorem Copy.refl (u : L.Copy X.refl) : u.run = id :=
  funext fun x => L.inj (u.hit x)

def Copy.seq (u : L.Copy f) {g : Y.Ar Z} (v : L.Copy g) : L.Copy (f.seq g) where
  run x := v.run (u.run x)
  hit x i := (v.hit _ (f i)).trans (u.hit _ _)
  miss x y i h := by
    by_cases k : i ∈ range g
    · obtain ⟨j, rfl⟩ := k
      rw [v.hit, v.hit]
      apply u.miss
      rintro ⟨l, rfl⟩
      exact h ⟨l, rfl⟩
    · exact v.miss _ _ _ k

theorem exists_seq {g : Y.Ar Z} (w : L.Copy (f.seq g)) :
    ∃ (u : L.Copy f) (v : L.Copy g), w = u.seq v := by
  inhabit Idx (L.mat X)
  obtain ⟨v, y, h⟩ := L.exists_copy g (w.run default)
  obtain ⟨u, x, rfl⟩ := L.exists_copy f y
  exact ⟨u, v, (joint (show w.run default = (u.seq v).run x from h.symm)).1⟩

variable (L)

def left (y : Idx (L.mat Y)) : L.Copy (X.inl Y) where
  run x := (x, y)
  hit _ _ := rfl
  miss _ _ i h := by
    cases i with
    | inl i => exact (h ⟨i, rfl⟩).elim
    | inr i => rfl

def right (x : Idx (L.mat X)) : L.Copy (X.inr Y) where
  run y := (x, y)
  hit _ _ := rfl
  miss _ _ i h := by
    cases i with
    | inr i => exact (h ⟨i, rfl⟩).elim
    | inl i => rfl

theorem exists_left (u : L.Copy (X.inl Y)) : ∃ y, u = L.left y := by
  inhabit Idx (L.mat X)
  let p := u.run default
  exact ⟨p.2, (joint (show u.run default = (L.left p.2).run p.1 from rfl)).1⟩

theorem exists_right (u : L.Copy (X.inr Y)) : ∃ x, u = L.right x := by
  inhabit Idx (L.mat Y)
  let p := u.run default
  exact ⟨p.1, (joint (show u.run default = (L.right p.1).run p.2 from rfl)).1⟩

end Layout
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing
