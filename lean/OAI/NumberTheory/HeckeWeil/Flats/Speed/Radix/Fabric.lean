module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Compact

/-!
# Programmable relations

A Fabric is the payload-carrying part of our matchings: given knobs it
applies a relation to a set (forwards and backwards) cheaply.

We keep it separate from compiling the matching (determining knobs).
Thus we can use static layouts, arbitrary payload widths, and e.g.
pay for compiling once per batch of bits transported.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix

open scoped Classical

variable {I J K : Type}

/-- Relation. -/
structure Link (I J : Type) where
  pairs : I → J → Prop

namespace Link

def flip (r : Link I J) : Link J I := ⟨fun j i => r.pairs i j⟩

/-- Set-image. -/
def post (r : Link I J) (x : I → Prop) : J → Prop :=
  fun j => ∃ i, r.pairs i j ∧ x i

/-- Set-image along converse. -/
def pre (r : Link I J) (y : J → Prop) : I → Prop :=
  fun i => ∃ j, r.pairs i j ∧ y j

def dom (r : Link I J) (i : I) := ∃ j, r.pairs i j

def ran (r : Link I J) (j : J) := ∃ i, r.pairs i j

/-- Sequential composition. -/
def seq (r : Link I J) (s : Link J K) : Link I K :=
  ⟨fun i k => ∃ j, r.pairs i j ∧ s.pairs j k⟩

/-- Union. -/
def join (r s : Link I J) : Link I J :=
  ⟨fun i j => r.pairs i j ∨ s.pairs i j⟩

lemma post_seq (r : Link I J) (s : Link J K) (x) :
    (r.seq s).post x = s.post (r.post x) := by
  funext k
  apply propext
  exact ⟨fun ⟨i, ⟨j, h, g⟩, e⟩ => ⟨j, g, i, h, e⟩, fun ⟨j, g, i, h, e⟩ => ⟨i, ⟨j, h, g⟩, e⟩⟩

lemma pre_seq (r : Link I J) (s : Link J K) (z) :
    (r.seq s).pre z = r.pre (s.pre z) := by
  funext i
  apply propext
  exact ⟨fun ⟨k, ⟨j, h, g⟩, e⟩ => ⟨j, h, k, g, e⟩, fun ⟨j, h, k, g, e⟩ => ⟨k, ⟨j, h, g⟩, e⟩⟩

lemma post_join (r s : Link I J) (x) :
    (r.join s).post x = fun j => r.post x j ∨ s.post x j := by
  funext; simp [post, join, or_and_right, exists_or]

lemma pre_join (r s : Link I J) (y) :
    (r.join s).pre y = fun i => r.pre y i ∨ s.pre y i :=
  post_join r.flip s.flip y

/-- Partial matching. -/
structure Matching (r : Link I J) : Prop where
  right_unique : ∀ {i j j'}, r.pairs i j → r.pairs i j' → j = j'
  left_unique : ∀ {i i' j}, r.pairs i j → r.pairs i' j → i = i'

/-- Matching of precisely these masks. -/
structure Matches (r : Link I J) (a : I → Prop) (b : J → Prop) : Prop where
  matching : r.Matching
  dom : r.dom = a
  ran : r.ran = b

variable {r : Link I J} {a : I → Prop} {b : J → Prop}

lemma Matching.flip (hr : r.Matching) : r.flip.Matching :=
  ⟨fun h g => hr.left_unique h g, fun h g => hr.right_unique h g⟩

lemma Matches.flip (hr : r.Matches a b) : r.flip.Matches b a :=
  ⟨hr.matching.flip, hr.ran, hr.dom⟩

lemma Matching.pop (hr : r.Matching) : pop r.dom = pop r.ran := by
  let f (i : Subtype r.dom) : Subtype r.ran :=
    ⟨i.2.choose, i, i.2.choose_spec⟩
  let g (j : Subtype r.ran) : Subtype r.dom :=
    ⟨j.2.choose, j, j.2.choose_spec⟩
  apply Nat.card_congr
  exact ⟨f, g,
    fun i => Subtype.ext (hr.left_unique (f i).2.choose_spec i.2.choose_spec),
    fun j => Subtype.ext (hr.right_unique (g j).2.choose_spec j.2.choose_spec)⟩

lemma Matching.seq (hr : r.Matching) {s : Link J K} (hs : s.Matching) :
    (r.seq s).Matching where
  right_unique := by
    rintro i k k' ⟨j, a, b⟩ ⟨j', a', b'⟩
    cases hr.right_unique a a'
    exact hs.right_unique b b'
  left_unique := by
    rintro i i' k ⟨j, a, b⟩ ⟨j', a', b'⟩
    cases hs.left_unique b b'
    exact hr.left_unique a a'

lemma Matches.seq (hr : r.Matches a b) {s : Link J K} {c} (hs : s.Matches b c) :
    (r.seq s).Matches a c where
  matching := hr.matching.seq hs.matching
  dom := by
    rw [← hr.dom]
    ext i
    refine ⟨fun ⟨k, j, p, _⟩ => ⟨j, p⟩, ?_⟩
    rintro ⟨j, p⟩
    have : s.dom j := by rw [hs.dom, ← hr.ran]; exact ⟨i, p⟩
    obtain ⟨k, q⟩ := this
    exact ⟨k, j, p, q⟩
  ran := by
    rw [← hs.ran]
    ext k
    refine ⟨fun ⟨i, j, _, q⟩ => ⟨j, q⟩, ?_⟩
    rintro ⟨j, q⟩
    have : r.ran j := by rw [hr.ran, ← hs.dom]; exact ⟨k, q⟩
    obtain ⟨i, p⟩ := this
    exact ⟨i, j, p, q⟩

private lemma Matching.right_join (hr : r.Matching) {s : Link I J} (hs : s.Matching)
    (disj : ∀ i, s.dom i → ¬ r.dom i) {i j j'}
    (h : (r.join s).pairs i j) (g : (r.join s).pairs i j') : j = j' := by
  rcases h with h | h <;> rcases g with g | g
  · exact hr.right_unique h g
  · exact (disj _ ⟨_, g⟩ ⟨_, h⟩).elim
  · exact (disj _ ⟨_, h⟩ ⟨_, g⟩).elim
  · exact hs.right_unique h g

private lemma dom_fill {s : Link I J} (hr : r.dom ≤ a)
    (hs : s.dom = fun i => a i ∧ ¬ r.dom i) :
    (r.join s).dom = a := by
  ext i
  simp only [dom, join, exists_or]
  change r.dom i ∨ s.dom i ↔ _
  rw [hs]
  by_cases h : r.dom i
  · simp [h, hr i h]
  · simp [h]

/-- Fill the misses of a matching. -/
lemma Matching.fill (hr : r.Matching) (ha : r.dom ≤ a) (hb : r.ran ≤ b)
    {s : Link I J}
    (hs : s.Matches (fun i => a i ∧ ¬ r.dom i) (fun j => b j ∧ ¬ r.ran j)) :
    (r.join s).Matches a b where
  matching :=
    { right_unique := fun h g =>
        hr.right_join hs.matching (by rw [hs.dom]; exact fun _ => And.right) h g
      left_unique := fun h g =>
        hr.flip.right_join hs.flip.matching (by rw [hs.flip.dom]; exact fun _ => And.right) h g }
  dom := dom_fill ha hs.dom
  ran := dom_fill (r := r.flip) hb hs.flip.dom

end Link

/-- Programmable relation, applicable at given toll per bit. -/
structure Fabric (I J : Type) where
  Knob : Type
  [bus : Bus Knob]
  get : Knob → Link I J
  toll : ℕ
  post : Gates (fun p : Knob × (I → Prop) => (get p.1).post p.2) toll
  pre : Gates (fun p : Knob × (J → Prop) => (get p.1).pre p.2) toll

attribute [instance] Fabric.bus
attribute [wire_rule] Fabric.post Fabric.pre

namespace Fabric

@[wire_rule] lemma dom (f : Fabric I J) :
    Gates (fun k => (f.get k).dom) f.toll := by
  have e : ∀ k, (f.get k).dom = (f.get k).pre (fun _ => True) := by
    intro; funext; simp [Link.dom, Link.pre]
  simp only [e]
  wire; oom

@[wire_rule] lemma ran (f : Fabric I J) :
    Gates (fun k => (f.get k).ran) f.toll := by
  have e : ∀ k, (f.get k).ran = (f.get k).post (fun _ => True) := by
    intro; funext; simp [Link.ran, Link.post]
  simp only [e]
  wire; oom

@[implicit_reducible]
def flip (f : Fabric I J) : Fabric J I where
  Knob := f.Knob
  get k := (f.get k).flip
  toll := f.toll
  post := f.pre
  pre := f.post

@[implicit_reducible]
def seq (f : Fabric I J) (g : Fabric J K) : Fabric I K where
  Knob := f.Knob × g.Knob
  get k := (f.get k.1).seq (g.get k.2)
  toll := f.toll + g.toll
  post := by
    simp only [Link.post_seq]
    wire; oom
  pre := by
    simp only [Link.pre_seq]
    wire; oom

@[implicit_reducible]
def join [Finite I] [Finite J] (f g : Fabric I J) : Fabric I J where
  Knob := f.Knob × g.Knob
  get k := (f.get k.1).join (g.get k.2)
  toll := 256 * (f.toll + g.toll + Nat.card I + Nat.card J)
  post := by
    simp only [Link.post_join]
    change Gates (fun p : (f.Knob × g.Knob) × _ =>
      let a := (f.get p.1.1).post p.2
      let b := (g.get p.1.2).post p.2
      fun j => a j ∨ b j) _
    wire; oom
  pre := by
    simp only [Link.pre_join]
    change Gates (fun p : (f.Knob × g.Knob) × _ =>
      let a := (f.get p.1.1).pre p.2
      let b := (g.get p.1.2).pre p.2
      fun i => a i ∨ b i) _
    wire; oom

@[oom_hint] lemma toll_flip (f : Fabric I J) : f.flip.toll = f.toll := rfl

@[oom_hint] lemma toll_seq (f : Fabric I J) (g : Fabric J K) :
    (f.seq g).toll = f.toll + g.toll := rfl

@[oom_hint] lemma toll_join [Finite I] [Finite J] (f g : Fabric I J) :
    (f.join g).toll = 256 * (f.toll + g.toll + Nat.card I + Nat.card J) := rfl

end Fabric

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix
