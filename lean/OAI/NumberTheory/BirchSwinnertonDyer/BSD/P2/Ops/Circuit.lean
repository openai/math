module
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Fintype.Option
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Board
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LatTerm

/-!
# Circuits of lattice terms

One variable per node. At a meet, require each child equal to the parent; at
a join, require their sum to equal the parent.

At a lattice of submodules, root values give the whole term if variables at
leaves are constrained by their cuts. Also in an abstract gauge: with operator
values and "membership" meaning to carry a given input cut into the assigned cut,
the root value lands in the term.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops


structure Circuit (Λ : Type) where
  Node : Type
  Leaf : Type
  root : Node
  atLeaf : Leaf → Node
  injLeaf : Function.Injective atLeaf
  label : Leaf → Λ
  wires : Node → Finset Node → Prop
  [small : Finite Node]
  [smallLeaf : Finite Leaf]

namespace Circuit

open Classical

attribute [instance] small smallLeaf

variable {Λ : Type}

def atom (l : Λ) : Circuit Λ where
  Node := Unit
  Leaf := Unit
  root := ()
  atLeaf := id
  injLeaf := fun _ _ h => h
  label _ := l
  wires _ _ := False

variable (p q : Circuit Λ)

abbrev N := Option (p.Node ⊕ q.Node)
def l : p.Node ↪ N p q := ⟨fun i => some (.inl i), by intro _ _ h; simpa using h⟩
def r : q.Node ↪ N p q := ⟨fun i => some (.inr i), by intro _ _ h; simpa using h⟩

inductive Fork : Bool → N p q → Finset (N p q) → Prop
  | left (s i S) : p.wires i S → Fork s (l p q i) (S.map (l p q))
  | right (s i S) : q.wires i S → Fork s (r p q i) (S.map (r p q))
  | L : Fork false none {l p q p.root}
  | R : Fork false none {r p q q.root}
  | both : Fork true none {l p q p.root, r p q q.root}

def fork (s : Bool) : Circuit Λ where
  Node := N p q
  Leaf := p.Leaf ⊕ q.Leaf
  root := none
  atLeaf := Sum.elim (fun i => l p q (p.atLeaf i)) (fun i => r p q (q.atLeaf i))
  injLeaf := by
    rintro (i|i) (j|j) h
    · exact congrArg _ (p.injLeaf ((l p q).injective h))
    · cases h
    · cases h
    · exact congrArg _ (q.injLeaf ((r p q).injective h))
  label := Sum.elim p.label q.label
  wires := Fork p q s

def build : LatTerm Λ → Circuit Λ
  | .atom i => atom i
  | .inf a b => fork (build a) (build b) false
  | .sup a b => fork (build a) (build b) true

def Holds {G : Type*} [AddCommMonoid G] (x : p.Node → G) : Prop :=
  ∀ i S, p.wires i S → x i = ∑ j ∈ S, x j

private lemma lr (i j) : l p q i ≠ r p q j := by intro h; cases h

private lemma holds {G : Type*} [AddCommMonoid G] (s : Bool) (x : N p q → G) :
    (p.fork q s).Holds x ↔
      p.Holds (fun i => x (l p q i)) ∧ q.Holds (fun i => x (r p q i)) ∧
      ((s = false → x none = x (l p q p.root) ∧ x none = x (r p q q.root)) ∧
        (s = true → x none = x (l p q p.root) + x (r p q q.root))) := by
  change (∀ i S, Fork p q s i S → x i = ∑ j ∈ S, x j) ↔ _
  constructor
  · intro h
    refine ⟨fun i S hi => ?_,fun i S hi => ?_,?_,?_⟩
    · simpa using h _ _ (.left _ _ _ hi)
    · simpa using h _ _ (.right _ _ _ hi)
    · rintro rfl; exact ⟨by simpa using h _ _ .L,by simpa using h _ _ .R⟩
    · rintro rfl; simpa [lr] using h _ _ .both
  · rintro ⟨hp,hq,F,T⟩ i S he
    cases he with
    | left _ _ _ h => simpa using hp _ _ h
    | right _ _ _ h => simpa using hq _ _ h
    | L => simpa using (F rfl).1
    | R => simpa using (F rfl).2
    | both => simpa [lr] using T rfl

variable {L : Type*} [Lattice L]

/-- Pushing the root lands in the term, if pushing at leaves lands in the labels. -/
lemma push {A : Type*} [Ring A] [OrderBot L] (g : Gauge A L) (S : L) (f : Λ → L)
    (t : LatTerm Λ) (x : (build t).Node → A)
    (h : (build t).Holds x)
    (hx : ∀ i, g.push (x ((build t).atLeaf i)) S ≤ f ((build t).label i)) :
    g.push (x ((build t).root)) S ≤ t.eval f := by
  induction t with
  | atom l => exact hx ()
  | inf a b ha hb =>
    obtain ⟨h₁,h₂,F,_⟩ := (holds (build a) (build b) false _).mp h
    have x₁ := ha _ h₁ fun i => hx (.inl i)
    have x₂ := hb _ h₂ fun i => hx (.inr i)
    change g.push (x none) S ≤ _
    exact le_inf ((F rfl).1.symm ▸ x₁) ((F rfl).2.symm ▸ x₂)
  | sup a b ha hb =>
    obtain ⟨h₁,h₂,_,T⟩ := (holds (build a) (build b) true _).mp h
    change g.push (x none) S ≤ _
    rw [T rfl]
    exact (g.push_add ..).trans (sup_le_sup
      (ha _ h₁ fun i => hx (.inl i)) (hb _ h₂ fun i => hx (.inr i)))

lemma under (f : Λ → L) {top} (h : ∀ i, f i ≤ top) (t : LatTerm Λ) : t.eval f ≤ top := by
  induction t with
  | atom i => exact h i
  | inf _ _ ha _ => exact inf_le_of_left_le ha
  | sup _ _ ha hb => exact sup_le ha hb

variable {M : Type*} [AddCommMonoid M] [Membership M L]

lemma assigns (mono : ∀ {a b : L} {y : M}, a ≤ b → y ∈ a → y ∈ b)
    (split : ∀ {a b : L} {y : M}, y ∈ a ⊔ b → ∃ u ∈ a, ∃ v ∈ b, u + v = y)
    (f : Λ → L) {top} (h : ∀ i, f i ≤ top) (t : LatTerm Λ)
    {y : M} (hy : y ∈ t.eval f) :
    ∃ x, (build t).Holds x ∧ x ((build t).root) = y ∧ (∀ i, x i ∈ top) ∧
      ∀ i, x ((build t).atLeaf i) ∈ f ((build t).label i) := by
  induction t generalizing y with
  | atom i => exact ⟨fun _ => y, fun _ _ h => h.elim, rfl, fun _ => mono (h i) hy, fun _ => hy⟩
  | inf a b ha hb =>
    obtain ⟨x,hx,ex,bx,lx⟩ := ha (mono inf_le_left hy)
    obtain ⟨z,hz,ez,bz,lz⟩ := hb (mono inf_le_right hy)
    refine ⟨fun i => Option.elim i y (Sum.elim x z),
      (holds (build a) (build b) false _).mpr
        ⟨hx,hz, fun _ => ⟨ex.symm,ez.symm⟩, by simp⟩, rfl, ?_, ?_⟩
    · rintro (_|i|i)
      · exact mono (under _ h _) hy
      · exact bx _
      · exact bz _
    · rintro (i|i)
      · exact lx _
      · exact lz _
  | sup a b ha hb =>
    obtain ⟨u,hu,v,hv,e⟩ := split hy
    obtain ⟨x,hx,ex,bx,lx⟩ := ha hu
    obtain ⟨z,hz,ez,bz,lz⟩ := hb hv
    refine ⟨fun i => Option.elim i y (Sum.elim x z),
      (holds (build a) (build b) true _).mpr
        ⟨hx,hz, by simp, fun _ => ((congrArg₂ _ ex ez).trans e).symm⟩, rfl, ?_, ?_⟩
    · rintro (_|i|i)
      · exact mono (under _ h _) hy
      · exact bx _
      · exact bz _
    · rintro (i|i)
      · exact lx _
      · exact lz _

/-! ### Circuit with a head and errors

Add head and error variables; root should equal head plus sum of errors.
These variables as well as variables on all nodes are the **pins**.
-/

inductive Pin (E : Type)
  | head
  | error (k : E)
  | node (i : p.Node)

variable {E : Type}

instance [Finite E] : Finite (p.Pin E) :=
  Finite.of_surjective (fun x : Option (E ⊕ p.Node) =>
    x.elim Pin.head (Sum.elim Pin.error Pin.node)) (by
      rintro (_|k|i)
      · exact ⟨none,rfl⟩
      · exact ⟨some (.inl _),rfl⟩
      · exact ⟨some (.inr _),rfl⟩)

def leafPin (i : p.Leaf) : p.Pin E := .node (p.atLeaf i)

lemma inj_leafPin : Function.Injective (p.leafPin (E:=E)) :=
  fun _ _ h => p.injLeaf (Pin.node.inj h)

def errorEmb : E ↪ p.Pin E := ⟨Pin.error,by intro _ _ h; cases h; rfl⟩
def nodeEmb : p.Node ↪ p.Pin E := ⟨Pin.node,by intro _ _ h; cases h; rfl⟩

variable [Fintype E]

inductive Link : p.Pin E → Finset (p.Pin E) → Prop
  | body (i S) : p.wires i S → Link (.node i) (S.map p.nodeEmb)
  | last : Link (.node p.root) (insert .head (Finset.univ.map p.errorEmb))

def Linked (x : p.Pin E → M) : Prop := ∀ i S, p.Link i S → x i = ∑ j ∈ S, x j

lemma linked_iff (x : p.Pin E → M) :
    p.Linked x ↔ p.Holds (fun i => x (.node i)) ∧
      x (.node p.root) = x .head + ∑ k, x (.error k) := by
  have ne : Pin.head ∉ Finset.univ.map (p.errorEmb (E:=E)) := by simp [errorEmb]
  constructor
  · intro h
    refine ⟨fun i S hi => ?_,?_⟩
    · simpa [nodeEmb] using h _ _ (.body _ _ hi)
    · have := h _ _ .last
      rwa [Finset.sum_insert ne,Finset.sum_map] at this
  · rintro ⟨a,b⟩ i S hi
    cases hi with
    | body _ _ h => simpa [nodeEmb] using a _ _ h
    | last => rw [Finset.sum_insert ne, Finset.sum_map]; exact b

lemma push_head {A : Type*} [Ring A] [OrderBot L] (g : Gauge A L) (S : L)
    (f : Λ → L) (w : E → L) (t : LatTerm Λ)
    (x : (build t).Pin E → A) (h : (build t).Linked x)
    (hl : ∀ i, g.push (x ((build t).leafPin i)) S ≤ f ((build t).label i))
    (he : ∀ k, g.push (x (.error k)) S ≤ w k) :
    g.push (x .head) S ≤ t.eval f ⊔ Finset.univ.sup w := by
  obtain ⟨h,h₁⟩ := (linked_iff ..).mp h
  rw [← sub_eq_of_eq_add h₁, sub_eq_add_neg]
  refine (g.push_add ..).trans (sup_le_sup (push g S f t _ h hl) ?_)
  rw [g.push_neg]
  exact (g.push_sum ..).trans (Finset.sup_mono_fun fun k _ => he k)

end Circuit

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
