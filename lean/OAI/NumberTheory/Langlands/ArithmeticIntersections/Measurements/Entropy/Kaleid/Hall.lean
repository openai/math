module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Rack

/-!
# Display calculus

We give an interface to rendering kernel results across an entire
family of tube tests. A *wire* is an available input for further
computation, known exactly at current valid tests. A *scene* is a
prospective result specified only through its projection at each
positive (i.e. finite, strictly positive mark) axial shard.
Renders have a natural number depth bound. We charge one step
for the following operations:

* adding or subtracting scenes;
* making the product of wires available, then rendering;
* making an angular split of a wire available, then rendering;
* making an angular binning of a wire available, then rendering
  each term of a sum indexed by those bins.

These are *binding* constructs: we can only render scenes
specified independently of the new wires. Moreover, valid tests
may shrink through a construction. So it's best to spell out
the situation of a render (what wires are available, what tests
are valid).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Kaleid

open Zoom Film Filter
open scoped Topology RealInnerProductSpace

set_option autoImplicit false

open Function (update)
open Air Mesh

variable {P Q : Type}

abbrev Lampion {T : Type 2} (D : T → Tube) := ∀ t, Air (D t)
abbrev Scene {T : Type 2} (D : T → Tube) := ∀ t, ℕ → Shard → Air (D t)

variable {T : Type 2} {D : T → Tube}

def lantern (x : Lampion D) : Scene D := fun t _ _ => x t

def shine (g : Loom) (x : ℕ → Lampion D) (z : Lampion D) : Scene D :=
  fun t k w => g (D t) k w (fun i => x i t) (z t)

def bright (D : Tube) (w : Shard) := ∃ v : ℝ, 0 < v ∧ stamp D w = v


/-- Agreement on each valid test for sufficiently large scratch.
Uniformly in the entire set of valid tests and all positive shards. -/
def Match (valid : T → Prop) (f g : Scene D) :=
  ∀ᶠ k in atTop, ∀ t, valid t → ∀ w, bright (D t) w →
    pick (D t) w (f t k w) = pick (D t) w (g t k w)

structure Room {T : Type 2} (D : T → Tube) where
  sees : T → Prop
  Wire : Lampion D → Prop
  Render : ℕ → Scene D → Prop

structure Grows (r s : Room D) : Prop where
  sees : ∀ t, s.sees t → r.sees t
  wire {x} : r.Wire x → s.Wire x

/-- Axioms at one room, given a family H of rooms. -/
structure DeskOps (μ : ℝ) (H : Room D → Prop) (r : Room D) : Prop where
  rises {x} (h : r.Wire x) (t) : r.sees t → Rises (D t) (x t)
  hand {x} (h : r.Wire x) (t) : r.sees t → Hand μ (D t) (x t)
  zero : r.Wire 0
  wire {x} : r.Wire x → r.Render 0 (lantern x)
  eqv {d f g} : r.Render d f → Match r.sees g f → r.Render d g
  mono {a b f} : r.Render a f → a ≤ b → r.Render b f
  add {d f g} : r.Render d f → r.Render d g → r.Render (d+1) (f+g)
  sub {d f g} : r.Render d f → r.Render d g → r.Render (d+1) (f-g)

  mul {d f x y} (hx : r.Wire x) (hy : r.Wire y)
    (cont : ∀ s, H s → Grows r s → s.Wire (x*y) → s.Render d f) :
    r.Render (d+1) f
  split {d f x} (h : r.Wire x) (i a) (l : μ/2 ≤ |a|)
    (cont : ∀ s, H s → Grows r s → ∀ y : Bool → Lampion D,
      (∀ b, s.Wire (y b)) →
      (∀ t, s.sees t → Cleave (D t) i a (x t) (fun b => y b t)) →
      s.Render d f) : r.Render (d+1) f
  bins {d f x} (h : r.Wire x) (i b)
    (horizon : ∀ t, r.sees t → Palm (D t) i (rung μ b 0) b (x t))
    (cont : ∀ s, H s → Grows r s → ∀ n (y : ℕ → Lampion D),
      (∀ j, s.Wire (y j)) →
      (∀ t, s.sees t → Portion μ (D t) i b (x t) n (fun j => y j t)) →
      ∃ g : ℕ → Scene D, (∀ j, s.Render d (g j)) ∧
        Match s.sees f (∑ j ∈ Finset.range n, g j)) :
    r.Render (d+1) f

def Hall (μ : ℝ) (r : Room D) : Prop :=
  ∃ H : Room D → Prop, H r ∧ ∀ s, H s → DeskOps μ H s


lemma Hall.ops {μ} {r : Room D} (h : Hall μ r) : DeskOps μ (Hall μ) r := by
  obtain ⟨H,e,u⟩ := h
  have a := u r e
  exact { a with
    mul := fun hx hy k => a.mul hx hy (fun s e => k s ⟨H,e,u⟩)
    split := fun h i b l k => a.split h i b l (fun s e => k s ⟨H,e,u⟩)
    bins := fun h i b l k => a.bins h i b l (fun s e => k s ⟨H,e,u⟩) }


/-- Condition on a wire input. -/
abbrev Guard := ∀ D : Tube, Air D → Prop
def any : Guard := fun _ _ => True

structure Good (r : Room D) (A : Guard) (x : Lampion D) : Prop where
  wire : r.Wire x
  holds (t) : r.sees t → A (D t) (x t)

lemma Good.grow {r s : Room D} {A x} (h : Good r A x) (e : Grows r s) : Good s A x :=
  ⟨e.wire h.wire, fun t ht => h.holds t (e.sees t ht)⟩

lemma good_any {r : Room D} {x} (h : r.Wire x) : Good r any x :=
  ⟨h,fun _ _ => trivial⟩

/-- Render the kernel on guarded wires. -/
def Display (μ : ℝ) (s : Finset ℕ) (A : ℕ → Guard) (B : Guard) (d : ℕ) (g : Loom) : Prop :=
  ∀ ⦃T : Type 2⦄ ⦃D : T → Tube⦄ ⦃r : Room D⦄, Hall μ r →
    ∀ ⦃x : ℕ → Lampion D⦄ ⦃z⦄,
    (∀ i ∈ s, Good r (A i) (x i)) → Good r B z →
    r.Render d (shine g x z)

abbrev Perform (μ : ℝ) (s : Finset ℕ) := Display μ s (fun _ => High) any

variable {μ : ℝ} {s : Finset ℕ} {A : ℕ → Guard} {B : Guard} {d : ℕ}

namespace Display


variable {f g : Loom}

lemma zero : Display μ s A B d 0 :=
  fun _ _ _ h _ _ _ _ => h.ops.mono (h.ops.wire h.ops.zero) (Nat.zero_le _)

lemma mono (hf : Display μ s A B d f) {e} (l : d ≤ e) :
    Display μ s A B e f :=
  fun _ _ _ h _ _ hx hz => h.ops.mono (hf h hx hz) l

lemma add (hf : Display μ s A B d f) (hg : Display μ s A B d g) :
    Display μ s A B (d+1) (f+g) :=
  fun _ _ _ h _ _ hx hz => h.ops.add (hf h hx hz) (hg h hx hz)

lemma sub (hf : Display μ s A B d f) (hg : Display μ s A B d g) :
    Display μ s A B (d+1) (f-g) :=
  fun _ _ _ h _ _ hx hz => h.ops.sub (hf h hx hz) (hg h hx hz)

lemma drop {i} (hf : Display μ (s.erase i) A any d f) (hi : i ∈ s) :
    Display μ s A B (d+1) (drop i f) :=
  fun _ _ _ h _ _ hx hz => h.ops.mul (hx i hi).wire hz.wire (fun _ k e w =>
    hf k (fun j hj => (hx j (Finset.mem_of_mem_erase hj)).grow e) (good_any w))


lemma via {A' B'} (hf : Display μ s A' B' d f)
    (hA : ∀ i ∈ s, ∀ D x, Hand μ D x → A i D x → A' i D x)
    (hB : ∀ D z, Hand μ D z → B D z → B' D z) :
    Display μ s A B d f := by
  intro _ _ _ h _ _ hx hz
  exact hf h (fun i hi => ⟨(hx i hi).wire, fun t ht =>
    hA i hi _ _ (h.ops.hand (hx i hi).wire _ ht) ((hx i hi).holds _ ht)⟩)
    ⟨hz.wire,fun t ht => hB _ _ (h.ops.hand hz.wire _ ht) (hz.holds _ ht)⟩

end Display

lemma Edge.display {f : Cube} {m} (e : Edge s f m) {p}
    (anchor : Display μ s A B d (f p))
    (small : ∀ i ∈ s, ∀ η, Display μ (s.erase i) A any d (m i η))
    (ε) : Display μ s A B (d + 1 + s.card) (f ε) := by
  suffices Display μ s A B (d+1+distance s p ε) (f ε) from
    this.mono (Nat.add_le_add_left (Finset.card_filter_le ..) _)
  induction ε using walk s p with
  | here ε he =>
    rw [e.congr he]; exact anchor.mono (by omega)
  | step ε i hi he ih =>
    rw [e.from_toggle hi]
    exact ((((small i hi ε).drop hi).mono (Nat.le_add_right ..)).sub ih).mono
      (by have := nearer hi he; omega)



end Kaleid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
