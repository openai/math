module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Sharp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Hall

/-!
# Focusing a seat

Tool for using a single lens argument, numbered or extra.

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

namespace Seats

abbrev Seat := Option ℕ

def used (s : Finset ℕ) : Seat → Prop
  | none => True
  | some i => i ∈ s

abbrev Rack (α : Type*) := (ℕ → α) × α

variable {α : Type*} {s : Finset ℕ}

def read (x : Rack α) : Seat → α
  | none => x.2
  | some i => x.1 i

def put (x : Rack α) (a : Seat) (y : α) : Rack α :=
  match a with
  | none => (x.1,y)
  | some i => (update x.1 i y,x.2)

@[simp] lemma read_put (x : Rack α) (a y) : read (put x a y) a = y := by
  cases a <;> simp [put,read]

lemma read_ne {a b} (ne : b ≠ a) (x : Rack α) (y) :
    read (put x a y) b = read x b := by
  cases a <;> cases b <;> simp_all [put,read]

@[simp] lemma put_read (x : Rack α) (a) : put x a (read x a) = x := by
  cases a <;> simp [put,read]

variable {D : Tube} {v : ℝ} {f : Rack ℝ} {x : Rack (Air D)} {a : Seat}

abbrev Rowed (v : ℝ) (s : Finset ℕ) (f : Rack ℝ) (x : Rack (Air D)) :=
  Row v s f.1 f.2 x.1 x.2


lemma row_pure (h : Rowed v s f x) (ha : used s a) :
    Pure (read f a*v) (read x a) := by
  cases a with
  | none => exact h.right
  | some i => exact h.left i ha

lemma put_row (h : Rowed v s f x) {y} (hy : Pure (read f a*v) y) :
    Rowed v s f (put x a y) := by
  cases a with
  | none => exact h.last hy
  | some i => exact h.update hy

def say (c : Pixel) (g : Loom) (x : Rack (Air c.D)) := c.eval g x.1 x.2

def solo (c : Pixel) (g : Loom) (x : Rack (Air c.D)) (a : Seat) (y) :=
  say c g (put x a y)

lemma add_solo {g} (hg : Solid s g) (ha : used s a) (c x) :
    ∃ r : Air c.D →+ Air c.D, ∀ y, solo c g x a y = r y := by
  have reg : Reg _ (solo c g x a) := by
    cases a with
    | none => exact (hg _ _).z_reg _ _
    | some i => exact (hg _ _).x_reg _ _ _ ha
  exact ⟨⟨⟨_,reg.van⟩,reg.map_add⟩, fun _ => rfl⟩

lemma mute {g} (hg : Solid s g) (ha : used s a) {c x}
    (he : read x a = 0) : say c g x = 0 := by
  obtain ⟨r,e⟩ := add_solo hg ha c x
  simpa [solo] using (e (read x a)).trans (show r (read x a) = 0 by simp [he])


lemma detect {g} (hg : Solid s g) {c : Pixel} {x : Rack (Air c.D)}
    (hx : ∀ a, used s a → Rises c.D (read x a))
    (test : ∀ y f, (∀ a, used s a → ∃ r, read y a = pick c.D r (read x a)) →
      Rowed c.v s f y → say c g y = 0) :
    pick c.D c.w (say c g x) = 0 := by
  refine (hg _ _).see c.pos c.stamp_eq (fun i hi => hx (some i) hi) (hx none trivial) ?_
  intro y r f b h k
  refine test (y, _) (f,b) ?_ k
  intro a ha
  cases a with
  | none => exact ⟨_,rfl⟩
  | some i => exact h _ ha

abbrev Trick := ∀ D, Air D → Air D

structure TrickOk (u : Trick) : Prop where
  pure {D b x} : Pure b x → Pure b (u D x)
  ok {D T slot A} [AddCommMonoid A] (C : Chord D T slot A)
     {x : T → Air D} {b} : x ∈ C.ok b → (fun t => u D (x t)) ∈ C.ok b

def via (g : Loom) (a : Seat) (u : Trick) : Loom :=
  fun D k w x z =>
    let y := put (x,z) a (u D (read (x,z) a))
    g D k w y.1 y.2


lemma via_solid {g} (hg : Solid s g) {u} (hu : TrickOk u) (ha : used s a) :
    Solid s (via g a u) := by
  intro D k
  constructor
  intro _ _ _ _ C x m z _ hx hz
  cases a with
  | none => exact (hg _ _).preserve C hx (hu.ok C hz)
  | some i =>
    refine (hg _ _).preserve C (x := fun t => update (x t) i (u D (x t i))) ?_ hz
    intro j hj
    by_cases e : j=i
    · subst j; simp_rw [Function.update_self]; exact hu.ok C (hx _ ha)
    simp_rw [Function.update_of_ne e]
    exact hx _ hj

section

variable {T : Type 2} {d : T → Tube}

def cast (X : Rack (Lampion d)) (t : T) : Rack (Air (d t)) :=
  (fun i => X.1 i t, X.2 t)

lemma read_cast (X : Rack (Lampion d)) (t a) :
    read (cast X t) a = read X a t := by cases a <;> rfl

lemma cast_put (X : Rack (Lampion d)) (a y t) :
    cast (put X a y) t = put (cast X t) a (y t) := by
  cases a with
  | none => rfl
  | some i =>
    refine Prod.ext (funext fun j => ?_) rfl
    by_cases h : j=i <;> simp [h,cast,put]

def play (g : Loom) (X : Rack (Lampion d)) : Scene d :=
  shine g X.1 X.2

end


structure Mask where
  soft : Guard
  firm : Guard
  relax {D x : _} : firm D x → soft D x
  piece {D x : _} : soft D x → ∀ r, soft D (pick D r x)
  back {D x : _} : soft D x → soft D (back D x)

def lax (g : Guard) : Mask :=
  ⟨any,g,fun _ => trivial,fun _ _ => trivial,fun _ => trivial⟩

def localBin (μ : ℝ) (i : Chart) (b : Bool) (j : ℕ) : Mask :=
  { soft := fun D => Bin μ D i b j
    firm := fun D => Bin μ D i b j
    relax := id
    piece := by
      intro D x h r
      rw [pick_eq D r i]
      exact h.cell _
    back := Bin.back }

abbrev Masks := Seat → Mask

def Soft (s : Finset ℕ) (m : Masks) (x : Rack (Air D)) :=
  ∀ a, used s a → (m a).soft D (read x a)

lemma put_soft {m} (h : Soft s m x) {n : Mask} {y} (k : n.soft D y) :
    Soft s (update m a n) (put x a y) := by
  intro b hb
  by_cases e : b = a
  · subst b; rw [Function.update_self, read_put]; exact k
  rw [Function.update_of_ne e, read_ne e]; exact h _ hb

section
variable {T : Type 2} {d : T → Tube}

def Firm (s : Finset ℕ) (m : Masks) (r : Room d) (X : Rack (Lampion d)) :=
  ∀ a, used s a → Good r (m a).firm (read X a)


variable {r r' : Room d} {m : Masks} {X : Rack (Lampion d)}

lemma Firm.put (h : Firm s m r X) {n : Mask} {y} (k : Good r n.firm y) :
    Firm s (update m a n) r (put X a y) := by
  intro b hb
  by_cases e : b = a
  · subst b; rw [Function.update_self, read_put]; exact k
  rw [Function.update_of_ne e, read_ne e]; exact h _ hb

lemma Firm.grow (h : Firm s m r X) (e : Grows r r') : Firm s m r' X :=
  fun _ ha => (h _ ha).grow e

lemma Firm.soft (h : Firm s m r X) {t} (ht : r.sees t) :
    Soft s m (cast X t) := by
  intro b hb
  rw [read_cast]
  exact (m b).relax ((h _ hb).holds _ ht)

lemma Firm.rises {μ} (h : Firm s m r X) (k : Hall μ r) {t} (ht : r.sees t) (a)
    (ha : used s a) : Rises (d t) (read (cast X t) a) := by
  rw [read_cast]
  exact k.ops.rises (h _ ha).wire _ ht

end

end Seats

end Kaleid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
