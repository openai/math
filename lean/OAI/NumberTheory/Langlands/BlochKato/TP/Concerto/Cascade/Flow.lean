module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Signal

/-!
# A cascade: digitization data into a zoom-system
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Set Filter Scale Amp
open scoped NNReal ENNReal Topology

namespace Concerto

variable {E : Point}

/-- Zoom-side data abstractly.
A Mark at (x,k) represents a raw prefix at x through an epoch-varying depth.
Threads are entire raw port elements; `peek` reads their prefixes.
`Match` compares two marks at related depths; `Lines` means a family solves
a raw system. `digit` compares an Arch zoomed prefix to a mark.
Meaningful when `Flowing`; then even so not subject to any guarantees on
arbitrary stage sequences or digits on unbounded domains. -/
structure Cascade (C : Concerto E Amp.w) (T : Zoom E) (I : ℕ → Type) where
  Mark : ℕ → (ℕ → ℕ) → Type
  [markAdd : ∀ x k, AddCommGroup (Mark x k)]
  [markMod : ∀ x k, Module T.target.R (Mark x k)]
  Thread : ℕ → Type
  [threadAdd : ∀ x, AddCommGroup (Thread x)]
  [threadMod : ∀ x, Module T.target.R (Thread x)]
  lower : ∀ x j k, Mark x k →ₗ[T.target.R] Mark x j
  peek : ∀ x k, Thread x →ₗ[T.target.R] Mark x k
  Match : ∀ {x y} (e : ℕ → C.Edge x y) k, Mark x k → Mark y (C.later e k) → Prop
  Lines : Finset ℕ → ℝ → (∀ x, Thread x) → Prop
  digit : ∀ x k, C.Pulse T I x k → Mark x k

namespace Cascade

attribute [instance] markAdd markMod threadAdd threadMod

variable {C : Concerto E Amp.w} {T : Zoom E} {I : ℕ → Type} (F : Cascade C T I)
section
variable {x y : ℕ}

/-- Entire raw edge-solving, on a pair of threads. -/
def Rides (P : Tactus C) (a : C.Edge x y) (u : F.Thread x) (v : F.Thread y) : Prop :=
  ∀ k, P.Drive (fun _ => a) k →
    F.Match (fun _ => a) k (F.peek x _ u) (F.peek y _ v)

/-- Raw threads at all vertices have the digits coming from a signal. -/
def Accepts (z : C.Signal T I) (q : ∀ x, F.Thread x) : Prop :=
  ∀ x k, Fine k → F.peek x k (q x) = F.digit x k (C.pre x k z)

/-- Matching of two pulse digitizations. -/
def Resonates (e : ℕ → C.Edge x y) (k : ℕ → ℕ)
    (u : C.Pulse T I x k) (v : C.Pulse T I y (C.later e k)) : Prop :=
  F.Match e k (F.digit x _ u) (F.digit y _ v)

/-- A raw thread reading the digits of an entire song. -/
def Records (u : C.Song T I x) (q : F.Thread x) : Prop :=
  ∀ k, Fine k → F.peek x k q = F.digit x k (C.readSong x k u)

end

/-- Raw-side laws; digit laws follow in `Flowing`. -/
structure Alive (F : Cascade C T I) (P : Tactus C) : Prop where
  peek_lower {x j k} (k' : Fine k) (j' : Fine j) (le : j ≤ᶠ[uf.f] k) (q : F.Thread x) :
    F.lower x j k (F.peek x k q) = F.peek x j q
  peek_ext {x} {q q' : F.Thread x} (h : ∀ k, Fine k → F.peek x k q = F.peek x k q') : q = q'
  knit {x} (f : ∀ k, F.Mark x k)
      (h : ∀ j k, Fine k → Fine j → j ≤ᶠ[uf.f] k → F.lower x j k (f k) = f j) :
    ∃ q, ∀ k, Fine k → F.peek x k q = f k
  zero {x y} {e : ℕ → C.Edge x y} {k} (g : P.Drive e k) : F.Match e k 0 0
  sub {x y} {e : ℕ → C.Edge x y} {k} (g : P.Drive e k)
      {a a' b b'} (h : F.Match e k a b) (h' : F.Match e k a' b') :
    F.Match e k (a-a') (b-b')
  predict {x y} {e : C.Edge x y} {k} (b : P.booster e) (g : P.Drive (fun _ => e) k)
      {a} (h : F.Match (fun _ => e) k a 0) : a = 0
  descend {x y} {e : ℕ → C.Edge x y} {j k} (f : P.Drive e j) (g : P.Drive e k)
      (le : j ≤ᶠ[uf.f] k) {a b} (h : F.Match e k a b) :
    F.Match e j (F.lower x j k a) (F.lower y _ _ b)
  lines {S η q} (η' : 0 < η) :
    F.Lines S η q ↔ (∀ x ∉ S, q x = 0) ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ a ∈ P.tests η x y, F.Rides P a (q x) (q y)
  span {S : Finset ℕ} {η θ q} (η' : 0 < η) (θ' : 0 < θ) (many : 2 ≤ S.card)
      (h : F.Lines S η q) : F.Lines S θ q
  extend {S : Finset ℕ} {η q} (η' : 0 < η) (many : 2 ≤ S.card)
      {x} (fresh : x ∉ S) (h : F.Lines S η q) :
    ∃ q', F.Lines (insert x S) η q' ∧ ∀ y ∈ S, q' y = q y

variable {F} {x y : ℕ} {P : Tactus C} {S : Finset ℕ} {η : ℝ}

theorem Accepts.records {z q} (a : F.Accepts z q) (x) :
    F.Records (C.solo x z) (q x) := a x

theorem records_pair (g : P.Steady) {u : C.Song T I x} {v : C.Song T I y}
    {a b} (hu : F.Records u a) (hv : F.Records v b) (f : C.Edge x y) :
    F.Rides P f a b ↔
      ∀ k, P.Drive (fun _ => f) k →
        F.Resonates (fun _ => f) k (C.readSong x k u) (C.readSong y _ v) := by
  apply forall_congr' fun k => forall_congr' fun d => ?_
  rw [hu k d.fine,hv _ (g.later_fine d)]
  rfl

namespace Alive

variable (h : F.Alive P)
include h

theorem records_unique {u : C.Song T I x} {a b} (ha : F.Records u a) (hb : F.Records u b) :
    a = b :=
  h.peek_ext fun k k' => (ha k k').trans (hb k k').symm

theorem accepts_unique {z q q'} (a : F.Accepts z q) (a' : F.Accepts z q') : q = q' :=
  funext fun x => h.records_unique (a.records x) (a'.records x)

theorem ride {q} (ln : F.Lines S η q) (η' : 0 < η) (hx : x ∈ S) (hy : y ∈ S)
    {f} (f' : f ∈ P.tests η x y) : F.Rides P f (q x) (q y) :=
  ((h.lines η').mp ln).2 x hx y hy f f'

theorem ride_unique (g : P.Steady) {f : C.Edge x y} (boost : P.booster f)
    {a a' b} (r : F.Rides P f a b) (r' : F.Rides P f a' b) : a = a' := by
  apply h.peek_ext
  intro j j'
  obtain ⟨k,d,le⟩ := g.beyond (g.boost_ok boost) j'
  rw [← h.peek_lower d.fine j' le,← h.peek_lower d.fine j' le]
  have m := h.sub d (r k d) (r' k d)
  rw [sub_self] at m
  rw [sub_eq_zero.mp (h.predict boost d m)]

/-- Checking just one booster edge when adjoining a vertex. -/
theorem insert (g : P.Steady) (many : 2 ≤ S.card) (η' : 0 < η)
    (hx : x ∉ S) (hy : y ∈ S) {f} (f' : f ∈ P.tests η x y) (boost : P.booster f)
    {q} (ln : F.Lines S η q)
    {u} (r : F.Rides P f u (q y)) :
    F.Lines (insert x S) η (Function.update q x u) := by
  obtain ⟨v,v',e⟩ := h.extend η' many hx ln
  suffices v = Function.update q x u by rwa [← this]
  funext j
  rcases eq_or_ne j x with rfl | ne
  · rw [Function.update_self]
    apply h.ride_unique g boost _ r
    rw [← e y hy]
    exact h.ride v' η' (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hy) f'
  rw [Function.update_of_ne ne]
  by_cases hj : j ∈ S
  · exact e j hj
  · rw [((h.lines η').mp ln).1 j hj]
    exact ((h.lines η').mp v').1 j (by simp [ne,hj])

end Alive
