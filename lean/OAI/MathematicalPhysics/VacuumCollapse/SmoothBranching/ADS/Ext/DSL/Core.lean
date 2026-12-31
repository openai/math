module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull.KHull
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BJetBasic

/-!
# Grammars of effective kernels

Vocabulary for a language of kernels used in exterior WKB. In ADS,
see in particular bchirp ("Integration along rulings" and the
reduction of charge forests) and their use in breact.

The grammars describe which scalar profiles can occur. They give
qualitative information — e.g., that an averaged coefficient vanishes,
or that fields are analytic on certain discs or on certain arcs. They
need not give price bounds. They're graded by multiindices; the degree
domain can be restricted to a down-set. Everything is about actual
fields at a pricing system `Zoom`, so we can close under limits and
mixtures (the `Hull`).

There can be many cuts (prefixes of clocks). We'll build the grammars
**backwards**, starting with a terminal grammar of weakly conormal
kernels. At a cut:

* We can project (by means) towards the next, slower grammar, and
  include it here (`Link`).
* For the faster colors that have been eliminated, we still use a set
  of edge operations (moving on their rulings); we don't need their
  full solver syntax. We'll want good control of how many switches
  between such colors are needed. For that we use tickets (`Theory`).
* Inserting back a packet of faster clocks will then require checking
  a transmission property for the older edges through the larger grammar,
  as well as the new packet's solver operations.

The fastest grammar, also closed under solver operations, will suffice
as a certificate for a whole solution, retaining any projectable
criterion one can check at the terminal grammar.

Here the edge operations are abstract and so are the grammars.
-/

/-!
## Movement tickets

For the exterior WKB proof we use grammars of effective kernels
(see also ADS bchirp). One of their constructors moves to another
event, along a ruling of color `i`. The same color can need to move
over and over: convolution inverses can be expanded without a bound
on the number of edges before closure. But we want a bound on the
number of *switches*, per ancestry path. We also want straightforward
rules, e.g. taking products, without partitioning budgets between factors.

Our ledger for this is a vector (`Ticket`), indexed by colors
in elimination order, with each entry between 0 and twice a chosen
cap. It governs what can go on **below** a node.

* It permits a move in color `i` if the entry there is positive.
  After the move:
  * it is rounded **down to odd**;
  * every **later** entry is rounded down to even;
  * earlier entries are unaffected.
* Larger tickets permit more. A move strictly decreases the ticket
  unless the last odd entry was already at that color. In particular
  we can budget for a change of charts as a function of the sum of
  entries.
* A vector of counts (e.g. wave-leaf counts) gives a ticket with
  even entries, from which we can also refill a suffix. Refilling
  commutes with moves in earlier colors; we'll use this in splicing
  grammars.

This part is just the arithmetic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL

set_option autoImplicit false

public section

noncomputable section

/-- Tickets with given color set and cap. -/
abbrev Ticket (C : Type) (N : ℕ) := C → Fin (2 * N + 1)

namespace Ticket

variable {C : Type} {N : ℕ}

/-- Can make a move. -/
@[expose] def Enabled (t : Ticket C N) (i : C) : Prop := 0 < (t i).val

theorem Enabled.mono {t u : Ticket C N} {i : C} (e : t.Enabled i) (h : t ≤ u) :
    u.Enabled i := Nat.lt_of_lt_of_le e (h i)

section Ordered

variable [LinearOrder C]

/-- Last odd entry. -/
structure Active (t : Ticket C N) (i : C) : Prop where
  here : (t i).val % 2 = 1
  later (j : C) : i < j → (t j).val % 2 = 0

variable {t u : Ticket C N} {i j : C}

theorem Active.enabled (h : t.Active i) : t.Enabled i := by
  have := h.here
  unfold Enabled
  omega

theorem Active.unique (h : t.Active i) (k : t.Active j) : i = j := by
  rcases lt_trichotomy i j with l | e | l
  · exact absurd (h.later _ l) (by rw [k.here]; decide)
  · exact e
  · exact absurd (k.later _ l) (by rw [h.here]; decide)

/-- Move (used when enabled). -/
def step (t : Ticket C N) (i : C) : Ticket C N := fun j =>
  let x := (t j).val
  if j < i then t j
  else if i < j then ⟨x - x % 2, lt_of_le_of_lt (Nat.sub_le _ _) (t j).isLt⟩
  else ⟨x - (1 - x % 2), lt_of_le_of_lt (Nat.sub_le _ _) (t j).isLt⟩

theorem step_earlier (t : Ticket C N) (h : j < i) : step t i j = t j := by
  simp only [step, ite_eq_left h]

theorem step_later (t : Ticket C N) (h : i < j) :
    (step t i j).val = (t j).val - (t j).val % 2 := by
  simp only [step, ite_eq_right h.not_gt, ite_eq_left h]

theorem step_here (t : Ticket C N) (i : C) :
    (step t i i).val = (t i).val - (1 - (t i).val % 2) := by
  simp only [step, ite_eq_right (lt_irrefl i)]

theorem step_congr_apply (i : C) (h : t j = u j) : step t i j = step u i j := by
  simp only [step, h]

theorem step_le (t : Ticket C N) (i : C) : step t i ≤ t := by
  intro j
  dsimp only [step]
  split
  · exact le_rfl
  split <;> exact Fin.mk_le_mk.mpr (Nat.sub_le _ _)

theorem step_mono (h : t ≤ u) (i : C) : step t i ≤ step u i := by
  intro j
  have := Fin.le_def.mp (h j)
  rw [Fin.le_def]
  rcases lt_trichotomy i j with l | rfl | l
  · rw [step_later _ l, step_later _ l]
    omega
  · rw [step_here, step_here]
    omega
  · rwa [step_earlier _ l, step_earlier _ l]

theorem Active.step_eq (h : t.Active i) : step t i = t := by
  funext j
  rcases lt_trichotomy i j with l | rfl | l
  · exact Fin.ext (by rw [step_later _ l, h.later _ l, Nat.sub_zero])
  · exact Fin.ext (by rw [step_here, h.here, Nat.sub_self, Nat.sub_zero])
  · exact step_earlier _ l

theorem Enabled.active_step (e : t.Enabled i) : (step t i).Active i where
  here := by rw [step_here]; unfold Enabled at e; omega
  later j l := by rw [step_later _ l]; omega

end Ordered

/-! ## Fresh counts and refills -/

/-- Ticket from counts, e.g. the degree in each color. -/
def fresh (N : ℕ) (w : C → ℕ) : Ticket C N :=
  fun i => ⟨2 * min N (w i), Nat.lt_succ_iff.mpr (Nat.mul_le_mul_left _ (min_le_left _ _))⟩

theorem val_fresh (N : ℕ) (w : C → ℕ) (i : C) :
    (fresh N w i).val = 2 * min N (w i) := by
  unfold fresh
  rfl

theorem fresh_even (N : ℕ) (w : C → ℕ) (i : C) : (fresh N w i).val % 2 = 0 :=
  Nat.mul_mod_right ..

theorem fresh_mono (N : ℕ) {w w' : C → ℕ} (h : w ≤ w') : fresh N w ≤ fresh N w' :=
  fun i => Nat.mul_le_mul_left _ (min_le_min le_rfl (h i))

open Classical in
/-- Refill a set of colors from counts. -/
def refill (t : Ticket C N) (s : Set C) (w : C → ℕ) : Ticket C N :=
  fun i => if i ∈ s then fresh N w i else t i

variable {t u : Ticket C N} {s : Set C} {w w' : C → ℕ} {i : C}

theorem refill_of_mem (hi : i ∈ s) : refill t s w i = fresh N w i := ite_eq_left hi

theorem refill_of_notMem (hi : i ∉ s) : refill t s w i = t i := ite_eq_right hi

@[simp] theorem refill_fresh : refill (fresh N w) s w = fresh N w := by
  funext i
  simp only [refill, ite_self]

theorem refill_mono (ht : t ≤ u) (hw : w ≤ w') : refill t s w ≤ refill u s w' := by
  intro i
  unfold refill
  split
  · exact fresh_mono N hw i
  · exact ht i

theorem refill_enabled_of_notMem (hi : i ∉ s) (e : t.Enabled i) :
    (refill t s w).Enabled i := by
  unfold Enabled
  rwa [refill_of_notMem hi]

theorem refill_enabled_of_mem (hi : i ∈ s) (pos : 0 < w i) (cap : w i ≤ N) :
    (refill t s w).Enabled i := by
  unfold Enabled
  rw [refill_of_mem hi, val_fresh, min_eq_right cap]
  exact Nat.mul_pos (by decide) pos

/-- Refilling commutes with moves outside the set. -/
theorem step_refill [LinearOrder C] (hi : i ∉ s) :
    step (refill t s w) i = refill (step t i) s w := by
  funext j
  by_cases hj : j ∈ s
  · rw [refill_of_mem hj]
    rcases lt_trichotomy i j with l | rfl | l
    · exact Fin.ext (by rw [step_later _ l, refill_of_mem hj, fresh_even, Nat.sub_zero])
    · exact (hi hj).elim
    · rw [step_earlier _ l, refill_of_mem hj]
  · rw [refill_of_notMem hj]
    exact step_congr_apply _ (refill_of_notMem hj)

/-- One more associated leaf affords a move. -/
theorem refill_lt_step [LinearOrder C] (hs : IsUpperSet s) (hi : i ∈ s)
    (hw : w ≤ w') (hw' : w i < w' i) (cap : w' i ≤ N) :
    refill t s w < step (refill t s w') i := by
  have hi' : refill t s w i < step (refill t s w') i i := by
    rw [Fin.lt_def, step_here, refill_of_mem hi, refill_of_mem hi, fresh_even, val_fresh,
      val_fresh, min_eq_right cap]
    omega
  refine lt_of_le_not_ge ?_ (fun h => hi'.not_ge (h i))
  intro j
  rcases lt_trichotomy i j with l | rfl | l
  · have hj := hs l.le hi
    rw [Fin.le_def, step_later _ l, refill_of_mem hj, refill_of_mem hj,
      fresh_even, Nat.sub_zero]
    exact fresh_mono _ hw _
  · exact hi'.le
  · rw [step_earlier _ l]
    exact refill_mono le_rfl hw _

/-! ## Mass -/

variable [Finite C]

def mass (t : Ticket C N) : ℕ :=
  letI := Fintype.ofFinite C
  ∑ i, (t i).val

theorem mass_mono (h : t ≤ u) : t.mass ≤ u.mass :=
  Finset.sum_le_sum fun i _ => h i

theorem mass_lt (h : t < u) : t.mass < u.mass := by
  obtain ⟨i, hi⟩ : ∃ i, t i ≠ u i := by
    by_contra! he
    exact h.ne (funext he)
  let := Fintype.ofFinite C
  exact Finset.sum_lt_sum (fun j _ => Fin.le_def.mp (h.le j))
    ⟨i, Finset.mem_univ _, Fin.lt_def.mp ((h.le i).lt_of_ne hi)⟩

theorem Enabled.mass_step_lt [LinearOrder C] (e : t.Enabled i) (h : ¬ t.Active i) :
    (step t i).mass < t.mass := by
  apply mass_lt
  refine (step_le _ _).lt_of_ne ?_
  intro he
  exact h (he ▸ e.active_step)

theorem mass_le (t : Ticket C N) : t.mass ≤ Nat.card C * (2 * N) := by
  let := Fintype.ofFinite C
  calc
    t.mass ≤ ∑ _ : C, 2 * N := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (t i).isLt
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]; rfl

end Ticket

end
end

/-! ## Grammars of effective kernels -/

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom]
variable {σ β : Type}

/-! ## Hull algebras -/

section
variable {X R : Type} [Prices X] [Reps X R]

/-- Ungraded stable algebra. -/
structure Coeffs (P : (β → X → KC) → Prop) : Prop extends Hull.Stable P where
  one : P 1
  mul {f g} : P f → P g → P (f * g)

/-- Graded stable algebra. -/
structure Alg (D : Set (MI σ)) (G : MI σ → (β → X → KC) → Prop) : Prop where
  down : MI.Down D
  stable {d} : d ∈ D → Hull.Stable (G d)
  one : G 0 1
  mul {d d' f g} : d + d' ∈ D → G d f → G d' g → G (d + d') (f * g)

theorem Coeffs.const {P : (β → X → KC) → Prop} (a : Coeffs P) (z : KC) :
    P (fun _ _ => z) := by
  have h := a.smul z a.one
  change P (fun _ _ => z * 1) at h
  rwa [mul_one] at h

variable {D : Set (MI σ)} {G : MI σ → (β → X → KC) → Prop}
variable {f g : β → X → KC}

theorem Alg.coeff_mul {d} (a : Alg D G) (hd : d ∈ D) (hf : G 0 f) (hg : G d g) :
    G d (f * g) := by
  simpa only [zero_add] using a.mul (by rwa [zero_add]) hf hg

theorem Alg.coeffs (a : Alg D G) : Coeffs (G 0) where
  toStable := a.stable a.down.zero
  one := a.one
  mul := a.coeff_mul a.down.zero

end

/-! ## Grammars -/

variable {α ρ : Type} {ι : α → Type}

/-- Coordinates for fields: clock shifts, spectator variables,
spacetime. -/
abbrev Site (ι : α → Type) (ρ : Type) := Clocks ι × (ρ → K) × K4

/-- Scalar fields, allowing arbitrary indexing (e.g. by scenarios).
Liftability is joint in site but not in the index. -/
abbrev Sheet (β : Type) (ι : α → Type) (ρ : Type) := β → Site ι ρ → KC

/-- Graded predicates on sheets. -/
abbrev Grammar (σ β : Type) (ι : α → Type) (ρ : Type) :=
  MI σ → Sheet β ι ρ → Prop

/-- Spacetime derivative (at fixed shifts). -/
def Sheet.dx (i : Fin 4) (f : Sheet β ι ρ) : Sheet β ι ρ :=
  fun b p => difZ (fun x => f b (p.1, p.2.1, x)) p.2.2 (Pi.single i 1)

/-- Treat the spectator as an additional arbitrary parameter. -/
def Sheet.slice (f : Sheet β ι ρ) : β × (ρ → K) → Clocks ι × K4 → KC :=
  fun b p => f b.1 (p.1, b.2, p.2)

/-- Inverse of `Sheet.slice`. -/
def Sheet.gather (f : β × (ρ → K) → Clocks ι × K4 → KC) : Sheet β ι ρ :=
  fun b p => f (b, p.2.1) (p.1, p.2.2)

/-- The predicate when treating the spectator as a parameter. -/
def Grammar.sliced (G : Grammar σ β ι ρ) :
    MI σ → (β × (ρ → K) → Clocks ι × K4 → KC) → Prop :=
  fun d f => G d (Sheet.gather f)

variable [LinearOrder α]

section
variable [Finite α] [∀ a, Finite (ι a)]

/-- Mean in clocks before a cut. -/
def Sheet.before (s : Set α) (f : Sheet β ι ρ) : Sheet β ι ρ :=
  fun b => Clocks.before s (f b)

/-- Projection for one clock axis. -/
def Sheet.proj (a : α) (f : Sheet β ι ρ) : Sheet β ι ρ :=
  fun b => Clocks.proj a (f b)

/-- Basic conditions at a cut. We will typically have also
a common width of regularity. -/
structure Sound (D : Set (MI σ)) (s : Set α) (G : Grammar σ β ι ρ) : Prop
    extends Alg D G where
  cut : IsLowerSet s
  free {d f} : d ∈ D → G d f → ∀ b, Clocks.Free s (f b)
  dx {d f} : d ∈ D → G d f → ∀ i, G d (Sheet.dx i f)

/-- Link from a faster grammar to a slower one. -/
structure Link (D : Set (MI σ)) (s t : Set α) (G H : Grammar σ β ι ρ) : Prop where
  sub : s ⊆ t
  lift {d f} : d ∈ D → H d f → G d f
  lower {d f} : d ∈ D → G d f → H d (Sheet.before t f)
  before {u d f} : IsLowerSet u → s ⊆ u → u ⊆ t →
    d ∈ D → G d f → G d (Sheet.before u f)

end

variable {C : Type} [LinearOrder C] {N : ℕ}

/-- Family of grammars at a cut with movement tickets for colors.
The edges are indexed by color (some can have none). -/
structure Theory (D : Set (MI σ)) (s : Set α)
    (E : C → Set (Sheet β ι ρ → Sheet β ι ρ))
    (G : Ticket C N → Grammar σ β ι ρ) : Prop where
  sound (t) : Sound D s (G t)
  mono {t u d f} : t ≤ u → d ∈ D → G t d f → G u d f
  edge {t i op d f} : Ticket.Enabled t i → op ∈ E i →
    d ∈ D → G (Ticket.step t i) d f → G t d (op f)

/-- At the active color can reuse a ticket indefinitely. -/
theorem Theory.edge_active {D s E} {G : Ticket C N → Grammar σ β ι ρ}
    (h : Theory D s E G) {t : Ticket C N} {i op d f}
    (ha : t.Active i) (ho : op ∈ E i) (hd : d ∈ D) (hf : G t d f) :
    G t d (op f) :=
  h.edge ha.enabled ho hd (ha.step_eq.symm ▸ hf)

/-! ## Tickets from counts -/

/-- Counts (e.g. of wave leaves) for the ticket mechanism. -/
structure Counts (D : Set (MI σ)) (N : ℕ) (w : MI σ → C → ℕ) : Prop where
  add {d d'} : d + d' ∈ D → w (d + d') = w d + w d'
  bound {d} : d ∈ D → ∀ i, w d i ≤ N

/-- Grammar using tickets just from counts at each degree. -/
def counted (w : MI σ → C → ℕ)
    (G : Ticket C N → Grammar σ β ι ρ) : Grammar σ β ι ρ :=
  fun d => G (Ticket.fresh N (w d)) d

variable {D : Set (MI σ)} {w : MI σ → C → ℕ}

omit [Zoom] [LinearOrder C] in
theorem Counts.left (h : Counts D N w) {d d'} (hd : d + d' ∈ D) :
    w d ≤ w (d + d') := by
  rw [h.add hd]
  exact fun _ => Nat.le_add_right ..

omit [Zoom] [LinearOrder C] in
theorem Counts.right (h : Counts D N w) {d d'} (hd : d + d' ∈ D) :
    w d' ≤ w (d + d') := by
  rw [h.add hd]
  exact fun _ => Nat.le_add_left ..

theorem Theory.sound_counted {s E} {G : Ticket C N → Grammar σ β ι ρ}
    (h : Theory D s E G) (hw : Counts D N w) :
    Sound D s (counted w G) where
  cut := (h.sound 0).cut
  down := (h.sound 0).down
  stable hd := (h.sound _).stable hd
  one := (h.sound _).one
  mul hdd hf hg := (h.sound _).mul hdd
    (h.mono (Ticket.fresh_mono N (hw.left hdd)) ((h.sound 0).down.mem hdd
      (fun _ => Nat.le_add_right ..)) hf)
    (h.mono (Ticket.fresh_mono N (hw.right hdd)) ((h.sound 0).down.mem hdd
      (fun _ => Nat.le_add_left ..)) hg)
  free hd hf := (h.sound _).free hd hf
  dx hd hf := (h.sound _).dx hd hf

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL
