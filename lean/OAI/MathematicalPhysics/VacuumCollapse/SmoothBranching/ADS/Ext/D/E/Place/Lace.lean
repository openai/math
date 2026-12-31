module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Shape

/-!
# Packet combinatorics

Properties of the finite hypergraphs used to allocate resonances (F.D3, ADS dann).
Partite, linear hypergraphs; in the filler we allow *one* relation among rows of
the incidence matrix for each square (see Shape). The main tools here:

* `Dim.pack`, `Dim.packAvoid`: many disjoint sets of legs giving full row rank,
  respecting the tag assignments and with integer right inverses. Also resilient to
  removal of an edge or a component (for block extension arguments).
* `Dim.sparse`: row combinations whose visible support isn't much bigger than one
  edge are actually *multiples* of single rows.
* `Dim.earn`, `Dim.pairEarn`: integer null vectors for detecting nonresonance,
  with small disjoint supports so one can play different velocities on them, and
  use further rank bags in reserve.
* `Dim.address`: the tags can reconstruct edge ID.

All of these are over standard finite sets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

namespace Dim

variable (d : Dim) {k : Kind}

/-- Which parts hold the tag (`none` = public). -/
def vis (p : d.Part) : Option d.Tag → Prop
  | none => True
  | some t => d.sees p t

instance : DecidableRel d.vis := by
  intro p t; cases t <;> unfold vis <;> infer_instance

lemma hidden_vis (t : Option d.Tag) :
    ({p | ¬ d.vis p t} : Finset d.Part).card ≤ d.base := by
  cases t with
  | none => simp [vis]
  | some t => exact d.hidden_bound t

/-! ## Bags -/

/-- Removal regimes for block extension. -/
inductive Mask (d : Dim) (k : Kind)
  | clear
  | features
  | fiber (f : d.Fiber k)
  | edge (e : d.Edge k)

namespace Mask
variable {d}

/-- Removed equations. -/
def dead : d.Mask k → Set (d.Edge k)
  | .clear => ∅
  | .features => {e | d.Feature e}
  | .fiber f => Set.range (d.stitch f)
  | .edge e => {e}

/-- Remaining legs, after removing full support of removed equations. -/
def safe (m : d.Mask k) : Set (d.Leg k) :=
  {v | ∀ e ∈ m.dead, ¬ d.On e v}

end Mask

/--
A set of visible legs giving full rank, also for masked systems. Plus contacts in
both halves (especially useful for a star).
-/
structure Bag (d : Dim) (k : Kind) (t : Option d.Tag) where
  set : Set (d.Leg k)
  visible : ∀ v ∈ set, d.vis (d.part v) t
  left : ∃ v ∈ set, d.part v ∈ d.half
  right : ∃ v ∈ set, d.part v ∉ d.half
  /-- Uniform integer solution operator after removal. -/
  strips (m : d.Mask k) : ∃ r : d.Edge k → d.Leg k → ℤ,
    (∀ e, Function.support (r e) ⊆ set ∩ m.safe) ∧
    ∀ {A : Type} [AddCommGroup A] (y : d.Edge k → A), d.Balanced y →
      (∀ e ∈ m.dead, y e = 0) → d.bill (fun v => ∑ e, r e v • y e) = y

namespace Bag
variable {d} {t : Option d.Tag} (b : d.Bag k t)

lemma solve (m : d.Mask k) {A : Type} [AddCommGroup A] (y : d.Edge k → A)
    (hy : d.Balanced y) (h0 : ∀ e ∈ m.dead, y e = 0) :
    ∃ x, Function.support x ⊆ b.set ∩ m.safe ∧ d.bill x = y := by
  obtain ⟨r, hs, h⟩ := b.strips m
  refine ⟨_, ?_, h y hy h0⟩
  intro v hv
  by_contra hnv
  apply hv
  exact Finset.sum_eq_zero fun e _ =>
    have hz : r e v = 0 := Classical.byContradiction fun h => hnv (hs e h)
    by rw [hz, zero_smul]

lemma key_exists (a : d.Seat k) :
    ∃ x : d.Leg k → ℤ, Function.support x ⊆ b.set ∧
      ∀ a' : d.Seat k, d.bill x a'.val = if a' = a then 1 else 0 := by
  obtain ⟨x, hs, hx⟩ := b.solve .clear _
    (d.balanced_settle (fun e => if e = a.val then (1 : ℤ) else 0))
    (fun _ h => False.elim h)
  refine ⟨x, hs.trans Set.inter_subset_left, fun a' => ?_⟩
  rw [hx, d.settle_keep _ a'.property]
  exact if_congr Subtype.coe_inj rfl rfl

/-- Column of a right inverse to the incidence matrix (basis rows only). -/
def key (a : d.Seat k) : d.Leg k → ℤ := (b.key_exists a).choose

lemma key_support (a) : Function.support (b.key a) ⊆ b.set :=
  (b.key_exists a).choose_spec.1

lemma key_bill (a a' : d.Seat k) :
    d.bill (b.key a) a'.val = if a' = a then 1 else 0 :=
  (b.key_exists a).choose_spec.2 a'

end Bag

/-! ## Earnings predicates -/

/-- Extra half-row on a star. -/
def hem (v : d.Leg k) : Prop := k = .star ∧ d.part v ∈ d.half
instance : DecidablePred (d.hem (k := k)) := by unfold hem; infer_instance

variable {A : Type} [AddCommGroup A]

/-- Row combination on the visible legs in `s`. -/
def InRow (t : Option d.Tag) (y : d.Leg k → A) (s : Set (d.Leg k)) : Prop :=
  ∃ z, ∀ v ∈ s, d.vis (d.part v) t → y v = d.load z v

/-- Visible row combination, allowing also the hem. -/
def InHem (t : Option d.Tag) (y : d.Leg k → A) : Prop :=
  ∃ c, d.InRow t (fun v => y v - if d.hem v then c else 0) Set.univ

/-- Integer kernel vector `x` detecting that `y` isn't a row combination. -/
def Profit (t : Option d.Tag) (y : d.Leg k → A) (x : d.Leg k → ℤ) : Prop :=
  (∀ v ∈ Function.support x, d.vis (d.part v) t) ∧
  d.bill x = 0 ∧ ∑ v, x v • y v ≠ 0

end Dim

/-! ## Main results -/

/-- Packet graph theory. Lemmas available in namespace `Dim`. -/
class Lace : Prop where
  /-- Simultaneously pack disjoint rank bags, avoiding the given small set of parts. -/
  packAvoid (d : Dim) (k : Kind) {I : Type} [Fintype I] (tag : I → Option d.Tag)
    (size : 32 * Fintype.card I ≤ d.order) (s : Finset d.Part) (hs : s.card ≤ 100) :
      ∃ b : ∀ i, d.Bag k (tag i),
        Pairwise (fun i j => Disjoint (b i).set (b j).set) ∧
        ∀ i, ∀ v ∈ (b i).set, d.part v ∉ s

  /-- A small visible support forces the full combination to be a multiple of a row. -/
  sparse (d : Dim) {k : Kind} {A : Type} [AddCommGroup A] (t : Option d.Tag)
    (z : d.Edge k → A) (s : Finset (d.Leg k)) (hs : s.card ≤ d.order + 3)
    (h : ∀ v, d.vis (d.part v) t → v ∉ s → d.load z v = 0) :
      ∃ e c, ∀ v, d.load z v = if d.On e v then c else 0

  /-- Longitude mismatch: get a detecting vector, annihilating also the hem. -/
  earn (d : Dim) {k : Kind} {A : Type} [AddCommGroup A] {t : Option d.Tag}
    {y : d.Leg k → A} (h : ¬ d.InHem t y) :
      ∃ s : Finset d.Part, s.card ≤ 5 ∧ ∃ x : d.Leg k → ℤ,
        Function.support x ⊆ {v | d.part v ∈ s} ∧
        d.Profit t y x ∧ ∑ v, (if d.hem v then x v else 0) = 0

  /-- Mismatch modulo any common single leg: get two disjoint detecting vectors. -/
  pairEarn (d : Dim) {k : Kind} {A : Type} [AddCommGroup A] {I : Type}
    (tag : I → Option d.Tag) (y : I → d.Leg k → A)
    (h : ¬ ∃ v, ∀ i, d.InRow (tag i) (y i) {v}ᶜ) :
      ∃ s : Finset d.Part, s.card ≤ 10 ∧ ∃ i j x x',
        d.Profit (tag i) (y i) x ∧ d.Profit (tag j) (y j) x' ∧
        Disjoint (Function.support x) (Function.support x') ∧
        Function.support x ∪ Function.support x' ⊆ {v | d.part v ∈ s}

  /-- Common visibility. -/
  triple (d : Dim) (s : Finset d.Tag) (h : s.card ≤ 3) :
      ∃ p, ∀ t ∈ s, d.sees p t

  /-- The tags can pay a common ID. -/
  address (d : Dim) (k : Kind) :
      ∃ (χ : d.Edge k → ℤ) (mark : d.Tag → d.Leg k → ℤ),
        Function.Injective χ ∧ (∀ t v, ¬ d.sees (d.part v) t → mark t v = 0) ∧
          (∀ t, d.bill (mark t) = χ)

  /-- All tags available in three disjoint zones. -/
  zoning (d : Dim) :
      ∃ zone : d.Part → Fin 3, ∀ i t, ∃ p, zone p = i ∧ d.sees p t

  /-- Peeling in an individual fabric. -/
  peel (d : Dim) (s : Finset d.Point) (hne : s.Nonempty) (hs : s.card ≤ 3) :
      ∃ e : d.Stripe, ∃! v, v ∈ s ∧ d.On (k := .square) e v

namespace Dim

export Lace (packAvoid sparse earn pairEarn triple address zoning peel)

theorem pack (d : Dim) [Lace] (k : Kind) {I : Type} [Fintype I] (tag : I → Option d.Tag)
    (size : 32 * Fintype.card I ≤ d.order) :
    ∃ b : ∀ i, d.Bag k (tag i), Pairwise (fun i j => Disjoint (b i).set (b j).set) := by
  obtain ⟨b, h, -⟩ := d.packAvoid k tag size ∅ (by simp)
  exact ⟨b, h⟩

end Dim

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place
