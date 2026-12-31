module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.KickDefs

@[expose] public section
noncomputable section

open Set Metric

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal

variable {d : ℕ}

/-- A branch of an instruction, given by a word of elementary maps. `K` is the
compact set of inputs. The transitions we follow usually use a subset strictly
inside this input patch. -/
structure Version (d : ℕ) where
  K : Set (PC d)
  word : Word d

def Version.G (v : Version d) : PC d ≃ PC d := v.word.equiv

def Version.image (v : Version d) : Set (PC d) := v.G '' v.K

/-- Identity version for waiting. -/
def wait (K : Set (PC d)) : Version d := ⟨K, []⟩

abbrev Slot (d : ℕ) := Set (Version d)

/-- Requirement on external slots: all versions commute with translations
along one common dyadic direction. In particular an elementary slot consisting
of translations or centered shears in a fixed direction works. -/
def HasAxis (S : Slot d) : Prop :=
  ∃ u : PC d, u ≠ 0 ∧ (∀ i, IsDyad (u.1 i)) ∧ (∀ i, IsDyad (u.2 i)) ∧
    ∀ v ∈ S, ∀ z : PC d, ∀ t : ℝ, v.G (z + t • u) = v.G z + t • u

structure Version.Regular (v : Version d) (patch : Set (PC d) → Prop := Convex ℝ) : Prop where
  compact : IsCompact v.K
  /-- Usually convex; sometimes generalized to a symplectic image of a convex set. -/
  convex : patch v.K
  nonempty : (interior v.K).Nonempty
  dyadic : v.word.Dyadic

structure RegularSlot (S : Slot d) (patch : Set (PC d) → Prop := Convex ℝ) : Prop where
  finite : S.Finite
  version (v : Version d) : v ∈ S → v.Regular patch
  inputs : S.Pairwise (fun v w => Disjoint v.K w.K)
  outputs : S.Pairwise (fun v w => Disjoint v.image w.image)

/-! ## Request -/

/--
* Through versions in `left`, the distinguished slot `air`, and `right`.
* Default reservations: at the distinguished slot leave free, on both sides, the closed ball of
  radius `radius` (sup norm), for sending and receiving passages.
* On going cyclically back from `right` to `left`, the enlargement will include
  additional slots each containing the identity version for `wrapRadius`.
-/
structure Request (d : ℕ) where
  left : List (Slot d)
  air : Slot d
  right : List (Slot d)
  radius : ℝ
  wrapRadius : ℝ

namespace Request

def hole (q : Request d) : Set (PC d) := closedBall 0 q.radius

/-- Central fiber reserved for depth changes. -/
def axis (q : Request d) : Set (PC d) := {z ∈ q.hole | z.1 = 0}

def wrap (q : Request d) : Version d := wait (closedBall 0 q.wrapRadius)

def slots (q : Request d) : List (Slot d) := q.left ++ [q.air] ++ q.right

structure Valid (q : Request d) (patch : Set (PC d) → Prop := Convex ℝ)
    (holes := q.hole) (axes := fun _ : Bool => q.axis) : Prop where
  pos : 0 < q.radius
  wrap_pos : 0 < q.wrapRadius
  regular : ∀ S ∈ q.slots, RegularSlot S patch
  hasAxis : ∀ S ∈ q.slots, HasAxis S
  left : q.left ≠ []
  right : q.right ≠ []
  air : ∀ v ∈ q.air, v.word = [] ∧ Disjoint v.K holes
  send : ∀ v ∈ q.left.getLast left, Disjoint v.image (axes false)
  recv : ∀ v ∈ q.right.head right, Disjoint v.K (axes true)

end Request

/-! ## Machine -/

/-- Machine alphabet and clock.
`gate` is the phase of the distinguished slot (where the itinerary may be
interrupted). `cut` is the phase at the cut of the reproduction schedule.
Coordinates of each phase live in a disk of radius `radius`.
-/
structure Machine (d : ℕ) where
  Phase : Type
  next : Equiv.Perm Phase
  slot : Phase → Slot d
  gate : Phase
  cut : Phase
  radius : ℝ

namespace Machine

variable {m : Machine d}

def disk (m : Machine d) : Set (PC d) := closedBall 0 m.radius

/-- Versions labeled with their phases. -/
structure Edge (m : Machine d) extends Version d where
  src : m.Phase
  mem : toVersion ∈ m.slot src

def Edge.tgt (e : m.Edge) : m.Phase := m.next e.src

/-- A list of edges with matching phases (no requirement that they
be traversable on a common data set). -/
def Trail (m : Machine d) : m.Phase → List m.Edge → m.Phase → Prop
  | p, [], q => p = q
  | p, e :: es, q => p = e.src ∧ Trail m e.tgt es q

/-- External slots embedded as subsets of successive slots. -/
def Includes (m : Machine d) : m.Phase → List (Slot d) → m.Phase → Prop
  | p, [], q => p = q
  | p, S :: ss, q => S ⊆ m.slot p ∧ Includes m (m.next p) ss q

structure Regular (m : Machine d) (patch : Set (PC d) → Prop := Convex ℝ) : Prop where
  finite : Finite m.Phase
  cyclic : ∀ p q : m.Phase, ∃ n : ℕ, (m.next^[n]) p = q
  slot (p : m.Phase) : RegularSlot (m.slot p) patch
  input (e : m.Edge) : e.K ⊆ ball 0 m.radius
  output (e : m.Edge) : e.image ⊆ ball 0 m.radius

structure Enlarges (m : Machine d) (q : Request d) (patch : Set (PC d) → Prop := Convex ℝ)
    (holes := q.hole) : Prop extends m.Regular patch where
  radius : q.radius < m.radius
  schedule :
    ∃ p r : m.Phase, ∃ n : ℕ, q.slots.length + n = Nat.card m.Phase ∧
      m.Includes p q.left m.gate ∧ m.Includes (m.next m.gate) q.right r ∧
      m.Includes r (List.replicate n {q.wrap}) p
  air : q.air ⊆ m.slot m.gate
  wait : ∀ v ∈ m.slot m.gate, v.word = [] ∧ Disjoint v.K holes

variable {patch : Set (PC d) → Prop}

lemma Regular.edge (h : m.Regular patch) (e : m.Edge) : e.Regular patch :=
  (h.slot e.src).version _ e.mem

lemma Regular.finite_edge (h : m.Regular patch) : Finite m.Edge := by
  have := h.finite
  have (p : m.Phase) : Finite (m.slot p) := (h.slot p).finite
  exact Finite.of_surjective
    (fun x : (p : m.Phase) × (m.slot p) => (⟨x.2, x.1, x.2.property⟩ : m.Edge))
    fun e => ⟨⟨e.src, e.toVersion, e.mem⟩, rfl⟩

lemma Trail.append {p q r : m.Phase} {l₁ l₂ : List m.Edge}
    (h₁ : m.Trail p l₁ q) (h₂ : m.Trail q l₂ r) :
    m.Trail p (l₁ ++ l₂) r := by
  induction l₁ generalizing p with
  | nil =>
    rw [Trail] at h₁
    rwa [List.nil_append, h₁]
  | cons e es ih =>
    rw [Trail] at h₁
    rw [List.cons_append, Trail]
    exact ⟨h₁.1, ih h₁.2⟩

end Machine
end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal
