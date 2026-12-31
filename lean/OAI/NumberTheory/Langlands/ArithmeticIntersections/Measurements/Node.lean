module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.SafeBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Clock

/-!
# Valid looms as binary trees with two kinds of leaves

These are shared between deck building for arithmetic and for LAND.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Filter
open scoped Ac Topology

variable {I : Type}

abbrev Clock.timer (c : Clock I) : Directed.Timer I where
  u := c.U.ultra
  n := c.n
  pos := c.pos
  top := c.top

namespace Directed.Spindle

/-- Horizontal leaf. -/
structure Cable (c : Clock I) where
  box : I → Box
  energy : I → ℝ
  size : WireSize c.timer box energy

variable {c : Clock I}

namespace Cable

abbrev pair (a b : Cable c) : Cable c where
  box i := (a.box i).prod (b.box i)
  energy := a.energy + b.energy
  size := a.size.prod b.size

abbrev wire (a : Cable c) : PureWire c where
  idx i := (a.box i).Ix
  energy := a.energy
  bounded_energy := by
    obtain ⟨m, h⟩ := a.size.lower
    obtain ⟨M, g⟩ := a.size.energy
    refine ⟨max (-m) M, ?_⟩
    filter_upwards [h, g] with i hi gi
    exact ⟨(neg_le.mp (le_max_left ..)).trans hi,
      gi.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))⟩
  bounded_mass := by
    obtain ⟨_, r, _, h⟩ := size_iff.mp a.size.size
    exact ⟨r, h.mono fun _ hi ↦ hi.2⟩

lemma wire_pair (a b : Cable c) : (a.pair b).wire = a.wire.tensor b.wire := rfl

end Cable

variable {V : Type}

abbrev Marks (I V : Type) := (I → V) → (I → ℝ) → Prop

/-- Vertical leaf. -/
structure Jug (w : Marks I V) where
  val : I → V
  energy : I → ℝ
  ok : w val energy

/-- A valid loom (forgetting colors). -/
structure Node (c : Clock I) (w : Marks I V) where
  val : Loom I V
  ok : Loom.ok c.timer w val

namespace Node

variable {w : Marks I V}

abbrev one : Node c w := ⟨.one, trivial⟩
abbrev hor (a : Cable c) : Node c w := ⟨.hor a.box a.energy, a.size⟩
abbrev vert (x : Jug w) : Node c w := ⟨.vert x.val x.energy, x.ok⟩
abbrev pair (X Y : Node c w) : Node c w := ⟨.pair X.val Y.val, X.ok, Y.ok⟩

universe u

abbrev ind {motive : Node c w → Sort u}
    (one : motive one)
    (hor : ∀ a, motive (.hor a))
    (vert : ∀ x, motive (.vert x))
    (pair : ∀ X Y, motive X → motive Y → motive (.pair X Y))
    (X : Node c w) : motive X :=
  Loom.rec (motive := fun s ↦ ∀ h, motive ⟨s, h⟩)
    (fun _ ↦ one)
    (fun _ _ h ↦ vert ⟨_, _, h⟩)
    (fun _ _ h ↦ hor ⟨_, _, h⟩)
    (fun _ _ i j h ↦ pair _ _ (i h.1) (j h.2)) X.val X.ok

abbrev energy (X : Node c w) := X.val.energy

/-- Blank rack realizing the node, for stating colorless laws on Safe arrows. -/
abbrev rack (X : Node c w) : Rack I V Unit :=
  ⟨X.val, ind (motive := fun X ↦ X.val.Palette Unit)
    () (fun _ ↦ ()) (fun _ ↦ 0) (fun _ _ ↦ Prod.mk) X⟩

variable {C : Ac.{0}} [Tensor C]

abbrev obj {w : Marks I C} (X : Node c w) : I → C := X.rack.obj

end Node

variable {C : Ac.{0}} [Tensor C]

/-- Kept as a conjunction, not a kit-specific predicate; nodes the same
for kits agreeing on ranks and fits definitionally. -/
abbrev marks (c : Clock I) (k : Kit C) : Marks I C := fun X e ↦
  Size c.timer (fun i ↦ k.rank (X i)) e ∧
  ∃ r, ∀ᶠ i in c.timer.fl, k.fits (X i) (r * c.timer.N i)

abbrev Arbor (c : Clock I) (k : Kit C) := Node c (marks c k)

variable {k : Kit C}

lemma Jug.healthy (x : Jug (marks c k)) : Healthy c.timer k x.val x.energy :=
  ⟨x.ok.1, x.ok.2⟩

abbrev node {H : Type} (A : Rack I C H) (ha : A.Valid c.timer k) : Arbor c k :=
  ⟨A.shape, ha⟩

abbrev SafeMap (X Y : Arbor c k) (f : Arr X.obj Y.obj) :=
  X.energy = Y.energy ∧ Temp c.timer k f

namespace Node

lemma valid (X : Arbor c k) : X.rack.Valid c.timer k := X.ok

abbrev mass (X : Arbor c k) := X.rack.mass c.timer k


lemma rack_pair (X Y : Arbor c k) :
    (X.pair Y).rack = X.rack.pair Y.rack := rfl

lemma mass_pair (X Y : Arbor c k) : (X.pair Y).mass = X.mass * Y.mass := by
  unfold mass
  rw [rack_pair]
  exact X.valid.mass_pair Y.valid

lemma mass_node {H : Type} (A : Rack I C H) (ha : A.Valid c.timer k) :
    (node A ha).mass = A.mass c.timer k := by
  unfold mass Rack.mass
  exact congrArg (limUnder c.timer.fl) rfl

lemma mass_hor (k : Kit C) (a : Cable c) :
    (hor a : Arbor c k).mass = a.wire.mass := by
  unfold mass Rack.mass PureWire.mass
  apply congrArg (limUnder c.timer.fl)
  funext i
  change k.rank ((a.box i).obj C) * _ = _
  rw [k.rank_box]
  rfl

end Node

lemma okNode {H : Type} {A B : Rack I C H} {f : Arr A.obj B.obj}
    (h : Safe c.timer k A B f) :
    SafeMap (node A h.src) (node B h.tgt) f :=
  ⟨h.balance, h.temp⟩


lemma SafeMap.seq {X Y Z : Arbor c k} {f g} (h : SafeMap X Y f) (h' : SafeMap Y Z g) :
    SafeMap X Z (fun i ↦ f i ≫ₐ g i) :=
  ⟨h.1.trans h'.1, h.2.seq h'.2⟩

lemma SafeMap.tensor {X Y Z P : Arbor c k} {f g} (h : SafeMap X Y f) (h' : SafeMap Z P g) :
    SafeMap (X.pair Z) (Y.pair P) (fun i ↦ f i ⊗ₐ g i) :=
  ⟨show X.energy + Z.energy = Y.energy + P.energy by rw [h.1, h'.1], h.2.tensor h'.2⟩

lemma safeId (X : Arbor c k) : SafeMap X X (fun _ ↦ aid _) :=
  ⟨rfl, temp_id ..⟩

end Directed.Spindle

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
