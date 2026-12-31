module

public import OAI.Geometry.PlaneColoring.Cover.Knot

/-!
# Incidence of wheels and pods

Wheels and pods share an incidence structure. Their vertices and sides are knots,
and an incident vertex and side are adjacent knots.

In a `Wheel`, the arc opposite `vert i` joins the vertices at indices `i - 1` and `i
+ 1`. The label records the narrow color other than the center color. Paired pods
use the same Boolean indices for their wide colors. Each pod has a root opposite its
base and a leg joining the root to each ear.

`Shape` is the union of the two families. A wheel is always kept. A pod is kept if
it is not strictly inside a wheel. We choose representatives by their knot sets, so
the choice of representative need not commute with rotations or reversals.

`Cover.Shapes` collects the incidence properties. `Cover.Recurrent` gives the
recurrence conditions.
-/

@[expose] public section

noncomputable section

open Filter Set _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover}

/-- Closed side of a unit circle, inside for true. -/
def closedSide (x : ℂ) (inside : Bool) : Set ℂ :=
  if inside then {z | dist z x ≤ 1} else {z | 1 ≤ dist z x}

/-- Closed shape and boundary, common to wheels and pods. -/
structure Cell (H : Cover) where
  K : Set ℂ
  center : Color
  verts : Set (Knot H)
  sides : Set (Knot H)
  inside : Knot H → Bool
  compact : IsCompact K
  regular : closure (interior K) = K
  connected_interior : IsConnected (interior K)
  connected_frontier : IsConnected (frontier K)
  finite_verts : verts.Finite
  finite_sides : sides.Finite
  nonempty_verts : verts.Nonempty
  inj_verts : InjOn Knot.x verts
  front_iff {z} : z ∈ frontier K ↔ ∃ s ∈ sides, z ∈ s.trace
  incident {v s : Knot H} : v.Adj s → (v ∈ verts ↔ s ∈ sides)
  center_side {s} : s ∈ sides → center ∈ H.narrow s.x
  side_constraint {s} : s ∈ sides → K ⊆ closedSide s.x (inside s)
  tight {s z} : s ∈ sides → z ∈ K → dist z s.x = 1 → z ∈ s.trace
  local_constraints {z} : z ∈ K → ∀ᶠ w in 𝓝 z,
    (∀ s ∈ sides, w ∈ closedSide s.x (inside s)) → w ∈ K

theorem Cell.closed (S : Cell H) : IsClosed S.K := S.compact.isClosed

theorem Cell.side_front (S : Cell H) {s} (h : s ∈ S.sides) :
    s.trace ⊆ frontier S.K :=
  fun _ hz => S.front_iff.mpr ⟨_, h, hz⟩

theorem Cell.side_K (S : Cell H) {s} (h : s ∈ S.sides) : s.trace ⊆ S.K :=
  (S.side_front h).trans S.closed.frontier_subset

/-- Wheel data before label-period theorem. -/
structure WheelBase (H : Cover) extends Cell H where
  n : ℕ
  vert : ℤ → Knot H
  label : ℤ → Color
  n_odd : Odd n
  n_ge : 5 ≤ n
  verts_eq : verts = range vert
  sides_eq : sides = verts
  vert_eq {i j} : vert i = vert j ↔ i ≡ j [ZMOD n]
  adj (i) : (vert i).Adj (vert (i+1))
  narrow (i) : H.narrow (vert i).x = {center, label i}
  wide (i) : H.wide (vert i).x = {label (i-1), label (i+1)}
  inside_vert (i) : inside (vert i) = true
  disk_test {z} : z ∈ K ↔ ∀ i, dist z (vert i).x ≤ 1

theorem WheelBase.vert_mem (W : WheelBase H) (i) : W.vert i ∈ W.verts :=
  W.verts_eq ▸ mem_range_self _

theorem WheelBase.vert_side (W : WheelBase H) (i) : W.vert i ∈ W.sides :=
  W.sides_eq ▸ W.vert_mem _

structure WheelCore (H : Cover) extends WheelBase H where
  period : ℕ
  period_cases : period = 3 ∨ period = 5
  period_dvd : period ∣ n
  label_eq {i j} : label i = label j ↔ i ≡ j [ZMOD period]

/-- Type I XOR pattern: distance to first vertex >1, to others <1.
Type II XOR pattern: reversed. -/
def xorPattern (x : ℂ) (u : Bool → ℂ) (typeI : Bool) : Set ℂ :=
  if typeI then {z | 1 < dist z x ∧ ∀ b, dist z (u b) < 1}
  else {z | dist z x < 1 ∧ ∀ b, 1 < dist z (u b)}

structure PodBase (H : Cover) extends Cell H where
  typeI : Bool
  root : Knot H
  ear : Bool → Knot H
  base : Knot H
  leg : Bool → Knot H
  fill : Color
  wide : Bool → Color
  wild : Bool → Color
  verts_eq : verts = insert root (range ear)
  sides_eq : sides = insert base (range leg)
  root_ne_ear (b) : root ≠ ear b
  ear_inj : Function.Injective ear
  base_adj (b) : base.Adj (ear b)
  leg_root (b) : (leg b).Adj root
  leg_ear (b) : (leg b).Adj (ear b)
  root_narrow : H.narrow root.x = {center, fill}
  root_wide : H.wide root.x = {wide false, wide true}
  ear_narrow (b) : H.narrow (ear b).x = {fill, wide b}
  ear_wide (b) : H.wide (ear b).x = {center, wild b}
  inside_base : inside base = !typeI
  inside_leg (b) : inside (leg b) = typeI
  chamber_full : (xorPattern base.x (fun b => (leg b).x) true).Nonempty →
    xorPattern base.x (fun b => (leg b).x) typeI ⊆ interior K
  roots_typeI : typeI = true → 1 < dist root.x base.x ∧ dist root.x base.x < Real.sqrt 3
  ear_single (b) : ¬H.Double (ear b).x
  double_typeI : H.Double root.x → typeI = true

namespace PodBase

variable (P : PodBase H)

theorem root_mem : P.root ∈ P.verts := P.verts_eq ▸ mem_insert _ _
theorem ear_mem (b) : P.ear b ∈ P.verts := P.verts_eq ▸ Or.inr (mem_range_self _)
theorem base_mem : P.base ∈ P.sides := P.sides_eq ▸ mem_insert _ _
theorem leg_mem (b) : P.leg b ∈ P.sides := P.sides_eq ▸ Or.inr (mem_range_self _)

structure Pairing (Q : PodBase H) : Prop where
  typeI_eq : P.typeI = Q.typeI
  center_eq : P.center = Q.fill
  wide_eq : P.wide = Q.wide
  root_eq : P.root = Q.base
  ear_eq : P.ear = Q.leg
  disjoint_verts : Disjoint P.verts Q.verts

end PodBase

structure PodCore (H : Cover) extends PodBase H where
  mate : PodBase H
  pairing : toPodBase.Pairing mate
  pairing' : mate.Pairing toPodBase

def PodCore.swap (P : PodCore H) : PodCore H :=
  ⟨P.mate, P.toPodBase, P.pairing', P.pairing⟩

@[simp] theorem PodCore.swap_swap (P : PodCore H) : P.swap.swap = P := rfl

abbrev ShapeCore (H : Cover) := WheelCore H ⊕ PodCore H

def ShapeCore.block : ShapeCore H → Set (Knot H)
  | .inl W => W.verts
  | .inr P => P.verts ∪ P.mate.verts

def ShapeCore.Canonical (S : ShapeCore H) : Prop :=
  Classical.choose (show ∃ R, block R = block S from ⟨S, rfl⟩) = S

/-- A wheel (canonical representative). -/
structure Wheel (H : Cover) extends WheelCore H where
  canonical : ShapeCore.Canonical (.inl toWheelCore)

/-- A pod. -/
structure Pod (H : Cover) extends PodCore H where
  canonical : ShapeCore.Canonical (.inr toPodCore) ∨
    ShapeCore.Canonical (.inr toPodCore.swap)

namespace Pod

variable (P : Pod H)

/-- Other pod of this six-cycle. -/
def partner : Pod H := ⟨P.toPodCore.swap, P.canonical.symm⟩

@[simp] theorem partner_partner : P.partner.partner = P := rfl
@[simp] theorem partner_typeI : P.partner.typeI = P.typeI := P.pairing'.typeI_eq
@[simp] theorem partner_center : P.partner.center = P.fill := P.pairing'.center_eq
@[simp] theorem partner_fill : P.partner.fill = P.center := P.pairing.center_eq.symm
@[simp] theorem partner_wide : P.partner.wide = P.wide := P.pairing'.wide_eq
@[simp] theorem partner_base : P.partner.base = P.root := P.pairing.root_eq.symm
@[simp] theorem partner_root : P.partner.root = P.base := P.pairing'.root_eq
@[simp] theorem partner_leg : P.partner.leg = P.ear := P.pairing.ear_eq.symm
@[simp] theorem partner_ear : P.partner.ear = P.leg := P.pairing'.ear_eq

theorem partner_verts : P.partner.verts = P.sides := by
  rw [P.partner.verts_eq, P.sides_eq, partner_root, partner_ear]

theorem partner_sides : P.partner.sides = P.verts := P.partner.partner_verts.symm

theorem disjoint_partner : Disjoint P.verts P.partner.verts :=
  P.pairing.disjoint_verts

theorem ne_partner : P ≠ P.partner := by
  intro h
  have := P.disjoint_partner
  rw [← h] at this
  exact disjoint_left.mp this P.root_mem P.root_mem

theorem base_narrow : H.narrow P.base.x = {P.fill, P.center} := by
  simpa only [partner_root, partner_center, partner_fill] using P.partner.root_narrow

theorem leg_narrow (b) : H.narrow (P.leg b).x = {P.center, P.wide b} := by
  simpa only [partner_ear, partner_fill, partner_wide] using P.partner.ear_narrow b

abbrev xorSet (t : Bool) : Set ℂ :=
  xorPattern P.root.x (fun b => (P.ear b).x) t

/-- Testing both patterns against the vertices of P. In particular in type I,
every point realizing the first pattern is interior to the partner. -/
theorem xor_full : (P.xorSet true).Nonempty →
    P.xorSet P.typeI ⊆ interior P.partner.K := by
  simpa only [partner_base, partner_leg, partner_typeI] using P.partner.chamber_full

end Pod

/-- The tagged union; use cases S to split into wheel W / pod P.
Cell fields are also available directly on S. -/
structure Shape (H : Cover) extends Cell H where
  kind : Wheel H ⊕ Pod H
  cell_eq : toCell = Sum.elim (fun W => W.toCell) (fun P => P.toCell) kind

namespace Shape

abbrev wheel (W : Wheel H) : Shape H := ⟨W.toCell, .inl W, rfl⟩
abbrev pod (P : Pod H) : Shape H := ⟨P.toCell, .inr P, rfl⟩

@[elab_as_elim, cases_eliminator, induction_eliminator]
def cases {motive : Shape H → Sort*} (S : Shape H)
    (wheel : ∀ W, motive (.wheel W))
    (pod : ∀ P, motive (.pod P)) : motive S := by
  obtain ⟨_, k, rfl⟩ := S
  cases k
  · exact wheel _
  · exact pod _

@[simp] theorem wheel_cell (W : Wheel H) : (wheel W).toCell = W.toCell := rfl
@[simp] theorem pod_cell (P : Pod H) : (pod P).toCell = P.toCell := rfl

@[simp] theorem wheel_inj {W W' : Wheel H} : wheel W = wheel W' ↔ W = W' :=
  ⟨fun h => Sum.inl.inj (congrArg kind h), congrArg _⟩

@[simp] theorem pod_inj {P P' : Pod H} : pod P = pod P' ↔ P = P' :=
  ⟨fun h => Sum.inr.inj (congrArg kind h), congrArg _⟩

@[simp] theorem wheel_ne_pod {W : Wheel H} {P : Pod H} : wheel W ≠ pod P :=
  fun h => Sum.inl_ne_inr (congrArg kind h)

@[simp] theorem pod_ne_wheel {W : Wheel H} {P : Pod H} : pod P ≠ wheel W :=
  wheel_ne_pod.symm

/-- Outer shapes. -/
def Kept (S : Shape H) : Prop :=
  ¬ ∃ (P : Pod H), S = pod P ∧ ∃ W : Wheel H, P.K ⊆ interior W.K

@[simp] theorem kept_wheel (W : Wheel H) : (wheel W).Kept := by simp [Kept]

end Shape

abbrev Pod.Kept (P : Pod H) := (Shape.pod P).Kept

theorem Pod.not_kept (P : Pod H) : ¬P.Kept ↔ ∃ W : Wheel H, P.K ⊆ interior W.K := by
  simp [Pod.Kept, Shape.Kept]

/-- Type-I foot, the point of the circle centered at y in direction x. -/
def footPoint (x y : ℂ) : ℂ := y + (dist x y)⁻¹ • (x-y)

abbrev Pod.foot (P : Pod H) : ℂ := footPoint P.root.x P.partner.root.x

/-- Exposed for palette p in the sense of the neighbor test. -/
def Exposed (H : Cover) (y : ℂ) (p : Palette) : Prop :=
  ∀ k : Knot H, y ∈ k.body → ¬H.narrow k.x ⊆ p

/-- Consecutive triples (rotating or reversing just re-indexes). -/
def WheelBase.triple (W : WheelBase H) (i : ℤ) : Palette :=
  {W.label i, W.label (i+1), W.label (i+2)}

/-- Shapes consequences for use by surgery and the later arguments. -/
class Shapes (H : Cover) : Prop where
  /- Every knot occurs exactly once, in each role. -/
  vertex (k : Knot H) : ∃! S : Shape H, k ∈ S.verts
  side (k : Knot H) : ∃! S : Shape H, k ∈ S.sides
  locallyFinite (H) : LocallyFinite (fun S : Shape H => S.K)

  /- Common shape properties. -/
  vertex_front (S : Cell H) {v} : v ∈ S.verts → v.x ∈ frontier S.K
  crown_vertex (S : Cell H) {x} :
    H.Crown x → x ∈ frontier S.K → ∃ v ∈ S.verts, v.x = x
  center_front (S : Cell H) : frontier S.K ⊆ H S.center
  confined (S : Cell H) {x} : x ∈ S.K → ∀ᶠ y in 𝓝 x, y ∈ H S.center → y ∈ S.K
  diameter (S : Cell H) {x y} : x ∈ S.K → y ∈ S.K → dist x y ≤ 1
  tangent (S : Cell H) {v t} :
    v ∈ S.verts → (∃ᶠ y in beam v.x t, y ∈ S.K) → H.Hull v.x S.center t
  side_open (S : Shape H) {s} : s ∈ S.sides → ∀ x ∈ s.body,
    (∀ t ∈ S.sides, x ∈ t.trace → t = s) ∧
    S.K =ᶠ[𝓝 x] closedSide s.x (S.inside s)

  /- Spindle estimates. -/
  spindle_near (S : Cell H) {z} : (∀ v ∈ S.verts, dist z v.x ≤ 1) →
    ∀ x ∈ S.K, dist z x ≤ 1
  spindle_far (S : Cell H) {z r} : z ∉ interior S.K → 1/2 ≤ r →
    (∀ v ∈ S.verts, r ≤ dist z v.x) →
    ∀ x ∈ S.K, Real.sqrt (r^2-1/4) + Real.sqrt 3/2 - 1 ≤ dist z x
  spindle_one (S : Cell H) {z} : z ∉ interior S.K →
    (∀ v ∈ S.verts, 1 ≤ dist z v.x) → ∀ x ∈ S.K, Real.sqrt 3 - 1 ≤ dist z x

  /- Wheels. -/
  wheel_convex (W : Wheel H) : Convex ℝ W.K
  wheel_isolation (W : Wheel H) {y} : y ∈ H W.center → y ∉ W.K → ∀ x ∈ W.K, 1 ≤ dist x y
  wheel_single (W : Wheel H) {v} : v ∈ W.verts → ¬H.Double v.x
  wheel_test (W : Wheel H) (i) :
    ∃ x ∈ (W.vert i).body, H.M x = {W.center, W.label i} ∧
      ∀ S : Shape H, x ∈ S.K → S = .wheel W
  wheel_neighbor (W : Wheel H) {i y} :
    W.period = 5 → H.Legal y (W.triple i) → H.Exposed y (W.triple i) →
    y ∉ interior W.K → ∀ x ∈ W.K, 1 ≤ dist y x

  /- Pods, including the foot. -/
  pod_no_crown (P : Pod H) {x} : x ∈ interior P.K → ¬H.Crown x
  pod_foot (P : Pod H) : P.typeI = true →
    0 < dist P.root.x P.foot ∧
    dist P.root.x P.foot = dist P.root.x P.partner.root.x - 1 ∧
    dist P.root.x P.foot < Real.sqrt 3 - 1 ∧
    P.foot ∈ P.base.body ∧
    openSegment ℝ P.root.x P.foot ⊆ interior P.K
  pod_nearest (P : Pod H) {x} : P.typeI = true →
    dist x P.partner.root.x ≤ 1 → x ≠ P.foot →
    dist P.root.x P.foot < dist P.root.x x
  pod_roots_unique {P Q : Pod H} :
    P.root.x = Q.root.x → P.partner.root.x = Q.partner.root.x → P = Q

  /- Meetings of shapes. -/
  interior_pod {P Q : Pod H} : P ≠ Q → Disjoint (interior P.K) Q.K
  pod_front_ne {P : Pod H} {S : Shape H} :
    S ≠ .pod P → ¬frontier S.K ⊆ P.K
  disjoint {S T : Shape H} :
    S.Kept → T.Kept → S ≠ T → Disjoint (interior S.K) T.K
  finite_contact {S T : Shape H} :
    S ≠ T → (frontier S.K ∩ frontier T.K).Finite

  /- Exterior color carried by each side. -/
  contact_side {S T : Shape H} {s x a} :
    S.Kept → T.Kept → s ∈ S.sides → x ∈ s.trace →
    a ∈ H.narrow s.x → a ≠ S.center → x ∈ T.K → a ≠ T.center
  contact_open {S T : Shape H} {s x} :
    S.Kept → T.Kept → S ≠ T → s ∈ S.sides → x ∈ s.body → x ∈ T.K →
    S.center ≠ T.center ∧
      ∃ t ∈ T.sides, ∃ a, x ∈ t.body ∧
        H.M x = {S.center, T.center, a} ∧
        H.narrow s.x = {S.center, a} ∧ H.narrow t.x = {T.center, a}
  arc_no_blocker (k : Knot H) {x p} :
    x ∈ k.body → H.Blocker x p → Disjoint (H.narrow k.x) p

  /- Double crowns. -/
  double_root {S : Shape H} {v} : v ∈ S.verts → H.Double v.x →
    ∃ P, S = .pod P ∧ v = P.root
  vertex_eq {S T : Shape H} {u v} :
    u ∈ S.verts → v ∈ T.verts → u.x = v.x → ¬H.Double u.x → S = T
  root_exists {x} : H.Double x → ∃ P : Pod H, P.root.x = x
  double_mate (P : Pod H) : H.Double P.root.x →
    ∃! Q : Pod H, Q.root.x = P.root.x ∧ Q ≠ P
  same_root {P Q : Pod H} : P.root.x = Q.root.x → P ≠ Q →
    H.Double P.root.x ∧ P.center = Q.fill ∧ (P.Kept ↔ Q.Kept)

/-- Required recurrence; signatures not needed at the two distant occurrences. -/
class Recurrent (H : Cover) : Prop where
  wheel (W : Wheel H) : (∀ W : Wheel H, W.period ≠ 5) →
    ∀ R : ℝ, ∃ W' : Wheel H, ∀ x ∈ W'.K, R < ‖x‖
  double {x} : H.Double x → ∀ R : ℝ, ∃ y, H.Double y ∧ R < ‖y‖

end OAI.Geometry.PlaneColoring.Cover
