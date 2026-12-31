module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Atlas

/-!
# Placement in the power limit

Non-collision tests and their consequences. This is the nominal
(station) geometry.

An encounter means coincidence in residue (`Close`); clearance means
distance `r` satisfying `K.Lo 0 r`. These are insensitive to power-small
errors in the values under comparison. Inner encounters with rulings:
* Live portions: compare positions directly (in spacetime).
* Even at dead depth (power-small): `Deep` gives angular label
  and comoving tests accounting for differing zoom scales.

Inner tests unless otherwise indicated. In both charts, tests include
all epoch copies. Cast domains `Here` include some buffers.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit

set_option autoImplicit false

open Ep Ray Set

/-- Residue equality: distance is power-small. -/
abbrev Close {E : Type*} [PseudoMetricSpace E] (x y : ℋ E) : Prop :=
  ¬ K.Lo 0 (dist x y)

variable [Epoch]

/-- Live criterion. -/
structure DepthLaw : Prop where
  live_iff {c : ℋ Cast} {t : ℋ ℝ} : Cast.Here c t →
    (Cast.Live c t ↔ K.Mag 0 (Real.exp (t - c.u)))
  axis {c : ℋ Cast} {t : ℋ ℝ} : Cast.Here c t → Ev (¬ c.Printing) →
    (Cast.Live c t ↔ K.Lo 0 (dist (c.pt t) (station.orbit.ray t)))
  pose {c : ℋ Cast} {t : ℋ ℝ} : Cast.Live c t → K.Mag 0 (freq (c.pose t))
  meet {c b : ℋ Cast} {t s : ℋ ℝ} :
    Cast.Live c t → Cast.Live b s → Close (c.pt t) (b.pt s) →
    Ev (|c.u - b.u| ≤ Δ / 4)

/-- Separation of knots and null connections between them. -/
structure Wiring : Prop where
  knot {a b : ℋ Knot} :
    Ev a.Ok → Ev b.Ok → Close a.pt b.pt → Ev (a = b)
  time {l : ℋ Lens} {a : ℋ Knot} :
    Ev l.Ok → Ev a.Ok → Close l.t a.t → Ev (a = .bend l)
  /-- Free null links in residue (within Δ/2 in time)
  are single wire edges (or time 0). -/
  link {a b : ℋ Knot} {z : ℋ (Phase 3)} :
    Ev a.Ok → Ev b.Ok → Ev (a.t ≤ b.t ∧ b.t ≤ a.t + Δ / 2) →
    Ev (freq z = 1 ∧ z.1 = X.tail a.pt) →
    Close (dflow stationI a.t b.t z).1 (X.tail b.pt) →
    (Ev (a = b)) ∨
    ∃ r : ℋ Link, Ev (r.Ok ∧ a = r.src ∧ b = r.dst) ∧
      Close z r.left.z ∧ Close (dflow stationI a.t b.t z) r.right.z
  /-- Live casts meeting with aligned directions have origins identical
  or a single link apart, with directions matched in residue. -/
  aligned {c b : ℋ Cast} {t s : ℋ ℝ} :
    Cast.Live c t → Cast.Live b s → Close (c.pt t) (b.pt s) →
    Close (c.dir t) (b.dir s) → Ev (c.u ≤ b.u) →
    (Ev (c.knot = b.knot) ∧ Close c.z b.z) ∨
    ∃ r : ℋ Link, Ev (r.Ok ∧ c.knot = r.src ∧ b.knot = r.dst) ∧
      Close c.z r.left.z ∧ Close b.z r.right.z

/-- Clearance of ruling lines. -/
structure Silence : Prop where
  knot {l : ℋ Lens} {t : ℋ ℝ} {a : ℋ Knot} :
    Cast.Here (.rule l) t → Ev a.Ok → Close ((Cast.rule l).pt t) a.pt →
    Ev (a = .bend l)
  inner {l m : ℋ Lens} {t s : ℋ ℝ} :
    Cast.Live (.rule l) t → Cast.Here (.rule m) s →
    Close ((Cast.rule l).pt t) ((Cast.rule m).pt s) →
    Ev (l = m)
  outer {l m : ℋ Lens} {t s : ℋ ℝ} :
    Ev (l.Ok ∧ t ∈ l.lineTimes .outer) → Ev (m.Ok ∧ s ∈ m.lineTimes .outer) →
    Close ((l.ruling .exterior).pt t) ((m.ruling .exterior).pt s) → Ev (l = m)
  /-- A live ruling can meet a different cast only at the ruling's origin
  (so the other cast is subject to the null-link test). -/
  cast {l : ℋ Lens} {c : ℋ Cast} {t s : ℋ ℝ} :
    Cast.Live (.rule l) t → Cast.Here c s → Ev (c ≠ .rule l) →
    Close ((Cast.rule l).pt t) (c.pt s) →
    Close t l.t ∧ K.Lo 0 (dist ((Cast.rule l).dir t) (c.dir s))
  probe {l : ℋ Lens} {a : ℋ Addr} {j : ℋ ℤ} {t s : ℋ ℝ} :
    Cast.Live (.rule l) t → Cast.Here (.probe a j) s →
    K.Lo 0 (dist ((Cast.rule l).pt t) ((Cast.probe a j).pt s))

/-- Comoving position of an aligned event x shadows a cast.
An estimate strong enough to distinguish even deep tails. -/
structure Mimic (c : ℋ Cast) (t : ℋ ℝ) (x : ℋ (X 4)) : Prop extends Cast.Here c t where
  time : Close t (x 0)
  sample : Close (c.sample t).1 (X.tail (Wedge.uncom Cyl.focus rates c.u x))

/-- Deep clearance. -/
structure Deep : Prop where
  /-- Angular label clearance, comparing in ruling's comoving zoom. -/
  y {l : ℋ Lens} {c : ℋ Cast} :
    Ev l.Ok → Ev c.Ok → Ev (¬ c.Printing ∧ c ≠ .rule l) →
    K.Lo 0 (dist (Cast.rule l).y (Wedge.adil rates (c.d l.t) c.y))
  /-- At dead depth no comoving encounter with another non-printing cast,
  even with astronomical launch separation. -/
  dead {l : ℋ Lens} {c : ℋ Cast} {t s : ℋ ℝ} {x : ℋ (X 4)} :
    Mimic (.rule l) t x → Mimic c s x →
    (¬ Cast.Live (.rule l) t) → Ev (¬ c.Printing) → Ev (c = .rule l)
  probe {l : ℋ Lens} {a : ℋ Addr} {j : ℋ ℤ} {t s : ℋ ℝ} {x : ℋ (X 4)} :
    Mimic (.rule l) t x → ¬ Mimic (.probe a j) s x

/-- Track incidences with vertices and bends respect the indexing;
different tracks meet only at shared vertices, directions separated;
likewise live probe encounters respect vertex incidences. -/
structure Traffic : Prop where
  vertex {v w : ℋ Vertex} {i j : ℋ ℤ} :
    Ev (board.HasVertex v) → Ev (board.HasVertex w) →
    Close (nominal v i) (nominal w j) → Ev (v = w ∧ i = j)
  visit {c : ℋ Cast} {t : ℋ ℝ} {p : ℋ Port} {i : ℋ ℤ} {v : ℋ Vertex} {j : ℋ ℤ} :
    Ev (OnTrack p i c t) → Ev (board.HasVertex v) →
    Close (c.pt t) (nominal v j) → Ev (Visits p i v j)
  lens {c : ℋ Cast} {t : ℋ ℝ} {p : ℋ Port} {i : ℋ ℤ} {l : ℋ Lens} :
    Ev (OnTrack p i c t) → Ev l.Ok →
    Close (c.pt t) l.pt → Ev (l.track = p ∧ l.epoch = i)
  meet {c b : ℋ Cast} {t s : ℋ ℝ} {p q : ℋ Port} {i j : ℋ ℤ} :
    Ev (OnTrack p i c t) → Ev (OnTrack q j b s) → Ev ((p, i) ≠ (q, j)) →
    Close (c.pt t) (b.pt s) →
    K.Lo 0 (dist (c.dir t) (b.dir s)) ∧
    ∃ (v : ℋ Vertex) (k : ℋ ℤ), Ev (Visits p i v k ∧ Visits q j v k) ∧
      Close (c.pt t) (nominal v k)
  probe {c : ℋ Cast} {t s : ℋ ℝ} {p : ℋ Port} {i : ℋ ℤ} {a : ℋ Addr} {j : ℋ ℤ} :
    Ev (OnTrack p i c t) → Cast.Live (.probe a j) s →
    Close (c.pt t) ((Cast.probe a j).pt s) →
    K.Lo 0 (dist (c.dir t) ((Cast.probe a j).dir s)) ∧ Ev (Visits p i (.gate a) j) ∧
      Close (c.pt t) (nominal (.gate a) j)

/-- Subpower equipment count. -/
structure Census : Prop where
  lens (a b : ℋ ℝ) :
    K.Bd 0 (b - a) →
    ∃ s : ℋ (Finset Lens), K.Bd 0 (fun [_] => (s.card : ℝ)) ∧
      Ev (∀ l : Lens, l.Ok → l.t ∈ Icc a b → l ∈ s)
  /-- Restrict to inner ruling visits away from axis. -/
  inner (a b r : ℋ ℝ) :
    K.Bd 0 (b - a) → Ev (0 < r) → K.Lo 0 r →
    ∃ s : ℋ (Finset Lens), K.Bd 0 (fun [_] => (s.card : ℝ)) ∧
      Ev (∀ l : Lens, l.Ok → ∀ t ∈ Icc a b, t ≤ l.finish →
        r ≤ dist ((Cast.rule l).pt t) (station.orbit.ray t) → l ∈ s)

/-- The ideal placement meets the separation tests. -/
structure Spacing : Prop where
  atlas : ∃ C : ℝ, Ev (Atlas C)
  depth : DepthLaw
  wiring : Wiring
  silence : Silence
  deep : Deep
  traffic : Traffic
  census : Census

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit
