module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Light
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.PermitAPI

/-!
# Through passages

The geometric itinerary used on arbitrary rays to organize kernel
calculations (Vd). Uses clean crossing certificates, and also
**smooth** endpoint face versions ("actual"), suitable also for
unmarked junctions with a rank estimate. The size of each direction
aperture needed on the itinerary is not important for us; we give
infinitesimal proximity to ensure passage through any slightly
smaller aperture that the kernel estimates require. The duration
bound is for charging the *exterior* of the passage chain, i.e.
the two ends including any residence near the red horizon.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Param Code Pass Bichar

local notation "ly" => Budget.level YY

structure Passlet where
  node : Node
  /-- Actual faces. -/
  left : Face
  right : Face
  /-- Clean. -/
  bow : Bow
  δ : ℝ
  deriving Inhabited

namespace Passlet

def l (p : Passlet) : ℝ := p.left.center 0
def r (p : Passlet) : ℝ := p.right.center 0

/-- Clean crossing with smooth faces. -/
structure OK [Scale] [Built] (p : Hy Passlet) (g : Hy Met) : Prop where
  bright : Bright p.node g p.δ p.bow
  clocks : Ev (p.l = p.bow.l 0 ∧ p.r = p.bow.r 0)
  left : SoftFace p.left
  right : SoftFace p.right
  near_left : NearFace p.left p.bow.src (3 * A)
  near_right : NearFace p.right p.bow.dst (3 * A)

end Passlet

/-- A possibly empty sequence of interior full crossings, with
junctions indexed by their preceding passage. At each junction
we record an edge witnessing the transition and an echo for
the marked case. -/
structure Trek where
  n : ℕ
  via : ℕ → Passlet
  spark : ℕ → Spark
  marked : ℕ → Bool
  deriving Inhabited

/-- Rank along the second transverse coordinate, testing the right-end
phase from the preceding passage in coordinates of the left end of
the succeeding one. -/
def Ranks (a b : Hy Face) : Prop :=
  pd 2 (pd 2 (fun z : V 3 => a.phase (b.loc (tx 0 z)) - z 0)) 0 ≐[ly] 1

/-- Common menu for cuts. -/
def OnMenu (F : Finset ℝ) (P u : ℝ) : Prop :=
  ∃ t₀ ∈ F, ∃ i : ℤ, u = t₀ + i * P

/-- Gap of at least 30% of a crossing duration. -/
def Separated [UIdx] [Scale] (u v : ℝ) : Prop :=
  0.3 * t * L ≤ v - u

/-- Oriented passage close to a face. -/
def Touch [Clock] [Drum] (f : Hy Track) (u : Hy ℝ) (a : Hy Face) : Prop :=
  (f.beam g₀ u).gap a.stamp ≺[ly] 1 ∧ dirErr (f.beam g₀ u).k a.stamp.k ≺[ly] 1

namespace Trek

def exterior (w : Trek) (s t : ℝ) : ℝ :=
  t - s - if w.n = 0 then 0 else (w.via (w.n - 1)).r - (w.via 0).l

variable [Clock] [Drum] [Built] [Badges] [Ribbons] [Scale]

structure Segment (F : Hy (Finset ℝ)) (P : Hy ℝ) (g : Hy Met)
    (s t : Hy ℝ) (f : Hy Track) (p : Hy Passlet) : Prop where
  ok : Passlet.OK p g
  order : Ev (Separated s p.l ∧ Separated p.l p.r ∧ Separated p.r t)
  menu : Ev (OnMenu F P p.l ∧ OnMenu F P p.r)
  clear : ¬ Horizon (f.beam g₀ p.l)
  left : Touch f p.l p.left
  right : Touch f p.r p.right

structure Joint (p q : Hy Passlet) (e : Hy Spark) (marked : Hy Bool) : Prop where
  common : Ev (p.right.center = q.left.center ∧ p.right.side = q.left.side)
  edge : Ev (e.Valid ∧ e.link.src = p.node ∧ e.link.dst = q.node)
  at_mark : Ev marked → Ev (q.left = e.face ∧
    p.right = Ribbons.cut (.link e.link .unstable) e.echo)
  rank : Ev (marked = false) → Ranks p.right q.left

/-- A through itinerary. Duration charged against log frequency drop. -/
structure Ready (F : Hy (Finset ℝ)) (P : Hy ℝ) (g : Hy Met)
    (s t : Hy ℝ) (f : Hy Track) (w : Hy Trek) : Prop where
  std : Std YY w.n
  segment {i : Hy ℕ} : Ev (i < w.n) → Segment F P g s t f (w.via i)
  joint {i : Hy ℕ} : Ev (i+1 < w.n) →
    Joint (w.via i) (w.via (i+1)) (w.spark i) (w.marked i)
  exterior {d : Hy ℝ} : Std YY d → f.freq s ≲[sub] f.freq t * hh ^ (-d) →
    Ev (w.exterior s t ≤ (Splan * d + 5) * L)

end Trek

/-! ## Receipts

Apart from extracting treks, two facts about sparks are useful for
processing passage masks:

* exclusivity at an echo;
* imprint and licenses on traversing five low-defocus encounters
  through the pin aperture (the first and last are just padding).

For eligibility and same-bank conclusions see the wire geometry.
-/

variable [Clock] [Drum] [Built] [Badges] [Ribbons]

section
variable [Scale]

/-- Low defocus and within the pin aperture at this spark. -/
def Gold (f : Hy Track) (e : Hy Spark) : Prop :=
  Hits f e ∧ Ev e.Eligible ∧ e.read f ≲[sub] hh ^ (0.95 * σpin)

/-- Five such encounters, separated. -/
def Five (s t : Hy ℝ) (f : Hy Track) (e : Hy Spark) : Prop :=
  ∃ a b c d : Hy Spark,
    Gold f a ∧ Gold f b ∧ Gold f e ∧ Gold f c ∧ Gold f d ∧
    Ev (Separated s a.time ∧ Separated a.time b.time ∧
      Separated b.time e.time ∧ Separated e.time c.time ∧
      Separated c.time d.time ∧ Separated d.time t)

end

class SparkAPI : Prop where
  exclusive [Scale] :
    ∃ ε : Hy ℝ, Std YY ε ∧ Ev (0 < ε) ∧
      ∀ {s t : Hy ℝ} {f : Hy Track} {p q : Hy Spark},
        Alive s → Travels g₀ s t f →
        Ev (p.Valid ∧ q.Valid ∧ p.echo = q.echo ∧
          p.time ∈ Set.Icc s t ∧ q.time ∈ Set.Icc s t) →
        Ev (p.gap f ≤ ε ∧ q.gap f ≤ ε) → Ev (p = q)
  receipt [Scale] {s t : Hy ℝ} {f : Hy Track} {e : Hy Spark} {b b' : Hy Beam} :
    Alive s → Travels g₀ s t f → FastBeat g₀ 0.32 s t f → Five s t f e →
    OnBeam 0.32 b (f.beam g₀ s) → OnBeam 0.32 b' (f.beam g₀ t) →
      Catch 0.31 e.voltsHere b ∧ Fire 0.31 e.voltsHere b' ∧
      (hh ^ (-1 + 19 / Λ) ≲[sub] b'.freq → Ev (imprint b b'))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo
