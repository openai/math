module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Terrain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Rule

/-!
# Probe motion through a ruling edge

We want to know the aperture of effective coefficients, by the
ticket theory for exterior high frequencies. The aperture here is
encoded by which probes work through ruling moves.

* `Transport`: direct arc test, not sensitive to how one verifies
  it (e.g., the affine and slope times on a ruling may have very
  different speeds).
* `Trace`: a sufficient condition using translations on pieces
  of a normalized edge annulus. The important point is to allow
  the contour to move when tracing out a probe. For instance, the
  ruling may cross a thin shoulder; one can choose to translate the
  ruling-time variable to move with the crossing.
* `Boost`: when changing rulings has a cost, one can charge for
  mileage without charging at every edge. Use an intermediate test
  appropriate to the current ruling, which works without cost.
* `MotionTheory`: general trace theorem, and stability of ticket
  theory with such probe tests.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

open DSL ChirpPair
variable [Zoom]

/-- Arc transport through one ruling operation. Other variables are
abstracted as moving with `t`; `Q` tests eligible child paths. -/
def Transport (H : ℝ) (r : K → Ruling) (x : K → Loc K)
    (Q : Set (K → Loc K)) : Prop :=
  ∀ m : Move, m.Legal H → ∀ f : K → Loc K → KC,
    (∀ t ∈ delta, Lifts (f t)) →
    (∀ y ∈ Q, Arc (fun t => f t (y t))) →
    Arc (fun t => m.op (r t) (f t) (x t))

def Works (H : ℝ) (r : K → Ruling) (p : Roger) : Prop :=
  ∀ a ∈ p, Transport H (fun t => r (a t).1) (fun t => (a t).2)
    {y | (fun t => ((a t).1, y t)) ∈ p}

/-- For each mileage we can choose a test boosted in the current
ruling (sandwiched between the two ordinary tests). -/
def Boost (w : Weather) (H : ℝ) (r : K → Ruling) : Prop :=
  ∀ i, ∃ p : Roger, Test p ∧ w.probes (i+1) ⊆ p ∧ p ⊆ w.probes i ∧ Works H r p

section
variable {H : ℝ} {r : K → Ruling} {w w' : Weather} {p q : Roger}

theorem Works.empty : Works H r ∅ := fun _ h => h.elim

theorem Works.union (hp : Works H r p) (hq : Works H r q) : Works H r (p ∪ q) := by
  rintro a (h | h) m hm f hf he
  · exact hp a h m hm f hf (fun y hy => he y (.inl hy))
  · exact hq a h m hm f hf (fun y hy => he y (.inr hy))

theorem Boost.of_works (hw : w.OK) (h : ∀ i, Works H r (w.probes i)) :
    Boost w H r :=
  fun i => ⟨_, hw.test i, hw.antitone (Nat.le_succ i), .rfl, h i⟩

theorem Boost.empty : Boost Weather.empty H r :=
  .of_works Weather.empty_ok fun _ => Works.empty

theorem Boost.union (b : Boost w H r) (b' : Boost w' H r) :
    Boost (w.union w') H r := by
  intro i
  obtain ⟨p, tp, lp, rp, hp⟩ := b i
  obtain ⟨q, tq, lq, rq, hq⟩ := b' i
  exact ⟨_, tp.union tq, Set.union_subset_union lp lq, Set.union_subset_union rp rq,
    hp.union hq⟩

end

/-! ## Trace criterion -/

def bright (x : K) : Prop := ∃ n, flare n x ≠ 0

def light (r : Ruling) (z : Coord K) : K :=
  r.chart.light (r.warp.unbend z)

def pos (r : Ruling) (z : Coord K) : Loc K :=
  r.chart.pos (r.warp.unbend z)

structure Usable (r : Ruling) : Prop where
  chart : r.chart.Legal
  warp : r.warp.Legal r.chart
  light_lifts : Lifts (light r)
  pos_lifts : Lifts (pos r)
  g_lifts : Lifts r.warp.g
  limit_lifts (s : Side) : Lifts (r.warp.limit s)

structure Root (r : K → Ruling) (x : K → Loc K) (z : K → Coord K) : Prop where
  lit : ∀ t ∈ delta, bright (light (r t) (z t))
  position : ∀ t ∈ delta, pos (r t) (z t) = x t
  arc : Arc (fun t => light (r t) (z t))

def child (z : K → Coord K) (e g : K) (d : K → K) : K → Coord K :=
  fun t => ((z t).1, (z t).2 + e * (g + d t))

def appears (r : K → Ruling) (s : Side) (y : K → Coord K) : Prop :=
  ∃ t ∈ delta, bright (light (r t) (y t)) ∧ bright ((r t).warp.limit s (y t))

def tailGap (r : K → Ruling) (z y : K → Coord K) (e : K) : K → K :=
  fun t => ((r t).warp.g (y t) - (r t).warp.g (z t)) / e

/-- Child test along a moving contour: markers, eligibility, and
signature since the kernel also sees that. -/
structure Sound (H : ℝ) (r : K → Ruling) (Q : Set (K → Loc K))
    (s : Side) (e : K) (z y : K → Coord K) : Prop where
  arc_light : Arc (fun t => light (r t) (y t))
  arc_guard : Arc (fun t => (r t).warp.limit s (y t))
  position : ∃ u ∈ Q, ∀ t ∈ delta, pos (r t) (y t) = u t
  arc_gap : Arc (tailGap r z y e)
  high_gap : ∀ t ∈ delta, High H (tailGap r z y e t - tailGap r z y e 0)

/-- If marked, supply a root in slope coordinates; test movements
out of it. Near each normalized gap one can translate the contour.
Any appearing child needs to be sound along the contour. -/
def Trace (H : ℝ) (r : K → Ruling) (x : K → Loc K)
    (Q : Set (K → Loc K)) : Prop :=
  (∃ t ∈ delta, bright ((r t).chart.pad (x t))) →
  ∃ z, Root r x z ∧
    ∀ (s : Side) (e : K), 0 < e →
    ∀ c : ℝ, s.sign * K.real c ∈ Set.Icc (1/2) 2 →
    ∃ (a : ℝ) (d : K → K), 0 < a ∧ Arc d ∧ (∀ t ∈ delta, High H (d t)) ∧
      ∀ g, |g - K.real c| < K.real a →
        appears r s (child z e g d) → Sound H r Q s e z (child z e g d)

/-! ## Ticket tests -/

def feeds (p : Roger) {β : Type} (f : Ground β Unit) : Prop :=
  ∀ b, On p (fun x => f b (fun _ => x.1, x.2))

def passes (w : Weather) {β : Type} (k : Palette β Unit) : Prop :=
  ∀ b, Boost w k.band (fun v => k.rule b (fun _ => v))

/-- General probe motion theorems. -/
class MotionTheory : Prop where
  usable : ∀ [Zoom] {ρ : Type} [Finite ρ] {w η fee : ℝ}
    {r : (ρ → K) → Ruling},
    Chart.Quality w η (fun v => (r v).chart) →
    Warp.Quality w fee (fun v => (r v).chart) (fun v => (r v).warp) →
    ∀ v, Usable (r v)
  transport : ∀ [Zoom] {H r x Q},
    Trace H r x Q → 0 ≤ H → (∀ t ∈ delta, Usable (r t)) → Transport H r x Q
  upgrade : ∀ [Zoom] {σ β C : Type} [Finite C] [LinearOrder C] {N : ℕ}
    {D : Set (MI σ)} {k : C → Palette β Unit} {w : Weather}
    {G : Ticket C N → GroundGrammar σ β Unit},
    GroundTheory D k G → w.OK → (∀ c, passes w (k c)) →
    (∀ t d, d ∈ D → ∀ f, G t d f → ∀ b, ∃ s, UniformZ s (f b)) →
    ∃ H : Ticket C N → GroundGrammar σ β Unit, GroundTheory D k H ∧
      (∀ t d f, G t d f → feeds (w.probes 0) f → H t d f) ∧
      (∀ t d f, H t d f → G t d f ∧ feeds (w.probes (t.mass + 1)) f)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones
