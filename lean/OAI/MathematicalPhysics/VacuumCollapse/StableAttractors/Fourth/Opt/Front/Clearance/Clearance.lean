module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Office
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeTiming

/-!
# Cleared places for ribbon sites

Outer coordinates and scales as in `Ambient`. This is the interface for
clearance in EOpt. We have regular and tail instances:

* Regular spaces: an inverse-subpower radius around a ruling at
  cleared times, in cylinder coordinates. Only the assigned lens
  can be seen.
* Narrow: infinitely before the bend. Test clearance in cylinder
  coordinates for a comoving chart.
* Sectors: wider, from an inverse-subpower depth threshold, down to
  the minimum mild depth with room. If a tape can be seen, only one lens,
  infinitely before its bend; bounded distance in time between
  the sector and lens anchors.

We record these places, both for ambient constructions (host motion and
positions) and for reading tape coordinates whenever the venue sees a
tape. There's also stamp clearance (timing for these tape coordinates).
`Fleck` means close by a power.

See `ClearanceAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Clearance

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Kit Wedge
open Ep (K Fleck stamp rates uSeedOn tuned)

variable [Epoch]

/-- Stamp: reading at cylinder time t of the mixed clock
on the ruling. -/
def dial (R : Region) [Cur] (i : Lens) (t : ℝ) :=
  stamp i R.rulingSide t

/-- Clear room for the stamp. -/
structure OpenTime (R : Region) (i : ℋ Lens) (t : ℋ ℝ) : Prop where
  times (u : ℋ ℝ) : Fleck u t → Ev (u ∈ (i.ruling R).times)
  tick (s : ℋ ℝ) : Fleck s (dial R i t) →
    Ev ((R.roster i).s.lo < s ∧ s < (R.roster i).hi)

/-- Cleared in regular cylinders. At macroscopic depth in powers;
stamp bounded in X or on compact interior segments, power-close
to zero only in the interior. -/
structure WarmTime (R : Region) (i : ℋ Lens) (t : ℋ ℝ) : Prop
    extends OpenTime R i t where
  depth : K.Mag 0 ((R.roster i).s.d (dial R i t))
  compact : (R = .interior → ordinary.Dom (t - i.t) 1) →
    ordinary.Dom (dial R i t) 1
  bend : Fleck (dial R i t) 0 → R = .interior

/-- Cleared in the tail. `a` is an anchor for comoving coordinates. -/
structure TailTime (i : ℋ Lens) (a t : ℋ ℝ) : Prop
    extends OpenTime .interior i t where
  anchor : ordinary.Dom (a - i.t) 1
  depth : Cv (depth rates i.t t) 0
  stamp (u : ℋ ℝ) : Fleck u t → Ev (dial .interior i u = u - i.t)

/-- A sector can be labelled with a lens or left blank. -/
structure Tag where
  active : Bool
  lens : Lens
  deriving Inhabited

def on (i : Lens) : Tag := ⟨true, i⟩

/-- Permit, and in view for the tape formula. -/
structure Stage (R : Region) (j : Task) (a : ℋ ℝ) (q : ℋ (X 4)) : Prop
    extends Permit R j a q where
  visible : Ev (j.place a q ∈ R.visible)

/-- Stage. Range condition in exterior (for well-conditioned master
projection). If a tape is encountered (even with power-small
displacement in outer coordinates), the tag selects it and its
tick is realized by the stamp within a fleck in time. -/
structure Spot (R : Region) (j : Task) (a : ℋ ℝ) (i : ℋ Tag) (q : ℋ (X 4)) : Prop
    extends Stage R j a q where
  exterior : R = .exterior → Ev (Cyl.rad (j.place a q) ∈ Icc 0.1 1)
  tape (u : ℋ (X 4)) : Fleck u q →
    ∀ (k : ℋ Lens) (w : ℋ (X 4)), Ev k.Ok →
      Ev (w ∈ (R.roster k).box) →
      Ev (R.roster.place R.tapes k w = R.master (j.place a u)) →
      Ev (i.active = true ∧ k = i.lens) ∧
        ∃ r : ℋ ℝ, Fleck r (q 0) ∧ Ev (dial R k r = w 3)

/-- Regular times and spaces. -/
structure RegularPost (R : Region) (j : Task) (i : ℋ Lens) (l : ℋ Ruling)
    (δ r : ℋ ℝ) : Prop where
  time (t : ℋ ℝ) : Ev (t ∈ Regular.times R l δ r) → WarmTime R i t
  spot (q : ℋ (X 4)) : Ev (q ∈ Regular.space R l δ r) →
    Spot R j 0 (on i) q

/-- Narrow times and places. Time range with radius r padding;
at same time within radius r of ruling (distance in cylinder),
for spatially bounded outer points subject to fleck stability of placement
(automatic where needed; see `Site`). -/
structure NarrowPost (i : ℋ Lens) (l : ℋ Ruling) (s e r : ℋ ℝ) : Prop where
  time (t : ℋ ℝ) : Ev (t ∈ Narrow.times s e r) →
    TailTime i i.t t ∧ K.Mag 0 (depth rates i.t t)
  spot (q : ℋ (X 4)) : Ev (q 0 ∈ Narrow.times s e r) →
    ordinary.Dom (X.tail q) 1 →
    (∀ y : ℋ (X 4), Fleck y q → Fleck (Task.narrow.place i.t y) (Task.narrow.place i.t q)) →
    Ev (dist (Task.narrow.place i.t q) (l.pt (q 0)) ≤ r) →
      Spot .interior .narrow i.t (on i) q

/-- Transverse reference of the ribbon, rescaled to anchor `a`. -/
def label [Cur] (a : ℝ) (i : Lens) : X 2 :=
  adil rates (depth rates i.t a) (uSeedOn tuned i).y

/-- Cleared sectors. -/
structure SectorPost (j : Task) (ζ w : ℋ ℝ) (c : ℋ Mild.Center)
    (i : ℋ Tag) : Prop where
  spotlight (q : ℋ (X 4)) : Ev (q ∈ Sector.space ζ w c) →
    Spot .interior j c.time i q
  extra (q : ℋ (X 4)) : Ev (q ∈ Sector.space ζ (5 * w) c) →
    Stage .interior j c.time q
  active : Ev (i.active = true) →
    Ev (i.lens.Ok ∧ dist (label c.time i.lens) c.y ≤ 3 * w) ∧
    ordinary.Dom (c.time - i.lens.t) 1 ∧
    ∀ t : ℋ ℝ, Ev (t ∈ Sector.times ζ c) →
      TailTime i.lens c.time t

/-- Sufficient cleared places (essentially I/X macro patches in the
manuscript, and the mild-sector segregation). -/
structure Posts : Prop where
  regular (R : Region) (j : Task) (δ : ℋ ℝ) :
    (j = .crossing ∨ j = .sweep) → Margin δ →
    (∀ q : ℋ (X 4), Ev (R.safeAt δ q) → Permit R j 0 q) ∧
    ∃ r, Margin r ∧ ∀ (i : ℋ Lens) (l : ℋ Ruling),
      Ev i.Ok → Ev (l = i.ruling R) → RegularPost R j i l δ r

  narrow (i : ℋ Lens) (l : ℋ Ruling) (s e δ : ℋ ℝ) :
    Ev i.Ok → Ev (l = i.ruling .interior) →
    Ev (s ≤ e) → Ev (Icc s e ⊆ l.times) →
    Bad.Room δ → Ev (Bad.tube l s e δ ⊆ Region.interior.safe) →
    (∀ c : ℝ, Ev (e < i.t - c)) →
      ∃ r, Margin r ∧ NarrowPost i l s e r

  sector : ∃ ζ w, Sector.Climate ζ w ∧
    ∀ j : Task, (j = .short ∨ j = .wide) →
      ∃ tag : ℋ (Mild.Center → Tag),
        ∀ c : ℋ Mild.Center, Ev c.ok → SectorPost j ζ w c (tag c)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Clearance
