module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.RangeRally
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax.RangeSeal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Heel.RangeSlide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetMarch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastWardrobeAPI

/-!
# Criteria for motion through a relay lane

See ADS rattach (motion hypotheses), breact, rell.
Here we work at one zoom, with relay pencils on a current year
and optionally a next year.

A `VenueLane` specifies a set of poses to use on the relay.
We'll work in **lanes** within that test:

* Poses in a lane form a test all by themselves. E.g., if
  working in an option for downwind probes we'll trace
  ruling ancestry for those probes through the downwind lane.
* `Permit`: the geometric checks for the lane. It is coupled
  to one seal (test kind known to the wave builders). Allows all the
  ruling contacts needed to support that lane.
* `Covered`: at least one such lane for each pose. Enough by itself
  for the venue geometry `Runs`, and it'll also let us use the
  sliding contour theorem and give pose lifting through markers.

Orientation: we test segments from a child to its consuming parent
(like a transport forward from an earlier input). Security goes
the other way. And to check a thin crossing it's the child at
which we want to test transversality (`Pierced`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rally

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc DSL Room Room.Zones Wax Heel Stave Silo
open Zinc (Iron)

variable [Zoom]

section
variable (f : K → Half K)

/-- The ruling of the wing of this half. -/
def track : Heel.Track :=
  fun v => ⟨(f v).wing.chart, (f v).wing.warp⟩

def site (e : Heel.Step) : Pin :=
  (e.1, (f e.1).win.pos e.2)

def point (v : K) (l : Launch K) (s : K) : Pin :=
  site f (v, l, s)

/-- A segment of transmission. -/
structure Leg (v : K) (l : Launch K) (s t : K) : Prop where
  first : Bright ((f v).light (l, s))
  last : Bright ((f v).light (l, t))
  gate : (f v).Gate l s t

variable (U : Set Pin)

def Secure : Prop :=
  ∀ ⦃v l s t⦄, Leg f v l s t → point f v l t ∈ U → point f v l s ∈ U

/-- Secancy through required segments, for hard lanes. -/
def Pierced (L : Lane) : Prop :=
  ∀ v l, ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃s t⦄, s ≠ t → Leg f v l s t →
    (∀ r ∈ Set.uIcc s t, point f v l r ∈ L.pocket ∧ Bright ((f v).light (l, r))) →
    L.thin (point f v l s) →
    Low 0 (difZ (L.depth ∘ point f v l) s 1) ∧
      (L.thin (point f v l t) → |s-t| ≤ K.real δ → High L.T (s-t))

end

section
variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [PiecerAll] [Iron]
variable (c : Coupon) (μ : K)

/-- Paying for motion in one wing. Every active meeting (flagged
in the iron record, which includes haze) in the lane's pocket
accepts the seal. The lane's relative pose rule fits into the
actor's, with equality if not using the hard option. Movement to
inputs preserves the pocket. With the hard option test piercings. -/
structure Tollgate (i : Seal) (L : Lane) (a : Take) (d e : Bool) (hard : Prop) : Prop where
  fare {x} : (Iron.get c (a.tag e)).flag d x → x ∈ L.pocket →
    i.chooses a.role = true ∧
    {y | L.nudge x y} ⊆ i.goal c μ (a.tag e) d x ∧
    (¬ hard → i.goal c μ (a.tag e) d x ⊆ {y | L.nudge x y})
  secure : Secure (a.half e) L.pocket
  pierced : hard → Pierced (a.half e) L

def Seated (x : Pin) : Prop :=
  0.04 ≤ c.y.hall.R x.2 ∨ 2 ≤ |x.2 3|

/-- Lane criteria. -/
structure Permit (j : VenueLane) (i : Seal) (L : Lane) : Prop where
  ok : L.OK
  fine {x} : x ∈ L.pocket → disc (j.cost c) x ⊆ {y | L.nudge x y}
  seat {x} : x ∈ L.pocket → Seated c x
  nom (d) : On L.probes (Function.uncurry (c.day d).nom)
  earned : i.earned c μ
  grid : L.toGrid = i.grid c μ
  crop : i.crop = j.crop
  charge {x} : x ∈ L.pocket → i.charge c x
  gate {a : Take} {d} : a.Scope c d → a.crop = j.crop → j.chooses a.role.rank →
    ∀ e, ∃ hard, Tollgate c μ i L a d e hard

def Covered (j : VenueLane) (R : Roger) : Prop :=
  ∀ b ∈ R, ∃ i L, Permit c μ j i L ∧ b ∈ L.probes ∧ L.probes ⊆ R

variable {c μ} {j : VenueLane} {i : Seal} {L : Lane}

theorem Permit.covered (h : Permit c μ j i L) : Covered c μ j L.probes :=
  fun _ hb => ⟨_, _, h, hb, .rfl⟩

theorem Covered.union {R S} (h : Covered c μ j R) (g : Covered c μ j S) :
    Covered c μ j (R ∪ S) := by
  rintro b (hb | hb)
  · obtain ⟨_, _, p, m, s⟩ := h b hb
    exact ⟨_, _, p, m, s.trans Set.subset_union_left⟩
  · obtain ⟨_, _, p, m, s⟩ := g b hb
    exact ⟨_, _, p, m, s.trans Set.subset_union_right⟩

theorem Permit.width (h : Permit c μ j i L) {a} (ha : a ∈ L.probes) {b}
    (hb : Arc b) (hi : ∀ u ∈ delta, High (j.cost c) (b u - a u)) :
    b ∈ L.probes := by
  have near u hu : L.nudge (a u) (b u) :=
    h.fine (h.ok.pose ha hu).1 (hi u hu)
  refine ⟨hb, (h.ok.keeps ha.2.1 (near _ zero_mem_delta)).1, fun u hu => ?_⟩
  have s := h.ok.pose ha hu
  exact h.ok.reroot ha.2.1 (near _ zero_mem_delta)
    (h.ok.reroot s.1 (s.2 zero_mem_delta) (near u hu))

theorem Covered.runs [Loom] [Facia] [Keel] {z}
    (h : Covered c μ j (j.probes c μ z)) : j.Runs c μ z where
  test := {
    arc := fun b hb => by
      obtain ⟨_, _, _, hb, _⟩ := h b hb
      exact hb.1
    fat := fun b hb => by
      obtain ⟨_, _, p, hb, s⟩ := h b hb
      exact ⟨j.cost c, fun _ g => s (p.width hb (hb.1.add (.const _))
        (fun _ _ => by simpa using g))⟩ }
  seat b hb _ ht := by
    obtain ⟨_, _, p, hb, _⟩ := h b hb
    exact p.seat (p.ok.pose hb ht).1
  width b hb _ w hi := by
    obtain ⟨_, _, p, hb, s⟩ := h b hb
    exact s (p.width hb w hi)
  nom d b hb := by
    obtain ⟨_, _, p, hb, _⟩ := h b hb
    exact p.nom d _ hb

end

/-! ## Secancy to the motor tests -/

section
open ChirpPair

private theorem bright_min {x y : K} (hx : Bright x) (hy : Bright y) :
    Bright (min x y) :=
  (le_total x y).elim (fun h => by rwa [min_eq_left h]) (fun h => by rwa [min_eq_right h])

variable [Request] [Design] [Forecast] [PiecerAll]
variable {a : Take} (clean : a.Clean) {e : Bool}
include clean

theorem Leg.mid {v l s t} (leg : Leg (a.half e) v l s t) {r} (h : r ∈ Set.uIcc s t) :
    Leg (a.half e) v l r t := by
  refine ⟨?_, leg.last, clean.gate_mid leg.gate h⟩
  rcases Set.mem_uIcc.mp h with ⟨lo, hi⟩ | ⟨lo, hi⟩
  · exact (bright_min leg.first leg.last).mono (clean.between _ _ _ lo hi)
  · exact (bright_min leg.last leg.first).mono (clean.between _ _ _ lo hi)

theorem Leg.through {U} {v l s t} (leg : Leg (a.half e) v l s t)
    (safe : Secure (a.half e) U) (h : point (a.half e) v l t ∈ U) :
    ∀ r ∈ Set.uIcc s t, point (a.half e) v l r ∈ U ∧ Bright ((a.half e v).light (l, r)) :=
  fun _ hr => ⟨safe (leg.mid clean hr) h, (leg.mid clean hr).first⟩

variable {L : Lane} {i : Heel.Step} {z : Side} {g : K}

private theorem gate (hg : Goes (track (a.half e)) z i g)
    {r} (hr : z.sign * r ≤ z.sign * g) :
    (a.half e i.1).Gate i.2.1 (i.2.2 + g) (i.2.2 + r) := by
  have lit : 0 < (a.half e i.1).light (i.2.1, i.2.2 + g) := hg.lit.pos
  cases z with
  | plus =>
    exact .inr ⟨by simpa using hr, (clean.plus lit) ▸ hg.limit.pos⟩
  | minus =>
    exact .inl ⟨by simpa using hr, (clean.minus lit) ▸ hg.limit.pos⟩

private theorem segment (h : Starts L (track (a.half e)) i)
    (hg : Goes (track (a.half e)) z i g) :
    Leg (a.half e) i.1 i.2.1 (i.2.2 + g) i.2.2 := by
  refine ⟨hg.lit, h.lit, ?_⟩
  simpa using gate clean hg (r := 0) (by rw [mul_zero]; exact hg.side.le)

variable (safe : Secure (a.half e) L.pocket)
include safe

theorem swing (h : Starts L (track (a.half e)) i)
    (hg : Goes (track (a.half e)) z i g) {r} (hr : r ∈ Set.uIcc 0 g) :
    Starts L (track (a.half e)) (Heel.shift i r) := by
  have hm : i.2.2 + r ∈ Set.uIcc (i.2.2 + g) i.2.2 := by
    rw [Set.uIcc_comm]; simpa [Set.mem_uIcc] using hr
  have b := (segment clean h hg).through clean safe h.pocket _ hm
  exact ⟨b.1, b.2⟩

variable (pierce : Pierced (a.half e) L)
include pierce

theorem transverse (h : Starts L (track (a.half e)) i)
    (hg : Goes (track (a.half e)) z i g) (hg' : L.thin (site (a.half e) (Heel.shift i g))) :
    Low 0 (difZ (L.depth ∘ site (a.half e) ∘ Heel.shift i) g 1) := by
  have leg := segment clean h hg
  obtain ⟨_, _, test⟩ := pierce i.1 i.2.1
  have gn : g ≠ 0 := right_ne_zero_of_mul hg.side.ne'
  have d := test (by simpa using gn) leg (leg.through clean safe h.pocket) hg'
  have eq : difZ (L.depth ∘ site (a.half e) ∘ Heel.shift i) g 1 =
      difZ (L.depth ∘ point (a.half e) i.1 i.2.1) (i.2.2 + g) 1 := by
    refine difZ_congr_line (.of_forall (fun _ => ?_))
    rw [add_assoc]; rfl
  rw [eq]
  exact d.1

theorem unique (h : Starts L (track (a.half e)) i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {z g u},
      Goes (track (a.half e)) z i g → Goes (track (a.half e)) z i u →
      L.thin (site (a.half e) (Heel.shift i g)) → L.thin (site (a.half e) (Heel.shift i u)) →
      |u-g| ≤ K.real δ → High L.T (u-g) := by
  obtain ⟨δ, hp, test⟩ := pierce i.1 i.2.1
  refine ⟨δ, hp, ?_⟩
  intro z g u hg hu tg tu d
  have aux {s t} (hs : Goes (track (a.half e)) z i s) (ht : Goes (track (a.half e)) z i t)
      (ts : L.thin (site (a.half e) (Heel.shift i s)))
      (tt : L.thin (site (a.half e) (Heel.shift i t)))
      (d : |s-t| ≤ K.real δ) (le : z.sign * t ≤ z.sign * s) : High L.T (s-t) := by
    by_cases eq : s = t
    · rw [eq, sub_self]
      exact .zero
    have leg : Leg (a.half e) i.1 i.2.1 (i.2.2 + s) (i.2.2 + t) :=
      ⟨hs.lit, ht.lit, gate clean hs le⟩
    have k := safe (segment clean h ht) h.pocket
    have p := (test (by simpa using eq) leg (leg.through clean safe k) ts).2 tt
    rw [add_sub_add_left_eq_sub] at p
    exact p d
  rcases le_total (z.sign*g) (z.sign*u) with le | le
  · exact aux hu hg tu tg d le
  · rw [← neg_sub]
    exact (aux hg hu tg tu (abs_sub_comm u g ▸ d) le).neg

end

/-! ## From hazy motion to motor data -/

section

private theorem via_inverse [ArcTheory] {f : K → K} (h : Lens.Steady f)
    (g : Arc (fun u => (f u)⁻¹)) : Arc f := by
  have low u (hu : u ∈ delta) : Low 0 (f u / f 0) := by simpa using bright_one.low.add (h u hu)
  have nz : f 0 ≠ 0 := by
    intro hz
    exact (low 0 zero_mem_delta).ne_zero (by rw [hz, zero_div])
  have ah : Arc (fun u => ((f u / f 0)⁻¹)⁻¹) := by
    apply Arc.inv (p := 0)
    · simp only [inv_div]; simp only [div_eq_mul_inv]; exact (Arc.const (f 0)).mul g
    · intro u hu
      simpa using (low u hu).inv
    · simpa [nz] using bright_one.low
  exact (ah.mul (.const (f 0))).congr fun u _ => by simp [nz]

structure Fuel (r : Gear) (f : K → Half K) (short : Bool) : Prop where
  knows (v) : Cross.Knows (track f v)
  g (v l y z) : Price 0 (((track f v).warp.g (l, y) - (track f v).warp.g (l, z)) / (y-z))
  slope (x : Heel.Step) : Bright ((f x.1).light x.2) → |Heel.slope (track f) x| ≤ 1
  rate (x : Heel.Step) : Bright ((f x.1).light x.2) →
    Heel.rate (track f) x = (f x.1).shot.rate x.2
  haze (x : Heel.Step) : Bright ((f x.1).light x.2) → Bright ((f x.1).haze short x.2)
  clutch (b : Heel.Path) :
    Hazy r (fun t => f (b t).1) short (fun t => (b t).2) → Clutch (track f) b

theorem fuel [Lens.Theory] [ArcTheory] [CrossTheory]
    {c : Costume K} {band} (h : c.Dressed band) (e) :
    Fuel c.gear (c.half e) c.short := by
  have quality := h.entry.stave.wing e
  let R : Passport.Sky → DSL.Ruling :=
    fun z => ⟨(c.sky.half e z).wing.chart, (c.sky.half e z).wing.warp⟩
  have calm v : track (c.half e) v = R (Passport.calm v) := by
    unfold R
    rw [Costume.sky_half_calm]
    rfl
  have trim v : Spark.Trim c.short (c.half e v) := by
    rw [← c.sky_half_calm]
    exact (h.entry.escort e).trim _
  have haze v a (hb : Bright ((c.half e v).light a)) :
      Bright ((c.half e v).haze c.short a) := by
    rw [(trim v).of_light hb.pos]
    exact bright_one
  have solo v := (h.calm v).shot e
  have lens := Lens.valid c.h c.gear
  refine ⟨fun v => ?_, fun v => ?_, fun x b => ?_, fun x b => ?_, fun x => haze x.1 x.2, ?_⟩
  · rw [calm]
    exact CrossTheory.knows quality.chart quality.warp _
  · rw [calm]
    exact quality.warp.sec_g _
  · exact abs_le.mpr ((lens.legal (solo x.1)).aperture.slope b)
  · exact (lens.formulas (solo x.1) ((trim _).ink (haze _ _ b))).slope_deriv
  · intro b hb
    have law t (ht : t ∈ delta) := lens.formulas (solo _) (hb.ink ht)
    have probe := lens.probes (fun _ _ => solo _) hb.toAlong
    refine ⟨hb.light, ?_, probe.slope, probe.g, ?_⟩
    · intro z
      cases z with
      | plus => exact hb.plus.congr (fun t ht => (law t ht).plus.symm)
      | minus => exact hb.minus.congr (fun t ht => (law t ht).minus.symm)
    · exact (via_inverse hb.rate (probe.stretch.congr (fun t ht => (law t ht).stretch))).congr
        (fun t ht => (law t ht).slope_deriv.symm)

end

/-! ## Paying for courses -/

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [PiecerAll] [Iron]
variable {c : Coupon} {μ : K} {j : VenueLane} {i : Seal} {L : Lane} {a : Take} {d e : Bool}

section
variable (scope : a.Scope c d) (p : Permit c μ j i L)
variable {hard : Prop} (q : Tollgate c μ i L a d e hard)
variable {r : Gear}
variable (ride : i.chooses a.role → ∃ k, Ride i c μ (a.tag e) d r a.short (a.half e) k)

include scope p q ride

private theorem motors (f : Fuel r (a.half e) a.short) :
    ∃ k, Motor L (track (a.half e)) k hard := by
  let runs := Starts L (track (a.half e))
  by_cases starts : ∃ x, runs x
  swap
  · have no {x} (h : runs x) : False := starts ⟨x, h⟩
    exact ⟨fun _ _ => True, p.ok, f.knows, f.g,
      fun h => (no h).elim, fun h => (no h).elim, ⟨1, one_pos, fun _ h => (no h).elim⟩,
      fun h => (no h).elim, fun h => (no h).elim, fun h => (no h).elim,
      fun _ _ _ _ h => (no h).elim, fun _ _ h => (no h).elim⟩
  have fare {x} (h : runs x) := q.fare ((scope.hop e x.1).flag (.inl h.lit.pos)) h.pocket
  obtain ⟨_, h⟩ := starts
  obtain ⟨k, fwd⟩ := ride (fare h).1
  obtain ⟨δ, hp, fast⟩ := fwd.fast
  refine ⟨k, p.ok, f.knows, f.g, fun b => f.slope _ b.lit, ?_, ⟨δ, hp, ?_⟩, ?_, ?_,
    fun b g _ => swing scope.clean q.secure b g,
    fun hard _ _ _ => transverse scope.clean q.secure (q.pierced hard),
    fun hard _ => unique scope.clean q.secure (q.pierced hard)⟩
  · intro x b
    rw [f.rate _ b.lit]
    exact (fast x b.lit (p.charge b.pocket)).1
  · intro x b
    rw [f.rate _ b.lit]
    exact (fast x b.lit (p.charge b.pocket)).2
  · intro x b
    have t := fwd.ticket (f.haze x b.lit) (p.charge b.pocket)
    rw [← p.grid] at t
    refine ⟨_, t, (fare b).2.1, fun _ h => ⟨?_, fun nh => (fare b).2.2 nh h⟩⟩
    rw [p.grid]
    exact h.1
  · intro x b
    rw [p.grid]
    exact fun z hz hb => f.clutch z (fwd.arc (f.haze x b.lit) (p.charge b.pocket) z hz hb)

private theorem lease (le : j.cost c ≤ 1000 * r.b) {b} (hb : b ∈ L.probes) :
    Spark.Lease false r a.short
      (fun u => a.half e (b u).1) (fun u => (b u).2)
      (fun l => Arc l ∧ Arc (fun u => (a.half e (b u).1).fringe.tile (l u).1)) := by
  intro y hy hi _ t ht s hs pos
  let w u := ((b u).1, y u)
  have hw : w ∈ L.probes := by
    refine p.width hb (hb.1.fst.pair hy) fun u hu => High.pair ?_ ((hi u hu).mono le)
    simp [w]
  let x := ((b t).1, s)
  have px : site (a.half e) x = w t := Prod.ext rfl pos
  have pocket := px.symm ▸ (p.ok.pose hw ht).1
  have flag := (scope.hop e (b t).1).flag (.inr (.inr ⟨_, hs.pos⟩))
  obtain ⟨choose, into, _⟩ := q.fare flag pocket
  obtain ⟨k, fwd⟩ := ride choose
  have ticket := fwd.ticket (e := x) hs (p.charge pocket)
  rw [← p.grid] at ticket
  obtain ⟨z, hz, meet, eq⟩ := ticket.entry p.ok into hw ht px.symm
  rw [p.grid] at hz
  let path u := ((w u).1, z u)
  have maps : Set.MapsTo path delta (cloud (i.grid c μ) k x) := by
    rw [← meet]
    exact fun _ hu => hz.reach ht hu
  exact ⟨z, congrArg Prod.snd meet,
    ⟨fun _ hu => congrArg Prod.snd (eq hu),
     fwd.arc hs (p.charge pocket) path hz.arc maps,
     hz.arc.snd, fwd.tile hs (p.charge pocket) path hz.arc maps⟩,
    by simp⟩

end

variable [Loom] [Facia] [Keel]
variable [Lens.Theory] [CrossTheory] [ChartTheory] [ArcTheory] [IntegrationTheory]

/-- Under the criteria, use willingness of the waves to ride.
If the venue test is covered by many lanes, transport on a pose
only needs a transport result from *one* such lane, since a test
for the whole venue is good along every child motion in that lane. -/
theorem Covered.courses {t : Toll} {z}
    (cv : Covered c μ j (j.probes c μ z))
    (scope : a.Scope c d) (crop : a.crop = j.crop) (choose : j.chooses a.role.rank)
    (dress : (a.costume t).Dressed a.band)
    (ride : ∀ i : Seal, i.earned c μ → a.crop = i.crop → ∀ e, i.chooses a.role →
      ∃ k, Ride i c μ (a.tag e) d (a.gear t) a.short (a.half e) k) :
    j.Courses c μ z a t where
  works e b hb := by
    obtain ⟨i, L, p, hb, sub⟩ := cv b hb
    obtain ⟨_, q⟩ := p.gate scope crop choose e
    obtain ⟨_, m⟩ := motors scope p q
      (ride i p.earned (crop.trans p.crop.symm) e) (fuel dress e)
    exact fun _ M _ f w => m.works b hb _ M _ f (fun _ hy => w _ (sub hy))
  lease le b hb e := by
    obtain ⟨i, L, p, hb, _⟩ := cv b hb
    obtain ⟨_, q⟩ := p.gate scope crop choose e
    exact lease scope p q (ride i p.earned (crop.trans p.crop.symm) e) le hb

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rally
