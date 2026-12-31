module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill.Anchor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill.Fast

/-!
# Stationarity estimates and assembly

Perturb the raw column by a pure gauge. We show that **both** of these,
including their multiplier fields, enjoy stationarity estimates for
both the main and velocity bilinear forms. The gain is really second
order if both entries have a spare radial power in their decay
(`Freight`). In particular we get this second order on the quadratic
form. This estimate uses the comparison to a stationary geometry
(the pilot) in the inner region, with its second order accuracy.

This finishes `Bill.Theory` from the other interfaces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix Ultra.Grow

open Ultra Filter MeasureTheory Topology
open Cal (SmoothNear)
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## A weighted criterion -/

variable {m r : Hy ℝ} {x : Hy X3} {u w : Hy Train}

structure Freight (m r : Hy ℝ) (u : Hy Train) : Prop where
  test : Ev (Ride (ball m) u)
  cargo : Pool fun (x : Hy X3) t => Light (r*t/R x) (parcel m u x)

/-- Second order estimate tested against freight. -/
def Stabilizes (m : Hy ℝ) (a : Family (Forms m)) (u : Hy Train) : Prop :=
  ∀ (r : Hy ℝ) (w : Hy Train), Freight m r w →
    contrast (opening a (board m u)) (board m w) ≲ m^2 * r

structure Rest (m : Hy ℝ) (a a' : Family (Forms m)) (u : Hy Train) : Prop where
  test : Ev (Ride (exterior m) u)
  freight : Freight m 1 u
  main : Stabilizes m a u
  velo : Stabilizes m a' u

section
variable {u w : Train}

theorem Ride.add {U} (p : Ride U u) (q : Ride U w) : Ride U (u+w) :=
  ⟨PairTest.domain.add p.pair q.pair,p.test.add q.test⟩

theorem parcel_add {U} (p : Ride U u) (q : Ride U w) (m x) :
    parcel m (u+w) x = parcel m u x + parcel m w x :=
  Prod.ext (congrFun ((line_yval m _).add p.pair.toTest q.pair.toTest) x)
    (congrFun ((line_hval m _).add p.test q.test) x)

variable {m : ℝ}

theorem opening_add (a : Forms m) (p : Ride (ball m) u) (q : Ride (ball m) w) :
    opening a (board m (u+w)) = opening a (board m u) + opening a (board m w) := by
  have e : board m (u+w) = board m u + board m w :=
    Prod.ext ((yValid m).map_add p.pair q.pair) ((hValid m).map_add p.test q.test)
  rw [e]
  simp [opening]
  abel

theorem contrast_add (u v w : Load m) :
    contrast (u+v) w = contrast u w + contrast v w := by
  simp [contrast,inner_add_left]
  abel

end

theorem Freight.bound (h : Freight m r u) : ‖board m u‖ ≲ r := by
  apply Budget.bound_base.mp
  refine board_pool (.of_forall (fun e => e)) h.test
    (h.cargo.mono fun x _ k _ => ?_)
  exact Budget.bound_base.mpr ((k.to (by ugrow [Rlarge x])).big)

theorem light_freight (s : FineMass m) (t : Ev (Ride (ball m) u))
    (k : ‖board m u‖ ≲ 1) : Freight m m⁻¹ u := by
  refine ⟨t,(parcel_pool m Budget.base u 1 t (Budget.bound_base.mpr k)).mono
    fun x _ a => ?_⟩
  rcases caseEv (x ∈ ball m) with e | e
  · exact (Budget.bound_base.mp a).trans (by ugrow [s.pos,Rlarge x,(local_bound s.bound e).1])
  · refine Drift.zero.via ?_
    filter_upwards [t,e] with _ p k using (p.off k _).symm

theorem Freight.add (h : Freight m r u) (k : Freight m r w) : Freight m r (u+w) := by
  refine ⟨(h.test.and k.test).mono fun p => p.1.add p.2,?_⟩
  pool_with [h.cargo,k.cargo]
  intro x t a b
  exact (a.add b).via ((h.test.and k.test).mono fun p => (parcel_add p.1 p.2 _ _).symm)

variable {a a' : Family (Forms m)}

theorem Stabilizes.add (g : Stabilizes m a u) (k : Stabilizes m a w)
    (p : Ev (Ride (ball m) u)) (q : Ev (Ride (ball m) w)) :
    Stabilizes m a (u+w) := by
  intro r v h
  have e : Ev (contrast (opening a (board m (u+w))) (board m v) =
      contrast (opening a (board m u)) (board m v) + contrast (opening a (board m w)) (board m v)) :=
    (p.and q).mono fun i => by rw [opening_add a i.1 i.2,contrast_add]
  ugrow [e,g _ _ h,k _ _ h]

theorem Rest.add (g : Rest m a a' u) (k : Rest m a a' w) : Rest m a a' (u+w) :=
  ⟨(g.test.and k.test).mono (fun p => p.1.add p.2), g.freight.add k.freight,
    g.main.add k.main g.freight.test k.freight.test, g.velo.add k.velo g.freight.test k.freight.test⟩

private theorem dual {z : Family (Load m)} {c : Hy ℝ} (h : ∀ w : Hy Train,
    Ev (Ride (ball m) w) → (‖board m w‖ ≲ 1) → (contrast z (board m w) ≲ c)) :
    (‖z.1‖ ≲ c) ∧ (‖z.2‖ ≲ c) := by
  constructor
  · obtain ⟨u,p,b,k⟩ := lens_norm (.of_forall (yValid m).toLens) z.1
    have q := h (u,0) (p.mono fun g => ⟨g,Test.zero⟩) (by
      simp only [board,(hValid _).map_zero]
      vgrow [b])
    apply k.trans
    simpa only [contrast,board,(hValid _).map_zero,inner_zero_right,add_zero] using q
  · obtain ⟨u,p,b,k⟩ := lens_norm (.of_forall (hValid m).toLens) z.2
    have q := h (0,u) (p.mono fun g => ⟨PairTest.domain.zero,g⟩) (by
      simp only [board,(yValid _).map_zero]
      vgrow [b])
    apply k.trans
    simpa only [contrast,board,(yValid _).map_zero,inner_zero_right,zero_add] using q

private theorem diagonal {m : ℝ} (a : Forms m) (z : Load m) :
    contrast (opening a z) z =
      ⟪a.1 z.1, z.1⟫_ℝ + 2 * ⟪a.2 z.1, z.2⟫_ℝ := by
  simp only [contrast,opening]
  rw [inner_add_left,adj,ContinuousLinearMap.adjoint_inner_left,real_inner_comm z.2]
  ring

theorem Stabilizes.atRest (s : FineMass m) (g : Stabilizes m a u) (h : Freight m 1 u) :
    AtRest a (board m u).1 (board m u).2 := by
  have b := dual (z:=opening a (board m u)) (c:=m)
    (fun _ p k => (g _ _ (light_freight s p k)).trans (by ugrow [s.pos]))
  refine ⟨b.1,b.2,?_⟩
  simpa only [diagonal,mul_one] using g _ _ h

/-! ## The two forms -/

def Scene.index (s : Scene) (fast : Bool) (m t : ℝ) (x : X3) :=
  if fast then s.tempoPrice m t x else s.priceAt t x

def Data.index (d : Data) (p : Params) (i) :=
  (d.scene p.2).index i d.m (d.atTime p)

def Data.file (d : Data) (p : Params) (i : Bool) :=
  if i then office.velocity d p else office.form d p

theorem Score.index {s j : Hy Scene} {p t : Hy ℝ} {ρ} (h : Score ρ s j p t x) (i) :
    Duet ρ 1 (s.index i p t x) (j.index i p t x) := by
  cases i
  · exact h.price
  · exact h.velocity

theorem Rated.index {s : Hy Scene} {p t : Hy ℝ} (h : Rated s p (tx t x)) (i) :
    Light 1 (s.index i p t x) := by
  cases i
  · exact (h.tag (fun _ => smooth_rank)).big
  · exact (h.tag (fun _ => smooth_veloPrice)).big

def entry (d : Data) (p : Params) (u w : Train) (i) (x : X3) :=
  d.index p i x (parcel d.m u x) (parcel d.m w x)

theorem Data.Ready.entry {d : Data} {p : Params} (h : d.Ready p) {u w} (k : Ride (ball d.m) u)
    (g : Ride (ball d.m) w) (i) :
    contrast (opening (d.file p i) (board d.m u)) (board d.m w) =
      book (exterior d.m) (entry d p u w i) := by
  have l := desk h.mass
  cases i
  · exact l.both h.menu k g
  · change contrast (opening (office.velocity d p) _) _ = _
    rw [h.velocity l]
    exact l.both h.velo k g

/-! ## Exact stationary comparison form

On the pilot the velocity vanishes. For the main form we know an exact
error (the `toll`). We mask the second entry before testing, and assume
that the support of the gauge input meets this mask compactly inside the
pupil.
-/

def skirt (m : ℝ) (w : Train) := dam (iris m) w

def stripProbe (m : ℝ) (w : Train) : Script := flat (location (skirt m w))

def echoTrain (d : Data) (p : Params) (v : X4 → M4) (ξ : Smearing) :=
  (station v).ferry (d.atTime p) ξ

def slotNote (d : Data) (p : Params) (v : X4 → M4) (ξ : Smearing) (w : Train) (i) (x : X3) :=
  (station v).index i d.m (d.atTime p) x (parcel 0 (echoTrain d p v ξ) x)
    (parcel 0 (skirt d.m w) x)

def levy (d : Data) (p : Params) (v : X4 → M4) (ξ : Smearing) (w : Train) (i : Bool) (x : X3) :=
  if i then 0 else (station v).toll (stripProbe d.m w) ξ (d.pt p x)

structure Clip (m : ℝ) (ξ : Smearing) : Prop where
  smooth (x : X3) : SmoothNear ξ x
  overlap : ∃ K, IsCompact K ∧ K ⊆ pupil m ∧
    ∀ x ∈ pupil m, x ∈ tsupport (iris m) → x ∉ K → ξ =ᶠ[𝓝 x] 0

section
open scoped Calculator
variable {m : ℝ} {ξ : Smearing}

theorem Clip.of_test (k : Test (exterior m) ξ) : Clip m ξ where
  smooth := test_point k
  overlap := ⟨_,k.cpt.inter_right (isClosed_tsupport (iris m)),
    (Set.inter_subset_inter k.sub .rfl).trans (iris_pupil _),
    fun _ _ i e => notMem_tsupport_iff_eventuallyEq.mp fun g => e ⟨g,i⟩⟩

theorem Clip.boost (k : 0 < m) (b) : Clip m (boostField b) where
  smooth := boost_ok b
  overlap := ⟨_,clip_compact k,clip_sub k,fun _ _ i e =>
    boost_off _ (not_le.mp fun g => e ⟨i,g⟩)⟩

theorem Ride.smooth_pair {U} {w : Train} (a : Ride U w) (x) :
    SmoothNear w.1 x ∧ SmoothNear w.2 x :=
  ⟨test_point a.pair.toTest _,test_point a.test _⟩

variable {w : Train}

theorem Ride.withSkirt (k : Ride (ball m) w) : Ride (ball m) (skirt m w) :=
  (k.dam (iris_cd _)).mono Set.inter_subset_left

theorem Ride.act_probe (k : Ride (ball m) w) (y) : Scene.Actor (stripProbe m w) y := by
  refine ⟨?_,.of_forall fun _ => k.withSkirt.pair.sym _⟩
  unfold stripProbe flat location
  have a := (k.withSkirt.smooth_pair (sp y)).1
  have b := (k.withSkirt.smooth_pair (sp y)).2
  bill_track

theorem Ride.pack_probe (k : Ride (ball m) w) (v t x) :
    (station v).pack (stripProbe m w) (tx t x) = parcel 0 (skirt m w) x := by
  have e : sceneAt (stripProbe m w) t = skirt m w :=
    Prod.ext (by funext; simp [sceneAt,stripProbe,flat,location])
      (by funext; simp [sceneAt,stripProbe,flat,location])
  rw [pack_parcel (k.act_probe _).smooth,e]; rfl

theorem Clip.probe (h : Clip m ξ) (t) (w : Train) :
    ∃ K, IsCompact K ∧ K ⊆ pupil m ∧ ∀ x ∈ pupil m, x ∉ K →
      ξ =ᶠ[𝓝 x] 0 ∨ stripProbe m w (tx t x) = 0 := by
  obtain ⟨K,c,g,e⟩ := h.overlap
  refine ⟨K,c,g,fun x i j => ?_⟩
  by_cases a : x ∈ tsupport (iris m)
  · exact .inl (e x i a j)
  · right; simp [stripProbe,flat,location,skirt,dam,veil,image_eq_zero_of_notMem_tsupport a]

theorem Pier.note [EE.Theory] {d p v} (h : Pier d p v)
    (a : Clip d.m ξ) (k : Ride (ball d.m) w) (i) :
    book (pupil d.m) (slotNote d p v ξ w i) = book (pupil d.m) (levy d p v ξ w i) := by
  cases i
  · refine Eq.trans ?_ (Scene.stationary (s:=station v) h.steady h.opens
      (fun _ _ => k.act_probe _) (fun _ _ => a.smooth _) (pupil_open _) (a.probe _ _))
    refine book_eq fun x e => ?_
    have r := h.opens x e
    have f := (r.send_actor (a.smooth _)).smooth
    rw [Scene.pairing,←r.rate_pack f (k.act_probe _).smooth,k.pack_probe,pack_parcel f]
    rfl
  · have s : Steady (Bill.station v) := fun _ => h.steady (by simp)
    refine book_eq fun x _ => ?_
    simp [levy,slotNote,Scene.index,Scene.tempoPrice,velo_steady s]

end

/-! ## Riding along with a pilot

Compare actual to pilot throughout the pupil; require second order
agreement deep inside.
-/

open Bay (ticket)

structure Berth (d : Hy Data) (p : Hy Params) (v : Hy (X4 → M4)) (ξ : Hy Smearing)
    (u : Hy Train) (x : Hy X3) (t : Hy ℝ) : Prop where
  voice : Light (R x * t) (antenna 0 ξ x)
  wave : Light (t/R x) (parcel 0 (echoTrain d p v ξ) x)
  match_deep : (d.m * R x ≺ 1) → Duet (.timed (ticket d x)) (t/R x)
    (parcel d.m u x) (parcel 0 (echoTrain d p v ξ) x)

structure Candidate (d : Hy Data) (p : Hy Params) (v : Hy (X4 → M4)) (ξ : Hy Smearing)
    (u : Hy Train) : Prop where
  route : Route d p v
  clip : Ev (Clip d.m ξ)
  test : Ev (Ride (exterior d.m) u)
  freight : Freight d.m 1 u
  match_pilot : Pool fun (x : Hy X3) t => Ev (x ∈ pupil d.m) → Berth d p v ξ u x t

variable {d : Hy Data} {p : Hy Params} {v : Hy (X4 → M4)} {ξ : Hy Smearing} {t : Hy ℝ}

namespace Bay
variable (h : Bay d p v x) (k : Berth d p v ξ u x t)
    (z : Ev (Ride (ball d.m) w)) (b : Light (r*t/R x) (parcel d.m w x))
include h b

theorem half (near : d.m * R x ≺ 1) :
    Duet (.timed (ticket d x)) (r*t/R x)
      (parcel d.m w x) (parcel 0 (skirt d.m w) x) :=
  (h.rhythm.parcel b).via (.of_forall rfl) ((deep_on near).mono fun g => (parcel_on g w 0).symm)

include k in
theorem together (near : d.m * R x ≺ 1) (i) :
    Light (d.m^2 * r * t^2) (entry d p u w i x - slotNote d p v ξ w i x) := by
  have y := ((((h.score near).index i).apply (k.match_deep near)).app (h.half b near)).gap.timed
  exact y.trans (by unfold ticket; ugrow [Rlarge x])

include z

theorem shelf : Light (r*t/R x) (parcel 0 (skirt d.m w) x) :=
  (h.rhythm.parcel (h.fabric.dam_light (z.mono fun f => f.smooth_pair _) b)).right

include k

theorem note (i) :
    Light (t/R x * (r*t/R x)) (slotNote d p v ξ w i x) :=
  (((h.rated.index i).app k.wave).app (h.shelf z b)).to (by ugrow [])

theorem tax (g : Ev (Clip d.m ξ)) (i) :
    Light (d.m^2*r*t^2) (levy d p v ξ w i x) := by
  cases i
  swap; · exact Drift.zero
  obtain ⟨_,_,l⟩ := h.look
  have pay := h.shelf z b
  refine (h.rated.toll (u:=stripProbe d.m w) (ξ:=ξ) (W:=R x*t) (r:=r*t/R x)
    l.soil (z.mono fun f => (f.act_probe _).smooth) (g.mono fun f => f.smooth _) ?_ ?_).big.trans ?_
  · exact Budget.bound_base.mpr (via_norm (z.mono fun f => f.pack_probe ..) pay.big)
  · simp only [sp_tx]
    exact Budget.bound_base.mpr k.voice.big
  · simp only [sp_tx]
    ugrow [(local_bound h.shape.fine.bound h.inside).1,h.shape.fine.bound]

end Bay

open scoped Classical in
def rider (d : Data) (p : Params) (v : X4 → M4) (ξ : Smearing) (w : Train) (i) :=
  (pupil d.m).indicator (slotNote d p v ξ w i - levy d p v ξ w i)

namespace Candidate
variable (h : Candidate d p v ξ u)
include h

theorem error (f : Freight d.m r w) (i) :
    Pool fun (x : Hy X3) t => Ev (x ∈ exterior d.m) →
      Light (d.m^2*r*t^2) (entry d p u w i x - rider d p v ξ w i x) := by
  pool_with [h.freight.cargo,f.cargo,h.match_pilot]
  intro x t a b j e
  have q : Rated (d.scene p.2) d.m (tx (d.atTime p) x) := rated h.route.shape.ready e
  have away (n : ¬ d.m*R x ≺ 1) : Light (d.m^2*r*t^2) (entry d p u w i x) :=
    (((q.index i).app a).app b).to (by ugrow [n])
  rcases caseEv (x ∈ pupil d.m) with l | l
  · have y := h.route.bay l
    have c : Light (d.m^2*r*t^2) (entry d p u w i x - slotNote d p v ξ w i x) := by
      by_cases n : d.m*R x ≺ 1
      · exact y.together (j l) b n i
      · exact (away n).sub ((y.note (j l) f.test b i).to (by ugrow [n]))
    exact (c.add (y.tax (j l) f.test b h.clip i)).via (l.mono fun k => by simp [rider,k]; abel)
  · have n : ¬ d.m*R x ≺ 1 := fun r => ?_
    · exact (away n).via (l.mono fun k => by simp [rider,k])
    · exact ev_const.mp ((l.and (bay_deep h.route e r).pupil).mono fun k => k.1 k.2)

variable [EE.Theory]

theorem low (f : Freight d.m r w) (i) :
    contrast (opening (d.file p i) (board d.m u)) (board d.m w) ≲ d.m^2*r := by
  have k := book_big (U:=exterior d.m) (s:=d.m^2*r)
    (f:=entry d p u w i - rider d p v ξ w i)
    (h.error f i) (fun _ _ z e => (z e).big_real)
  refine (Bound.of_ev_eq ?_).trans k
  filter_upwards [h.route.pier,h.freight.test,f.test,h.clip] with _ e a b c
  have z : book (pupil d.m) (slotNote d p v ξ w i - levy d p v ξ w i) = 0 :=
    book_sub.symm.trans (sub_eq_zero.mpr (e.note c b i))
  have j : book (exterior d.m) (rider d p v ξ w i) = 0 := by
    rw [book_narrow (show pupil d.m ⊆ exterior d.m from fun _ k => k.1) (fun x _ l =>
      show rider d p v ξ w i x = 0 by simp [rider,l])]
    exact (book_eq (fun _ l => by simp only [rider, Set.indicator_of_mem l])).trans z
  rw [e.ready.entry a b]
  exact (show _ = _ - book (exterior d.m) (rider d p v ξ w i) by rw [j,sub_zero]).trans book_sub

theorem rest : Rest d.m (office.form d p) (office.velocity d p) u :=
  ⟨h.test,h.freight,fun _ _ f => h.low f false,fun _ _ f => h.low f true⟩

end Candidate

/-! ## The two candidates -/

namespace Route
variable (h : Route d p v)
include h

theorem raw {b : Hy Modes} (a : Light 1 b) :
    Candidate d p v (boostField b) (anchor d p v b) where
  route := h
  clip := h.shape.mass.mono fun g => Clip.boost g _
  test := h.ride_ext b
  freight := ⟨(h.ride_ext b).mono Ride.full,radius_pool.mono fun x _ g =>
    (h.decay a x).to (by ugrow [g.1,Rlarge x])⟩
  match_pilot := by
    refine radius_pool.mono fun x t g e => ?_
    have y := h.bay e
    obtain ⟨_,_,k⟩ := y.look
    have l : Light (t/R x) (parcel 0 (echoTrain d p v (boostField b)) x) :=
      (k.decay a).to (by ugrow [g.1,Rlarge x])
    refine ⟨(boost_light a x).to (by ugrow [g.1,Rlarge x]),l,fun n => ?_⟩
    exact (y.rhythm.symm.parcel l).symm.via
      ((deep_on n).mono fun e => (parcel_on e (tower d p v b) _).symm) (.of_forall rfl)

omit h in
private theorem echo_bound {s : Hy Scene} {m t r : Hy ℝ} (k : Rated s m (tx t x))
    (a : Ev (SmoothNear ξ x)) (b : Light r (antenna s.m ξ x)) :
    Light r (parcel s.m (s.ferry t ξ) x) :=
  ((k.receiver.app b).to (by ugrow [])).via ((k.here.and a).mono fun p => (p.1.ferry p.2 _).symm)

theorem perturb (a : Ev (Test (exterior d.m) ξ)) (c : cost d.m ξ ≲ 1) :
    Candidate d p v ξ (d.ship p ξ) := by
  have r : Ev (Ride (exterior d.m) (d.ship p ξ)) :=
    (h.shape.ready.and a).mono fun k => k.1.ride_ship k.2
  have k : Pool fun (x : Hy X3) t => Ev (x ∈ exterior d.m) →
      Light (t/R x) (antenna d.m ξ x) :=
    (antenna_pool (a.mono Test.full)).mono fun _ _ b e =>
      (b (e.mono And.left)).trans (by ugrow [c])
  refine ⟨h,a.mono Clip.of_test,r,⟨r.mono Ride.full,?_⟩,?_⟩
  · refine k.mono fun x t b => ?_
    rcases caseEv (x ∈ exterior d.m) with e | e
    · exact (echo_bound (t:=d.atTime p) (rated h.shape.ready e) (test_near a _) (b e)).to (by ugrow [])
    · exact Drift.zero.via ((r.and e).mono fun p => (p.1.off p.2 _).symm)
  refine k.mono fun x t b e => ?_
  have y := h.bay e
  have i := b y.here
  have j := (y.rhythm.antenna i).right
  have c1 := echo_bound (s:=station v) (t:=d.atTime p) (r:=t/R x) y.rated (test_near a x) j
  have c2 := fun n => (y.score n).ferry (r:=t/R x) (test_near a x) i
  exact ⟨j.to (by ugrow [Rlarge x]),c1,c2⟩

variable [EE.Theory]

theorem columns : Columns (office.form d p) (office.velocity d p) (office.gauge d p) := by
  refine ⟨(fun b => (anchor d p v b).1),
    h.pier.mono (fun k b => (k.ride b).pair.mono Set.inter_subset_left),
    h.pier.mono (fun k => k.linear), ?_⟩
  intro b a
  have j := (h.raw a).rest
  refine ⟨(show ‖(board d.m (anchor d p v b)).1‖ ≲ 1 by vgrow [j.freight.bound]),h.weight_check a,?_⟩
  intro ξ t c
  have k := j.add (h.perturb t c).rest
  have k₁ := k.main.atRest h.shape.fine k.freight
  have k₂ := k.velo.atRest h.shape.fine k.freight
  exact ⟨(anchor d p v b + d.ship p ξ).2,k.test.mono Ride.test,
    (show ‖(board d.m (anchor d p v b + d.ship p ξ)).2‖ ≲ 1 by vgrow [k.freight.bound]),k₁,k₂⟩

end Route

/-! ## The office honors the contract -/

variable [EE.Theory] [Ellipse] [Mass.Theory]

theorem sound (h : Shape d p) :
    SoundSlice (office.form d p) (office.velocity d p) (office.gauge d p) := by
  obtain ⟨i,j,k,l⟩ := office_forms h.ready (h.mass.mono desk)
  obtain ⟨v,μ,a⟩ := h.pilot
  have z : Route d p v := ⟨h,μ,a⟩
  exact
    { norm_a := i
      norm_a' := j
      symm := k
      symm' := l
      weak := fun _ _ => h.weak
      test := h.ready.mono fun r _ => r.gauge_test
      linear := h.ready.mono fun r _ _ _ b c => r.gauge_linear b c _
      strong := fun _ => h.strong
      fast := h.fast
      columns := z.columns }

theorem office_valid : Valid office where
  sound h := ⟨h.ready, sound h⟩
  cost := costs
  receipt := office_receipt

theorem provider : Theory :=
  ⟨office,office_valid⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Slab.Bill.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill
