module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Wallet.Return
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.ActorTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular

/-!
# Paying for the physical solve

* Actor stage on the cabin, with `Cloth` and the joint wallet bank.
* Local solo equations and transactions establish the writing
  hypotheses of the actor solve. We recall: not all premises
  come from a solo scene; e.g. `Cloth` also requires regularity
  along moving probes, which is where the preparations on wake
  stability are used.
* Apply the solve, then read the paid bill on the final floor.

## Cabin stage for the physical transaction

We play the actor game on through-going chords with this wallet as the
bank. Here we build the stage. Each site also has a solo scene, carrying
its own domains and widths. Wide regularity on the stage is proved
directly from weather; there is no need to cover the stage rectangles
with the solo domain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Wallet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Head Geo DSL Lyre Grade Grade.Therapy
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] [Camera] [Flute] [E.Size]

variable {i : Issue} {o : Clinic i} {t : Order o}

variable (w : Wallet t)

variable [Pen.Press] {ζ : Slip}

section Stage

/-- Physical request, with planning information. -/
structure Quest (ζ : Slip) extends w.Body ζ where
  lo : K
  hi : K
  Q : ℝ
  target : paidField
  order : Shield i ζ (exhibit i) o.venue t.d lo hi Q target
  n : ℕ
  enough : Enough t Q n
  b : Stair
  schedule : w.Schedule lo hi n b

namespace Quest

variable {w} (q : w.Quest ζ)

def stage : Dict.Actor.Stage Label where
  w := wage i.y
  gain := Keyway.gain i.y
  b := Keyway.bill i.y
  N := hard i
  p₀ := base t
  n := q.n
  hop x z := sit (air x) ((q.pose x).a z)
  g := w.bg
  μ x := w.volume (seat x)
  Λ := (unit w.y : KC)^2 * i.h.lam
  γ x := (w.lower (seat x)).map (algebraMap K KC)
  G x := (w.upper (seat x)).map (algebraMap K KC)
  ν x := w.volume (seat x)
  Q _ := 1
  D := chairs w.Cabin
  U j := {x ∈ chairs w.Cabin | w.openTo (q.b.s j) (seat x)}
  W _ := chairs w.Cabin
  cutU j x := w.bar q.b j (seat x)
  cutW _ := 1
  P _ := w.Cloth
  take := spool
  Can _ := w.Can

theorem rates : q.stage.Rates := by
  constructor
  · change 0 < wage i.y
    eprice [i.y.pos]
  · change _ * wage i.y ≤ Keyway.gain i.y
    eprice [i.y.pos]
  · change _ * Keyway.gain i.y ≤ Keyway.bill i.y
    eprice [i.y.pos]
  · change _ * Keyway.bill i.y ≤ hard i
    eprice [i.y.pos]

abbrev hop := q.stage.hop

omit [Request] [Design] [Forecast] [Camera] [Flute] [Pen.Press] [E.Size] in
theorem actor_axis (s : K) : Dict.Actor.axis s = Solo.axis s := by
  ext j
  fin_cases j <;> rfl

theorem axis (x : Site) (s) : q.hop x (Solo.axis s) = (x.1,s) :=
  congrArg (sit (air x)) (q.a_axis (air x) x.1.2 s)

theorem here (x : Site) : q.hop x (Solo.axis x.2) = x := q.axis ..

theorem room_le : room i.y ≤ q.stage.w := by
  change room i.y ≤ wage i.y
  eprice [i.y.pos]

theorem rect_le (j) :
    bands (widen i) (room i.y) j ≤ q.stage.width j := by
  unfold Dict.Actor.Stage.width
  split
  · subst j; exact q.room_le
  · change _ ≤ -(1000 * hard i)
    fin_cases j
    · change -1.3 * widen i ≤ _
      eprice [i.y.pos]
    · change -0.6 * widen i ≤ _
      eprice [i.y.pos]
    · change -0.6 * widen i ≤ _
      eprice [i.y.pos]
    · exact absurd rfl ‹_›

theorem close {x z} (hz : z ∈ q.stage.rect x) :
    (q.pose x).a z ∈ disc (room i.y) (seat x) := by
  have small : room i.y ≤ 0.4*widen i := by eprice [i.y.pos]
  have h := (q.pose x).move small (box_anti q.rect_le hz)
  rw [actor_axis] at h
  change seat (q.hop x z) ∈ disc (room i.y) (seat (q.hop x (Solo.axis x.2))) at h
  rw [q.here] at h
  exact h

theorem stableStage : q.stage.Stable q.stage.D :=
  fun _ hx _ hz => q.cabin.steady hx (q.close hz)

theorem wide {X R : Type} [Arcs X] [Reps X R] {f : Site → X}
    (h : w.AwakeOn f) : q.stage.Wide f := by
  intro x hx z arc m
  have root := q.cabin.roomy.root (a := seat x) hx (air x)
  exact h.calm (q.cabin.roomy.shift root ((q.pose x).reg arc m)
    (fun _ hv => q.close (m hv)))

theorem wide_of {X R : Type} [Arcs X] [Reps X R] {f : Site → X}
    (h : w.Fabric w.Cabin f) : q.stage.Wide f :=
  q.wide (.of_fabric h)

theorem acts {f : Accent} (h : w.Fabric w.Cabin f) : q.stage.Acts f :=
  fun _ _ _ g => Cloth.act g h

include q in
theorem climb {a b} (ha : w.Cabin a) (d : b ∈ disc (room i.y) a) :
    Fuzzy (w.depth a) (w.depth b) := by
  obtain ⟨r,hr,p⟩ := mem_disc.mp d
  let s := mon (r - room i.y)
  let v := s⁻¹ • (b-a)
  have price : Price (room i.y) v :=
    (((ExactPrice.mon _).low.inv).smul p).mono (by linarith)
  have small : s ∈ delta :=
    mem_delta.mpr ((Price.mon _).high (sub_pos.mpr hr))
  have step := q.cabin.roomy.shift (q.cabin.roomy.root ha 0) (Arc.line a v)
    (fun _ h => mapsTo_line_disc a price h)
  have h := q.term.lower step small
  simpa only [v,zero_smul,add_zero,smul_inv_smul₀ (show s ≠ 0 from (mon_pos _).ne'),
    add_sub_cancel] using h

theorem shrinkU : q.stage.Shrink q.stage.U q.stage.cutU where
  sub _ _ _ h := h.1
  anti _ _ le _ _ h := ⟨h.1,Fuzzy.trans_left h.2 (q.schedule.mono le)⟩
  stable _ _ x h z hz :=
    ⟨q.stableStage _ h.1 hz,Fuzzy.trans h.2 (q.climb h.1 (q.close hz))⟩
  wide _ lt := q.wide_of (q.schedule.fabric lt).ofK
  acts _ lt := q.acts (q.schedule.fabric lt).ofK
  price _ _ _ _ := (Price.smoothTransition _).ofK
  zero {j} _ x c n := by
    change (w.bar q.b j (seat x) : KC) = 0
    rw [q.schedule.zero (fun h => n ⟨c,h⟩),KC.ofK_zero]
  one {j} _ x h := by
    change (w.bar q.b j (seat x) : KC) = 1
    rw [q.schedule.one h.2,KC.ofK_one]

theorem shrinkW : q.stage.Shrink q.stage.W q.stage.cutW where
  sub _ _ := Set.Subset.rfl
  anti _ _ _ _ := Set.Subset.rfl
  stable _ _ := q.stableStage
  wide _ _ := q.wide_of (.const _)
  acts _ _ := q.acts (.const _)
  price _ _ _ _ := Price.one
  zero _ _ _ c n := (n c).elim
  one _ _ _ _ := rfl

theorem narrowP [ArcTheory] [TransferTheory] [FilterTheory] (k) : q.stage.Narrow k where
  congr _ _ e h := Cloth.congr h e
  zero := Cloth.zero
  add _ _ a b := Cloth.add a b
  smul c _ h := Cloth.act h (.const c)
  dot_mem _ h := Cloth.slope h q.cabin
  wide _ h := q.wide_of (Cloth.toFabric h)

theorem extent {x} (hx : x ∈ q.stage.D) : Price (-q.stage.w) x.2 := by
  obtain ⟨_,e,_,_,_,l⟩ := q.lucid.clear
  refine (l.aperture.extent (q.lucid.lit (Cabin.pane hx).1)).mono
    (neg_le_neg (e.symm.le.trans ?_))
  change 2.01 * (i.y.f * t.band.scale) ≤ wage i.y
  rw [q.band,Band.scale_zero]
  eprice [i.y.pos]

theorem primitive [IntegrationTheory] [GenericTheory] {k f} (h : w.Cloth f) :
    q.stage.Primitive k f where
  mem := h.wind q.cabin
  derivative _ c := h.dot_spool q.cabin c
  price _ p _ c := h.price_spool q.cabin c (q.extent c) (fun _ d _ => p _ d)
  local_price _ _ _ p _ c :=
    h.price_spool q.cabin c.1 (q.extent c.1) (fun _ d l => p _ ⟨d,Fuzzy.trans c.2 l⟩)

section

variable [Fares] [Travel] [CameraLaw] [Heads]
variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]

theorem bankStage (k) : q.stage.Bank k where
  congr _ _ e h := Can.congr h e
  zero := q.can_zero
  add _ _ a b := q.can_add a b
  narrow _ h := fun i j => (q.can_cloth h).entry i j
  symm _ h _ hx := q.can_symm h hx

end

abbrev scene (x) := (q.pose x).s
abbrev focus (x : Site) := Solo.axis x.2

theorem at_axis {x} (hx : x ∈ q.stage.D) : focus x ∈ (q.scene x).D :=
  q.mem_axis (Cabin.pane hx) _

theorem cosmo (x) : (q.scene x).Λ = q.stage.Λ := by
  change ((unit w.y ^ 2 : K) : KC) * (i.h.lam : KC) = _
  rw [KC.ofK_pow]
  rfl

theorem Γ (x z) : (q.scene x).Γ z = q.stage.γ (q.hop x z) := rfl
theorem invG (x z) : (q.scene x).G z = q.stage.G (q.hop x z) := rfl
theorem m (x z) : (q.scene x).m z = q.stage.m (q.hop x z) := rfl

theorem symm_γ {x} (hx : x ∈ q.stage.D) : (q.stage.γ x).IsSymm := by
  have h := ((q.pose x).good.ready (q.at_axis hx)).symm
  rwa [q.Γ,q.here] at h

theorem inv_γ {x} (hx : x ∈ q.stage.D) : q.stage.γ x * q.stage.G x = 1 := by
  have h := ((q.pose x).good.ready (q.at_axis hx)).inv
  rwa [q.Γ,q.invG,q.here] at h

variable [ArcTheory] [ElemTheory] [CameraLaw] [Heads]

theorem g_mem {x z} (hz : z ∈ (q.scene x).D) :
    q.stage.g (q.hop x z) = (q.scene x).bg z :=
  q.bg hz

theorem g_symm {x} (hx : x ∈ q.stage.D) : (q.stage.g x).IsSymm := by
  have m := q.at_axis hx
  have h := ((q.pose x).good.ready m).bg_symm
  rwa [← q.g_mem m,q.here] at h

theorem g_sharp {x} (hx : x ∈ q.stage.D) :
    Price (1000*q.stage.N) (q.stage.g x - q.stage.m x) := by
  have m := q.at_axis hx
  have h : Price (1000*q.stage.N) ((q.scene x).bg (focus x) - (q.scene x).m (focus x)) :=
    (q.sharp _).2 _ m.1
  rwa [← q.g_mem m,q.m,q.here] at h

theorem pairing {x} (hx : x ∈ q.stage.D) :
    Low 0 (EE.pair (q.stage.G x) (q.stage.Q x)) := by
  let V := q.stage.G x
  have d (i) : High 0 (V i i - 1) := by
    have h := (q.lustre (Cabin.pane hx)).close
    have e : High 0 (w.upper (seat x) i i - 1) := by simpa using (h.apply i).apply i
    have k := e.ofK
    rw [KC.ofK_sub,KC.ofK_one] at k
    exact k
  change Low 0 (EE.pair V 1)
  simp [EE.pair,Fin.sum_univ_two]
  rw [show V 0 0 + V 1 1 = 2 + (V 0 0-1 + (V 1 1-1)) by ring]
  exact Low.add (by zprice []) ((d 0).add (d 1))

variable [Travel]

theorem νFabric : w.Fabric w.Cabin q.stage.ν :=
  (q.vol.restrict (fun _ => Cabin.pane)).ofK

theorem γFabric : w.Fabric w.Cabin q.stage.γ :=
  .matrix fun i j => ((q.lower.restrict (fun _ => Cabin.pane)).entry i j).ofK

omit [ArcTheory] [ElemTheory] [CameraLaw] [Heads] in
theorem upperFabric : w.Fabric w.Cabin q.stage.G :=
  .matrix fun i j => ((q.upper.restrict (fun _ => Cabin.pane)).entry i j).ofK

theorem acts_ν : q.stage.Acts (fun x => (q.stage.ν x)⁻¹) := by
  have h := q.vol.inverse (fun _ hx => q.volume_price hx)
  refine q.acts ((h.ofK.restrict (fun _ => Cabin.pane)).congr ?_)
  exact fun _ _ => KC.ofK_inv _

theorem acts_G : q.stage.Acts (fun x => (q.stage.G x 0 0)⁻¹) := by
  have h := (q.upper.entry 0 0).inverse
    (fun _ hx => ⟨(q.lustre hx).upper 0 0,(q.lustre hx).diag 0⟩)
  refine q.acts ((h.ofK.restrict (fun _ => Cabin.pane)).congr ?_)
  exact fun _ _ => KC.ofK_inv _

variable [Fares] [FilterTheory] [TransferTheory]

omit [ArcTheory] [ElemTheory] [CameraLaw] [Heads] in
theorem gWide : q.stage.Wide q.stage.g := q.wide q.metric

theorem metricAt {x} (hx : x ∈ q.stage.D) :
    EE.Spot.IsMetricAt (q.stage.g ∘ q.hop x) (Dict.Actor.axis x.2) where
  nice i j := by
    have h : Hol (fun z => q.stage.g (q.hop x z) i j) (q.stage.rect x) :=
      fun _ a m => q.gWide x hx a m i j
    exact h.at_box mem_box_self
  eventually_isSymm :=
    ((WideZ.box _ _).near mem_box_self).mono fun _ hz =>
      q.g_symm (q.stableStage x hx hz)
  det_ne := by
    rw [actor_axis,Function.comp_apply,q.here]
    exact (q.bg_det (Cabin.pane hx)).low.ne_zero

variable [Cal.ZoomTheory]

theorem baseAt {x} (hx : x ∈ q.stage.D) : q.stage.BaseAt x := by
  have p := Cabin.pane hx
  have l := q.lustre p
  have v := (q.volume_price p).ofK
  have b := q.rates.pos.le
  exact {
    hop_axis s _ := by rw [actor_axis]; exact q.axis _ _
    γ_symm := q.symm_γ hx
    inverse := q.inv_γ hx
    ν_sq := by
      change (w.volume (seat x) : KC)^2 =
        ((w.lower (seat x)).map (algebraMap K KC)).det
      rw [← KC.ofK_pow,q.vol_sq p]
      exact (algebraMap K KC).map_det _
    γ_price := fun i j => (l.lower i j).ofK.mono (neg_nonpos.mpr b)
    G_price := fun i j => (l.upper i j).ofK.mono (neg_nonpos.mpr b)
    ν_price := v.price.mono (neg_nonpos.mpr b)
    ν_low := v.low.mono b
    G_low := (l.diag 0).ofK.mono b
    Q_price := Price.one.mono (neg_nonpos.mpr b)
    Q_low := (q.pairing hx).mono b
    metric := q.metricAt hx
    volume := (q.metricAt hx).isVolumeAt_of_sq_neg
      ((q.wide_of q.νFabric x hx).at_box mem_box_self)
      (((WideZ.box _ _).near mem_box_self).mono fun _ hz =>
        q.bg_vol (Cabin.pane (q.stableStage x hx hz)))
    g_err := q.g_sharp hx
    μ_err := by
      change Price _ (q.stage.μ x - q.stage.μ x)
      rw [sub_self]
      exact Price.zero
    Λ_err := by
      rw [← q.cosmo x]
      exact (q.sharp _).1
  }

variable [IntegrationTheory] [GenericTheory]

theorem goodStage
    (defect : ∀ x ∈ q.stage.U 0, Price (hush i) (q.stage.density x)) :
    q.stage.Good where
  toRates := q.rates
  stable := q.stableStage
  shrinkU := q.shrinkU
  shrinkW := q.shrinkW
  base _ := q.baseAt
  defect x hx := (defect x hx).mono q.enough.defect
  Q_wide := q.wide_of (.const _)
  γ_wide := q.wide_of q.γFabric
  G_wide := q.wide_of q.upperFabric
  ν_wide := q.wide_of q.νFabric
  g_wide := q.gWide
  μ_wide := q.wide_of q.νFabric
  γ_acts i j := q.acts (q.γFabric.entry i j)
  G_acts i j := q.acts (q.upperFabric.entry i j)
  Ginv_acts := q.acts_G
  ν_acts := q.acts q.νFabric
  νinv_acts := q.acts_ν
  narrow k _ := q.narrowP k
  bank k _ := q.bankStage k
  mono _ _ _ _ _ h := h
  can_mono _ _ _ _ _ h := h
  primitive _ _ _ := q.primitive

end Quest

end Stage

/-!
## Lights on the stage

Quiet aperture for the transactions; agreement between solo and
stage coordinates. The chart change brings in the defect and the
divergence constraint and pays the neutral column.
-/

section Lights

namespace Quest

variable {w} (q : w.Quest ζ)

/-- The quiet aperture: those points of each scene that belong
to the initial solve region. (This uses the lowest open floor.) -/
def lights (x) := {z ∈ (q.scene x).D | q.hop x z ∈ q.stage.U 0}

variable {x : Site} {z : K4}

theorem lightsStable :
    Solo.Stable (q.lights x) (q.scene x).R (q.scene x).g := by
  intro z l y h
  let p := q.pose x
  have small : p.s.g ≤ 0.4*p.A := p.good.tariff.g_lt_w.le.trans p.headroom
  have boxle : p.wide ≤ Solo.rate p.s.R p.s.g := by
    intro j
    unfold Solo.rate
    split
    · subst j; exact le_rfl
    · exact (p.wide_width _).trans (p.width_h j ‹_›)
  have d : p.a y ∈ disc (room i.y) (p.a z) :=
    (p.move small (box_anti boxle h)).mono q.room_g
  exact ⟨p.good.slab.stable l.1 h,q.cabin.steady l.2.1 d,
    Fuzzy.trans l.2.2 (q.climb l.2.1 d)⟩

theorem lightsHere (hx : x ∈ q.stage.U 0) : focus x ∈ q.lights x :=
  ⟨q.at_axis hx.1,(q.here x).symm ▸ hx⟩

theorem altitude (hx : x ∈ q.stage.U 0) :
    Fuzzy q.lo (w.depth (seat x)) := Fuzzy.trans_left hx.2 q.schedule.low

theorem altitudeHigh (hx : x ∈ q.stage.U 0) : w.high (seat x) :=
  (q.altitude hx).trans_left q.schedule.base

theorem hallFloor (hx : x ∈ q.stage.U 0) :
    w.pos (seat x) ∈ Therapy.floor i q.lo :=
  ⟨(q.cabin.place hx.1).through,q.altitude hx⟩

theorem lightsAxis {s} (l : Solo.axis s ∈ q.lights x) :
    (x.1,s) ∈ q.stage.U 0 := by
  rw [← q.axis]
  exact l.2

theorem chord {s} (l : Solo.axis s ∈ q.lights x) :
    Set.MapsTo Solo.axis ((q.scene x).chord (Solo.axis s)) (q.lights x) := by
  intro t ht
  constructor
  · have k := (q.pose x).good.slab.maps l.1 ht
    simpa [Solo.axis] using k
  rw [q.axis]
  have c := q.lightsAxis l
  obtain ⟨e,b,m⟩ : ∃ e, |e| ≤ w.edge ∧ t ∈ Set.uIcc e s := by
    rcases ht with h|h
    · refine ⟨-w.edge,by rw [abs_neg,abs_of_pos q.cabin.edge],?_⟩
      exact h
    refine ⟨w.edge,by rw [abs_of_pos q.cabin.edge],?_⟩
    exact h
  have k := q.cabin.along (a := seat (x.1,s)) c.1 b m
  exact ⟨k.1,Fuzzy.trans c.2 k.2⟩

include q in
theorem venue_metric (σ y) : EE.Spot.IsMetricAt (o.venue σ) y := by
  rw [q.venue]
  have p := q.good.legacy.valid.patch σ y
  exact {
    nice := Cal.niceM_zoom.mpr ⟨_,p.hol⟩
    eventually_isSymm := Filter.Eventually.of_forall (q.good.legacy.venue_symm σ)
    det_ne := by
      intro e
      have k := p.pos
      rw [e,neg_zero] at k
      simp at k
  }

omit [Request] [Design] [Forecast] [Camera] [Flute] [Pen.Press] [E.Size] in
theorem nice {g : paidField} {b} (h : UniformZ b (Function.uncurry g))
    (σ y) : Cal.niceM (g σ) y :=
  Cal.niceM_zoom.mpr ⟨_,(h.fix_fst σ).hol y⟩

theorem fits_g :
    Boost.Metric (q.pose x).p.boost (q.pose x).p.hit z
      (o.venue (air x)) (q.stage.g ∘ q.hop x) :=
  Filter.Eventually.of_forall fun _ => rfl

abbrev density (x) :=
  EE.Spot.density q.stage.Λ (q.stage.μ ∘ q.hop x) (q.stage.g ∘ q.hop x)

variable [CameraLaw] [Heads] [ArcTheory] [ElemTheory]

theorem fits_vol (d : z ∈ (q.scene x).D) :
    (q.stage.μ ∘ q.hop x) z = ((q.pose x).p.boost z).volume
      (Raw.vol (o.venue (air x)) ((q.pose x).p.hit z)) := by
  rw [q.good.venue]
  exact (q.seated _ _).vol d

theorem fits_bg (d : z ∈ (q.scene x).D) :
    Boost.Metric (q.pose x).p.boost (q.pose x).p.hit z
      (o.venue (air x)) (q.scene x).bg :=
  ((q.pose x).good.slab.stable.near d).mono (fun _ m => (q.g_mem m).symm)

omit [CameraLaw] [Heads] [ArcTheory] [ElemTheory] in
theorem paid_hush (l : z ∈ q.lights x) :
    Price (hush i) (w.haul (fun σ => Raw.E i.h.lam (o.venue σ)) (q.hop x z)) :=
  (q.loose (Cabin.pane l.2.1)).charge (q.order.vacuum _ _ (q.hallFloor l.2))

variable [Cal.ZoomTheory] [EE.Theory]

theorem defect_pays (x) (hx : x ∈ q.stage.U 0) :
    Price (hush i) (q.stage.density x) := by
  unfold Dict.Actor.Stage.density
  rw [actor_axis]
  have l := q.lightsHere hx
  have e : q.density x (focus x) =
      w.haul (fun σ => Raw.E i.h.lam (o.venue σ)) (q.hop x (focus x)) :=
    ((q.pose x).fits l.1).pull_density (Λ := (i.h.lam : KC))
      (q.venue_metric _ _) q.fits_g (q.fits_vol l.1)
  change Price (hush i) (q.density x (focus x))
  exact e.symm ▸ q.paid_hush l

theorem nom (l : z ∈ q.lights x) :
    Price (hush i) ((q.scene x).nom z) := by
  unfold Solo.Scene.nom
  rw [q.cosmo]
  have e : EE.Spot.density q.stage.Λ (q.scene x).μ (q.scene x).bg z =
      w.haul (fun σ => Raw.E i.h.lam (o.venue σ)) (q.hop x z) :=
    ((q.pose x).fits l.1).pull_density (Λ := (i.h.lam : KC))
      (q.venue_metric _ _) (q.fits_bg l.1) (q.fits_vol l.1)
  rw [e]
  exact q.paid_hush l

theorem aisle (hx : x ∈ q.stage.U 0) : q.Aisle x (q.lights x) (hush i) := by
  have r := (q.pose x).good.tariff
  exact {
    stage := {
      quiet := {
        sub := Set.inter_subset_left
        stable := q.lightsStable.mono le_rfl r.g_lt_w.le
        taper := by
          intro z h
          change (w.y.kit.cut (w.pos (seat (q.hop x z))) : KC) = 1
          rw [q.taper (Cabin.pane h.2.1) (q.cabin.place h.2.1).through,KC.ofK_one]
        nom := fun _ => q.nom
      }
      reserve := by
        change 10^8 * hard i ≤ hush i
        linarith only [fees i]
      stable := q.lightsStable.mono le_rfl r.g_lt_p.le
      chord := q.chord
      tint := fun l => (q.cabin.place l.2.1).tint
    }
    axis := q.lightsHere hx
    height := fun h => ⟨(q.lightsAxis h).1,q.altitudeHigh (q.lightsAxis h)⟩
  }

abbrev goal := w.haul q.target

omit [CameraLaw] [Heads] [ArcTheory] [ElemTheory] in
theorem goal_div (hx : x ∈ q.stage.U 0) :
    Price q.stage.hard (q.stage.divergence q.goal x) := by
  have d := q.at_axis hx.1
  have pay : Price q.Q
      (Raw.div (o.venue (air x)) (q.target (air x)) ((q.pose x).p.hit (focus x))) := by
    apply q.order.div
    change Fuzzy _ (w.depth (seat (q.hop x (focus x))))
    rw [q.here]
    exact q.altitude hx
  rw [Dict.Actor.Stage.divergence,actor_axis,
    ((q.pose x).fits d).pull_div (T := q.goal ∘ q.stage.hop x) (q.venue_metric _ _) q.fits_g
      (nice q.order.width (air x) _) (Filter.Eventually.of_forall fun _ => rfl)]
  exact ((shot_rate _ d).burden pay).mono q.enough.divergence

theorem neutral [Fares] [Travel] [FilterTheory] [TransferTheory]
    {f} (h : w.Fabrication f) :
    ∃ T, w.Can T ∧ ∀ x ∈ q.stage.U 0, q.stage.Lin f T x := by
  obtain ⟨g,n,p,r⟩ := h.buy q.toBody
  refine ⟨_,p,fun x hx => ?_⟩
  have covers {z} (l : z ∈ q.lights x) :
      Boost.Metric (q.pose x).p.boost (q.pose x).p.hit z (g (air x)) (f ∘ q.hop x) :=
    (q.lightsStable.near l).mono (fun _ k => (r _ _ k.2.1 (q.altitudeHigh k.2)).symm)
  rw [Dict.Actor.Stage.Lin,actor_axis]
  exact (q.lightsStable.near (q.lightsHere hx)).mono (fun z l =>
    (((q.pose x).fits l.1).pull_lin (Λ := (i.h.lam : KC))
      (q.venue_metric _ _) q.fits_g (q.fits_vol l.1)
      ⟨nice n.width _ _,Filter.Eventually.of_forall (n.symm _)⟩ (covers l)).symm)

end Quest

end Lights

/-!
## Physical columns

Put solo readouts on the actor stage. The transaction inputs
can be normalized to zero price; the readouts are then rescaled
exactly on the scene.
-/

section Columns

namespace Quest

variable {w} (q : w.Quest ζ)

open Dict (ActorTheory)
open Dict.Stress

abbrev coin (d : ℝ) : KC := mon d

omit [Request] [Design] [Forecast] [Camera] [Flute] [Pen.Press] [E.Size] in
theorem denominations (d) : ExactPrice d (coin d) := (ExactPrice.mon d).ofK

def column (w : Wallet t) (d : ℝ) (p : Invoice) : Bill :=
  (coin d / w.resonance) • w.haul p.1

/-- A solo performance at this site contributing a column; relation of
its reading to the joint bill. The column is in units of price `d`. -/
structure Plays (x : Site) (d : ℝ) (b : Bill) (T : MF) : Prop where
  lit : focus x ∈ q.lights x
  paid {z} : z ∈ (q.scene x).D → b (q.hop x z) = coin d • T z
  clean : Txn.Clean (q.pose x) (q.lights x) (hush i) T

variable {x : Site} {d : ℝ} {b : Bill} {T : MF}

theorem plays (hx : x ∈ q.stage.U 0) {p} (h : q.Fee x p T)
    (c : Txn.Clean (q.pose x) (q.lights x) (hush i) T)
    [CameraLaw] [Heads] [ArcTheory] [ElemTheory] :
    q.Plays x d (column w d p) T :=
  ⟨q.lightsHere hx,q.fee_mul _ h,c⟩

namespace Plays

variable {q} (h : q.Plays x d b T)
include h

theorem at_line {s} (hs : Solo.axis s ∈ (q.scene x).D) :
    q.stage.stress b (x.1,s) =
      coin d • stress (q.scene x) T (Solo.axis s) := by
  unfold Dict.Actor.Stage.stress stress
  rw [← q.axis,h.paid hs,q.m,mul_smul_comm,smul_mul_assoc]

theorem at_focus :
    q.stage.stress b x = coin d • stress (q.scene x) T (focus x) :=
  h.at_line h.lit.1

theorem tilt (v) :
    q.stage.tilt v b x = coin d • Dict.Stress.tilt (q.scene x) v T (focus x) := by
  refine Matrix.ext fun _ _ => ?_
  simp only [Dict.Actor.Stage.tilt, Dict.Stress.tilt, Matrix.smul_apply, Matrix.of_apply,
    h.at_focus, smul_sub, mul_smul_comm]
  rfl

theorem trace :
    q.stage.trace b x = coin d • Dict.Stress.trace (q.scene x) T (focus x) := by
  have p := h.paid h.lit.1
  rw [q.here] at p
  rw [Dict.Actor.Stage.trace, Dict.Stress.trace, p, q.m, q.here]
  simp only [EE.pair, Matrix.smul_apply,mul_smul_comm, Finset.smul_sum]

omit h [Request] [Design] [Forecast] [Camera] [Flute] [Pen.Press] [E.Size] in
theorem rosen {g : K → Txn.Mat} (a : Arc g) :
    Arc (fun t => SW.Rosen.metric (g t)) := by
  have v {g : K → Fin 2 → KC} (p : Arc g) (x y) :
      Arc (fun t => SW.Rosen.vec x (g t) y) := by
    intro j
    fin_cases j
    · exact Arc.const x
    · exact p 0
    · exact p 1
    · exact Arc.const y
  intro i
  fin_cases i
  · exact Arc.const (SW.Rosen.vec (0:KC) 0 (-1))
  · exact v (g := fun t => g t 0) (a 0) 0 0
  · exact v (g := fun t => g t 1) (a 1) 0 0
  · exact Arc.const (SW.Rosen.vec (-1:KC) 0 0)

theorem stressWidth :
    let c := q.scene x
    Solo.Width c.D c.R c.w (stress c T) := by
  have g := (q.pose x).good
  intro _ _ hz _ a m
  have e := rosen ((g.Γ.width.mono le_rfl g.tariff.g_lt_w.le) hz a m)
  exact (e.mul (h.clean.1 hz a m)).mul e

theorem row (i j) :
    HolAt (fun t => stress (q.scene x) T (Solo.axis t) i j) x.2 := by
  have a := h.stressWidth.long h.lit.1
  simp only [focus,Solo.axis,Solo.put_put,Solo.put_here] at a
  exact ⟨_,fun _ b m => a b m i j⟩

theorem turn [ArcTheory] :
    q.stage.turn b x = coin d • Dict.Stress.turn (q.scene x) T x.2 := by
  have a := (q.pose x).good.slab.stable.put_maps h.lit.1
  simp only [Set.MapsTo,focus,Solo.axis,Solo.put_put,Solo.put_here] at a
  refine Matrix.ext fun i j => ?_
  simp only [Dict.Actor.Stage.turn,Dict.Stress.turn,Matrix.of_apply,
    Dict.Actor.dot, Matrix.smul_apply, smul_eq_mul]
  unfold coin
  rw [← KC.smul_def, ← (h.row (Dict.Stress.y i) (Dict.Stress.y j)).difZ_const_smul]
  refine difZ_congr ?_ _
  exact ((WideZ.disc (q.scene x).g _).near mem_disc_self).mono (fun t ht => by
    simp only [Set.mem_ofPred_eq]
    rw [h.at_line (a ht)]
    exact (KC.smul_def ..).symm)

theorem divergence [CameraLaw] [Heads] [ArcTheory] [ElemTheory] [Cal.ZoomTheory]
    (p : q.stage.floor ≤ d) :
    Price q.stage.hard (q.stage.divergence b x) := by
  let z := focus x
  let s := coin d
  have scene := (q.pose x).good
  have g := Cal.niceM_zoom.mpr (scene.bg.width.atZ h.lit.1)
  have u := Cal.niceM_zoom.mpr (h.clean.1.atZ h.lit.1)
  have m := scene.slab.stable.near h.lit.1
  have e : (q.scene x).bg =ᶠ[nhdsZ z] q.stage.g ∘ q.hop x :=
    m.mono (fun _ a => (q.g_mem a).symm)
  have f : (fun z => s • T z) =ᶠ[nhdsZ z] b ∘ q.hop x :=
    m.mono (fun _ a => (h.paid a).symm)
  have l := EE.Spot.divDen_linear (q.scene x).bg
  rw [Dict.Actor.Stage.divergence,actor_axis]
  change Price _ (EE.Spot.divDen (q.stage.g ∘ q.hop x) (b ∘ q.hop x) z)
  rw [← Boost.divDen_metric_congr g e,
    ← l.congr (u.smul (Cal.nice_const s)) f,l.smul s u]
  exact ((denominations d).price.smul (h.clean.2 z h.lit)).mono
    (q.enough.clean.trans (add_le_add_left p _))

end Plays

theorem mom (v x) :
    (q.scene x).mom v 1 (focus x) = q.stage.mom v x := by
  rw [Solo.Scene.mom,q.invG,q.here]
  rfl

section
omit [Request] [Design] [Forecast] [Camera] [Flute] [Pen.Press] [E.Size]

theorem clean {d} {X : Type} [AddCommGroup X] [Module KC X]
    (a : X) : coin d • (coin d)⁻¹ • a = a :=
  smul_inv_smul₀ (denominations _).low.ne_zero _

theorem clean_price {d} {X : Type} [Prices X] [SMul KC X] [PriceSMul KC X]
    {a : X} (p : Price d a) : Price 0 ((coin d)⁻¹ • a) :=
  ((denominations d).low.inv.smul p).mono (by simp)

end

variable [CameraLaw] [Heads] [ArcTheory] [ElemTheory] [Cal.ZoomTheory]

theorem iso_col (j) (p : q.stage.floor ≤ d) (v) (f : Accent)
    (h : q.Plays x d b T)
    (m : Txn.Sings (q.pose x) (q.lights x) (hush i) v ((coin d)⁻¹ • f x) T) :
    q.stage.Iso v d j f b x where
  divergence _ := h.divergence p
  static_divergence _ := h.divergence p
  static_trace _ := by
    rw [h.trace,add_sub_assoc]
    exact (denominations d).price.smul (m.trace h.lit)
  static_tilt _ := by
    rw [h.tilt,add_sub_assoc]
    exact (denominations d).price.smul (m.tilt h.lit)
  stress := by
    rw [h.at_focus, ← q.mom]
    have e := (denominations d).price.smul (m.stress h.lit)
    rwa [smul_sub, ← smul_assoc,clean] at e

theorem tx_col (p : q.stage.floor ≤ d) (c : Site → Txn.Mat)
    (h : q.Plays x d b T)
    (m : Txn.Says (q.pose x) (q.lights x) (hush i)
      (fun s => (coin d)⁻¹ • c (x.1,s)) T) :
    q.stage.Tx d (c x) b x where
  divergence := h.divergence p
  stress := by
    rw [h.at_focus,sub_eq_add_neg,add_assoc]
    exact (denominations d).price.smul (m.stress h.lit)
  trace := by rw [h.trace]; exact (denominations d).price.smul (m.trace h.lit)
  turn := by
    obtain ⟨z,hz⟩ := m.turn h.lit
    have e := (denominations d).price.smul hz
    rw [smul_sub,smul_sub,clean] at e
    refine ⟨coin d * z,?_⟩
    rw [h.turn, ← smul_smul]
    exact e

omit [Cal.ZoomTheory] in
theorem can_col (p : q.stage.floor ≤ d) {a} (u : w.Deal a) :
    w.Can (column w d a) :=
  u.can (q.multiplier p (denominations _).price)

omit [CameraLaw] [Heads] [ElemTheory] [Cal.ZoomTheory] in
theorem still_scale {f : Accent} (h : w.Cloth f)
    (still : Dict.Actor.StillOn f q.stage.D) (a : KC) :
    ∀ x ∈ chairs w.Cabin, dot (a • f) x = 0 := by
  intro x hx
  have s : difZ (rul f x.1) x.2 1 = 0 := still x hx
  have k := (h.line q.cabin.roomy hx).at_disc mem_disc_self
  change difZ (fun t => a * rul f x.1 t) x.2 1 = 0
  rw [(HolAt.const a).difZ_mul k,difZ_const,s,zero_mul,mul_zero,add_zero]

variable [Fares] [Travel] [FilterTheory] [TransferTheory] [IntegrationTheory]
variable [Solo.Theory] [EE.Theory] [Txn.Theory]

theorem writes : q.stage.Writes where
  neutral _ _ _ h s p := q.neutral ⟨.matrix h,p,s⟩
  transaction _ _ d p c h s v := by
    let b := fun x => (coin d)⁻¹ • c x
    have k : w.Cloth b := .matrix fun i j => Cloth.act (h i j) (.const _)
    obtain ⟨a,u,g⟩ := q.stress q.band k (fun x hx => (s x hx).smul _)
      (fun x hx => clean_price (v x hx))
    refine ⟨_,q.can_col p u,fun x hx => ?_⟩
    obtain ⟨T,fee,m⟩ := g x _ _ (q.aisle hx)
    exact q.tx_col p c (q.plays hx fee m.clean) m
  span := by
    right
    intro _ _ d p j _ i f h s v
    have k : w.Cloth ((coin d)⁻¹ • f) := Cloth.act h (.const _)
    obtain ⟨a,u,g⟩ := q.iso q.band i k (fun x hx => clean_price (v x hx)) (q.still_scale h s _)
    refine ⟨_,q.can_col p u,fun x hx => ?_⟩
    obtain ⟨T,fee,m⟩ := g x _ _ (q.aisle hx)
    exact q.iso_col j p _ f (q.plays hx fee m.clean) m

end Quest

end Columns

/-!
## Paying a shield

Play the actor game for half the real demand. Its solution is a paid
column; on the final floor the actor residue controls the unboosted
residue wherever needed, by support. Cash in and add conjugates.
-/

section Pay

namespace Cert

variable {w} (r : w.Cert ζ)
include r

theorem plain {p} (hp : E.Ark.Plain i.y p) (x) : (x,p) ∈ w.b.Ω := by
  unfold Shop.Ω
  rw [r.good.legacy.aperture]
  exact hp

theorem light {b f} (h : w.Light b f) : PlainPaid i b f :=
  fun σ x _ _ hp => h σ _ (r.plain hp x)

end Cert

section
omit [Request] [Design] [Forecast] [Camera] [Flute] [Pen.Press] [E.Size]

abbrev half : KC := (2 : KC)⁻¹

theorem pricePlus {p} {g : KM} (h : Price p g) : Price p (plus g) :=
  h.add (fun i j => by rw [Matrix.star_apply]; exact (h j i).conj)

theorem priceHalf {X : Type} [Prices X] [SMul KC X] [PriceSMul KC X] {p} {x : X}
    (h : Price p x) : Price p (half • x) :=
  ((show Price 0 half from by unfold half; zprice []).smul h).mono (by simp)

theorem price_payment {p} {f g : KM} (r : star f = f)
    (h : Price p (half • f - g)) : Price p (f - plus g) := by
  have e : star (half • f) = half • f := by simp [half,star_smul,r]
  have p := pricePlus h
  rwa [plus,star_sub,e,sub_add_sub_comm, ← add_smul,show half+half = 1 by unfold half; norm_num,
    one_smul] at p

end

namespace Quest

variable {w} (q : w.Quest ζ)

theorem goal_real (σ y) : star (q.target σ y) = q.target σ y := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.star_apply,q.order.real,(q.order.symm _ _).apply]

theorem goal_zoned : w.Zoned q.target := by
  refine q.target_zone fun _ _ n => ?_
  unfold SleeveHere
  rw [q.band]
  exact q.order.support n

theorem goal_price (x) (hx : x ∈ q.stage.U 0) :
    Price (q.stage.p₀ + q.stage.N) (q.goal x) :=
  ((q.loose (Cabin.pane hx.1)).charge (q.order.price _ _)).mono (initial t)

/-- Zoning suffices: on the final floor we land in the solved part. -/
theorem window {y} (hy : y ∈ Therapy.floor i q.hi)
    {f} (h : w.Zoned f) {σ} (n : f σ y ≠ 0) :
    ∃ a, w.pos a = y ∧ sit σ a ∈ q.stage.U q.stage.n := by
  obtain ⟨a,p,z,rfl⟩ := h σ _ n
  have s := hy.2.trans_left q.schedule.high
  have l : 3*w.dia ≤ q.b.s q.n :=
    q.schedule.base.trans (q.schedule.low.trans (q.schedule.mono (Nat.zero_le _)))
  exact ⟨a,rfl,q.cabin.admit p z (s.trans_left l),s⟩

abbrev residue := q.Q - buffer i.y
abbrev endPrice := q.stage.level q.stage.n - 4*q.stage.N

structure Reaches (f : paidField) : Prop where
  zoned : w.Zoned f
  price (x) : x ∈ q.stage.U q.stage.n →
    Price q.endPrice (half • q.goal x - w.haul f x)

theorem landed {f} (p : q.Reaches f) (σ y) (hy : y ∈ Therapy.floor i q.hi) :
    Price q.residue (q.target σ y - plus (f σ y)) := by
  refine price_payment (q.goal_real _ _) ?_
  by_cases z : ∃ a, w.pos a = y ∧ sit σ a ∈ q.stage.U q.stage.n
  · obtain ⟨a,rfl,u⟩ := z
    have e : Price q.endPrice ((w.boost a).charge
        (half • q.target σ (w.pos a) - f σ (w.pos a))) := by
      rw [map_sub,map_smul]
      exact p.price (sit σ a) u
    have c : w.Pane a := Cabin.pane u.1
    have b := ((q.loose c).refund e).mono q.enough.final
    rwa [(q.boost_valid c).refund_charge] at b
  have zf : f σ y = 0 := Classical.byContradiction (fun n => z (q.window hy p.zoned n))
  have zt : q.target σ y = 0 := Classical.byContradiction (fun n => z (q.window hy q.goal_zoned n))
  rw [zf,zt,smul_zero,sub_zero]
  exact Price.zero

theorem redeemed {a : Invoice} (buy : w.bought a) (p : q.Reaches a.1)
    {E J} (c : w.Cash a E J) :
    Covers i t.d q.hi q.Q q.target E J where
  light := q.light c.light
  goal σ y hy := by
    have e : Price q.residue (E σ y - plus (a.1 σ y)) := by
      refine (c.fit σ y).mono ?_
      unfold residue; linarith only [fees i,q.order.goal.2]
    change Price q.residue (E σ y - q.target σ y)
    simpa only [sub_sub_sub_cancel_right] using e.sub (q.landed p σ y hy)
  price σ y _ := by
    have e : Price (t.d.q-2*buffer i.y) (E σ y - plus (a.1 σ y)) :=
      (c.fit σ y).mono (by linarith only [fees i])
    simpa only [sub_add_cancel] using e.add (pricePlus ((q.good.value buy).energy σ y))

variable [Fares] [Travel] [CameraLaw] [Heads]
variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]

theorem goal_cloth : w.Cloth q.goal :=
  q.hauled q.order.width.lifts (.inl q.order.active)
    (fun _ _ _ d => q.order.deck d) q.goal_zoned

theorem start : q.stage.PMat 0 (half • q.goal) :=
  fun i j => (q.goal_cloth.entry i j).act (.const half)

variable [EE.Theory] [Cal.ZoomTheory]

theorem start_div (x) (hx : x ∈ q.stage.U 0) :
    Price q.stage.hard (q.stage.divergence (half • q.goal) x) := by
  have k := Cal.niceM_zoom.mpr
    ((q.wide_of q.goal_cloth.toFabric x hx.1).at_box mem_box_self)
  have s : q.stage.divergence (half • q.goal) x = half • q.stage.divergence q.goal x :=
    (EE.Spot.divDen_linear _).smul half k
  rw [s]
  exact priceHalf (q.goal_div hx)

variable [GenericTheory] [Dict.ActorTheory] [Solo.Theory] [Txn.Theory]

theorem solve : ∃ a, w.bought a ∧ q.Reaches a.1 := by
  obtain ⟨T,can,s⟩ := Dict.ActorTheory.solve
    (q.goodStage q.defect_pays) q.writes q.start
    (fun x _ => (w.haul_symm q.order.symm x).smul half)
    (fun x h => priceHalf (q.goal_price x h))
    (fun x h _ => q.start_div x h)
  obtain ⟨a,b,z,e⟩ := can
  exact ⟨a,b,z,fun x hx => by rw [e hx.1]; exact s x hx⟩

end Quest

variable [Fares] [Travel] [CameraLaw] [Heads]
variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
variable [EE.Theory] [Cal.ZoomTheory]
variable [GenericTheory] [Dict.ActorTheory] [Solo.Theory] [Txn.Theory]

namespace Body

variable {w} (r : w.Body ζ)
include r

theorem shield {lo hi Q f}
    (h : Shield i ζ (exhibit i) o.venue t.d lo hi Q f) :
    ∃ u, o.Change (exhibit i) t.d.r t.d.a u ∧
      Covers i t.d hi Q f ((o.out (t.v+u)).eff - (o.out t.v).eff)
        ((o.out (t.v+u)).J - (o.out t.v).J) := by
  obtain ⟨n,e⟩ := seats (t := t) h.goal.1 h.goal.2
  obtain ⟨b,k⟩ := r.term.schedule (r.cabin.thresholds h.floors) n
  let q : w.Quest ζ := ⟨r,_,_,_,_,h,_,e,b,k⟩
  obtain ⟨_,a,p⟩ := q.solve
  obtain ⟨u,v,c⟩ := r.good.collect a
  exact ⟨u,v,q.redeemed a p c⟩

end Body

end Pay

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Wallet
