module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint.Order
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Digit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Stress

/-!
# The box office

Each site gets a seat in the boosted slab, with endpoints.
The readings give actual lanes on the slab. The lane mask mean
represents a banked measurement in the very chart determining
the stage tests, as germs through the slab. We restrict further
to an apron where the defect is well priced; for div, flatness of
the singletons on that apron suffices.

The lanes for different orders at a site live on the *same* scene.
A transaction comparison measures a pair. We prove the basic rules
for response and its derivative in terms of charges here. This
does not use any special waveforms or layout.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint.Shop

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

open Filter Function

-- Group contract assumptions in these internal files.

set_option linter.unusedSectionVars false

variable [Zoom] [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief]
variable {y : Year} {ι : Type}

open Solo
variable [Stave.Theory] [ArcTheory] [PoseChart.Theory] [Cal.ZoomTheory] [EE.Theory]
variable [IntegrationTheory] [DigitTheory] [Solo.Theory]

open scoped Pen
variable (s : Shop y ι) {k : ℕ} {r : ℝ} {b : Bool}
variable {x : Site ι} {z : K4}

theorem solo_axis (t : K) : Actor.axis t = Solo.axis t := Mint.axis t

theorem hop_solo (r t) : s.hop r (Solo.axis t) = (r,t) := by
  rw [← solo_axis,s.hop_axis]

theorem last (t : K) : Solo.axis t 3 = t :=
  PoseChart.axis_end t

def seat (x : Site ι) : Seat where
  e := s.e x.1.i
  z := x.1.z
  l := x.1.l
  base := x.2
  pin := s.pin x.1

def scene (x : Site ι) :=
  (s.seat x).scene s.key (s.snap x.1.i) s.Λ

theorem scene_N (x) : (s.scene x).N = s.key.w 200000 := rfl

theorem scene_p (x) : (s.scene x).p = s.key.w 2000 := rfl

theorem scene_w (x) : (s.scene x).w = s.key.w 104000 := rfl

theorem scene_g (x) : (s.scene x).g = s.key.w 200 := rfl

theorem scene_h (x) : (s.scene x).h = s.key.w 109000 := rfl

theorem screen_hop (x z) : (s.scene x).Γ z = s.stage.γ (s.hop x.1 z) := rfl

theorem G_hop (x z) : (s.scene x).G z = s.stage.G (s.hop x.1 z) := rfl

theorem m_hop (x z) : (s.scene x).m z = s.stage.m (s.hop x.1 z) := rfl

theorem μ_hop (x) : (s.scene x).μ = s.stage.μ ∘ s.hop x.1 := rfl

theorem G_axis (x t) : (s.scene x).G (Solo.axis t) = s.stage.G (x.1,t) := by
  rw [G_hop,hop_solo]

/-- Apron in the scene. -/
def hall (x : Site ι) : Set K4 :=
  {z | z ∈ (s.scene x).D ∧ (x.1,z 3) ∈ s.stage.U 0}

/-- Also away from current waste. -/
def skim (j : ℕ) (x : Site ι) : Set K4 :=
  {z | z ∈ s.hall x ∧ (x.1,z 3) ∈ s.stage.W j}

variable {s}

theorem rect_scene (hz : z ∈ (s.scene x).D) : z ∈ s.stage.rect (x.1,z 3) :=
  s.box_of ((show High (-s.key.w 113000) _ from hz.1).mono (by penfee []))
    mem_disc_self

theorem times (hx : x ∈ s.stage.U 0) : x.2 ∈ (s.chart x.1).times :=
  SlotAperture.ShadeLE.of_le (le_trans (by norm_num) hx.2.lower)

theorem axis_hall {t} : Solo.axis t ∈ s.hall x ↔ (x.1,t) ∈ s.stage.U 0 := by
  refine ⟨fun h => last t ▸ h.2, fun h => ?_⟩
  refine ⟨⟨?_,?_⟩,by rw [last]; exact h⟩
  · change High _ (PoseChart.trans (Solo.axis t))
    rw [axis_eq, PoseChart.trans_axis]
    simp
  · rw [last]; exact times h

/-- We can take measurements at this site. -/
structure Manned (s : Shop y ι) (x : Site ι) : Prop where
  live : s.Live
  mem : x ∈ s.stage.U 0

namespace Manned
variable (m : s.Manned x)
include m

theorem fits (b ink) :
    (s.seat x).Fits (s.slip b x.1.i (s.clock x.1) ink) where
  face := m.live.licensed.face m.mem.1.1 (times m.mem)
  clock := by
    change IntK (s.clock x.1 - s.clock x.1)
    rw [sub_self]; exact .zero
  Λ := m.live.lic.constant
  venue := m.live.lic.nominal _

theorem scene : (s.scene x).Good :=
  (DigitTheory.range (m.fits false 0) (m.live.lic.built _).ready).scene

theorem hall : Solo.axis x.2 ∈ s.hall x := axis_hall.mpr m.mem

theorem domain : Solo.axis x.2 ∈ (s.scene x).D := m.hall.1

theorem axis_skim {j} (hx : x ∈ s.stage.W j) : Solo.axis x.2 ∈ s.skim j x :=
  ⟨m.hall,by rw [last]; exact hx⟩

theorem here (hz : z ∈ s.hall x) : s.HereAt 0 (s.hop x.1 z) :=
  m.live.stableU 0 _ hz.2 (rect_scene hz.1)

theorem clean {j} (hz : z ∈ s.skim j x) : s.hop x.1 z ∈ s.stage.W j :=
  m.live.stableW j _ hz.2 (rect_scene hz.1.1)

theorem fringe (hz : z ∈ s.hall x) :
    (s.wing x.1.i).fringe ((s.chart x.1).a z) = 1 :=
  Wing.fringe_eq_one (le_trans (by norm_num) (m.here hz).canvas.lower)

theorem taper (hz : z ∈ s.hall x) : (s.scene x).taper z = 1 := by
  change KC.ofK ((s.wing _).fringe ((s.chart x.1).a z)) = _
  rw [m.fringe hz, KC.ofK_one]

omit m in
private theorem through {D : Set (Site ι)} (p : s.stage.Stable D) {v}
    (hz : (x.1,z 3) ∈ D) (hv : v ∈ Solo.patch (s.scene x).R (s.scene x).g z) :
    (x.1,v 3) ∈ D := by
  rw [← s.hop_axis]
  apply p _ hz (s.rect_axis ?_)
  exact disc_anti (show s.key.w 20 ≤ s.key.w 200 from by penfee []) (hv 3)

theorem stable : Stable (s.hall x) (s.scene x).R (s.scene x).g :=
  fun _ hz _ hv => ⟨m.scene.slab.stable hz.1 hv, through (m.live.stableU 0) hz.2 hv⟩

theorem skim_stable (j) : Stable (s.skim j x) (s.scene x).R (s.scene x).g :=
  fun _ hz _ hv => ⟨m.stable hz.1 hv, through (m.live.stableW j) hz.2 hv⟩

theorem bg : (s.scene x).bg = s.stage.g ∘ s.hop x.1 :=
  funext fun z => (m.live.g_pull _ z).symm

theorem Λ : (s.scene x).Λ = s.stage.Λ := (m.live.Λ_hop x.1 0).symm

theorem n : (s.scene x).n = (s.mill.n : KC) := by
  change KC.ofK (s.snap _).mill.n = _
  rw [m.live.mill]

theorem quiet : (s.scene x).Quiet (s.hall x) s.buffer where
  sub _ hz := hz.1
  stable := m.stable.mono le_rfl (by rw [scene_g,scene_w]; penfee [])
  taper _ := m.taper
  nom z hz := by
    rw [Scene.nom,m.Λ,μ_hop,m.bg]
    exact m.live.density_price (x := (x.1,z 3)) hz.2 (rect_scene hz.1)

theorem skim_quiet (j) : (s.scene x).Quiet (s.skim j x) s.buffer where
  sub _ hz := hz.1.1
  stable := (m.skim_stable j).mono le_rfl (by rw [scene_g,scene_w]; penfee [])
  taper _ hz := m.taper hz.1
  nom _ hz := m.quiet.nom hz.1

theorem aperture : Stress.Aperture (s.scene x) (s.hall x) where
  quiet := { m.quiet with
    nom := fun _ hz => (m.quiet.nom hz).mono (by
      rw [scene_N]; penfee [m.live.buffer_min,s.toll_gap]) }
  stable := m.stable.mono le_rfl (by rw [scene_g,scene_p]; penfee [])

theorem ok (b) : (s.wing x.1.i).PinOk x.1.l b (s.pin x.1 b) := by
  have q := (m.live.pins m.mem.1.1).switch
  cases b
  · exact ⟨q.left,q.zero⟩
  · exact ⟨q.right,q.one⟩

theorem chord (t) (ht : Solo.axis t ∈ s.hall x) :
    Set.MapsTo Solo.axis ((s.scene x).chord (Solo.axis t)) (s.hall x) := by
  have a : (s.scene x).left (Solo.axis t) = s.pin x.1 false :=
    (s.seat x).left _ _ _ (m.ok false) _
  have b : (s.scene x).right (Solo.axis t) = s.pin x.1 true :=
    (s.seat x).right _ _ _ (m.ok true) _
  rw [Slab.chord,a,b,last]
  intro _ hv
  rw [axis_hall] at ht ⊢
  exact hv.elim (fun h => m.live.chord ht h) (fun h => m.live.chord ht h)

end Manned

/-! ## Readings -/

namespace Order
variable (o : s.Order b)

def ticket (r : ℝ) (x : Site ι) : Ticket (staff y) where
  i := o.l
  rate _ := o.coin r
  code _ := o.code r x (s.e x.1.i)

def lane (r : ℝ) (x : Site ι) : Solo.Lane (WZ.Leaf b) :=
  (o.ticket r x).lane (s.seat x) (o.coupon r x)

def pigment (x : Site ι) :=
  (s.snap x.1.i).mill.paint o.l

def word (x : Site ι) : WZ.Leaf b → Fin 2 :=
  fun j => (o.pigment x).pol j.species

def band (x : Site ι) : Band (WZ.Leaf b) :=
  let p := o.pigment x
  radio b false (fun z => ((s.chart x.1).screen (s.snap x.1.i).nom z)⁻¹) p.t p.wt p.optic

def mean (r : ℝ) (x : Site ι) : MF := (o.lane r x).mean (s.scene x)

theorem window (r x) : (o.lane r x).window = bank := rfl

theorem avg {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (r x) : (o.lane r x).avg = (wash : (K → A) → A) := rfl

namespace Valid
variable {o} (v : o.Valid k r)
include v

theorem unmuted (x) : (o.slip r x).muted = false :=
  v.live.set.unmuted b v.permit

theorem solo : (staff y).solo o.l = b :=
  congrArg Prod.fst v.lane.1

theorem issued (x) : (o.ticket r x).Issued (s.seat x) (o.slip r x) where
  batch := v.lane.1
  drum j := v.wage_ne _ j
  ink := {
    ne := v.coin.ne_zero
    ink := v.ink_coin x _
    lifts := (v.hired x).lifts _
    shift z _ _ h := (v.hired x).shift _ z (.inl h)
    price := price_pi_iff.mpr (v.code_price x _)
  }
  muted := by simp [v.unmuted]

theorem cost (x) : (o.ticket r x).cost (s.seat x) (o.slip r x) Finset.univ =
    (∏ j, o.wage x.1.i j) * o.coin r := by
  unfold Ticket.cost Ticket.fee
  rw [Finset.prod_mul_distrib]
  refine congrArg ((∏ j, o.wage x.1.i j) * ·) ?_
  simp [(o.slip r x).tints_iff,v.unmuted]
  rfl

variable (m : s.Manned x)
include m

theorem credit : (o.ticket r x).Credit (s.seat x) (o.coupon r x) :=
  DigitTheory.credit (m.fits ..) (v.coupon x) (v.issued x)

theorem rich : (o.lane r x).Rich (s.scene x) (o.band x) := (v.credit m).rich

theorem bounds : (o.lane r x).Bounds (s.scene x) (o.band x) :=
  Solo.Theory.lane (v.rich m).good

theorem track {t} (ht : t ∈ bank) :
    (o.ticket r x).Track (s.seat x) (o.coupon r x) t :=
  (v.credit m).track ht

theorem mean_pay (hz : z ∈ (s.scene x).D) :
    o.pay r (s.hop x.1 z) = jewel r • o.mean r x z := by
  rw [v.hop]
  have e := (v.credit m).vac
    (fun j hj hn => v.blank x j ((o.slip r x).mem_pool.mp hj) hn _) z hz
  change _ = ((Pen.Badge.step (staff y).lanes : KC) * (s.scene x).n^2 * _) • _ at e
  rw [v.cost,m.n,← factor,v.paid] at e
  exact e

end Valid
end Order

/-! ## Commuting the observations -/

/-- Correspondence between banked and measured. -/
structure Image (s : Shop y ι) (x : Site ι) (r : ℝ) (T : Banknote ι) (F : MF) : Prop where
  seat : s.Manned x
  wide : s.stage.Wide T
  paid {z : K4} : z ∈ (s.scene x).D → T (s.hop x.1 z) = jewel r • F z

theorem mom (v) : (s.scene x).mom v 1 (Solo.axis x.2) = s.stage.mom v x := by
  rw [Scene.mom,G_axis]
  rfl

theorem y_eq (i) : Actor.y i = Stress.y i := rfl

namespace Image
variable {T T' : Banknote ι} {F F' : MF} (h : s.Image x r T F)
include h

theorem sub (g : s.Image x r T' F') : s.Image x r (T-T') (F-F') where
  seat := h.seat
  wide _ hx := (h.wide _ hx).sub (g.wide _ hx)
  paid hz := by rw [Pi.sub_apply,Pi.sub_apply,h.paid hz,g.paid hz,smul_sub]

theorem stress_hop (hz : z ∈ (s.scene x).D) :
    s.stage.stress T (s.hop x.1 z) = jewel r • Stress.stress (s.scene x) F z := by
  rw [Actor.Stage.stress,h.paid hz,mul_smul_comm,smul_mul_assoc,Stress.stress,m_hop]

theorem stress :
    s.stage.stress T x = jewel r • Stress.stress (s.scene x) F (Solo.axis x.2) := by
  rw [← h.stress_hop h.seat.domain,hop_solo]

theorem trace :
    s.stage.trace T x = jewel r * Stress.trace (s.scene x) F (Solo.axis x.2) := by
  rw [Actor.Stage.trace,Stress.trace,m_hop,← EE.pair_smul,
    ← h.paid h.seat.domain,hop_solo]

theorem tilt (v) :
    s.stage.tilt v T x = jewel r • Stress.tilt (s.scene x) v F (Solo.axis x.2) := by
  ext i j : 1
  simp only [Actor.Stage.tilt,h.stress,Stress.tilt,y_eq,Matrix.smul_apply,
    Matrix.of_apply,smul_eq_mul]
  ring

theorem turn : s.stage.turn T x = jewel r • Stress.turn (s.scene x) F x.2 := by
  ext i j : 1
  simp only [Actor.Stage.turn,Actor.dot,Stress.turn,y_eq,Matrix.smul_apply,
    Matrix.of_apply,smul_eq_mul]
  have g :
      (fun t => Stress.stress (s.scene x) F (Solo.axis t) (Stress.y i) (Stress.y j))
      =ᶠ[nhdsZ x.2]
      fun t => (jewel r)⁻¹ * s.stage.stress T (x.1,t) (Stress.y i) (Stress.y j) := by
    refine (eventually_mem_set.mpr (disc_mem_nhdsZ (s.key.w 20))).mono fun t ht => ?_
    have hv := h.seat.live.stableU 0 x h.seat.mem (s.rect_axis ht)
    change s.hop _ _ ∈ _ at hv
    rw [s.hop_axis] at hv
    have eq := h.stress_hop ((axis_hall (x:=x)).mpr hv).1
    rw [hop_solo] at eq
    dsimp only
    rw [eq,Matrix.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ (jewel_ne r)]
  rw [difZ_congr g,(HolAt.const _).difZ_mul
    (h.seat.live.stress_nice h.wide h.seat.mem.1 _ _)]
  simp [mul_inv_cancel_left₀ (jewel_ne r)]

open Cal EE.Spot

theorem div (hn : HolAt F (Solo.axis x.2)) :
    s.stage.divergence T x =
      jewel r • divDen (s.scene x).bg F (Solo.axis x.2) := by
  have e : T ∘ s.hop x.1 =ᶠ[nhdsZ (Actor.axis x.2)] fun z => jewel r • F z := by
    rw [solo_axis]
    exact (eventually_mem_set.mpr (mem_nhdsZ.mpr
      (h.seat.scene.slab.stable.near h.seat.domain))).mono fun _ => h.paid
  have n := Live.nice h.wide h.seat.mem.1
  change divDen (s.stage.g ∘ s.hop x.1) (T ∘ s.hop x.1) _ = _
  rw [h.seat.bg, (divDen_linear _).congr n e,solo_axis,
    (divDen_linear _).smul _ (niceM_zoom.mpr hn)]

end Image

namespace Order.Valid
variable {o : s.Order b} (v : o.Valid k r)
include v

theorem wide : s.stage.Wide (o.pay r) :=
  v.live.wide_can v.steps v.can

variable (m : s.Manned x)
include m

theorem image : s.Image x r (o.pay r) (o.mean r x) :=
  ⟨m,v.wide,v.mean_pay m⟩

theorem divergence {A} (ha : (s.scene x).Quiet A s.buffer)
    (hf : Stress.Flat A (o.lane r x)) (hx : Solo.axis x.2 ∈ A) :
    Price s.stage.hard (s.stage.divergence (o.pay r) x) := by
  rw [(v.image m).div ((v.bounds m).mean.width.atZ m.domain)]
  refine ((jewel_exact r).price.smul ((v.bounds m).div ha hf hx)).mono
    (v.live.column_budget.trans ?_)
  rw [scene_N,buffer]
  penfee [v.level,s.toll_gap]

theorem hall_div (hf : Stress.Flat (s.hall x) (o.lane r x)) :
    Price s.stage.hard (s.stage.divergence (o.pay r) x) :=
  v.divergence m m.quiet hf m.hall

theorem skim_div {j} (hx : x ∈ s.stage.W j) (hf : Stress.Flat (s.skim j x) (o.lane r x)) :
    Price s.stage.hard (s.stage.divergence (o.pay r) x) :=
  v.divergence m (m.skim_quiet j) hf (m.axis_skim hx)

end Order.Valid

/-! ## The inputs on the hall

Glow is just badge glow. On transactions the inscription
samples at the chirp; this is independent of ruling time.
On isolated lanes it recovers the order waveform at the hop,
and gives flatness wherever that waveform is stationary.
-/

open Pen

theorem trans_put (z : K4) (t : K) :
    PoseChart.trans (put z t) = PoseChart.trans z := by
  funext i
  exact put_there _ _ i.castSucc_ne_last

theorem put_axis (u t) : put (Solo.axis u) t = Solo.axis t := by
  rw [axis_eq,axis_eq]
  ext i
  by_cases hi : i = 3
  · subst i; rw [put_here,PoseChart.axis_end]
  · rw [put_there _ _ hi,PoseChart.axis,PoseChart.axis,
      Pi.single_eq_of_ne hi,Pi.single_eq_of_ne hi]

theorem hop_put (s : Shop y ι) (a z t) :
    s.hop a (put z t) = ((s.hop a z).1,t) := by
  simp only [hop,PoseChart.Z,PoseChart.a,trans_put,put_here]

theorem D_put (f : K4 → SW.Lane KC) (z) :
    Cal.D 3 f z = difZ (fun t => f (put z t)) (z 3) 1 :=
  difZ_congr_line (.of_forall fun t => by rw [put_eq]; simp)

namespace Order
variable (o : s.Order b)

def spot (x : Site ι) (v z) :=
  (s.seat x).actual (s.snap x.1.i) o.l v z

theorem spot_axis (x v t) :
    o.spot x v (Solo.axis t) = plot o.l x.1.z (x.1.l,t) v :=
  (s.seat x).actual_axis ..

theorem spot_put (x v z t) :
    o.spot x v (put z t) = (o.spot x v z).slide t := by
  simp only [spot,Seat.actual, PoseChart.walk, PoseChart.spot, PoseChart.Z, PoseChart.a,
    put_here, trans_put]
  rfl

def bulb (x : Site ι) (v : K) (z : K4) : KC :=
  ((s.snap x.1.i).badge (s.e x.1.i) o.l (o.spot x v z)).glow

theorem bulb_put (x v z t) : o.bulb x v (put z t) = o.bulb x v z := by
  rw [bulb,spot_put]; rfl

theorem glow (m : s.Manned x) (hz : z ∈ s.hall x) (v) :
    Solo.glow (s.snap x.1.i) (s.e x.1.i) o.l (o.spot x v z) = o.bulb x v z := by
  have h : (s.wing x.1.i).fringe (o.spot x v z).a = 1 := m.fringe hz
  have g : (s.snap x.1.i).stave.glow (s.e x.1.i) (o.spot x v z).z (o.spot x v z).l = 1 :=
    m.live.licensed.glow (m.here hz).v.1
  unfold Solo.glow
  change KC.ofK ((s.wing _).fringe _ * _ * _) = _
  rw [h,g,one_mul,one_mul]
  rfl

def hue (r) (x : Site ι) (v z) :=
  Solo.tint (s.snap x.1.i) (s.e x.1.i) o.l (o.spot x v z) false
    (o.code r x (s.e x.1.i))

def seed (r : ℝ) (x : Site ι) (v : K) (z : K4) : WZ.Leaf b → KC :=
  (o.ticket r x).seed (s.seat x) (o.slip r x) (o.spot x v z)

theorem input (r x v j z) :
    ((o.lane r x).line v).input j z = Pi.single (o.word x j) (o.seed r x v z j) := rfl

namespace Valid

private theorem visible {o} (h : Order.Valid (s:=s) (b:=b) o k r) (x) (j : WZ.Leaf b) :
    (o.slip r x).tints j = true ↔ j = 0 := by
  rw [(o.slip r x).tints_iff,h.unmuted]
  simp

section
variable {o : s.Order false} (h : o.Valid k r)
include h

omit h in
private theorem same {q} (solo : (staff y).solo o.l = false) (x : Site ι) (t) :
    (s.snap x.1.i).record (s.e x.1.i) o.l (q.slide t) =
      (s.snap x.1.i).record (s.e x.1.i) o.l q := by
  simp only [Snap.record,Snap.sample,solo,Bool.false_eq_true,ite_false]
  rfl

private theorem hue_put (x v z t) :
    o.hue r x v (put z t) = o.hue r x v z := by
  simp only [hue,spot_put,tint,reg,same h.solo]

variable (m : s.Manned x)
include m

private theorem seed_tx (v j) (hz : z ∈ s.hall x) :
    o.seed r x v z j = o.bulb x v z * (if j = 0 then o.hue r x v z else 1) := by
  change Solo.glow (s.snap x.1.i) (s.e x.1.i) o.l (o.spot x v z) *
    (if (o.slip r x).tints j then o.hue r x v z else 1) = _
  simp only [o.glow m hz,h.visible]

theorem seed_put (v j) (hz : z ∈ s.hall x) {t} (ht : put z t ∈ s.hall x) :
    o.seed r x v (put z t) j = o.seed r x v z j := by
  rw [h.seed_tx m _ _ ht,h.seed_tx m _ _ hz, bulb_put,h.hue_put]

theorem tx_flat : Stress.Flat (s.hall x) (o.lane r x) := by
  intro v _ j z hz
  rw [D_put]
  have e : (fun t => ((o.lane r x).line v).input j (put z t)) =ᶠ[nhdsZ (z 3)]
      fun _ => ((o.lane r x).line v).input j z := by
    refine (eventually_mem_set.mpr (disc_mem_nhdsZ (s.scene x).g)).mono fun t ht => ?_
    simp only [input,h.seed_put m v j hz (m.stable.put_maps hz ht)]
  rw [difZ_congr e,difZ_const]

theorem tx_div : Price s.stage.hard (s.stage.divergence (o.pay r) x) :=
  h.hall_div m (h.tx_flat m)

theorem side :
    Stress.Side (s.scene x) (o.band x) (o.word x) (s.hall x) (o.lane r x) where
  rich := h.rich m
  flat := h.tx_flat m
  single v _ j := by
    refine ⟨o.seed r x v (Solo.axis x.2) j,fun t ht => ?_⟩
    rw [input, ← put_axis x.2 t]
    rw [h.seed_put m _ _ m.hall (by rw [put_axis]; exact ht)]

end

variable [DSL.ChartTheory]

theorem reg_of_solo {staff : Staff} {p : Snap staff K} {e q}
    (l : staff.Lane) (hl : staff.solo l = true) (gl : (p.wing e).chart.light q.a = 1)
    (ink) :
    Solo.reg p e l q ink = ink (q.z,(p.wing e).chart.pos q.a) := by
  simp [reg,Snap.record,Snap.sample,hl,gl, (show DSL.flare 1 (1:K) = 1 from DSL.flare_one (by norm_num))]

variable {o : s.Order true} (h : o.Valid k r) (m : s.Manned x)
include h m

theorem reg (v) (hz : z ∈ s.hall x) :
    Solo.reg (s.snap x.1.i) (s.e x.1.i) o.l (o.spot x v z) (o.code r x (s.e x.1.i)) =
      o.wave (s.hop x.1 z).1 (z 3) := by
  have g := (m.here hz).v
  rw [reg_of_solo _ h.solo]
  swap; · exact m.live.licensed.light g
  exact (h.hired x).here g

theorem seed_iso (v j) (hz : z ∈ s.hall x) :
    o.seed r x v z j = o.bulb x v z *
      (if j = 0 then o.wave (s.hop x.1 z).1 (z 3) else 1) := by
  change Solo.glow (s.snap x.1.i) (s.e x.1.i) o.l _ *
    (if (o.slip r x).tints j then Solo.reg (s.snap x.1.i) (s.e x.1.i) o.l _ (o.code r x (s.e x.1.i)) else 1) = _
  simp only [o.glow m hz,h.visible,h.reg m _ hz]

omit h m in
private theorem zero_dif {f : K → KC} {t} (hf : HolAt f t) (hd : difZ f t 1 = 0)
    (c : KC) (a : Fin 2) :
    difZ (fun u => Pi.single a (c * f u) : K → SW.Lane KC) t 1 = 0 := by
  let L : KC →ₗ[K] SW.Lane KC := LinearMap.single K (fun _ => KC) a
  change difZ (fun u => L (c * f u)) t 1 = _
  rw [((HolAt.const _).mul hf).difZ_linear, (HolAt.const _).difZ_mul hf, hd,difZ_const]
  simp

/-- Isolated column flat through any subset of the hall where
the waveform derivative vanishes along actual ruling times. -/
theorem flat {A} (ha : A ⊆ s.hall x)
    (hq : ∀ z ∈ A, dot o.wave (s.hop x.1 z).1 (z 3) = 0) :
    Stress.Flat A (o.lane r x) := by
  intro v _ j z hz
  let f : K → KC := fun t => if j = 0 then o.wave (s.hop x.1 z).1 t else 1
  have g := ha hz
  have e : (fun t => ((o.lane r x).line v).input j (put z t)) =ᶠ[nhdsZ (z 3)]
      fun t => Pi.single (o.word x j) (o.bulb x v z * f t) := by
    refine (eventually_mem_set.mpr (disc_mem_nhdsZ (s.scene x).g)).mono fun t ht => ?_
    simp only [input,h.seed_iso m _ _ (m.stable.put_maps g ht),bulb_put,put_here,hop_put,f]
  rw [D_put, difZ_congr e]
  dsimp only [f]
  split
  · exact zero_dif (((m.live.terrain h.steps.le).wide h.booked).lineAt (m.here g).v)
      (hq _ hz) _ _
  · exact difZ_const ..

end Valid
end Order

namespace Tune.Asked

variable [DSL.ChartTheory] {u : s.Tune} (q : u.Asked k) (m : s.Manned x)
include q m

theorem skim_flat : Stress.Flat (s.skim u.j x) (u.order.lane u.r x) :=
  q.valid.flat m (fun _ hz => hz.1) fun _ hz =>
    q.quiet (m.here hz.1).v (m.here hz.1).canvas.lower (q.still _ (m.clean hz))

theorem hall_flat (a : Actor.StillOn u.f s.stage.D) :
    Stress.Flat (s.hall x) (u.order.lane u.r x) :=
  q.valid.flat m .rfl fun _ hz =>
    q.quiet (m.here hz).v (m.here hz).canvas.lower (a _ (m.here hz).v)

end Tune.Asked

/-! ## Mask moments -/

theorem wash_congr {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f g : K → A} (h : ∀ v ∈ bank, f v = g v) : wash f = wash g := by
  apply integralZ_congr
  rw [boxZ_set_k]
  rw [Set.uIcc_of_le (by norm_num)]
  exact fun _ hv => h _ hv

theorem wash_weight {f : K → KC} {g : K → K} {w : KC}
    (h : ∀ v ∈ bank, f v = g v * w) :
    wash f = KC.ofK (wash g) * w := by
  have e : wash f = wash (fun v => g v • w) := wash_congr fun v hv => by
    rw [h v hv,Algebra.smul_def]; rfl
  rw [e,wash,integralZ_smul_const,Algebra.smul_def]
  rfl

open Stress

namespace Order.Valid

section
variable {o : s.Order false} (h : o.Valid k r) (m : s.Manned x)
include h m

theorem pay_tx {v} (hv : v ∈ bank) (t) :
    Stress.pay (o.word x) ((o.lane r x).line v) (Solo.axis t) =
      Solo.wage (s.snap x.1.i) (s.e x.1.i) o.l (plot o.l x.1.z (x.1.l,t) v)
        false (o.code r x (s.e x.1.i)) :=
  (h.track m hv).pay_tx rfl t

theorem moment_tx {v} (hv : v ∈ bank) :
    moment (s.scene x) (o.band x) ((o.lane r x).line v) =
      KC.cmat ((s.snap x.1.i).mix (s.e x.1.i) o.l (plot o.l x.1.z (x.1.l,x.2) v)) := by
  have g : moment (s.scene x) (o.band x) ((o.lane r x).line v) =
      ((1 : ℤ) : KC) • _ := (h.track m hv).moment rfl
  rw [g,Int.cast_one,one_smul]
  rfl

end

variable [DSL.ChartTheory] {o : s.Order true} (h : o.Valid k r) (m : s.Manned x)
include h m

theorem pay_iso {v} (hv : v ∈ bank) :
    Stress.pay (o.word x) ((o.lane r x).line v) (Solo.axis x.2) =
      o.bulb x v (Solo.axis x.2) ^ 2 * o.wave x.1 x.2 := by
  have g := (h.track m hv).pay_iso rfl x.2
  dsimp only at g
  rw [ite_eq_right (Bool.eq_false_iff.mp (h.unmuted x)),mul_one] at g
  let q := plot o.l x.1.z (x.1.l,x.2) v
  change Stress.pay (o.word x) ((o.lane r x).line v) (Solo.axis x.2) =
    Solo.glow (s.snap x.1.i) (s.e x.1.i) o.l q ^ 2 *
    Solo.reg (s.snap x.1.i) (s.e x.1.i) o.l q (o.code r x (s.e x.1.i)) at g
  rw [g,show q = _ from (o.spot_axis x v x.2).symm, o.glow m m.hall, h.reg m _ m.hall,
    hop_solo,last]

theorem mean_iso :
    meanPay (o.word x) (o.lane r x) (Solo.axis x.2) =
      KC.ofK (wash fun v =>
        ((s.snap x.1.i).badge (s.e x.1.i) o.l (plot o.l x.1.z (x.1.l,x.2) v)).glow ^ 2) *
      o.wave x.1 x.2 := by
  rw [meanPay,Order.avg]
  exact wash_weight fun v hv => by rw [h.pay_iso m hv,bulb,spot_axis,KC.ofK_pow]

end Order.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint.Shop
