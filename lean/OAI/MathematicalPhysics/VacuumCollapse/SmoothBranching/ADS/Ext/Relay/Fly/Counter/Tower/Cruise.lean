module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter.Tower.Reservoir

/-!
# Glider flights: first derivatives and shooting

First derivatives on the unit-speed path have precise stability
when compared to the quiet flights. Also the retiming lemma extends
shooting (including determinant stability) to modulations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter.Tower

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal throughout; use standing assumptions also for ancillary lemmas.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Geod DSL T.Glide
open ZoomCalc.Cart hiding uIcc
open scoped Matrix

-- Faster synthesizer paths

attribute [local instance 1001] AddCommGroup.toAddCommMonoid DivisionSemiring.toSemiring

open Filter Set Meter

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [Zoom]
variable [GenericTheory] [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [ElemTheory]
variable [SolveTheory] [Geod.Theory]

open scoped KSolve KArith PairLift

variable {c : Tower} {ε : K} {g : Background K} {w : ℝ}

theorem Packets.tether {z z'} (h : c.Packets ε z z' g) :
    Tether c.S c.budget g z c.g0 z' (c.M 520 * ε) := by
  have nn := mul_nonneg (c.M.pos 520).le h.gap.nn
  have r := le_mul_of_one_le_right nn (show 1 ≤ c.budget by karith [c.rich])
  refine ⟨?_,(h.slope.gap.pad 520).bd, ((Slope_grad h.slope).pad 520).bd.trans r,
    (h.hess.pad 520).bd.trans r⟩
  have e := ((c.unitBox.inv.ok.smul h.gap.snd).pad 520).bd
  rwa [size_inv_smul_le c.unitBox.pos] at e

theorem norm_ok (c : Tower) {v : Geod.Data} (hv : size v ≤ 1) :
    c.M.OK 2 (c.S.norm v) := by
  have b := c.M.unit hv
  apply c.M.ok_abs
  rw [Scale.norm,c.time]
  rcases max_choice (size (c.S.un v.1)) |v.2| with E|E
  · rw [E]; exact (un b.fst).sized.ab
  · rw [E]; exact (b.snd.mag.pad 2).ab

abbrev Paid (c : Tower) := Budget c.S c.budget (fun _ => c.budget)

theorem bill {a : Geod.Data} (p : c.Paid g a) {v : Geod.Data} (hv : size v ≤ 1) :
    c.M.OK 5 (tangent g a v) :=
  of_un ((c.Dok.mul (c.norm_ok hv)).capture (c.sensitivity.bound p v).1)

theorem norm_zero (c : Tower) : c.S.norm 0 = 0 := by
  rw [Scale.norm,c.time]
  change max (size (c.U⁻¹ • (0 : Phase K))) |(0 : K)| = _
  rw [smul_zero,size_eq_zero.mpr rfl,abs_zero,max_self]

variable (e : Bool) {a a' : Coord K}

def aboard (c : Tower) (e : Bool) (g : Background K) (a : Coord K) : Geod.Data :=
  (c.seed e g a.1,a.2)

namespace Loyal
variable (h : c.Loyal ε g) (b : c.Cloud w g) (p : c.Split ε a a')
include h b p

theorem endpoint_slope :
    c.M.Slope ε 524 (c.aboard e g a) (c.aboard e c.g0 a')
      (endpoint g) (endpoint c.g0) := by
  have b' := c.calm b.width
  have l := (p.left.pass e b).toClear
  have r := (p.right.pass e b').toClear
  have lpay := l.paid b
  have rpay := r.paid b'
  refine ⟨(l.safe b).ode.1, (r.safe b').ode.1, (h.arrival e b p).gap.up,
    fun v hv => ⟨(bill lpay hv).up, (bill rpay hv).up,?_⟩⟩
  have nv := (le_abs_self _).trans (c.norm_ok hv).ab
  have eq : c.S.norm (v-v) ≤ (c.M 520 * ε) * c.M 2 := by
    rw [sub_self,c.norm_zero]
    exact mul_nonneg (mul_nonneg (c.M.pos _).le h.nn) (c.M.pos _).le
  have diff := (c.sensitivity.compare lpay rpay
    (by rw [c.time]; exact (p.gap.snd.pad 520).abs)
    (fun _ ht => (h.packets e b p ht).tether) nv nv eq).1
  exact of_un (((c.Dok.mul (c.rate_cost h.nn 520)).smulL (c.M.ok_meter 2)).capture diff)

theorem aboard_slope :
    c.M.Slope ε 450 a a' (c.aboard e g) (c.aboard e c.g0) := by
  have s := h.toClose.seed e b (c.calm b.width) p.hop (.inr rfl)
  refine ⟨.pair (s.hl.comp (f := Prod.fst) (.fst .id)) (.snd .id),
    .pair (s.hr.comp (f := Prod.fst) (.fst .id)) (.snd .id),
    s.gap.pair p.gap.snd,fun v hv => ?_⟩
  have d {g : Background K} {a : Coord K} (r : HolAt (c.seed e g) a.1) :
      difZ (c.aboard e g) a v = (difZ (c.seed e g) a.1 v.1,v.2) :=
    ((r.hasDifZ_comp (f := Prod.fst) (.fst .id)).pair (.snd .id)).difZ
  rw [d s.hl,d s.hr]
  exact (s.test _ (size_pair_le.mp hv).1).pair ((c.M.unit hv).snd.refl h.nn)

theorem ride :
    c.M.Slope ε 526 a a' (c.unit e g).ride (c.unit e c.g0).ride :=
  (h.endpoint_slope e b p).comp (h.aboard_slope e b p)

theorem course :
    c.M.Slope ε 526 a a' (c.unit e g).Z (c.unit e c.g0).Z := by
  have s := h.ride e b p
  refine ⟨s.hl.fst,s.hr.fst,s.gap.fst,fun v hv => ?_⟩
  unfold Guide.Z
  rw [s.hl.difZ_fst,s.hr.difZ_fst]
  exact (s.test v hv).fst

theorem jac :
    c.M.Both ε 526 ((c.unit e g).jac a) ((c.unit e c.g0).jac a') := by
  have s := h.course e b p
  simp only [Guide.jac,Guide.heading]
  refine .matrix fun i j => Fin.lastCases ?_ (fun j => ?_) j
  · rw [basis_last,basis_last]
    exact (s.test (0,1) (size_pair_le.mpr ⟨(size_eq_zero.mpr rfl).trans_le zero_le_one,
      by rw [size_k,abs_one]⟩)).eval i
  · rw [basis_up,basis_up]
    exact (s.test (Pi.single j 1,0) (size_pair_le.mpr ⟨basis_size j,by rw [size_k,abs_zero];exact zero_le_one⟩)).eval i

end Loyal

theorem pilot (c : Tower) : c.Cloud (fare c.dw) c.g0 :=
  c.calm le_rfl

namespace Port
variable (p : c.Port a)
include p

theorem same : c.Split (c.tag 649) a a :=
  p.split (c.tag_pos _).le (by ksolve (dial := c.dial) [])

theorem exact_germ : (c.unit e c.g0).ride =ᶠ[nhdsZ a] c.keel e :=
  p.still_germ e c.pilot (c.still _)

theorem exact_Z : (c.unit e c.g0).Z =ᶠ[nhdsZ a] c.prow e :=
  (p.exact_germ e).mono fun _ h => congrArg Prod.fst h

theorem exact_jac :
    (c.unit e c.g0).jac a = grid (c.prow e) a := by
  simp only [Guide.jac, Guide.heading,difZ_congr (p.exact_Z e)]
  rfl

variable (b : c.Cloud w g)
include b

theorem ride :
    c.M.Slope (c.tag 649) 526 a a (c.unit e g).ride (c.unit e c.g0).ride :=
  (b.loyal le_rfl).ride e b p.same

theorem ride_hol : HolAt (c.unit e g).ride a := (p.ride e b).hl
theorem Z_hol : HolAt (c.unit e g).Z a := (p.ride_hol e b).fst

theorem jac : c.M.OK 526 ((c.unit e g).jac a) :=
  ((b.loyal le_rfl).jac e b p.same).lft

theorem det : c.M.Box 41 |((c.unit e g).jac a).det| := by
  have d := ((b.loyal le_rfl).jac e b p.same).det.mag
  rw [p.exact_jac] at d
  exact c.perturb p.same.hop.tiny (p.zone.keel_det e) d.gap

theorem still_ride (h : Still c.h g a.1) :
    (c.unit e g).ride =ᶠ[nhdsZ a] (c.unit e c.g0).ride :=
  (p.still_germ e b h).trans (p.exact_germ e).symm

theorem still_Z (h : Still c.h g a.1) :
    (c.unit e g).Z =ᶠ[nhdsZ a] (c.unit e c.g0).Z :=
  (p.still_ride e b h).mono fun _ h => congrArg Prod.fst h

theorem still_jac (h : Still c.h g a.1) :
    (c.unit e g).jac a = (c.unit e c.g0).jac a := by
  simp only [Guide.jac,Guide.heading,difZ_congr (p.still_Z e b h)]

theorem cruise : Cruise c.h c.m c.tab e g a := by
  have r := p.ride e b
  have E := (p.ref_germ e).trans (p.exact_germ e).symm
  have eqn : c.tab.displacement c.h c.m e g =ᶠ[nhdsZ a]
      fun t => (c.unit e g).ride t - (c.unit e c.g0).ride t :=
    E.mono fun _ h => congrArg (_ - ·) h
  have eq := eq_of_eventuallyEq_nhdsZ eqn
  have f : c.M 526 * c.tag 649 ≤ c.tag 641 :=
    by ksolve (dial := c.dial) [c.top 526]
  refine ⟨by rw [eq]; exact r.gap.bd.trans f, fun v hv => ?_,
    fun v hv => (r.test v hv).lft.sz.trans (c.toll_cap _), fun h => ?_⟩
  · rw [difZ_congr eqn,r.hl.difZ_sub r.hr]
    exact (r.test v hv).gap.bd.trans f
  · rw [eq,eq_of_eventuallyEq_nhdsZ (p.still_ride e b h), sub_self]

end Port

theorem if_far
    {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    {n} {z : X} (h : c.M.OK n z) (he : c.tag 602 ≤ ε)
    (hn : n ≤ 100000 := by decide) :
    size z ≤ toll c.h * ε := by
  refine h.sz.trans ?_
  unfold toll
  ksolve (dial := c.dial) [he,c.top n hn]

theorem jac_diff (p : c.Port a) (p' : c.Port a') (he : size (a-a') ≤ ε) :
    size ((c.unit e c.g0).jac a - (c.unit e c.g0).jac a') ≤ toll c.h * ε := by
  rcases le_total (c.tag 602) ε with far|near
  · exact if_far ((p.jac e c.pilot).sub (p'.jac e c.pilot)) far
  have s : c.Split ε a a' := ⟨p,p',near,(c.M.unit he).up⟩
  exact ((c.pilot_loyal s.gap.nn).jac e c.pilot s).gap.bd.trans
    (mul_le_mul_of_nonneg_right (c.toll_cap _) s.gap.nn)

variable {l l' : Launch K}

theorem Zone.port (p : c.Zone l) : c.Port (l,0) :=
  ⟨p,by simp⟩

theorem Zone.frame_eq (p : c.Zone l) :
    (c.chief e).frame l = (c.unit e c.g0).jac (l,0) :=
  (c.frame ..).trans (p.port.exact_jac e).symm

theorem frame_diff (p : c.Zone l) (p' : c.Zone l') :
    size ((c.chief e).frame l - (c.chief e).frame l') ≤ toll c.h * size (l-l') := by
  rw [p.frame_eq,p'.frame_eq]
  apply jac_diff e p.port p'.port
  rw [Prod.mk_sub_mk, sub_self]
  exact size_pair_le.mpr ⟨le_rfl,(size_eq_zero.mpr rfl).trans_le (size_nonneg _)⟩

/-! ## The modulated launch -/

abbrev boost (c : Tower) (F : K → K) := F ∘ level c.h.ann
abbrev ship (c : Tower) (e : Bool) (g : Background K) (F : K → K) :=
  c.tab.guide c.h.ann g e F

def rake (c : Tower) (l : Launch K) := slope c.h.ann (level c.h.ann l)
def oar (c : Tower) (l : Launch K) := c.tab.axial (level c.h.ann l)

theorem rake_eq (c : Tower) (l) :
    c.rake l = (c.b.uz + -l 2 * c.b.vz) * c.b.ut⁻¹ := by
  rw [rake,slope,level,c.h.ann.atDepth_x c.a.pos.ne',div_eq_mul_inv]

theorem Zone.rake (p : c.Zone l) : FairZ (c.fee 613) l c.rake := by
  have a := c.fee_pos 602
  have f : FairZ (c.fee 602) l (fun y => -y 2) := by
    refine ⟨a,(Hol.id.apply 2).neg,fun y hy => ?_⟩
    have h : High _ (y-l) := hy
    rw [← sub_add_cancel (-y 2) (-l 2),← neg_sub']
    exact (((h.price.apply 2).mono (by price [a])).neg).add (c.cost p.pitch.pOK)
  rw [funext c.rake_eq]
  exact (((FairZ.const a (c.cost c.uz.ok)).plus
    (f.mul (.const a (c.cost c.vz.ok)))).mul (.const a (c.cost c.ut.inv.ok))).mono
    (by price [c.weight])

theorem oar_fair (c : Tower) (l) : FairZ (c.fee 613) l c.oar := by
  have r : Rate (c.fee 613) univ c.oar :=
    (c.axial_rate.comp_shift c.level_shift (fun _ _ => trivial)
        (c.fee_pos _) (c.fee_pos _)).mono (by price [c.weight])
  exact ⟨c.fee_pos _,r.hol _ trivial,r.val _ trivial⟩

abbrev nextTime (c : Tower) := scaleTime c.h

/-- An open shooting zone for comparing the modulated and unit shots. -/
structure Crew (c : Tower) (w : ℝ) (g : Background K) (F : K → K) (a : Coord K) : Prop where
  air : c.Cloud w g
  speed : |c.boost F a.1 - 1| < 0.2
  fair : FairZ (w / 10) a.1 (c.boost F)
  port : c.Port (c.nextTime F a)

theorem next_one (c : Tower) (a) : c.nextTime 1 a = a :=
  Prod.ext rfl (one_mul _)

theorem Port.crew (p : c.Port a) (b : c.Cloud w g) : c.Crew w g 1 a :=
  ⟨b, by change |(1 : K)-1| < _;norm_num,
    FairZ.one.mono (by price [b.pos]), by rw [c.next_one]; exact p⟩

variable {F : K → K}

namespace Crew
variable (h : c.Crew w g F a)
include h

theorem zone : c.Zone a.1 := h.port.zone

theorem lower : 0.8 < c.boost F a.1 :=
  by karith [(abs_lt.mp h.speed).1]

theorem pos : 0 < c.boost F a.1 :=
  by karith [h.lower]

theorem bounds : 0.01 ≤ c.boost F a.1 ∧ c.boost F a.1 ≤ 100 := by
  constructor <;> karith [h.lower,(abs_lt.mp h.speed).2]

theorem fast : c.R.Box 0 (c.boost F a.1) :=
  c.R.box_const _ h.bounds

theorem box : c.M.Box 0 (c.boost F a.1) :=
  c.M.box_const _ h.bounds

theorem time : |a.2| ≤ 20 := by
  have t : |c.boost F a.1 * a.2| < 14 := h.port.time
  rw [abs_mul,abs_of_pos h.pos] at t
  karith [t,h.lower * abs_nonneg a.2]

theorem hol : HolAt (c.nextTime F) a :=
  .pair (.fst .id) (.mul (h.fair.holAt.comp (f := Prod.fst) (.fst .id)) (.snd .id))

theorem near : ∀ᶠ y in nhdsZ a, c.Crew w g F y := by
  have b := (contAtZ_iff_limZ.mp h.fair.holAt.contAtZ).sub (LimZ.const 1)
  have v := Spine.pilot_abs_lt b h.speed
  have t := (contAtZ_iff_limZ.mp h.hol.contAtZ).tendsto
  have d : ∀ᶠ y in nhdsZ a.1, y ∈ disc (w/10) a.1 := disc_mem_nhdsZ _
  exact (((LimZ.id (x := a)).fst.tendsto.eventually (v.and d)).and
    (t.eventually h.port.near)).mono fun _ r =>
      ⟨h.air, r.1.1, h.fair.center r.1.2, r.2⟩

theorem subtime {s} (hs : |s| ≤ |a.2|) : c.Crew w g F (a.1,s) := by
  refine ⟨h.air,h.speed,h.fair,h.zone, lt_of_le_of_lt ?_ h.port.time⟩
  change |c.boost F a.1 * s| ≤ |c.boost F a.1 * a.2|
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)

theorem j_fair : FairZ w a.1 (c.ship e g F).j := by
  have d : FairZ (c.fee 613) a.1 (fun l => (![1,-c.rake l,0] : Launch K)) := by
    refine .pi' fun i => ?_
    fin_cases i
    · exact FairZ.one.mono (c.fee_pos _)
    · exact h.zone.rake.neg
    · exact FairZ.zero.mono (c.fee_pos _)
  exact ((h.fair.mul (c.oar_fair a.1)).smul d).mono (by price [c.weight,h.air.ample])

theorem wide :
    FairZ w a.1 ((c.ship e g F).probe ((c.ship e g F).q a.1)) := by
  have r := (c.q_shift e).mono (show c.fee 614 ≤ w by price [c.weight,h.air.ample])
  have p := (c.lead_rate e).mono (show c.fee 614 ≤ w by price [c.weight,h.air.ample])
  exact .pair ⟨h.air.pos,(r.hol _ trivial).sub (.const _),
      fun _ hy => (r.diff _ trivial _ hy).price.mono (by price [h.air.pos])⟩
    (.pair ⟨h.air.pos,p.hol _ trivial,p.val _ trivial⟩ (h.j_fair e))

end Crew

structure Dilates (s s' : Socket K) (k : K) : Prop where
  b : s'.b = k * s.b
  delta : s'.delta = k^2 * s.delta
  root : s'.root = k • s.root

theorem dilates {s s' : Socket K} {k} (hk : 0 < k)
    (hg : s'.g = s.g) (he : s'.E = s.E) (j : s'.k = k • s.k) :
    Dilates s s' k := by
  have p : s'.P = k • s.P := by
    rw [Socket.P,Socket.P,he,j,← Matrix.mulVec_smul]
    congr 1
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Pi.smul_apply,pack,Fin.snoc_last,smul_zero]
    · simp [pack]
  have n : s'.n = s.n := by rw [Socket.n,Socket.n,he]
  have u : s'.a = s.a := by rw [Socket.a,Socket.a,hg,n]
  have v : s'.b = k * s.b := by
    rw [Socket.b,Socket.b,hg,n,p,Geod.bil,Geod.bil,
        Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul,mul_neg]
  have w : s'.c = k^2 * s.c := by
    rw [Socket.c,Socket.c,hg,p,Geod.bil,Geod.bil,
        Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,smul_smul,pow_two,smul_eq_mul]
  have d : s'.delta = k^2 * s.delta := by
    rw [Socket.delta,Socket.delta,u,v,w]
    ring
  refine ⟨v,d,?_⟩
  rw [Socket.root_def,Socket.root_def,Socket.rootWith,Socket.rootWith,p,n,v,d,w,
      K.sqrt_mul (sq_nonneg _),K.sqrt_sq hk.le,← mul_add,pow_two,mul_assoc,
      mul_div_mul_left _ _ hk.ne',mul_div_assoc,smul_add,smul_smul]

abbrev helm (d : Guide K) (l : Launch K) :=
  d.start l (d.j l)

namespace Crew
variable (h : c.Crew w g F a)
include h

local notation "d" => c.ship e g F
local notation "k" => c.boost F (Prod.fst a)
local notation "u" => c.unit e g
local notation "nextQ" => c.nextTime F a

theorem dilation : Dilates (c.loaded e g a.1) ((d).target a) (k) := by
  refine dilates h.pos rfl rfl ?_
  change (d).j a.1 = (k) • (c.chief e).j a.1
  rw [c.j,smul_smul]; rfl

theorem margin : Socket.Margin w ((d).target a) := by
  have m := h.air.gleam e h.zone
  have mb : c.M.Box 2 ((d).target a).b := (h.dilation e).b.symm ▸ h.box.mul m.b
  have md : c.M.Box 2 ((d).target a).delta := (h.dilation e).delta.symm ▸ h.box.sq.mul m.delta
  have hw : c.fee 602 ≤ w := by price [c.weight,h.air.ample]
  exact ⟨(c.low (h.zone.frame e)).mono hw,
    mb.pos, (c.low mb.mag).mono hw, md.pos, (c.low md.mag).mono hw⟩

theorem still (s : Still c.h g a.1) :
    ((d).target a).b = (k) ∧ ((d).target a).delta = (k)^2 := by
  rw [(h.dilation e).b,(h.dilation e).delta,c.still_socket e h.zone s,
      h.zone.quiet_b,h.zone.quiet_delta,mul_one,mul_one]
  exact ⟨rfl,rfl⟩

theorem start :
    helm (d) a.1 = retime (k) (c.seed e g a.1) :=
  Prod.ext rfl (h.dilation e).root

theorem scale :
    Reaches g (helm (d) a.1) a.2 ∧
    (d).ride a = retime (k) ((u).ride (nextQ)) := by
  have r := (h.port.pass e h.air).reach.scale h.pos.ne'
  have E : (nextQ).2 / (k) = a.2 :=
    (div_eq_iff h.pos.ne').mpr (mul_comm ..)
  rw [E] at r
  change _ ∧ sail g (helm (d) a.1) _ = _
  rw [h.start]; exact r

theorem pos_eq :
    (d).Z a = (u).Z (nextQ) :=
  without_expected_type congrArg Prod.fst (h.scale e).2

theorem level :
    |c.h.level ((d).Z a)| ≤ 20 * tip c.h := by
  rw [h.pos_eq,Guide.Z,← c.trail_one]
  exact (h.port.pass e h.air).pool.level ⟨zero_le_one,le_rfl⟩

theorem mom :
    size ((d).ride a).2 ≤ c.budget * c.U := by
  rw [(h.scale e).2,← c.trail_one]
  have r := (h.port.pass e h.air).mom ⟨zero_le_one,le_rfl⟩
  exact (h.fast.ok.smul r).bd.trans
    (mul_le_mul_of_nonneg_right (c.room _) c.unitBox.pos.le)

theorem path {t} (ht : t ∈ Icc (0 : K) 1) : c.Crew w g F (a.1,a.2*t) :=
  h.subtime (by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (abs_nonneg _) ht.2)

theorem clear : c.Clear g (helm (d) a.1) a.2 :=
  ⟨h.time,(h.scale e).1,(h.scale e).1.trackFlow.lifts,
    fun ht => (h.path ht).level e,fun ht => (h.path ht).mom e⟩

theorem ready : (d).Ready w c.S a :=
  ⟨h.wide e,h.margin e,(h.clear e).safe h.air,
    fun _ ht _ hx => h.air.symm (h.air.disc_closed
      (c.core_into ((h.clear e).pool.core ht)) hx)⟩

/-! ## Jacobian transformation -/

theorem pos_germ : (d).Z =ᶠ[nhdsZ a]
    fun y => (u).Z (c.nextTime F y) :=
  h.near.mono fun _ b => b.pos_eq e

theorem ride_hol : HolAt (d).ride a := by
  have s := (h.port.ride_hol e h.air).comp h.hol
  exact (s.fst.pair
    ((h.fair.holAt.comp (f := Prod.fst) (.fst .id)).smul s.snd)).congr
      (h.near.mono fun _ b => (b.scale e).2.symm)

theorem Z_hol : HolAt (d).Z a :=
  (h.ride_hol e).fst

theorem dif (v) :
    difZ (d).Z a v = difZ (u).Z (nextQ)
      (v.1, difZ (c.boost F) a.1 v.1 * a.2 + (k) * v.2) := by
  rw [difZ_congr (h.pos_germ e)]
  exact ((h.port.Z_hol e h.air).hasDifZ_comp (f := c.nextTime F)
    (.pair (.fst .id) ((h.fair.holAt.hasDifZ_comp (f := Prod.fst) (.fst .id)).mul
      (.snd .id)))).difZ

theorem column (v) :
    difZ (d).Z a (v,0) = difZ (u).Z (nextQ) (v,0) +
      (difZ (c.boost F) a.1 v * a.2) • (u).heading (nextQ) := by
  have s := h.port.Z_hol e h.air
  rw [Guide.heading,h.dif,← s.difZ_dir_smul,← s.difZ_dir_add]
  simp

theorem heading :
    (d).heading a = (k) • (u).heading (nextQ) := by
  have s := h.port.Z_hol e h.air
  rw [Guide.heading,Guide.heading,h.dif,← s.difZ_dir_smul]
  simp

end Crew

theorem det_shear (J : Fin 3 → K4) (L : K4) (v : Fin 3 → K) (k : K) :
    (basis4 (fun i => J i + v i • L) (k • L)).det = k * (basis4 J L).det := by
  have z (i : Fin 3) : axis (Fin.last 3) i.castSucc = 0 := by fin_cases i <;> rfl
  let B := basis4 (fun i => axis i.castSucc + v i • axis (Fin.last 3)) (k • axis (Fin.last 3))
  have p (i) : basis4 J L *ᵥ axis i.castSucc = J i := by
    rw [axis,Matrix.mulVec_single_one]
    exact funext (fun j => basis_up _ _ j i)
  have q : basis4 J L *ᵥ axis (Fin.last 3) = L := by
    rw [axis,Matrix.mulVec_single_one]
    exact funext (basis_last J L)
  have r : basis4 J L * B = basis4 (fun i => J i + v i • L) (k • L) := by
    simp only [B,basis_left,Matrix.mulVec_add, Matrix.mulVec_smul,p,q]
  have up : Bᵀ.submatrix Fin.castSucc Fin.castSucc = 1 := by
    unfold B
    ext i j
    rw [Matrix.submatrix_apply,Matrix.transpose_apply,basis_up]
    rw [Pi.add_apply, Pi.smul_apply,z,smul_zero, add_zero, Matrix.one_apply]
    simp [axis,Pi.single_apply,eq_comm]
  rw [← r, Matrix.det_mul,mul_comm,← Matrix.det_transpose B,
      det_tail, up,Matrix.det_one,mul_one,Matrix.transpose_apply]
  · unfold B
    rw [basis_last]
    simp [axis]
  · intro i
    unfold B
    rw [Matrix.transpose_apply,basis_last]
    rw [Pi.smul_apply,z,smul_zero]

theorem Crew.det (h : c.Crew w g F a) :
    ((c.ship e g F).jac a).det =
      c.boost F a.1 * ((c.unit e g).jac (c.nextTime F a)).det := by
  simp only [Guide.jac,h.column,h.heading]
  exact det_shear _ _ _ _

theorem Crew.det_box (h : c.Crew w g F a) :
    c.M.Box 42 |((c.ship e g F).jac a).det| := by
  rw [h.det,abs_mul]
  exact h.box.mag.mul (h.port.det e h.air)

theorem board (c : Tower) (h : Board c.h c.dw g F w a) : c.Crew w g F a := by
  have l : 0.9 ≤ c.boost F a.1 := h.norm.1
  have r : c.boost F a.1 ≤ 1.1 := h.norm.2
  have nn : 0 ≤ fare c.dw := c.fee_pos _
  refine ⟨⟨by price [nn,h.fare],.inl h.air⟩,by pairlift [l,r],h.smooth,c.zone h.base,?_⟩
  change |c.boost F a.1 * a.2| < _
  rw [abs_mul,abs_of_pos (by karith [l])]
  exact (mul_le_mul r h.time (abs_nonneg _) (by norm_num)).trans_lt (by norm_num)

theorem shoots (h : c.Crew w g F a) : Shoots c.h c.tab e g F w a :=
  ⟨h.ready e,c.pay _ (h.det_box e),c.pay _ (h.zone.frame e),
   h.still e,h.pos_eq e,without_expected_type congrArg Prod.snd (h.scale e).2,h.det e⟩

/-! ## Inputs to the shaft

Here we compute the twist, then express the central Gram matrix of
a modulated shot via a normalized, unit-shot kernel. In the next files
we use only these kernels and their time derivatives as geometric inputs
to all stability computations on turning and calibration.
-/

def axle : Launch K := ![0,0,1]

theorem axle_eq : axle = Pi.single 2 1 := by ext i; fin_cases i <;> rfl

abbrev ratio (c : Tower) (l : Launch K) := c.b.ct (-l 2)

def spoke (c : Tower) (l : Launch K) : Launch K :=
  ![c.b.cz (-l 2), c.ratio l, 0]

def mast (c : Tower) (l : Launch K) (i : Fin 2) : Launch K :=
  ![axle,c.spoke l] i

abbrev post (c : Tower) (l : Launch K) (i : Fin 2) : Coord K :=
  (c.mast l i,0)

theorem axle_ok (c : Tower) : c.M.OK 0 axle := by
  rw [axle_eq]; exact c.M.unit (basis_size _)

theorem Hop.ratio (h : c.Hop ε l l') :
    c.M.Both ε 86 (c.ratio l) (c.ratio l') :=
  h.hub.ct

theorem Hop.post (h : c.Hop ε l l') (i) :
    c.M.Both ε 86 (c.post l i) (c.post l' i) := by
  have z := (c.M.ok_zero (X := K)).refl h.nn
  have m : c.M.Both ε 86 (c.mast l i) (c.mast l' i) := by
    fin_cases i
    · exact (c.axle_ok.refl h.nn).up
    · refine .pi fun j => ?_
      fin_cases j
      · exact h.hub.cz
      · exact h.ratio
      · exact z.up
  exact m.pair z

theorem j_axle (c : Tower) (e : Bool) (g) (F) (y) :
    (c.ship e g F).j y ⬝ᵥ axle = 0 := by
  simp [ship,Table.guide,axle_eq]

theorem Zone.calibrate (h : c.Zone l) :
    c.oar l * c.b.cu (-l 2) = -(c.b.len^2) := by
  rw [oar,h.axial false,(c.start_local false l).lowerZ,h.start_p,neg_mul,
      mul_assoc,inv_mul_cancel₀ h.pitch.cu.pos.ne',mul_one]

theorem j_spoke (c : Tower) (e : Bool) (g F l y) :
    (c.ship e g F).j y ⬝ᵥ c.spoke l =
      c.boost F y * (c.oar y * c.b.cu (-l 2)) * (y 2 - l 2) := by
  have s : c.b.vz * c.b.ut⁻¹ * c.ratio l = c.b.cu (-l 2) := by
    rw [ratio,Spine.ct,c.orient,neg_neg,one_div,Spine.cu, div_eq_mul_inv,
      mul_assoc, mul_left_comm c.b.ut⁻¹,inv_mul_cancel₀ c.ut.pos.ne',mul_one]
  have z : c.b.cz (-l 2) = c.ratio l * c.rake l := c.cz _
  change ((c.boost F y * c.oar y) • ![1,-c.rake y,0]) ⬝ᵥ _ = _
  rw [← s,spoke,z,c.rake_eq,c.rake_eq,smul_dotProduct,smul_eq_mul]
  simp
  ring

theorem j_mast (c : Tower) (e : Bool) (g F l i) :
    (c.ship e g F).j l ⬝ᵥ c.mast l i = 0 := by
  fin_cases i
  · exact c.j_axle ..
  change _ ⬝ᵥ c.spoke l = _
  rw [j_spoke,sub_self,mul_zero]

abbrev spindle (c : Tower) (e : Bool) (g F f l) :=
  c.tab.shaft c.h e g F f l

abbrev area (c : Tower) := c.b.len ^ 2

theorem area_box (c : Tower) : c.M.Box 1 c.area := c.len.sq

theorem Crew.twist (h : c.Crew w g F a) (f) :
    (c.spindle e g F f a.1).twist = -(c.boost F a.1 * c.area) := by
  let j := (c.ship e g F).j
  change difZ j a.1 axle ⬝ᵥ c.spoke a.1 - difZ j a.1 (c.spoke a.1) ⬝ᵥ axle = _
  have dj (v u) : difZ j a.1 v ⬝ᵥ u = difZ (fun y => (c.ship e g F).j y ⬝ᵥ u) a.1 v := by
    rw [(((h.j_fair e).holAt.hasDifZ v).dotZ (.const u)).difZ,dotProduct_zero,add_zero]
  have x := h.fair.holAt.mul ((c.oar_fair a.1).holAt.mul (.const (c.b.cu (-a.1 2))))
  have y := (HolAt.id (x := a.1)).apply 2
  rw [dj,dj, funext (c.j_axle e g F), funext (c.j_spoke e g F a.1),
      difZ_const,sub_zero,x.difZ_mul (y.sub (.const _)),sub_self,mul_zero,
      zero_add,y.difZ_sub (.const _),label_dif,difZ_const,sub_zero,
      show axle 2 = 1 by rfl, mul_one,h.zone.calibrate,mul_neg]

def chord (c : Tower) (e : Bool) (g) (l : Launch K) (i) (t) :=
  difZ (c.unit e g).Z (l,t) (c.post l i)

def sheet (c : Tower) (e : Bool) (g : Background K) (a) :=
  g ((c.unit e g).Z a)

/-- Gram kernel in normalized units. -/
def kernel (c : Tower) (e : Bool) (g : Background K) (l : Launch K) (t : K) : Mat2 K :=
  Matrix.of fun i j => c.area⁻¹ *
    pair (c.sheet e g (l,t)) (c.chord e g l i t) (c.chord e g l j t)

theorem pair_symm {m : Mat4 K} (h : m.IsSymm) (x y) :
    pair m x y = pair m y x := by
  unfold pair
  rw [Matrix.dotProduct_mulVec, dotProduct_comm,
      ← Matrix.mulVec_transpose,h.eq]

theorem add_ray {m : Mat4 K} {r x y}
    (s : m.IsSymm) (n : pair m r r = 0)
    (i : pair m x r = 0) (j : pair m y r = 0) (u v : K) :
    pair m (x + u • r) (y + v • r) = pair m x y := by
  rw [pair_symm s] at j
  unfold pair at *
  simp [Matrix.mulVec_add,Matrix.mulVec_smul,n,i,j]

namespace Port
variable (p : c.Port a) (b : c.Cloud w g)
include p b

theorem ready : (c.unit e g).Ready w c.S a :=
  (p.crew b).ready e

theorem core : c.Core ((c.unit e g).Z a) :=
  ((p.crew b).level e).trans (by karith [c.tip_pos])

theorem symm : (c.sheet e g a).IsSymm :=
  b.symm (c.core_into (p.core e b))

local notation "u" => c.unit e g

theorem heading :
    (u).heading a = -((c.sheet e g a)⁻¹ *ᵥ ((u).ride a).2) := by
  unfold Guide.heading Guide.Z
  rw [(p.ride_hol e b).difZ_fst,(p.ready e b).ride_time]
  rfl

theorem orth (v) :
    pair (c.sheet e g a) (difZ (u).Z a v) ((u).heading a) =
      -((u).j a.1 ⬝ᵥ v.1) := by
  have d : (c.sheet e g a).det ≠ 0 := (b.det (p.core e b)).ne
  rw [p.heading e b,pair, Matrix.mulVec_neg,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ d.isUnit, Matrix.one_mulVec,dotProduct_neg,
      dotProduct_comm,(p.ready e b).ride_pull]

theorem null :
    pair (c.sheet e g a) ((u).heading a) ((u).heading a) = 0 := by
  simpa only [dotProduct_zero,neg_zero,Guide.heading] using p.orth e b (0,1)

theorem radial (i) :
    pair (c.sheet e g a) (c.chord e g a.1 i a.2) ((u).heading a) = 0 :=
  (p.orth e b (c.post a.1 i)).trans ((congrArg Neg.neg (c.j_mast e g 1 a.1 i)).trans neg_zero)

end Port

theorem spindle_C (c : Tower) (e : Bool) (g F f) (a : Coord K) (i j) :
    (c.spindle e g F f a.1).C a.2 i j =
      pair (g ((c.ship e g F).Z a))
        (difZ (c.ship e g F).ride a (c.post a.1 i)).1
        (difZ (c.ship e g F).ride a (c.post a.1 j)).1 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem Crew.C (h : c.Crew w g F a) (f) :
    (c.spindle e g F f a.1).C a.2 =
      c.area • c.kernel e g a.1 (c.nextTime F a).2 := by
  ext i j
  have dz (v) : (difZ (c.ship e g F).ride a v).1 = difZ (c.ship e g F).Z a v :=
    ((h.ride_hol e).difZ_fst _).symm
  rw [spindle_C,h.pos_eq,dz,dz,post,post,h.column,h.column,
      Matrix.smul_apply,kernel,Matrix.of_apply,smul_eq_mul,
      mul_inv_cancel_left₀ c.area_box.pos.ne']
  exact add_ray (h.port.symm e h.air) (h.port.null e h.air)
    (h.port.radial e h.air i) (h.port.radial e h.air j) _ _

/-! ## Kernel stability -/

theorem Port.mom (p : c.Port a) (b : c.Cloud w g) :
    c.M.OK 2 ((c.unit e g).ride a).2 := by
  have x : c.M.OK 0 c.budget :=
    c.M.ok_abs 0 ((abs_of_pos (by karith [c.rich])).trans_le c.capA)
  exact (x.mul c.unitBox.ok).capture ((p.crew b).mom e)

theorem partial_hol {f : Coord K → K4} (hf : HolAt f a) (v) :
    HolAt (fun z => difZ f z v) a :=
  (hf.holAt_difZ v).comp (f := fun z => (z,v)) (.pair .id (.const _))

theorem partial_time {f : Coord K → K4} (hf : HolAt f a) (v) :
    HasDifZ (fun t => difZ f (a.1,t) v) a.2 1
      (difZ (fun z => difZ f z (0,1)) a v) := by
  rw [hf.difZ_comm]
  exact (partial_hol hf v).hasDifZ_comp (f := fun t => (a.1,t))
    (.pair (.const _) .id)

theorem Port.chord_hol (p : c.Port a) (b : c.Cloud w g) (i) :
    HolAt (c.chord e g a.1 i) a.2 :=
  (partial_hol (p.Z_hol e b) _).comp (f := fun t => (a.1,t))
    (.pair (.const _) .id)

theorem Port.chord_dif (p : c.Port a) (b : c.Cloud w g) (i) :
    difZ (c.chord e g a.1 i) a.2 1 =
      difZ (c.unit e g).heading a (c.post a.1 i) :=
  (partial_time (p.Z_hol e b) _).difZ

namespace Loyal
variable (h : c.Loyal ε g) (b : c.Cloud w g) (p : c.Split ε a a')
  {v v' : Coord K}
include h b p

theorem sheet_jet (d : c.M.Both ε 86 v v') :
    c.M.Jet ε a a' v v' 530 (c.sheet e g) (c.sheet e c.g0) := by
  have t := h.arrival e b p
  have s := t.slope.comp (x := a) (y := a') (f := (c.unit e g).Z)
    (g := (c.unit e c.g0).Z) (h.course e b p)
  exact s.jet d (c.pilot.val t.right) p.hop.one

theorem heading_jet (d : c.M.Both ε 86 v v') :
    c.M.Jet ε a a' v v' 590 (c.unit e g).heading (c.unit e c.g0).heading := by
  have s := h.ride e b p
  have t : c.M.Jet ε a a' v v' 530
      (fun z => ((c.unit e g).ride z).2)
      (fun z => ((c.unit e c.g0).ride z).2) := by
    refine ⟨s.hl.snd,s.hr.snd,
      ⟨(p.left.mom e b).up, (p.right.mom e c.pilot).up, s.gap.snd.up⟩,?_⟩
    rw [s.hl.difZ_snd,s.hr.difZ_snd]
    exact (s.der d).snd.up
  have i := (h.sheet_jet e b p d).mi
    (b.det (p.left.core e b)) (c.pilot.det (p.right.core e c.pilot))
  exact ((i.mv t).neg.pad 590).congr
    (p.left.near.mono fun _ y => (y.heading e b).symm)
    (p.right.near.mono fun _ y => (y.heading e c.pilot).symm)

theorem chord_jet (i) :
    c.M.Jet ε a.2 a'.2 1 1 590 (c.chord e g a.1 i) (c.chord e c.g0 a'.1 i) := by
  have d := p.hop.post i
  refine ⟨p.left.chord_hol e b i,p.right.chord_hol e c.pilot i,
    ((h.course e b p).der d).up,?_⟩
  rw [p.left.chord_dif e b,p.right.chord_dif e c.pilot]
  exact (h.heading_jet e b p d).der

theorem kernel_jet :
    c.M.Jet ε a.2 a'.2 1 1 610 (c.kernel e g a.1) (c.kernel e c.g0 a'.1) := by
  have s : c.M.Jet ε a.2 a'.2 1 1 530
      (fun t => c.sheet e g (a.1,t)) (fun t => c.sheet e c.g0 (a'.1,t)) := by
    refine .restrict (i := fun t => (a.1,t)) (j := fun t => (a'.1,t))
      (.pair (.const _) .id) (.pair (.const _) .id) (h.sheet_jet e b p ?_)
    simp only [HolAt.difZ_pair (.const _) .id,difZ_const,difZ_id]
    exact ((c.M.ok_zero.pair c.M.one).refl h.nn).up
  exact Jet.matrix fun i j =>
    ((Jet.const (c.area_box.inv.ok.refl h.nn)).mul
      ((h.chord_jet e b p i).dot (s.mv (h.chord_jet e b p j)))).up

end Loyal

theorem Port.kernel_hol (p : c.Port a) (b : c.Cloud w g) :
    HolAt (c.kernel e g a.1) a.2 :=
  ((b.loyal le_rfl).kernel_jet e b p.same).hl

theorem Port.still_kernel (p : c.Port a) (b : c.Cloud w g) (s : Still c.h g a.1) :
    c.kernel e g a.1 a.2 = c.kernel e c.g0 a.1 a.2 := by
  have z := p.still_Z e b s
  have k : c.sheet e g a = c.sheet e c.g0 a := by
    rw [sheet,sheet,eq_of_eventuallyEq_nhdsZ z,eq_of_eventuallyEq_nhdsZ (p.exact_Z e)]
    exact eq_of_eventuallyEq_nhdsZ (c.still_keel e p.zone s)
  simp only [kernel,chord,Prod.mk.eta,difZ_congr z,k]

theorem up_time (a : Coord K) :
    Tendsto (fun t => (a.1,t)) (nhdsZ a.2) (nhdsZ a) :=
  ((LimZ.const a.1).pair .id).tendsto

theorem Port.still_germ_kernel (p : c.Port a) (b : c.Cloud w g) (s : Still c.h g a.1) :
    c.kernel e g a.1 =ᶠ[nhdsZ a.2] c.kernel e c.g0 a.1 :=
  ((up_time a).eventually p.near).mono fun _ y => y.still_kernel e b s

abbrev recoil (c : Tower) (e : Bool) (g l) (t) :=
  difZ (c.kernel e g l) t 1

theorem Crew.C_der (h : c.Crew w g F a) (f) :
    difZ (c.spindle e g F f a.1).C a.2 1 =
      (c.area * c.boost F a.1) • c.recoil e g a.1 (c.nextTime F a).2 := by
  let j := c.boost F a.1
  have E : (c.spindle e g F f a.1).C =ᶠ[nhdsZ a.2]
      (fun t => c.area • c.kernel e g a.1 (j * t)) :=
    ((up_time a).eventually h.near).mono fun _ y => y.C e f
  have k : HolAt (c.kernel e g a.1) (j * a.2) :=
    h.port.kernel_hol e h.air
  rw [difZ_congr E,
      ((k.hasDifZ_comp (f := fun t => j * t) (.const_smul .id _)).const_smul _).difZ,
      k.difZ_dir_smul,smul_smul]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter.Tower
