module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Green.Contacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.GreenIris
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Invite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.EpochDressed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.Sidewall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetHail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetLock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.Currency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty.Tariff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetAlchemy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.PoleLiteracy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Green.Courses
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Polar eye and sweep glimpse

Our slot eye has two purposes: depth detection (even with
time-varying widths), and delivery of the actual depth normal
for the radial solve. We check pose compatibility and stability
for the relevant charges.

# Polar depth at the opening

We check the polar depth requirement for the pier.
Movement of its gauge is easy at the stated prices,
as the opening even has the retreat fees capped. For
the radial conditions we work in the angular chart of
the pier. Over its whole slab our cap valuation works;
the score is high at the center and monotone moving out
from the waist to either side.

We also have a time symmetry from the polar part of
the stationary agreement.

# Through the year

Making the sleeves (the contribution to the whole atlas),
then cashing the kit estimates to read them
and verify acquisition and other criteria.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Green

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped ZoomCalc.Brace

section
open Ultra ZoomCalc Stage Silo
open Room (Pin)
open Zinc (ep p gamma)
open scoped ZoomCalc.Fast

open Wax Zinc
open AxK (srad)
open Room.CapStage (lat hood)
open Room.Zones

variable [Zoom] [Grain]

/-! ## Clearance and clearance panel -/

omit [Grain] in
theorem sci (n : Nat) (b : Bool) (d : Nat) :
    K.real (OfScientific.ofScientific n b d) = OfScientific.ofScientific n b d :=
  (Reads.real _).uniq (read_sci ..)

theorem hood_sine [AxK.Theory] {x r} (h : 2 ≤ srad x)
    (a : sine x ≤ K.real r) : hood p r x := by
  intro t ht
  refine le_trans ?_ (K.real_strictMono ht).le
  rw [Room.CapStage.lat, map_pow]
  have e : AxK.sdir x 2 = Zinc.lat x := by
    change (srad x)⁻¹ * x 3 = x 3 / max 2 (srad x)
    rw [max_eq_right h, div_eq_inv_mul]
  rw [e, lat_identity h, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ p_pos.ne')]
  exact pow_le_pow_left₀ (sine_nonneg x) a _

variable [Request] [Design] [Forecast] [Block] [Yard] [PiecerAll]
variable {b : Bool} {m : Coupon} {μ : K} {x : Pin} {P : Panel} {i : Seal}

namespace Report
variable (g : Report m)
include g

theorem no_crown {x} (hx : View m.y.hall b x) :
    x ∉ Panel.crown m.y.hall := by
  intro h
  have l := h.2 2 (by norm_num)
  rw [map_ofNat, div_le_iff₀ (pow_pos g.first.small.pos _)] at l
  apply not_lt_of_ge l
  brace [R_mem hx.span_one, g.first.small.pow_le (k := s 270) (by price []),
    g.first.small.minuscule]

theorem eye (b P d x) :
    Wax.eye m (coin b) P d x = (stamp m.y.hall b x.2).eye P := by
  rw [Wax.eye, glimpse, g.sleeve, ← g.hall d]
  rfl

theorem lid [AxK.Theory] (b) : Lid m (coin b) where
  eye P d x e := by
    rw [g.eye] at e
    have e' := (show (0:K) < 0.3 by brace).trans_le e
    have t := glance_eye e'
    have v := t.pool.view
    have u : sine x.2 ≤ 0.29 := (Signet.eye_pos e').2.2.1
    refine ⟨?_,fun _ => ⟨hood_sine (g.first.floor v) (by rw [sci]; brace [u]), ?_⟩⟩
    · change |srad x.2 - 3| ≤ _
      brace [g.first.thin.shell v.span_one]
    · rw [R_eq]
      linarith only [ep_pos,mul_le_mul_of_nonneg_left (abs_le.mp t.span).1 ep_pos.le]
  pole _ d x e := by
    rw [g.value] at e
    have t := (g.day d).glance_val ((by brace : (-70:K) < -60).trans_le e)
    exact hood_sine ((g.day d).floor t.pool.view) (by rw [sci]; brace [t.cone])

end Report

/-! ## Panel charges with an arm pinch

We can have a wide-panel charge even for this slot,
but we aren't the tagged shoulder there.
-/

/-- Kind of panel used in the polar glint. -/
inductive Focus : Seal → Panel → Prop
  | upper : Focus .upper .upper
  | lower : Focus .lower .lower
  | wide : Focus .wide .wide

/-- Narrow-depth seals (the ones with a possible tag match). -/
def aimed (i : Seal) : Prop := i = .upper ∨ i = .lower

omit [Zoom] [Grain] [Request] [Design] [Forecast] [Block] [Yard] [PiecerAll] in
theorem Focus.aimed (f : Focus i P) (h : tag P.top = P) : aimed i := by
  cases f
  · exact .inl rfl
  · exact .inr rfl
  · cases h

omit [Yard] [PiecerAll] [Grain] in
theorem Focus.move (f : Focus i P) {y} (h : (i.grid m μ).near x y) :
    HighCap m.y.hall (i.T m) y x := by
  have t : (i.frame m).pace x y := by cases f <;> exact h
  exact ⟨t.1,by rw [Hall.R,Hall.R,← sub_div,sub_sub_sub_cancel_right]; exact t.2⟩

theorem Report.grant (g : Report m) (μ) (f : Focus i P) (b) :
    0 ≤ i.T m ∧ i.cost m μ (coin b) ≤ i.T m := by
  have d : 0 ≤ m.dw := by rcases g.first.dw_cases with h|h <;> rw [h]; exact zero_le_one
  have w : 0 ≤ Wage.wide m.dw := by price [d]
  cases f
  · exact ⟨w.trans (le_max_left ..), le_rfl⟩
  · exact ⟨le_trans (by price [d]) Wage.Card.lower_floor, le_rfl⟩
  · refine ⟨w,show m.dw * s 272 ≤ Wage.wide m.dw from ?_⟩
    price [d]

omit [Request] [Design] [Forecast] [Block] [Yard] [PiecerAll] [Grain] in
theorem clear_vis {s : Signet K} (h : s.clear) : s.vis = 1 :=
  Signet.vis_on ((by brace : (-0.01:K) ≤ 0.003).trans h)

namespace Book
variable {y : Brochure} {dw : ℝ} (g : Book y dw)
include g

theorem glow (x : Pin) {j} (hx : Booth y.hall b j x.2)
    (h : |armD y b j x| ≤ y.hall.d ^ s 271) :
    (stamp y.hall b x.2).eye (tag j) = 1 := by
  have t : |0.5 - aim j (z y b x)| ≤ 1 / 10^10 := by
    apply le_of_mul_le_mul_left _ ep_pos
    calc
      _ = |armD y b j x| := by rw [armD,Rate.depth,abs_mul,abs_of_pos g.bounds.ep]; rfl
      _ ≤ ep / 10^10 := h.trans (g.small.ep_margin (by price []))
      _ = _ := (mul_one_div ..).symm
  refine Signet.see (show aim _ (X y.hall x.2) ∈ _ from ?_) hx.cone hx.axis
  brace [g.arm_slab x hx.view j,t]

theorem code_normal [GenericTheory] [ArcTheory] (x : Pin) (hx : View y.hall b x.2)
    (j n) :
    (look y b x).n n = drate (armD y b j) x (Pi.single n 1) /
      drate (armD y b j) x (ray x.2) ∧
      |(look y b x).n n - ray x.2 n| ≤ 1 / 10^18 := by
  constructor
  · rw [drate,drate,g.arrow_slice x hx,g.arrow_slice x hx]
    exact g.n_ratio x hx j n
  · exact (BigZ.abs_apply_le_size (_ - _) n).trans
      ((g.normal x hx).trans (by brace p_seed))

end Book

/-- Polar pose at an exposed charge. -/
structure Glint (m : Coupon) (b : Bool) (i : Seal) (P : Panel) (x : Pin) : Prop where
  focus : Focus i P
  pinch : Pinch m.y.hall b x.2
  edge : arm m.y.hall x.2 = P.top

namespace Glint
variable (e : Glint m b i P x)
include e

omit [Block] [Yard] [PiecerAll] in
theorem here : Booth m.y.hall b P.top x.2 := e.edge ▸ e.pinch.booth

variable [AxK.Theory] [GenericTheory] (g : Report m)

omit [Block] [Yard] [PiecerAll] in
theorem there {y} (p : HighCap m.y.hall 0 y x) :
    Booth m.y.hall b P.top y.2 := e.edge ▸ e.pinch.move p.soft

include g

theorem near {y} (h : (i.grid m μ).near x y) (d) :
    Booth (m.day d).hall b P.top y.2 :=
  g.booth (e.there ((e.focus.move h).mono (g.grant μ e.focus b).1)) d

theorem movement {y t} (ht : 0 ≤ t) (p : HighCap m.y.hall t y x) (d) :
    let f := answer m b P.top
    High t (f.D d y - f.D d x) ∧ High 0 ((f.E d y - f.E d x) / f.E d x) := by
  refine ⟨(g.day d).high_armD (g.view (e.there (p.mono ht)).view d)
    (g.view e.here.view d) ht (by rw [g.hall]; exact p) _, ?_⟩
  simp only [answer,sub_self,zero_div]
  exact .zero

end Glint

/-- Extra arc regularity at exposed poses (to be supplied
from movement credits on the polar charts). Only for tags that
can match, thus only the upper and lower seals. -/
def RadialGlow (m : Coupon) (μ : K) : Prop :=
  ∀ (i : Seal), i.earned m μ → aimed i → ∀ d b (x : Pin), Pinch m.y.hall b x.2 →
    Hol (z (m.day d) b) {y | (i.grid m μ).near x y}

theorem Report.radialGlow [AxK.Theory] (g : Report m)
    (W : ∀ d b, Water (m.day d) b) (R : Reservoir m) (μ) :
    RadialGlow m μ := by
  intro i a u d b x p
  have t := g.view p.view d
  have l := (g.day d).inside x t
  have w : Wet (m.day d) b x.1 (i.T m) (lab (m.day d) b x) := by
    rcases u with rfl|rfl
    · exact R.upper (μ := μ) a d b x.1 _ l
    · refine R.lower a d b x.1 _ l ?_
      brace [(g.day d).reach x t,sine_nonneg x.2,p.cone]
  have h := ((W d b).shower w).loc.apply 1
  have e : (kit (m.day d) b x.1).jump (lab (m.day d) b x) = x.2 :=
    (g.day d).loc x t
  rw [e,g.hall] at h
  rcases u with rfl|rfl <;> exact h

omit [PiecerAll] in
theorem hol_arm {y U} (h : Hol (z y b) U) (j) : Hol (armD y b j) U := by
  cases j
  · exact Hol.mul (.const ep) (.sub (.const 0.5) h.neg)
  · exact Hol.mul (.const ep) (.sub (.const 0.5) h)

namespace Report
variable (g : Report m)
include g

theorem stamps (b) (P : Panel) (d x) :
    Wax.stamp (coin b).role P.top (m.day d).slip ((answer m b P.top).E d x) :=
  show ExactPrice (pick (m.day d).slip.fee P.top) ((rate (m.day d)).E P.top) from
  ⟨((g.day d).stamp P.top).price, ((g.day d).stamp P.top).low⟩

theorem light (hx : Booth m.y.hall b P.top x.2)
    (t : tag P.top = P) (d)
    (h : |(answer m b P.top).D d x| ≤ m.y.hall.d ^ s 271) :
    Wax.eye m (coin b) P d x = 1 := by
  rw [g.eye, ← g.hall d, ← t]
  exact (g.day d).glow x (g.booth hx d) (by rw [g.hall]; exact h)

theorem normal_eq (P d) (hx : Booth (m.day d).hall b P.top x.2) :
    (glimpse m (coin b) P d x).normal x.2 = (look (m.day d) b x).n := by
  rw [glimpse,g.sleeve]
  change (stamp (m.day d).hall b x.2).vis • _ = _
  rw [clear_vis hx.clear,one_smul]

variable [AxK.Theory] [GenericTheory] [ArcTheory]

theorem gleam (r : RadialGlow m μ) (e : Glint m b i P x) (a : i.earned m μ) :
    Gleam i m μ (coin b) P x (answer m b P.top) where
  crown h := absurd h (g.no_crown e.here.view)
  stamps d := g.stamps b P d x
  ride d y h := by
    obtain ⟨t,c⟩ := g.grant μ e.focus b
    have p := e.focus.move h
    have h := e.movement g t p d
    refine ⟨h.1.mono c, h.2, ?_⟩
    rw [g.eye,g.eye]
    exact ((p.mono t).haze b).eye P
  patch t d := ⟨hol_arm (r i a (e.focus.aimed (Option.some.inj t)) d b x e.pinch) _,.const _⟩
  light t := g.light e.here (Option.some.inj t)
  depth d y h w := by
    rw [g.eye] at w
    rw [glimpse,g.sleeve]
    refine ⟨?_, ?_, rfl⟩
    · have t := (Signet.eye_pos ((by brace : (0:K) < 0.3).trans_le w)).1
      cases P; exact (t rfl).elim; rfl; rfl
    · change (stamp (m.day d).hall b y.2).vis * _ = _
      rw [clear_vis (e.near g h d).clear,one_mul]
      rfl
  normal d _ j := by
    rw [g.normal_eq _ _ (g.booth e.here d)]
    exact (g.day d).code_normal x (g.view e.here.view d) P.top j
  dawn _ _ _ y t h r :=
    e.movement g (by price [])
      ⟨high_prod_iff.mpr ⟨by rw [Prod.fst_sub,t,sub_self]; exact .zero, h⟩, r⟩ false

end Report

/-! ## Reading off the arm from the panel -/

variable [Peaks] [Iron]

omit [Yard] in
theorem charged (e : i.panel = some P) (t : i.charge m x) :
    Anchor m (i.query x) ∧ (i.query x).rank = 9 ∧
      (Top m.y.hall (i.query x) ↔ P.top) ∧
      (Focus i P ∨ x.2 ∈ Panel.crown m.y.hall) := by
  cases i <;> cases e
  case wide => exact ⟨t.2.1,rfl,iff_of_true t.2.2 rfl,.inl .wide⟩
  case roost => exact ⟨t.2.1,rfl,iff_of_true t.2.2.1 rfl,.inr t.2.2.2⟩
  case upper => exact ⟨t.2.1,rfl,iff_of_true t.2.2 rfl,.inl .upper⟩
  case lower => exact ⟨t.2.1,rfl,iff_of_false t.2.2.1 (by decide),.inl .lower⟩

namespace Report
variable [Turned] [Intake] [AxK.Theory] [GenericTheory]
variable (g : Report m) (k : Moats m)
include g k

theorem glint (e : i.panel = some P) (t : i.charge m x) (u : Due m (i.query x) (coin b)) :
    Glint m b i P x := by
  have p := g.pinch k u
  have h := charged e t
  exact ⟨h.2.2.2.resolve_right (g.no_crown p.view), p,
    Bool.eq_iff_iff.mpr ((g.top (q := i.query x) p.booth h.2.1).symm.trans h.2.2.1)⟩

omit g k [Intake] [AxK.Theory] [GenericTheory] [Peaks] [PiecerAll] in
theorem answer_of (e : Glint m b i P x) :
    reply m (coin b) (i.query x) = answer m b P.top :=
  (response ..).trans (congrArg (answer m b) e.edge)

theorem polished [ArcTheory] (r : RadialGlow m μ) (b) : Polished m μ (coin b) where
  lid := g.lid b
  gleam _ a _ e _ t u := by
    have f := g.glint k e t u
    rw [answer_of f]; exact g.gleam r f a
  downwind _ h := by cases h

theorem glint_flag (e : i.panel = some P) (t : i.charge m x) {d}
    (f : flying (m.day d) b x) :
    Glint m b i P x :=
  have h := charged e t
  g.glint k e t
    ⟨g.first.valid b,h.2.1.ge,h.1,x,.inl rfl,d,.inr (.inr (flag_iff.mpr f))⟩

omit g k [Intake] [AxK.Theory] [GenericTheory] [Turned] [Iron] [Peaks]
  [PiecerAll] [Yard] [Grain] [Request] [Design] [Forecast] [Block] in
theorem seal_sign (a : aimed i) :
    ∃ P, i.panel = some P ∧ (P.top ↔ i = .upper) ∧
      ∀ z : K, (if i = .upper then 1 else -1) * z = aim P.top z := by
  rcases a with rfl|rfl
  · exact ⟨_,rfl,by decide,fun _ => one_mul _⟩
  · exact ⟨_,rfl,by decide,fun _ => neg_one_mul _⟩

theorem bill [ArcTheory] (r : RadialGlow m μ) : IrisBill m μ where
  polish h v := by
    obtain ⟨b,rfl⟩ := g.first.coin_exists h v; exact g.polished k r b
  formula := by
    intro i d b v c _ a _ x f sign hd hc hr t
    have w := g.day d
    have l : Band (m.day d) 42 c := ⟨(w.deep_iff b v).mp hd,hc,hr⟩
    obtain ⟨P,p,u,s⟩ := seal_sign a
    have e : Glint m b i P x := g.glint_flag k p t (d := d) ⟨c,l,rfl⟩
    unfold sign
    constructor
    · have h := (w.along x (g.booth e.here d)).1
      have h' : z (m.day d) b x = c 1 :=
        congrFun (w.pop b v l (by brace)).2.2 1
      rw [s,← h']
      exact (by brace : (0.41:K) ≤ 0.47).trans h
    intro y h _ z
    unfold f
    rw [s,g.first.token,answer_of e]
    refine ⟨?_,?_,?_⟩
    · exact Set.Icc_subset_Icc (by brace : (0.41:K) ≤ 0.47) (by brace)
        (w.along y (e.near g h d))
    · rw [w.bay,cape_h]
      rfl
    · rw [w.date]
      simp only [← u]
      rfl

end Report
end

/-! ## Polar depth at the opening -/

section
open Ultra ZoomCalc Stage Silo
open Room (Pin)
open Zinc (ep p gamma)
open scoped ZoomCalc.Fast

open Wallet
open Room.Polaris hiding rp Book
open AxK (srad shiftT)

/-! ## Slot marks on the two caps -/

variable [Zoom]

theorem all_le {x y x' y' : K} (t : LEstd x y) (a : x' ≤ x) (b : y ≤ y') :
    LEstd x' y' := by
  rintro ⟨_,c,u⟩
  exact t ⟨_,c,u.trans (sub_le_sub a b)⟩

theorem below {x y : K} (t : LEstd x y) (r : ℝ) (hr : 0 < r) :
    x ≤ y + K.real r :=
  (sub_le_iff_le_add'.mp (lt_of_not_ge fun e => t ⟨r,hr,e⟩).le)

theorem std {x y : K} (h : Blur x y) : LEstd x y := by
  rintro ⟨c,a,b⟩
  have z : 0 < K.real c := (map_zero _).symm.trans_lt (K.real_strictMono a)
  have t := High.abs_lt h (ExactPrice.real a.ne').low
  rw [abs_of_pos z] at t
  exact (b.trans (le_abs_self _)).not_gt t

theorem Blur.max {x y a b} (h : Blur x y) (g : Blur a b) :
    Blur (max x a) (max y b) := by

  unfold Blur
  rw [← sub_add_sub_cancel (Max.max x a) (Max.max x b)]
  apply High.add (g.max_left _)
  rw [max_comm x, max_comm y]
  exact h.max_left _

theorem Blur.add_right {x y} (h : Blur x y) (a : K) :
    Blur (x+a) (y+a) := by rw [Blur,add_sub_add_right_eq_sub]; exact h

variable [Request] [Design] [Forecast] [Block] [Grain] [Yard] [PiecerAll]
variable {y : Brochure} {dw : ℝ}

namespace Book
variable (g : Book y dw)
include g

theorem read_mark (b x) : markAt y .pole (slot b) x = val y b false (0,x) := by
  change (Wallet.silk .pole y (slot b) 0).val _ _ = _
  rw [g.silk]; rfl

theorem le_mark (b x) : val y b false (0,x) ≤ mark y .pole x :=
  le_mark_iff.mpr (.inr ⟨_,g.valid b,(g.read_mark b x).ge⟩)

theorem mark_le {x t} (h : ∀ b, val y b false (0,x) ≤ t) : mark y .pole x ≤ t := by
  refine mark_le_iff.mpr ⟨?_, ?_⟩
  · exact (by brace : (-75:K) ≤ -70).trans ((val_mem ..).1.trans (h false))
  · intro _ a; obtain ⟨b,rfl⟩ := g.slot_exists a
    exact (g.read_mark b x).le.trans (h b)

variable [Survey]

theorem beta (x) : (pier y).beta x = max (val y false false (0,x)) (val y true false (0,x)) + 50 := by
  refine congrArg (· + 50) (le_antisymm (g.mark_le ?_) (max_le (g.le_mark ..) (g.le_mark ..)))
  rintro (_|_)
  · exact le_max_left ..
  · exact le_max_right ..

theorem beta_lifts : Lifts (pier y).beta := by
  rw [funext g.beta]
  have h (b) : Lifts (fun x => val y b false (0,x)) :=
    (g.val_lifts ..).comp (.pair (.const 0) .id) (fun _ _ => trivial)
  exact ((h _).max (h _)).add (.const _)

theorem beta_echo {t} (h : inTime (y.nom 0) (y.nom 0) t) (x) :
    (pier y).beta (shiftT t x) = (pier y).beta x := by
  simp only [g.beta, g.val_echo _ _ h]

variable [AxK.Theory]

theorem beta_view {b x} (h : View y.hall b x) :
    (pier y).beta x = val y b false (0,x) + 50 := by
  refine congrArg (· + 50) (le_antisymm (g.mark_le ?_) (g.le_mark b x))
  intro b'
  rcases (val_mem y b' false (0,x)).1.eq_or_lt with t|t
  · exact t.ge.trans (val_mem ..).1
  have e := axial_uni (show 0 < axial b x by brace [g.axis h]) (g.has_val t).1.axis
  exact e ▸ le_rfl

variable [GenericTheory]

theorem beta_haze (a : y.slip.age = 0) (e : ∀ t, inTime (y.nom 0) (y.nom 0) t) :
    (pier y).Haze (s 301) (pier y).beta where
  lifts := g.beta_lifts
  shift _ t := by rw [g.beta_echo (e t)]; exact std (.refl _)
  fade {x x'} _ _ h r := by
    have cap : HighCap y.hall (s 301) (0,x') (0,x) :=
      ⟨high_prod_iff.mpr ⟨by change High _ (0-0:K); rw [sub_self]; exact .zero, h⟩, r⟩
    have l : y.slip.fee.pole ≤ s 301 := by rw [g.patterns.pole_first a]; price []
    rw [g.beta,g.beta]
    exact std (((g.val_movement _ _ (cap.mono l)).max (g.val_movement _ _ (cap.mono l))).add_right _)

end Book

/-! ## Pier slab -/

section
omit [Yard]
variable [Survey]

theorem band_span {r} (h : r ∈ (pier y).band) : |r - 0.116| ≤ 0.61 * ep := by
  have t : LEstd |r - 0.116| (0.605 * ep) := h
  refine (below t (Grain.ep/1000) (div_pos Grain.ep_pos (by norm_num))).trans ?_
  rw [map_div₀,map_ofNat]
  change 0.605 * ep + ep / 1000 ≤ _
  linarith only [ep_pos]

theorem slab_span {x} (h : x ∈ (pier y).slab) : |X y.hall x| ≤ 0.61 := by
  rw [X,abs_div,abs_of_pos ep_pos,div_le_iff₀ ep_pos]
  exact band_span h.1

theorem waist (y : Brochure) : |(pier y).j - 0.116| ≤ 0.01 * ep := by
  change |0.116 - p^10 - 0.116| ≤ _
  rw [sub_right_comm,sub_self,zero_sub,abs_neg]
  brace [ep_band] p_seed

theorem delta (y : Brochure) : (pier y).δ ≤ ep / 100 := by
  have t := ExactPrice.real (ne_of_gt (div_pos Grain.ep_pos (by norm_num : (0:ℝ)<100)))
  rw [map_div₀,map_ofNat] at t
  change ExactPrice 0 (ep/100) at t
  have h := (((ExactPrice.mon (s 301)).price.high (by price [])).abs_lt t.low).le
  rw [abs_of_pos (mon_pos _), abs_of_pos (div_pos ep_pos (by brace))] at h
  exact h

end

variable [Survey]

namespace Book
variable (g : Book y dw)
include g

theorem slab_cone {x} (h : x ∈ (pier y).slab) : sine x ≤ 0.41 := by
  have t : LEstd (u x) (0.4 * p) := h.2
  have r := g.thin.floor ((slab_span h).trans (by brace))
  rw [sine,max_eq_right r,div_le_iff₀ p_pos]
  refine (below t (Grain.p/1000) (div_pos Grain.pos (by norm_num))).trans ?_
  rw [map_div₀,map_ofNat]
  change 0.4 * p + p / 1000 ≤ _
  linarith only [p_pos]

theorem slab_view {b x} (h : x ∈ (pier y).slab) (t : 0 ≤ axial b x) :
    View y.hall b x :=
  ⟨(slab_span h).trans (by brace), (g.slab_cone h).trans (by brace), t⟩

variable [AxK.Theory]

theorem waist_rich {x} (h : x ∈ (pier y).slab)
    (c : |(pier y).R x - (pier y).j| ≤ (pier y).δ) :
    0.4 ≤ (pier y).beta x := by
  obtain ⟨b,t⟩ := axial_exists x
  rw [g.beta_view (g.slab_view h t)]
  have a : |X y.hall x| ≤ 0.49 := by
    rw [X,abs_div,abs_of_pos ep_pos,div_le_iff₀ ep_pos]
    refine (abs_sub_le _ (pier y).j _).trans ?_
    exact (add_le_add (c.trans (delta y)) (waist y)).trans (by linarith only [ep_pos])
  brace [g.rich false (0,x) t a ((g.slab_cone h).trans (by brace))]

theorem extent {x} (h : x ∈ (pier y).behind 0.32) :
    |y.hall.R x - 0.116| ≤ 0.604 * ep := by
  obtain ⟨b,t⟩ := axial_exists x
  have v := g.slab_view h.1 t
  have u := below h.2 1 one_pos
  rw [g.beta_view v,map_one] at u
  have a : 0 ≤ K.real 0.32 := (map_zero _).symm.trans_le (K.real_strictMono (by norm_num)).le
  have e : -70 < val y b false (0,x) := by brace [a,u]
  rw [← div_le_iff₀ ep_pos,← abs_of_pos ep_pos,← abs_div]
  exact (g.has_val e).2.trans (by brace)

/-- Monotonicity along an outgoing steep chord of the slab. -/
theorem out {b x x'} (h : x ∈ (pier y).slab) (h' : x' ∈ (pier y).slab)
    (t : 0 ≤ axial b x) (t' : 0 ≤ axial b x')
    (o : Pier.Outer (pier y).j (y.hall.R x) (y.hall.R x'))
    (e : steep (lens y.hall b x' - lens y.hall b x)) :
    (pier y).beta x' ≤ (pier y).beta x := by
  have v := g.slab_view h t
  have v' := g.slab_view h' t'
  have m {r s} (l : r ≤ s) : (r-0.116)/ep ≤ (s-0.116)/ep :=
    div_le_div_of_nonneg_right (sub_le_sub l le_rfl) ep_pos.le
  let x₀ := ((pier y).j - 0.116) / ep
  have a : |x₀| ≤ 0.01 := by
    rw [show |x₀| = _ from abs_div ..,abs_of_pos ep_pos,div_le_iff₀ ep_pos]; exact waist y
  obtain ⟨i,c,d⟩ : ∃ i, aim i x₀ ≤ aim i (X y.hall x) ∧
      aim i (X y.hall x) ≤ aim i (X y.hall x') := by
    rcases o with ⟨c,d⟩|⟨c,d⟩
    · exact ⟨true,m c,m d⟩
    · exact ⟨false,neg_le_neg (m c),neg_le_neg (m d)⟩
  rw [g.beta_view v,g.beta_view v']
  refine add_le_add (g.outward v v' e d ?_ ?_ false 0) le_rfl
  · brace [a,c,aim_abs i x₀]
  · exact g.clear v ((slab_span h).trans (by brace)) ((g.slab_cone h).trans (by brace))

end Book

/-! ## Radial slices -/

section
omit [Request] [Design] [Forecast] [Block] [PiecerAll] [Yard] [Survey]

/-- Locked direction data for a radial chord. -/
structure Fixed (h : Hall K) (b : Bool) (t : K) (q : KV 2) (x : KV 4) : Prop where
  floor : 2 ≤ srad x
  time : lens h b x 0 = K.sqrt 27 * t
  direction : (cape h b).gno x = q
  axial : axial b x = srad x * factor q

theorem orient (h : Hall K) (b x) : (cape h b).orient x = isom b x := by
  cases b
  · rfl
  · exact ext4 rfl rfl rfl rfl

omit [Grain] in
theorem axial_eq (b x) : axial b x = isom b x 3 := by
  cases b
  · exact one_mul _
  · exact neg_one_mul _

namespace Fixed
variable {h : Hall K} {b : Bool} {t : K} {q : KV 2} {x x' : KV 4}
variable (f : Fixed h b t q x)
include f

theorem coord₂ : lens h b x 2 = ((cape h b).p⁻¹ • q) 0 := by
  rw [lens,Bay.cap,f.direction]; rfl

theorem coord₃ : lens h b x 3 = ((cape h b).p⁻¹ • q) 1 := by
  rw [lens,Bay.cap,f.direction]; rfl

theorem coord (f' : Fixed h b t q x') :
    lens h b x 2 = lens h b x' 2 ∧ lens h b x 3 = lens h b x' 3 :=
  ⟨f.coord₂.trans f'.coord₂.symm, f.coord₃.trans f'.coord₃.symm⟩

theorem axis [Room.Polaris.Book] : 0 ≤ Green.axial b x := by
  rw [f.axial]
  exact mul_nonneg (by brace [f.floor]) (Room.Polaris.Book.factor_pos q).le

theorem steep [GenericTheory] (f' : Fixed h b t q x') :
    steep (lens h b x - lens h b x') := by
  obtain ⟨c,d⟩ := f.coord f'
  refine BigZ.size_vector_le (mul_nonneg (by brace) (abs_nonneg _)) ?_
  intro i
  rw [Pi.sub_apply, Pi.sub_apply]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> decide) with rfl|rfl|rfl|rfl
  · rw [f.time,f'.time,sub_self,abs_zero]; brace
  · exact le_mul_of_one_le_left (abs_nonneg _) (by brace)
  · rw [c,sub_self,abs_zero]; brace
  · rw [d,sub_self,abs_zero]; brace

variable [AxK.Theory]

theorem u_sq : u x ^ 2 = 1 - factor q ^ 2 := by
  have e : x 3 ^ 2 = srad x ^ 2 * factor q ^ 2 := by
    rw [← mul_pow, ← f.axial, ← sq_abs (Green.axial ..), axial_abs,sq_abs]
  rw [u,div_pow,div_eq_iff (by brace [f.floor]),sub_mul,one_mul,
    mul_comm (factor q ^ 2), ← e, AxK.srad_sq', add_sub_cancel_right]

theorem u_nonneg : 0 ≤ u x :=
  div_nonneg (AxK.cylrad_nonneg _) (by brace [f.floor])

theorem same_u (f' : Fixed h b t q x') : u x = u x' :=
  (sq_eq_sq₀ f.u_nonneg f'.u_nonneg).mp (f.u_sq.trans f'.u_sq.symm)

end Fixed

variable [Room.Polaris.Book]

theorem fixed (h : Hall K) (b t q) {r} (hr : 2 ≤ r) :
    Fixed h b t q (embed b (pt t q r)) ∧ srad (embed b (pt t q r)) = r := by
  have a : 0 < pt t q r 3 := (by brace : (0:K)<2).trans_le hr
  have s : srad (embed b (pt t q r)) = r := Room.Polaris.Book.srad_embed b a.le
  refine ⟨⟨hr.trans s.ge, ?_, ?_, ?_⟩,s⟩
  · change (cape h b).orient _ 0 = _
    rw [orient,embed,Room.Polaris.Book.isom_isom]
    rfl
  · have c := Room.Polaris.Book.coords_embed b a
    rw [Bay.gno,orient]
    funext i
    fin_cases i
    · exact congrFun c 1
    · exact congrFun c 2
  · rw [s,axial_eq,embed,Room.Polaris.Book.isom_isom, q_pt]
    change r * (factor q * 1) = _
    rw [mul_one]

end

namespace Book
variable [Room.Polaris.Book]
variable (g : Book y dw)
include g

theorem here (b t x) {r} (hr : r ∈ (pier y).band) :
    Fixed y.hall b t x ((pier y).here b t x r) ∧ (pier y).R ((pier y).here b t x r) = r := by
  have p : 0 ≤ r := by brace [band_span hr,ep_tiny]
  have u : 2 ≤ 3 + y.hall.s * r :=
    (by brace : (2:K) ≤ 3).trans (le_add_of_nonneg_right (mul_nonneg g.thin.spin.le p))
  obtain ⟨f,e⟩ := fixed y.hall b t x u
  refine ⟨f, ?_⟩
  change (srad (embed b (pt t x (3+y.hall.s*r))) - 3) / y.hall.s = _
  rw [e,add_sub_cancel_left,mul_div_cancel_left₀ _ g.thin.spin.ne']

variable [AxK.Theory] [GenericTheory]

theorem deep_ok (a : y.slip.age = 0) (e : ∀ t, inTime (y.nom 0) (y.nom 0) t) :
    (pier y).DepthOK (s 301) where
  beta := g.beta_haze a e
  extent := g.extent
  waist := g.waist_rich
  radial {_ _} _ l _ {b t x r r'} hr hr' o h := by
    obtain ⟨f,v⟩ := g.here b t x hr
    obtain ⟨f',v'⟩ := g.here b t x hr'
    have h' : (pier y).here b t x r' ∈ (pier y).slab :=
      ⟨by rw [v']; exact hr', by rw [← f.same_u f']; exact h.1.2⟩
    rw [← v, ← v'] at o
    exact ⟨h', all_le h.2 (g.out h.1 h' f.axis f'.axis o (f'.steep f))
      (K.real_strictMono l).le⟩

end Book

omit [Yard] [Grain] [Survey] [PiecerAll] [Block] in
theorem birth_shift {p : Province} (h : Birth p y)
    (g : ∀ x, AxK.ToricAt p.venue x) (t) :
    inTime (y.nom 0) (y.nom 0) t := by
  intro x b
  have a : 1 ≤ |x 3| := by brace [b]
  rw [shift,h.venue x (.inr a), h.venue (shiftT t x) (.inr a)]
  exact (g x).time t

end

section
open Ultra ZoomCalc Stage Silo
open Room (Pin)
open Zinc (ep p gamma)
open scoped ZoomCalc.Fast

section
variable [Request] [Design] [Forecast] [Block] [Grain] [Yard]

/-! ## Our assigned piece

This connects us with `Epoch`: we use its polar pens.
And now
we're in a position to put in the recipe realizing our sleeves
(including in raw variables, using the kit renderers for
the normalized label and the normal for a glimpse).
-/

def rawInk (p : Print) (b : Bool) (k : Kit ℝ) (x : V4 ℝ) : Ink ℝ :=
  ⟨stampRaw p.hall.s b x, k.locRaw x 1, k.normalRaw x⟩

def rawPiece (p : Print) (l : Ledger ℝ) (b : Bool) : Sleeve ℝ :=
  paint (payRaw p) (rawInk p b (Yard.kitRaw p l b))

def zoomPiece [Zoom] (p : Hy Print) (l : Ledger K) (b : Bool) : Sleeve K :=
  paint (pay (shadowCard p).hall (shadowCard p).year)
    (ink (shadowCard p).hall b (Yard.kitK p l b))

/-- Our polar contribution. -/
public def polar : Piecework where
  colors := {color}
  slots := slots
  slot _ := slot
  deckRaw p l _ := deckRaw p l
  deckK p l _ := deckK p l
  sleeveRaw p l n := rawPiece p l (capOf n)
  sleeveK p l n := zoomPiece p l (capOf n)

@[instance_reducible, expose]
public def issue : Show := ⟨polar⟩

variable [PiecerAll]

public class Written : Prop where
  piece : Piecer.piece .pole = polar

section
attribute [local instance] issue

public theorem written [Fit] : Written := ⟨Fit.eq⟩

end

variable [Written]

public theorem dressed : Dressed where
  colors := by rw [Written.piece]; rfl
  raw := by rw [Written.piece]; rfl
  zoom := by intro _; rw [Written.piece]; rfl

theorem layout : Layout where
  colors := by rw [Written.piece]; rfl
  slots_eq := by rw [Written.piece]; rfl
  addresses := by rw [Written.piece]; rfl

end

/-! ## Coordinates on the decoding region -/

section
open scoped VBrace
variable [Zoom] [Grain] {h : Hall K} {β : ℝ} {b : Bool} {x : V4 K}

theorem lens_one (h : Hall K) (b x) : lens h b x 1 = X h x :=
  cape_R h b x

variable [AxK.Theory]

theorem View.sine (hx : View h b x) (d : Thin h) :
    sine x = Zinc.u x := sine_eq (d.floor hx.span_one)

theorem View.site (hx : View h b x) (c : City h b β) (d : Thin h) :
    Site h b x := by
  apply c.site hx.axis
  · rw [R_eq, add_sub_cancel_left, abs_mul, abs_of_pos ep_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right (hx.span.trans (by brace)) ep_pos.le
  · rw [← hx.sine d]; exact hx.cone.trans (by brace)

theorem View.delta (hx : View h b x) (c : City h b β) (d : Thin h) :
    |a (lens h b x) - Green.sine x| ≤ 1e-6 := by
  rw [hx.sine d, abs_sub_comm]
  exact ((hx.site c d).incline c).trans (by brace p_seed)

theorem from_quay (c : City h b β) (d : Thin h) {q} (t : q ∈ quay) :
    let x := (cape h b).cart gloss q
    View h b x ∧ lens h b x = q := by
  have tq : q ∈ block := by rw [block, Set.mem_ofPred]; vbrace [t.1,t.2]
  intro x
  have e : lens h b x = q := c.roundtrip tq
  have span : |X h x| ≤ 0.91 := by rw [← lens_one h b, e]; exact t.1.trans (by brace)
  refine ⟨⟨span,?_,le_trans (by brace) (c.quay_site t).north⟩,e⟩
  have u : |Zinc.u x - a q| ≤ p := c.cart_u tq
  rw [sine_eq (d.floor (span.trans (by brace)))]
  brace [u,t.2] p_seed

end

/-! ## Recording a year

In particular: the raw sleeves really report what we expect
(due to our frame we don't even care about rendering the
normal, for example, except well within the region of validity
of the locator). And we cash the width, decoding and variation
results for our kinematic estimates in `Book`.
-/

section
open AxK (shiftT)
open Room.Zones (ray)
open ZoomCalc.Cart (size)

variable [Request] [Design] [Forecast] [Block] [Grain] [Yard]
variable [Zoom]

/-- Input receipts for the sleeve. -/
structure Record (y : Brochure) (dw β w : ℝ) : Prop extends Weight y dw where
  board (b) : OnBoard y b β w
  bulletin (b) : Bulletin y b w
  soaked (b) : ∃ u, Soaked y b u
  water (b) : Water y b
  literate : Literate y
  spin : Reads y.hall.s y.print.hall.s
  card : ∃ g, shadowCard y.print = ⟨y.hall,y.slip.toAlmanac,g⟩

namespace Record
variable {dw β w} {y : Brochure} (r : Record y dw β w)
include r

theorem city (b) : City y.hall b β := (r.board b).city

theorem thin : Thin y.hall := r.small.thin

theorem coords (b v) :
    Unpacked y b v β w (kit y b v) :=
  (r.board b).pack v

theorem jump_lifts (b v) : LiftsOn (pos y b v) berth := by
  obtain ⟨l,hl⟩ := r.literate
  exact ⟨_, fun _ h =>
    (r.bulletin b).reports (hl (.rep v)) |>.jump (berth_cabin h)⟩

theorem jump_hol [ArcTheory] (b v) {c} (hc : c ∈ berth) :
    HolAt (pos y b v) c := by
  obtain ⟨u,f⟩ := r.soaked b
  have a : HolAt (fun x => (kit y b x.1).jump x.2) (v,c) :=
    ⟨u,((r.water b).shower (f v c hc)).jump⟩
  exact a.comp (f := fun x => (v,x)) ((HolAt.const v).pair .id)

variable [AxK.Theory] {b : Bool} {x : V4 K}

theorem site (hx : View y.hall b x) : Site y.hall b x :=
  hx.site (r.city b) r.thin

theorem lab_hol (x : Pin) (hx : View y.hall b x.2) : HolAt (lab y b) x :=
  ⟨w, (r.bulletin b).hol x.1 (r.site hx)⟩

theorem lifts (b) : LiftsOn (z y b) {x | View y.hall b x.2} :=
  ((r.bulletin b).lifts.fst.apply 1).mono (fun _ => r.site)

theorem packet (b) : Packet (look y b) :=
  r.thin.packet b (z y b) (fun x => (kit y b x.1).normal x.2)
    ((r.lifts b).mono fun _ => view_of)
    ((r.bulletin b).lifts.snd.snd.mono fun _ t => r.site (view_of t))

theorem raw (b) {v} {l : Hy (Ledger ℝ)} (hl : (y.ledger v).Link l) :
    (copy y b v).Link (rawPiece y.print l b) := by
  apply paint_link r.link r.toWeight.bounds
  intro x x' hx
  have f := (r.bulletin b).reports hl
  exact
    ⟨r.thin.link b hx r.spin,
     fun t => (f.loc (r.site (view_of t)) hx).apply 1,
     fun t => f.normal (r.site (view_of t)) hx⟩

section
variable [PiecerAll] [Written]

omit [AxK.Theory] in
theorem silk (b) : Wallet.silk .pole y (slot b) = copy y b := by
  funext v
  rw [Wallet.silk, Written.piece]
  change zoomPiece _ _ (capOf (slot b)) = _
  obtain ⟨g,e⟩ := r.card
  rw [cap_slot,zoomPiece,e]
  rfl

theorem linked (b) {v} {l : Hy (Ledger ℝ)} (hl : (y.ledger v).Link l) :
    (copy y b v).Link ((Piecer.piece .pole).sleeveRaw y.print l (slot b)) := by
  rw [Written.piece]
  change (copy y b v).Link (rawPiece y.print l (capOf (slot b)))
  rw [cap_slot]
  exact r.raw b hl

end

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]

theorem echo (b x) {v v' t} (ht : inTime (y.nom v) (y.nom v') t) :
    Same (look y b (v',shiftT t x)) (look y b (v,x)) := by
  refine ⟨stamp_shift .., fun hx => ?_⟩
  change (stamp _ _ _).local at hx
  rw [stamp_shift] at hx
  have a := r.site (view_of hx)
  let dt := bitSign b * t
  have ed : bitSign b * dt = t := bitSign_twice ..
  have ht' : inTime (y.nom v) (y.nom v') (bitSign b * dt) := ed.symm ▸ ht
  have eq : x + tvec (bitSign b * dt) = shiftT t x := by
    rw [ed, shift4]; funext i; fin_cases i <;> rfl
  constructor
  · change (kit y b v').loc (shiftT t x) 1 = _
    rw [← eq, (r.board b).echo_loc ht' a.holds, shift4]; rfl
  · have e : ray (x + tvec (bitSign b * dt)) = ray x := by
      rw [eq, ray, ray, Room.Zones.radius, Room.Zones.radius,
        show (fun i : Fin 3 => shiftT t x i.succ) = fun i => x i.succ by
          funext i; fin_cases i <;> rfl]
    change (kit y b v').normal (shiftT t x) = (kit y b v).normal x
    rw [← eq]
    funext i
    unfold Kit.normal Kit.probe
    rw [e, (r.board b).echo_dif ht' a, (r.board b).echo_dif ht' a]

theorem jump (b v) {c} (z : |c 1| ≤ 0.6) (e : Kit.reach c ≤ 0.675^2) :
    View y.hall b (pos y b v c) ∧ lab y b (v,pos y b v c) = c := by
  have u := r.coords b v
  have t : c ∈ cabin :=
    berth_cabin (reach_berth (z.trans (by brace)) (e.trans (by brace)))
  have s : Site y.hall b (pos y b v c) :=
    u.jump_site (z.trans (by brace)) (e.trans (by brace))
  have j : (kit y b v).loc (pos y b v c) = c := u.loc_jump t
  have span : |X y.hall (pos y b v c)| ≤ 0.91 := by
    have d := u.loc_one s
    rw [j,cape_R] at d
    unfold X; brace [z,d]
  refine ⟨⟨span, ?_, le_trans (by brace) s.north⟩,j⟩
  have d := u.loc_reach s
  rw [j] at d
  rw [sine_eq (r.thin.floor (span.trans (by brace)))]
  brace [e,d]

theorem book [PiecerAll] [Written] : Book y dw where
  toLayout := layout
  toWeight := r.toWeight
  board b := ⟨_,_,r.board b⟩
  first _ := lens_one ..
  cone h := h.delta (r.city _) r.thin
  cart h := (r.site h).cart (r.city _)
  from_quay b {_} h := from_quay (r.city b) r.thin h
  loc x h := (r.coords _ x.1).jump_loc (r.site h)
  inside x h := (r.coords _ x.1).loc_berth (r.site h)
  slab {b} x h := by
    rw [← lens_one _ b]
    exact ((r.coords b x.1).loc_one (r.site h)).trans (by brace)
  reach {b} x h := by
    rw [h.sine r.thin]
    exact ((r.coords b x.1).loc_reach (r.site h)).trans (by brace)
  jump := r.jump
  start b v l h := by
    rw [pos, (r.coords b v).jump, (r.bulletin b).foot v l h]
    exact ⟨(fire_withLast ..).symm ▸ h, by rw [last_withLast]; brace⟩
  jump_lifts := r.jump_lifts
  jump_hol := r.jump_hol
  lab_hol := r.lab_hol
  lifts := r.lifts
  echo := r.echo
  packet := r.packet
  silk := r.silk
  linked := r.linked
  high {b x x' t} h h' _ a := by
    have coin : Price 0 (y.hall.d ^ s 610) :=
      Price.one.of_le (pow_nonneg r.small.pos.le _) (pow_le_one₀ r.small.pos.le r.small.one)
    exact ((r.board b).loc_high coin (r.site h') (r.site h) a.pin.fst a.pin.snd a.radial).apply 1
  sec v h h' := ((r.coords _ v).loc_sub_one (r.site h) (r.site h')).trans
    (mul_le_mul_of_nonneg_right (by brace) (Cart.size_nonneg _))
  dif x h τ := by
    dsimp only
    rw [locator_dif (r.lab_hol x h)]
    exact ((r.coords _ x.1).loc_dif_one (r.site h) τ).trans
      (mul_le_mul_of_nonneg_right (by brace) (Cart.size_nonneg _))
  probe {b} x h := by
    have u := (r.coords _ x.1).probe (r.site h)
    rw [locator_dif (r.lab_hol x h)]
    change y.hall.s * ep * (kit y b x.1).probe x.2 ∈ _
    rw [mul_comm]
    have hpos := mul_pos r.thin.spin ep_pos
    exact ⟨le_trans (by brace) ((div_le_iff₀ hpos).mp u.1),
      ((le_div_iff₀ hpos).mp u.2).trans (by brace)⟩
  normal x h := ((r.coords _ x.1).normal (r.site h)).trans
    (r.small.spin.2.trans (r.small.tiny.trans (by brace p_seed)))

end Record
end

/-! ## First contracts in an era -/

variable [Request] [Design] [Forecast] [Block] [Grain] [Yard]
variable [Margin] [ExtraSmall]
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista]
  [T.Bridge.Outlook] [Bell] [Geod.RoundTheory] [Rider] [Province.Trust]
variable [Cash] [Intake] [Cellar] [Boiler] [Route]

variable [AlmanacTables] [Zoom] [Desk] [Calendar]

variable {p' : Province}

theorem record (hp : p'.OK) {a : Stagebill} (ha : a.OK p') :
    Record a.b Calendar.dw spin (base a) where
  toWeight := weight hp ha
  board := Cellar.board hp ha
  bulletin := Route.bulletin hp ha
  soaked b := ⟨_,Boiler.soaked hp ha b⟩
  water := Boiler.water hp ha
  literate := ha.literate
  spin := ha.edition.link.s
  card := ⟨p'.venue,by rw [ha.hall]; exact Event.card ha⟩

variable [AxK.Theory] [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
variable [PiecerAll] [Written]

theorem book (hp : p'.OK) {a : Stagebill} (ha : a.OK p') :
    Book a.b Calendar.dw :=
  (record hp ha).book

theorem report (hp : p'.OK) {e : Ensemble} (he : e.OK p') : Report e.coupon where
  stack := stack hp he
  day d := by
    cases d
    · exact book hp he.y
    · exact book hp he.z
  change {b} x h := by
    have y := record hp he.y
    have z := record hp he.z
    apply y.toWeight.epoch
    have t := (Cellar.year hp he b).loc_price (y.board b) (z.board b)
      (he.z.hall.trans he.y.hall.symm) x.1 (y.site h)
    exact t.apply 1

omit [AlmanacTables] [Zoom] [Desk] [Calendar]

/-- Contract for basic control of the scores. -/
public theorem key : Wallet.PoleKey where
  well hp ha _ h := (book hp ha).well h

/-- Clearance even before collecting wall moat reports. -/
public theorem escrow [Peaks] [Zinc.Iron] [Turned] : Escrow where
  clear hp he _ h r u f := by
    apply (report hp he).escrow h r u
    rw [← he.y.hall] at f
    exact f

end

section
open Ultra ZoomCalc Stage Silo
open Room (Pin)
open Zinc (ep p gamma)
open scoped ZoomCalc.Fast

open Zinc

/-! ## Paying the acquisition tests

We pay the pole funds: course verification,
wall/pole contacts, and separation from other layers.
Then we can discharge the silvering criteria:
here we can use the full acquisition result.
-/

section
variable [Request] [Design] [Forecast] [Block] [Grain] [Yard]
  [PiecerAll] [Peaks] [Iron]
variable [Zoom] [AxK.Theory]

/-- Localization of non-wall earlier sleeves puts them out of range. -/
theorem Report.exchange {m} (g : Report m)
    (L : ∀ r, r ≠ .pole → r ≠ .wall → Zinc.Local m r) :
    Exchange m := by
  have out {x b} (t : View m.y.hall b x) (r : Role)
      (rp : r ≠ .pole) (rw : r ≠ .wall) : ¬ r.region m.y.hall x := by
    intro h
    have a : 2.95 ≤ |x 3| := by rw [← axial_abs b]; brace [g.first.axis t]
    cases r
    case rim => exact (not_le.mpr (by brace [R_mem t.span_one])) h
    case fly => exact not_le.mpr (g.first.small.level t.span_one (by price [])) h
    case arc => exact (not_le.mpr (by brace [R_mem t.span_one])) h.2
    case wall => exact rw rfl
    case pole => exact rp rfl
    all_goals exact h.2.2 a
  constructor
  · intro _ _ _ t h
    by_contra! n
    exact out t _ n.1 n.2 ((L _ n.1 n.2).due rfl h)
  · intro _ _ _ t v h
    by_contra! n
    exact out t _ n.1 n.2 ((L _ n.1 n.2).score rfl v h)

end

section
variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider]
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

omit [Aperture] [Vista] [Bell] [Rider] [AlmanacTables] in
theorem day (e : Ensemble) (d) : e.coupon.day d = (e.day d).b := by cases d <;> rfl

variable [Yard] [PiecerAll] [Paint]

theorem decks {p' : Province} (hp : p'.OK) {e : Ensemble}
    (he : e.OK p') (d) : OnDeck (e.coupon.day d) := by
  rw [day]; exact Paint.single hp (he.day d)

end

section

variable [Request] [Design] [Forecast] [Block] [Grain] [Yard]
variable [Margin] [ExtraSmall]
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista]
  [T.Bridge.Outlook] [Bell] [Geod.RoundTheory] [Rider] [Province.Trust]
variable [Cash] [Intake] [Cellar] [Boiler] [Route]
variable [AxK.Theory] [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
variable [PiecerAll] [Written]

variable [Peaks] [Iron] [RimSide] [FlySide] [ArcSide] [BridgeSide] [MateSide]
variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {p' : Province} {e : Ensemble}

theorem exchange (hp : p'.OK) (he : e.OK p') : Exchange e.coupon := by
  refine (report hp he).exchange ?_
  intro r rp rw
  cases r
  case rim => exact RimSide.position hp he
  case fly => exact FlySide.position hp he
  case arc => exact ArcSide.position hp he
  case bridge => exact BridgeSide.position hp he
  case mate => exact MateSide.position hp he
  case wall => exact (rw rfl).elim
  case pole => exact (rp rfl).elim

variable [Paint] [Turned] [Wall.TrenchDeed]

omit [AlmanacTables] [Zoom] [Desk] [Calendar]

public theorem funds [WallFunds] [Peaks.OK] : PoleFunds where
  funds hp he := by
    have g := report hp he
    have k := Wall.TrenchDeed.moat hp he
    exact g.fund k (exchange hp he) (Route.erosion hp he) (WallFunds.funds hp he)
      (g.hops k (decks hp he))

public theorem silver [Loom] [Bank] [Facia] [Lock] : PoleSilver where
  refines := by
    intro _ _ _ _ _ e f _ _ _ _ hp he hf hs
    have same (d) : (e.day d).b.toTicket = (f.day d).b.toTicket := by
      rw [← day, ← day]; exact hs.ticket d
    apply Match.test
    exact {
      toReport := report hp he
      exchange := exchange hp he
      erosion := Route.erosion hp he
      moats := Wall.TrenchDeed.moat hp he
      level := hs.level
      glaze := (Bank.gold hp he).silverGlaze (Lock.frame hp he.y) hs
      mirror := hs
      also := report hp hf
      deck := decks hp he
      deck' := decks hp hf
      pair := fun d => by rw [day,day]; exact Paint.pair hp (he.day d) (hf.day d) (same d)
      read := fun d b => by
        rw [day,day]
        exact Route.arm hp (he.day d) (hf.day d) (same d) b _ _
          (Wall.TrenchDeed.recover hp (he.day d) (hf.day d) (same d) _ _) }

end

variable [Request] [Design] [Forecast] [Block] [Grain] [Yard]
variable [Margin] [ExtraSmall]
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista]
  [T.Bridge.Outlook] [Bell] [Geod.RoundTheory] [Rider] [Province.Trust]
variable [Cash] [Intake] [Cellar] [Boiler] [Route]
variable [AxK.Theory] [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
variable [PiecerAll] [Written]

/-! ## Layout and radius lock -/

section
variable [Iron] [Turned]

public theorem port : Gulf.PolePort where
  docks hp he d _ v r := by
    have g := report hp he
    obtain ⟨b,rfl⟩ := g.first.coin_exists r v
    exact ⟨fun t _ _ => g.layout t _,fun _ h _ _ _ => (g.blur h b d false).at_least⟩

public theorem hail [Peaks] : Wallet.PoleHail where
  hail hp he _ r v := by
    have g := report hp he
    obtain ⟨b,rfl⟩ := g.first.coin_exists r v
    refine ⟨fun _ w _ _ ha _ ht => g.caplock w.step ht ha.1, ?_⟩
    rintro _ ⟨_,t⟩; exact g.narrow t.symm

end

/-- Overlap criteria at polar rank. -/
public theorem paid [Paint] [Film] [Peaks] [Iron] [Wall.TrenchDeed] [Loom] [Bank] :
    Jetty.PolePaid where
  paid := by
    intro _ _ _ _ p' s hp hs
    have h : s.b.hall.h ≤ 1 := by
      rw [hs.hall,hp.depot.h_eq,← season.zero]
      exact season.anti (by price [])
    have t : s.b.hall.h.sqrt ≤ 1 := by brace [h]
    have e := Stagebill.OK.solo hs
    have g := report hp e
    refine ⟨?_,fun k => ((by decide : ¬ Role.pole.rank ≤ 8) k).elim⟩
    refine (g.permit (Wall.TrenchDeed.moat hp e) (Bank.gold hp e) t
      (Paint.single hp hs) ?_ g.first.speed).pass
    let A : Take := ⟨.pole,color,.full,false,s.b⟩
    have f : A.Valid p' := by
      refine ⟨?_,_,_,hs⟩
      change color ∈ (Piecer.piece .pole).colors
      rw [Paint.colors,Finset.mem_singleton]
    intro v b _
    exact (((Film.clean hp f).solo.fit.broad b).groom v).aperture.light

/-- The opening pier. -/
public theorem depth [Survey] [Room.Polaris.Book] : Deep where
  depth hp ha h := (book hp ha).deep_ok h.age (birth_shift h hp.depot.toric)

/-- Glimpse checks, including the polar formula test at exposed poses. -/
public theorem iris [Peaks] [Iron] [Turned] [Wall.TrenchDeed] : Iris where
  frame hp he := by
    have g := report hp he
    refine g.bill (Wall.TrenchDeed.moat hp he) (g.radialGlow ?_ (Boiler.reservoir hp he) _)
    intro d
    rw [day]; exact Boiler.water hp (he.day d)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Pole.Green.issue
  SmoothBranching.ADS.Ext.Relay.Pole.Green.written
  SmoothBranching.ADS.Ext.Relay.Pole.Green.dressed
  SmoothBranching.ADS.Ext.Relay.Pole.Green.key
  SmoothBranching.ADS.Ext.Relay.Pole.Green.escrow
  SmoothBranching.ADS.Ext.Relay.Pole.Green.funds
  SmoothBranching.ADS.Ext.Relay.Pole.Green.silver
  SmoothBranching.ADS.Ext.Relay.Pole.Green.port
  SmoothBranching.ADS.Ext.Relay.Pole.Green.hail
  SmoothBranching.ADS.Ext.Relay.Pole.Green.paid
  SmoothBranching.ADS.Ext.Relay.Pole.Green.depth
  SmoothBranching.ADS.Ext.Relay.Pole.Green.iris

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Green
