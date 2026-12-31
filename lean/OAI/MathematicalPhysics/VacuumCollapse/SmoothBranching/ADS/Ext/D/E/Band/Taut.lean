module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Stiff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Act
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.PinTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc

/-!
# Stiffness and radial estimates

ADS dann, F.D. The rigidity argument with slack works on any
admissible sector: boundary and flux recovery use the same sector.
At the price level we can work with strict gains rather than
small proportionality constants.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Place Engine

namespace Pin
open scoped ZoomCalc.ZMove

variable [Zoom]

/-! ## Linear Bianchi, with slack -/

private theorem div_swap {g g' Q : MF} {x : K4} {r s : ℝ}
    (h : Price r (Raw.gamma g x - Raw.gamma g' x))
    (k : Price s (Q x)) :
    Price (r+s) (Raw.div g Q x - Raw.div g' Q x) := by
  intro i
  unfold Raw.div EE.Spot.divDen
  simp only [Pi.sub_apply, EE.divDen, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← sub_mul]
  unfold Raw.gamma at h
  exact Price.sum fun a _ => Price.sum fun b _ => (h i a b).mul (k a b)

section
variable [RawTheory] [Cal.ZoomTheory] {U : Set K4} {w p r : ℝ} {Λ : KC} {g Q d : MF}

/-- Approximate linear constraint in an exact vacuum. The slack
takes a Bianchi derivative as though it were the Einstein density
itself. -/
private theorem linear_constraint
    (patch : ∀ x ∈ U, Raw.Patch w g x)
    (wide : ∀ x ∈ U, disc w x ⊆ U)
    (vac : Set.EqOn (Raw.E Λ g) 0 U) (ll : Price (-w) Λ)
    (dreg : UniformZ w d) (dsymm : ∀ x, (d x).IsSymm)
    (qreg : UniformZ w Q)
    (small : Raw.PriceOn U p (Raw.L Λ g d + Q))
    (paid : Price r d) :
    Raw.PriceOn U (p - 10000*w) (Raw.div g Q) := by
  intro x hx
  have nn := (patch x hx).nonneg
  let t := max (100*w - r) (p + 20000*w - min r p - r) + 1
  let T := (KC.ofK (mon t))
  have ht : 100*w < t+r := by
    unfold t; linarith only [le_max_left (100*w - r) (p + 20000*w - min r p - r)]
  have ht' : p + 20000*w - min r p - r ≤ t := by
    unfold t; exact (le_max_right ..).trans (le_add_of_nonneg_right zero_le_one)
  have ho : ExactPrice t T := .ofK (.mon t)
  let Y := (-T) • d
  have hu : ∀ z, Hol Y (disc w z) := by
    intro z
    unfold Y
    intro f hf fm
    zmove [dreg.hol z hf fm]
  have he : Price (t+r) Y := ho.price.neg.smul paid
  have pp := patch x hx
  have new : Raw.Patch w (g+Y) x :=
    Raw.patch_add pp (hu x) (fun z _ => (dsymm z).smul (-T)) (fun z _ => he z) ht
  have approx : Raw.PriceOn (disc w x) (t+p) (T • Q - Raw.E Λ (g+Y)) := by
    intro z hz
    have dU := wide x hx hz
    have py : Raw.PriceOn (disc w z) (t+r) Y := fun y _ => he y
    have a := Raw.E_sub_sub (patch z dU) (patch z dU) ll (hu z)
      (Y' := 0) (Hol.const _) py (fun _ _ => Price.zero) ht
      (by rw [sub_self]; exact fun _ _ => Price.zero) (p := t+r) (by rwa [sub_zero])
    have k : Raw.L Λ g Y z = -T • Raw.L Λ g d z :=
      (EE.Spot.linDensity_linear ..).smul _ (Cal.niceM_zoom.mpr ⟨_, dreg.hol z⟩)
    rw [add_zero, sub_self, sub_zero, vac dU, Pi.zero_apply, sub_zero, sub_zero,
      k, neg_smul] at a
    have b := ho.price.smul (small z dU)
    rw [Pi.add_apply, smul_add] at b
    rw [Pi.sub_apply, Pi.smul_apply]
    rw [sub_neg_eq_add, add_comm (Raw.E Λ _ z)] at a
    simpa only [add_sub_add_left_eq_sub] using b.sub (a.mono (by zprice [ht', nn]))
  have a := Raw.div_of_error new (by intro f hf fm; zmove [qreg.hol x hf fm]) approx
  have k : Raw.div (g+Y) (T • Q) x = T • Raw.div (g+Y) Q x :=
    (EE.Spot.divDen_linear _).smul _ (Cal.niceM_zoom.mpr ⟨_, qreg.hol x⟩)
  rw [k] at a
  have rough : Price (min r p - 10000*w) (Q x) := by
    have k := small x hx
    rw [Pi.add_apply] at k
    zprice [Raw.L_price pp ll (dreg.hol x) (fun z _ => paid z), k, nn]
  have close : Raw.PriceOn (disc w x) (t+r) (g+Y-g) := by
    rw [add_sub_cancel_left]
    exact fun z _ => he z
  zprice [a, ho, div_swap (Raw.gamma_sub new pp close) rough, ht', nn]

end

theorem L_replace [Cal.ZoomTheory] {g g' : MF} {x}
    (h : HolAt g x) (e : g =ᶠ[nhdsZ x] g') (Λ d) :
    Raw.L Λ g d x = Raw.L Λ g' d x := by
  have hx := mem_of_mem_nhdsZ e
  change g x = g' x at hx
  have n := Cal.niceM_zoom.mpr h
  unfold Raw.L EE.Spot.linDensity Raw.vol
  rw [hx, EE.Spot.dm_congr n e, EE.Spot.ddm_congr n e]

/-! ## Iterated normals -/

section
variable [ArcTheory] (w : Wedge) {x} {d g : MF}

private theorem N_hol {D} (wd : WideZ D) (hn : Hol w.n D) (h : Hol d D) :
    Hol (w.N d) D := by
  intro f hf fm
  exact h.arc_difZ wd hf (hn hf fm) fm

private theorem N_holAt (hn : HolAt w.n x) (h : HolAt d x) :
    HolAt (w.N d) x := by
  obtain ⟨p, hp⟩ := hn
  obtain ⟨q, hq⟩ := h
  exact ⟨_, N_hol w (.disc (max p q) x)
    (hp.mono (disc_anti (le_max_left ..))) (hq.mono (disc_anti (le_max_right ..)))⟩

private theorem N2_sub (hn : HolAt w.n x) (hd : HolAt d x) (hg : HolAt g x) :
    w.N (w.N (d - g)) x = w.N (w.N d) x - w.N (w.N g) x := by
  exact (difZ_congr ((hd.eventually.and hg.eventually).mono
    fun _ h => h.1.difZ_sub h.2 (w.n _)) (w.n x)).trans
      ((N_holAt w hn hd).difZ_sub (N_holAt w hn hg) _)

private theorem N2_add (hn : HolAt w.n x) (hd : HolAt d x) (hg : HolAt g x) :
    w.N (w.N (d + g)) x = w.N (w.N d) x + w.N (w.N g) x := by
  exact (difZ_congr ((hd.eventually.and hg.eventually).mono
    fun _ h => h.1.difZ_add h.2 (w.n _)) (w.n x)).trans
      ((N_holAt w hn hd).difZ_add (N_holAt w hn hg) _)

variable [RawTheory] [IntegrationTheory]

private theorem N2_mean (hn : HolAt w.n x)
    {d : K → MF} {r} (h : UniformZ r (Function.uncurry d)) :
    w.N (w.N (fun y => fourierCoeffZ (fun t => d t y) 0)) x =
      ∫ᶻ t, w.N (w.N (d t)) x ∂unitZ := by
  obtain ⟨p, hp⟩ := hn
  let D := disc (max p r) x
  have near {y} (hy : y ∈ D) : NearZ y D := ⟨_, (disc_eq hy).subset⟩
  have m (t : K) (_ : t ∈ unitZ.set) : Hol (d t) D :=
    ((h.freeze t).hol x).mono (disc_anti (le_max_right ..))
  have i (y) (_ : y ∈ D) : IntegrableZ (fun t => d t y) unitZ := by
    have : Lifts (fun t => Function.uncurry d (t,y)) := by zmove [h.lifts]; exact fun _ _ => trivial
    exact this.integrableZ _
  simp only [fourierCoeffZ_zero_index]
  refine (difZ_congr ?_ _).trans (hasDifZ_integralZ_hol (f := fun y t => w.N (d t) y)
    (fun t ht => N_hol w (.disc ..) (hp.mono (disc_anti (le_max_left ..))) (m t ht))
    (fun y hy => integrableZ_difZ_hol m i (near hy) _) (near (mem_disc_self ..)) (w.n x)).difZ
  exact ⟨_, fun _ hy => (hasDifZ_integralZ_hol m i (near hy) _).difZ⟩
end

/-! ## Sectors and their depth range -/

variable [Request] [Design] [Forecast] {b : Book} {a : Atlas b}

theorem bay_fund {L α} (lo : floor b ≤ L) (hi : 550 ≤ α) : bay a L α ⊆ fund a :=
  fun _ hx => ⟨hx.1.trans_left lo, hx.2.1, hx.2.2.mono b.yr.nextScale.Δ_pos.le hi⟩

theorem twin_gap (h : Shelter a) : Gap b (2*floor b) (a.depth (-1)) := by
  rw [floor_near, ←mul_assoc, show 2 * K.real 1e-32 = K.real (2*1e-32) by rw [map_mul, map_ofNat]]
  simpa only [map_neg, map_one] using h.near_day (s := 2*1e-32)
    (by norm_num) (t := -1) (by linarith)

theorem base_gap (a : Atlas b) : Gap b (home a).l (floor b) := by
  rw [floor_near]
  exact near_gap b (by norm_num) (by norm_num)

theorem top_gap (h : Shelter a) : Gap b (a.depth (-1)) (home a).u := by
  simpa only [map_neg, map_one, map_ofNat] using!
    h.day_gap (t := -1) (t' := -3) (by linarith) (by norm_num)

theorem mark_home (h : Shelter a) {x} (hx : x ∈ (home a).zone) :
    Mark b (b.ann.level x) :=
  span (base_gap a).left (top_gap h).right hx.1 hx.2

theorem fund_home (h : Shelter a) : fund a ⊆ (home a).zone :=
  fun _ hx => ⟨hx.1.trans_left (base_gap a).lt.le, hx.2.1.trans_right (top_gap h).lt.le⟩

theorem bay_sector (h : Shelter a) (T : ℝ) {B L α}
    (bb : 0 ≤ B) (ll : L ∈ Set.Icc (floor b) (2*floor b)) (hi : 550 ≤ α) :
    (window a T B).Sector L (a.depth (-1)) (bay a L α) where
  order := ⟨(base_gap a).lt.le.trans ll.1, ll.2.trans (twin_gap h).lt.le, (top_gap h).lt.le⟩
  subset := (bay_fund ll.1 hi).trans (fund_home h)
  aperture := by
    refine ⟨{y | b.dial.Ap b.ann α y}, ?_, ?_⟩
    · intro _ _ y hy z hz
      change High (b.d+B) (z-y) at hz
      exact (ap_move (hz.price.mono (by linarith only [bb, d_pos b]))).mp hy
    · intro p hp
      rw [show (window a T B).b = b.ann from rfl]
      unfold bay
      rw [Set.mem_ofPred, Door.level_chart h.regular hp, Dial.admit_pocket h.regular hp]
      rfl

theorem home_wide (h : Shelter a) : WideZ (home a).zone :=
  ⟨_, fun _ hx _ hy =>
    ⟨h.lower_width (base_gap a).left.cost.low hx.1 hy,
     h.upper_width (top_gap h).right.cost.low hx.2 hy⟩⟩

end Pin

open Pin

variable [Request] [Design] [Forecast] [E.Size] [Socket] [Zoom]
variable {b : Book} (o : Office b) (e : Age)

abbrev climate (b : Book) (e : Age) := G.Wx.day b.yr (b.dayT e.t) (b.dayX e.t)

abbrev LocalDay (b : Book) (e : Age) := Weather b (b.dayT e.t) (b.dayX e.t)

/-- Application assumptions for a day. -/
structure Radial : Prop where
  shelter : Shelter o.a
  oracle : o.oracle.Valid
  lesson : Lesson o.a (b.dayT e.t) (b.dayX e.t)
  dayX : 0 ≤ b.dayX e.t
  met {d} : (o.hearth e).Met d ↔
    UniformZ o.oracle.w (Function.uncurry d) ∧ G.Wx.Test b.ann (climate b e) d
  width : o.oracle.w = b.d * c 13.55
  lambda : Price (-(b.d/10000)) o.oracle.Λ
  venue (a) : Set.EqOn (o.oracle.venue a) (backdrop b) (home o.a).zone
  vac (a) : Set.EqOn (Raw.E o.oracle.Λ (o.oracle.venue a)) 0 (home o.a).zone

namespace Radial
variable {o} {e} (h : Radial o e)
include h

theorem cheap : 100 * b.d ≤ o.oracle.w := by
  rw [h.width]
  eprice [b.yr.pos]

theorem weather [RawTheory] {d} (hd : Tagged o e d) (a) : LocalDay b e (d a) where
  lift := ((h.met.mp hd.1).1.freeze a).lifts
  test := fun _ hs _ _ p =>
    (h.met.mp hd.1).2 hs ⟨.const a, p.arc, p.zone, p.move⟩
  symm := hd.2 a

theorem lin [Cal.ZoomTheory] {x} (hx : x ∈ (home o.a).zone) (a d) :
    Raw.L o.oracle.Λ (o.oracle.venue a) d x =
      Raw.L o.oracle.Λ (backdrop b) d x := by
  obtain ⟨_, k⟩ := home_wide h.shelter
  exact L_replace ⟨_, (h.oracle.patch a x).hol⟩
    ⟨_, fun _ hy => h.venue a (k x hx hy)⟩ _ _

end Radial

def shore (a : Atlas b) (U : Set K4) := {x ∈ U | b.ann.level x = a.depth (-1)}

abbrev FundSector (U) :=
  Sectorial (b.dayT e.t) (b.dayX e.t) o.a U (shore o.a U)

namespace Radial
variable {o} {e} (h : Radial o e)
include h

theorem sector {L α} (lo : L ∈ Set.Icc (floor b) (2*floor b)) (hi : 550 ≤ α) :
    ∃ boxes, FundSector o e (bay o.a L α) boxes :=
  h.lesson.sector (bay_sector h.shelter _ h.dayX lo hi)

theorem fund_sector : ∃ boxes, FundSector o e (fund o.a) boxes :=
  h.sector ⟨le_rfl, by linarith only [(floor_mark b).pos]⟩ le_rfl

theorem normal_iff [SW.Theory] {x} (hx : x ∈ fund o.a) (d) :
    Normal o.a d x ↔
      ((frame o.a).ful x).pin ((frame o.a).N ((frame o.a).N d) x) =
        (frame o.a).N ((frame o.a).N d) x := by
  obtain ⟨_, s⟩ := h.fund_sector
  let w := frame o.a
  change _ ↔ (w.ful x).pin (w.N (w.N d) x) = w.N (w.N d) x
  refine ⟨fun t => Fulcrum.pin_slice t, fun t => ?_⟩
  have m := Fulcrum.slice_pin (b := w.ful x) (s.calm _ h.lambda x hx).gauge (w.N (w.N d) x)
  rw [t] at m
  exact m

private theorem hol_n {x} (hx : x ∈ fund o.a) : HolAt (frame o.a).n x := by
  obtain ⟨_, s⟩ := h.fund_sector
  exact s.good.holAt s.good.n hx

variable [Cal.ZoomTheory] [RawTheory] {U boxes} (s : FundSector o e U boxes)

include s

/-- Slack control of a divergence. -/
private theorem constraint {d Q p} (sub : U ⊆ fund o.a)
    (hd : Tagged o e d) (hq : (o.hearth e).Met Q) (bd : ∃ r, Price r d)
    (supp : ∀ a x, x ∉ U → Q a x = 0) (a)
    (res : Raw.PriceOn U p (Raw.L o.oracle.Λ (o.oracle.venue a) (d a) + Q a)) :
    Price (p - 10000*o.oracle.w) (Raw.div (o.oracle.venue a) (Q a)) := by
  have wide (x) (hx : x ∈ U) : disc o.oracle.w x ⊆ U :=
    (disc_anti (show 1.01*(2*b.d) ≤ o.oracle.w by zprice [h.cheap, d_pos b])).trans (s.good.wide hx)
  obtain ⟨_, low⟩ := bd
  have qr := (h.met.mp hq).1.freeze a
  intro x
  by_cases hx : x ∈ U
  · exact linear_constraint (fun x _ => h.oracle.patch a x) wide
      ((h.vac a).mono (sub.trans (fund_home h.shelter))) h.oracle.lambda
      ((h.met.mp hd.1).1.freeze a) (hd.2 a) qr res (low a) x hx
  · have eq : Q a =ᶠ[nhdsZ x] 0 :=
      ⟨o.oracle.w, fun y hy => supp _ _ (fun yU => hx (wide _ yU (High.sub_symm hy)))⟩
    have lin := EE.Spot.divDen_linear (o.oracle.venue a)
    have k : Raw.div (o.oracle.venue a) (Q a) x = 0 :=
      (lin.congr (Cal.niceM_zoom.mpr ⟨_, qr.hol x⟩) eq).trans (lin.zero x)
    rw [k]
    exact Price.zero

variable [ArcTheory] [IntegrationTheory] [TransferTheory] [FilterTheory] [SW.Theory]

omit [Cal.ZoomTheory] [RawTheory] [ArcTheory] [IntegrationTheory] [TransferTheory]
  [FilterTheory] [SW.Theory] in
private theorem shore_tail
    {x} (hx : x ∈ shore o.a U) :
    ∀ᶠ y in nhdsZ x, y ∈ U ∧ ¬ edge o.a y := by
  refine ⟨_, fun y hy => ⟨s.good.wide hx.1 hy, fun k => ?_⟩⟩
  have m : Shelter.radius b ≤ 1.01*(2*b.d) :=
    h.shelter.radius_bound.trans (by linarith only [d_pos b])
  have n := h.shelter.edge_width k (disc_anti m (High.sub_symm hy))
  exact h.shelter.edge_fund.separate (hx.2 ▸ (n : Fuzzy _ _))

private theorem rigidity {p : ℝ} {d g} (sub : U ⊆ fund o.a) (a)
    (hd : Tagged o e d) (hg : Tagged o e g) (pg : Price p (g a))
    (bd : ∃ r, Price r d)
    (pin : ∀ x ∈ U, Normal o.a (d a - g a) x)
    (tail : ∀ x ∈ U, ¬ edge o.a x → d a x = 0)
    (pr : Raw.PriceOn U p (Raw.L o.oracle.Λ (o.oracle.venue a) (d a))) :
    Raw.PriceOn U (p - 10 * (2*b.d)) (d a) := by
  obtain ⟨_, low⟩ := bd
  let w := spindle o.a U boxes
  have wd := s.wx (h.weather hd a)
  have wg := s.wx (h.weather hg a)
  change Raw.PriceOn w.U (p - 10 * w.d) (d a)
  have t {x} (hx : x ∈ shore o.a U) : d a =ᶠ[nhdsZ x] 0 :=
    (h.shore_tail s hx).mono fun _ hy => tail _ hy.1 hy.2
  refine s.good.rigidity s.path wd ((h.weather hd a).lift.mono (Set.subset_univ _))
    (fun x _ => hd.2 a x) (s.calm _ h.lambda) ?_ ?_ ?_ ?_ ⟨_, fun x _ => low a x⟩
  · intro x hx
    have lp := pr x hx
    rw [h.lin (fund_home h.shelter (sub hx))] at lp
    exact ((s.good.paid hx).test lp).mono (by zprice [s.good.d_pos])
  · intro x hx
    have p2 := s.good.price_N (s.good.wx_N wg)
      (fun y hy => s.good.price_N wg (fun z _ => pg z) hy) hx
    have n : (w.ful x).pin (w.N (w.N (d a - g a)) x) = w.N (w.N (d a - g a)) x :=
      (h.normal_iff (sub hx) _).mp (pin x hx)
    rw [N2_sub w (s.good.holAt s.good.n hx) (s.good.holAt wd hx)
      (s.good.holAt wg hx), map_sub] at n
    rw [eq_comm, sub_eq_sub_iff_sub_eq_sub] at n
    rw [n]
    exact (p2.mono (by zprice [s.good.d_pos])).sub
      (((s.good.paid hx).pin p2).mono (by zprice [s.good.d_pos]))
  · intro x hx
    have m := mem_of_mem_nhdsZ (t hx)
    change d a x = 0 at m
    rw [m]; exact Price.zero
  · intro x hx
    rw [Wedge.N, difZ_congr (t hx), Pi.zero_def, difZ_const]
    exact Price.zero

omit s

theorem stiff : Stiff o e where
  slack {L α d g q p} ll hi := by
    intro U hd hg hq bd pg pin tail supp seen residual
    obtain ⟨_, s⟩ := h.sector ll hi
    have sub : U ⊆ fund o.a := bay_fund ll.1 hi
    let c := b.f * b.page.v 222.4
    have costs : 0 ≤ c ∧
        10000*o.oracle.w + b.f*b.page.v 222.25 ≤ c ∧
        c + 10*(2*b.d) ≤ b.f*b.page.v 222.5 := by
      unfold c
      rw [h.width]
      eprice [b.yr.pos]
    obtain ⟨cn, cb, cd⟩ := costs
    have k : p - c ≤ p := sub_le_self _ cn
    have pq : Price (p - c) q :=
      (seen _ (fun a => h.constraint s sub hd hq bd supp a (residual a))).mono
        (by linarith only [cb])
    refine ⟨pq, fun a => ?_⟩
    refine (h.rigidity s sub a hd hg ((pg a).mono k) bd (pin a) (tail a) ?_).mono
      (by linarith only [cd])
    intro x hx
    have m := (residual a x hx).mono k
    rw [Pi.add_apply] at m
    simpa only [add_sub_cancel_right] using m.sub (pq a x)
  normal_add hx hd hg k m := by
    rw [h.normal_iff hx] at k m ⊢
    rw [N2_add _ (h.hol_n hx) hd hg, map_add, k, m]
  normal_sub hx hd hg k m := by
    rw [h.normal_iff hx] at k m ⊢
    rw [N2_sub _ (h.hol_n hx) hd hg, map_sub, k, m]
  normal_mean {x _ _} hx hr m := by
    let l := ((frame o.a).ful x).pin.restrictScalars K
    rw [h.normal_iff hx, N2_mean _ (h.hol_n hx) hr]
    exact (map_integralZ _ _ l).trans (integralZ_congr'
      fun t _ => (h.normal_iff hx _).mp (m t))

end Radial

/-! ## Pedal and balance law -/

namespace Radial

variable {o} {e} (h : Radial o e)
local notation "Ripe" => Pedal.Ripe (o.hearth e)
include h

theorem front {d} (hd : Ripe d) :
    Front b (b.dayT e.t) (b.dayX e.t) o.oracle.w d :=
  ⟨(h.met.mp hd.met).1, (h.met.mp hd.met).2, hd.symm⟩

variable [RawTheory]

theorem sky {d} (hd : Ripe d) (a) : LocalDay b e (d a) :=
  h.weather ⟨hd.met, hd.symm⟩ a

variable [Cal.ZoomTheory]

omit [RawTheory] in
theorem symbol {d f p} (a)
    (hd : LocalDay b e d) (hf : LocalDay b e f) (pd : Price p d)
    (pr : Raw.PriceOn (home o.a).zone p
      (f - Raw.L o.oracle.Λ (o.oracle.venue a) d)) :
    Price (p + b.d/2) (Pin.pull o.a d f) := by
  apply h.lesson.symbol h.lambda hd hf pd
  intro x hx
  rw [Pi.sub_apply, ← h.lin hx a]
  exact pr x hx

theorem springs (t) :
    Pedal.Springs (o.hearth e) (o.rig.furnace t) (pedal o) (b.d/2) where
  pos := half_pos (d_pos b)
  reheats hd hf := by
    have n := h.lesson.wx h.cheap (h.front hd) (h.front hf)
    obtain ⟨r, pd⟩ := hd.bound
    obtain ⟨s, pf⟩ := hf.bound
    exact ⟨h.met.mpr ⟨n.joint, n.test⟩, n.symm, _, fun a =>
      h.lesson.price (h.sky hd a) (h.sky hf a) ((pd a).mono (min_le_left ..))
        ((pf a).mono (min_le_right ..))⟩
  sub hd hf hk hn := funext fun a =>
    h.lesson.sub (h.sky hd a) (h.sky hf a) (h.sky hk a) (h.sky hn a)
  price hd hf pd pf := fun a =>
    (h.lesson.price (h.sky hd a) (h.sky hf a) (pd a) (pf a)).mono
      (sub_le_sub_left (show 10*b.d ≤ 10^5 * o.oracle.w by zprice [h.cheap, d_pos b]) _)
  symbol hd hf pd pr := fun a =>
    h.symbol a (h.sky hd a) (h.sky hf a) (pd a) (fun x _ => pr a x)
  arc {d f p} hd hf r := fun a =>
    h.lesson.arc (hd a) (hf a) (p := p) fun s hs =>
      let ⟨i,j,k,l⟩ := r s hs
      ⟨h.sky i a, h.sky j a, k a, l a⟩

variable {d f d' f' : Bass}

theorem balance_sub (g : Forge o e .wall)
    (m : Balance o e d f) (n : Balance o e d' f') :
    Balance o e (d - d') (f - f') where
  drift := m.drift.sub (g.lit .bare) n.drift
  force := m.force.sub (g.lit .bare) n.force
  fixed := ((h.springs .wall).sub m.drift m.force n.drift n.force).trans
    (congrArg₂ _ m.fixed n.fixed)

theorem balance_add (g : Forge o e .wall)
    (m : Balance o e d f) (n : Balance o e d' f') :
    Balance o e (d + d') (f + f') := by
  simpa only [sub_self, zero_sub, sub_neg_eq_add] using
    h.balance_sub g m (h.balance_sub g (h.balance_sub g m m) n)

omit [Cal.ZoomTheory] in
theorem balance_fix (m : Balance o e d f) : Pinned o d ∧ Tested o f :=
  have k (a) := h.lesson.fixed ⟨_, fun _ hx => h.shelter.fund_width hx⟩
    (h.sky m.drift a) (h.sky m.force a) (congrFun m.fixed.symm a)
  ⟨fun a x hx => (k a x hx).1, fun a x hx => (k a x hx).2⟩

omit [E.Size] [Socket] h [RawTheory] [Cal.ZoomTheory] in
theorem weather_sub {x y} (hx : LocalDay b e x) (hy : LocalDay b e y) :
    LocalDay b e (x - y) where
  lift := hx.lift.sub hy.lift
  test := fun _ hs _ _ hp => (hx.test hs hp).sub (hy.test hs hp)
  symm z := (hx.symm z).sub (hy.symm z)

theorem balance_gift {p} (a a' a'') (m : Balance o e d f) (pd : Price p (d a - d a'))
    (pr : Raw.PriceOn (home o.a).zone p
      (f a - f a' - Raw.L o.oracle.Λ (o.oracle.venue a'') (d a - d a'))) :
    Price (p + b.d/2) (d a - d a') := by
  have x := h.sky m.drift
  have y := h.sky m.force
  have k := h.symbol a'' (weather_sub (x a) (x a')) (weather_sub (y a) (y a')) pd pr
  rw [← m.fixed]
  exact h.lesson.sub (x a) (y a) (x a') (y a') ▸ k

end Radial

/-! ## Vacuum through the wedge -/

namespace Forge

variable {o} {e} {t : Ret} (g : Forge o e t) {l : Load}
include g

theorem width {y} (hy : (o.hearth e).Has y) (a) :
    UniformZ o.oracle.w (y a) := by
  refine UniformZ.matrix fun m n => ?_
  refine ((g.lit .bare).full.width (hy m n)).comp
    ((UniformZ.const a).pair .id) (fun _ _ hΔ => ?_)
  exact High.pair (a := a-a) (by rw [sub_self]; exact .zero) hΔ

variable [RawTheory]

theorem patch {a m} (hm : o.oracle.Ready l a m) (x) :
    Raw.Patch o.oracle.w m x := by
  have h := g.sound.valid
  let d := m - o.oracle.venue a
  have prod := h.patch a x
  change Raw.Patch o.oracle.w .. at prod
  have hu : UniformZ o.oracle.w d := hm.width.sub (g.venue a).width
  have eq : m = o.oracle.venue a + d := (add_sub_cancel _ _).symm
  rw [eq]
  exact Raw.patch_add prod (hu.hol x)
    (fun y _ => (hm.symm y).sub ((g.venue a).symm y))
    (fun y _ => (h.bare_ready hm).price y)
    (show 100 * o.oracle.w < 10^6 * o.oracle.w by linarith only [h.pos])

end Forge

namespace Radial
variable {o} {e} {t : Ret}
variable (h : Radial o e) (g : Forge o e t)
include h

private theorem w_price :
    2*o.oracle.w ≤ b.f ∧
    b.f + 10000*o.oracle.w ≤ opening b := by
  rw [h.width]
  eprice [b.yr.pos]

variable [Axis.Theory] [AfterTheory] [RawTheory] {Y : Page b} {l : Load}

include g in
private theorem recovery (hy : Legal o e Y) {q}
    (op : Assay.Open o.rig.dock (fund o.a) o.rig.cost)
    (ck : Checked o q (out o l Y).F)
    (prior : l = .bare ∨
      ∀ m a, o.oracle.Ready l a m → ∀ p,
        Raw.PriceOn (fund o.a) p (o.oracle.serve l a m) →
        Raw.PriceOn (fund o.a) (min q (p + b.f)) (Raw.div m (o.oracle.serve l a m)))
    (a) : Assay.Recovery o.rig.dock (fund o.a) q o.rig.cost b.f
      (Y.1 a) (Y.2 a) ((out o l Y).F a) where
  safe := g.sound.safe
  widths := op
  test := ck a
  regularY := ⟨_, g.width hy.wave.has a⟩
  regularF := ⟨_, g.width (g.hot hy l).F a⟩
  meanY := hy.wave.mean a
  fine := (g.lit l).fine (g.hot hy l).F a
  symmF z := h.oracle.symm ((g.hot hy l).ready a z.1) z.2
  background := g.sound.background ((g.done hy .bare).metric.2 a)
  gain := g.sound.cost.trans_lt (by zprice [h.w_price.1, h.oracle.pos])
  bound := by
    refine ⟨budget b - 10000*o.oracle.w, fun z hz => ?_⟩
    have ob : budget b ≤ opening b := by zprice [g.opening_ge, h.oracle.pos]
    have lo (r) : budget b ≤ o.oracle.cost r :=
      le_trans (by zprice [g.deposit_ge, ob, h.oracle.pos]) (g.cost_ge r)
    have i := ((g.hot hy l).heat (hy.cash.mono ob)
      (.inr (le_min (lo _) (le_min (lo _) (lo _))))).1 a z
    have j := Raw.E_sub (g.patch ((g.done hy .bare).metric.2 a) z.2)
      (h.oracle.patch a z.2) h.oracle.lambda (fun x _ => hy.price a x)
    rw [h.vac a (fund_home h.shelter hz), Pi.zero_apply, sub_zero] at j
    change Price _ (_ - Raw.E o.oracle.Λ (Y.1 a) z.2) at i
    simpa only [sub_add_cancel] using! i.add j
  gamma θ x _ :=
    (Raw.gamma_sub (g.patch ((g.hot hy l).ready a θ) x)
      (g.patch ((g.done hy .bare).metric.2 a) x) (by
        change Raw.PriceOn _ (opening b) (Y.1 a + freeze (Y.2 a) θ - _)
        rw [add_sub_cancel_left]; exact fun u _ => hy.cash a (θ,u))).mono
      (by zprice [h.w_price.2])
  prior θ p hp := by
    have hr := (g.hot hy l).ready a θ
    obtain hb|pr := prior
    · subst l
      intro x _
      refine (Raw.div_of_error (g.patch hr x)
        (((g.width (g.hot hy .bare).F a).freeze θ).hol x)
        (Λ := o.oracle.Λ) (p := q + 10000*o.oracle.w) ?_).mono ?_
      · rw [← h.oracle.bare a]
        intro y _
        change Price _ ((out o .bare Y).F a (θ,y) - (out o .bare Y).F a (θ,y))
        rw [sub_self]; exact .zero
      · exact (min_le_left ..).trans (by zprice [])
    · exact pr _ a hr _ hp

variable [Cal.ZoomTheory]

include g in
omit [AfterTheory] in
private theorem gamma (hy : Legal o e Y) (a) :
    Raw.PriceOn (fund o.a) (-(0.54*(2*b.d))) (Raw.gamma (Y.1 a)) := by
  intro x hx
  have p := h.oracle.patch a x
  have eq : Raw.gamma (o.oracle.venue a) x = Raw.gamma (backdrop b) x := by
    unfold Raw.gamma EE.Spot.christ
    exact congrArg₂ EE.christ
      (congrArg Inv.inv (h.venue a (fund_home h.shelter hx)))
      (EE.Spot.dm_congr (Cal.niceM_zoom.mpr ⟨_, p.hol⟩)
        (show o.oracle.venue a =ᶠ[nhdsZ x] backdrop b from
          ⟨_, fun _ hy => h.venue a (fund_home h.shelter (h.shelter.fund_width hx hy))⟩))
  obtain ⟨boxes, s⟩ := h.fund_sector
  have i := s.calm _ h.lambda x hx
  let w := spindle o.a (fund o.a) boxes
  have j : Price (-(0.54*w.d)) (Raw.gamma (o.oracle.venue a) x) := by
    rw [eq]
    intro l m n
    unfold Raw.gamma EE.Spot.christ EE.christ EE.half
    rw [map_inv₀, map_ofNat]
    apply Price.mono (p := 0 + (-w.fee + -w.fee))
    · apply Price.mul (by zprice [])
      apply Price.sum
      intro k _
      exact (i.u l k).mul (((i.dm _ _ _).add (i.dm _ _ _)).sub (i.dm _ _ _))
    · zprice [s.good.d_pos]
  have k := Raw.gamma_sub (g.patch ((g.done hy .bare).metric.2 a) x) p
    (fun y _ => hy.price a y)
  have lo : 10^6 * o.oracle.w ≤ budget b := h.oracle.large.trans g.budget_ge
  simpa only [sub_add_cancel] using! (k.mono
    (show -(0.54*(2*b.d)) ≤ _ from by zprice [lo, h.oracle.pos, d_pos b])).add j

variable [ArcTheory] [IntegrationTheory] [SW.Theory] [ClockTheory]

include g

/-- Earn the full density on any legal record. Boundary price
can use the full density itself. -/
theorem earns (hy : Legal o e Y) {q}
    (op : Assay.Open o.rig.dock (fund o.a) o.rig.cost)
    (ck : Checked o q (out o l Y).F)
    (prior : l = .bare ∨
      ∀ m a, o.oracle.Ready l a m → ∀ p,
        Raw.PriceOn (fund o.a) p (o.oracle.serve l a m) →
        Raw.PriceOn (fund o.a) (min q (p + b.f)) (Raw.div m (o.oracle.serve l a m)))
    (a)
    (tang : ∀ x ∈ fund o.a,
      Price (q - o.oracle.w) (((frame o.a).ful x).test ((out o l Y).eff a x)))
    (bound : Raw.Above (shore o.a (fund o.a)) q ((out o l Y).F a)) :
    Raw.Above (fund o.a) (q - 2*o.oracle.w) ((out o l Y).F a) := by
  have r := h.recovery g hy op ck prior a
  obtain ⟨boxes, s⟩ := h.fund_sector
  have wx := h.weather
    (d := (out o l Y).eff) ⟨(g.hot hy l).eff, fun t =>
      Assay.mean_symm (h.recovery g hy op ck prior t).symmF⟩ a
  obtain ⟨_, bnd⟩ := r.bound
  obtain ⟨_, rf⟩ := r.regularF
  have m : Raw.PriceOn (fund o.a) (q - 2*o.oracle.w) ((out o l Y).eff a) := by
    have a1 : q - 2*o.oracle.w + 2*b.d ≤ q - o.oracle.w := by zprice [h.cheap, d_pos b]
    refine s.good.ward s.path (s.wx wx) (wx.lift.mono (Set.subset_univ _))
      (fun x _ => wx.symm x) (h.gamma g hy a)
      (fun x hx => (tang x hx).mono a1)
      ((Assay.mean_above rf.lifts bound).mono (a1.trans (sub_le_self _ h.oracle.pos.le)))
      ?_ ⟨_, Assay.mean_above rf.lifts bnd⟩
    intro p lt hp
    exact (r.div_mean hp).mono (by zprice [lt, h.oracle.pos, f_pos b])
  exact (r.full m).mono (by zprice [h.oracle.pos, g.sound.cost])

end Radial

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band
