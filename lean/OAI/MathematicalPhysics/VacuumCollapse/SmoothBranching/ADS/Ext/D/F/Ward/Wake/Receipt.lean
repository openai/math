module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Wake.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Ground
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Emission pocket: sector facts from the ledger

## Ancestry sector is in the recovery domain

ADS `demit`. For a compatible balance we can follow ancestry
within the Cartesian sector corresponding to positive depths above
the quiet section. Here we relate to the renewal regions and read off
the needed recovery and anchor claims from the ledger.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Wake

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped XPay

section

open ZoomCalc Pict Ultra

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway} {b : House} {u : Fan.Ash b.active}

namespace Site
variable (v : Site f b u)
include v

theorem valid : f.c.Valid := v.chance.symm ▸ v.lawful.chance

theorem ann : f.c.b = b.h.ann := congrArg Chance.b v.chance

theorem dial : b.z.dial = f.c.d := v.lawful.dial.trans (by rw [v.chance])

theorem fee : b.z.x = f.c.f := v.lawful.fee.trans (by rw [v.chance])

theorem pages : f.c.m.Next b.z.page := by rw [v.chance]; exact v.lawful.pages

theorem door : range f = b.door f.foreshore := by
  unfold range Purse.door
  rw [v.ann, v.dial]
  rfl

theorem goal_le : b.goal ≤ f.foreshore := by
  have p : Price f.c.ω b.goal := by rw [v.chance]; exact v.lawful.goal_price
  zprice +sign [p, f.foreshore_exact, f.c.ω_pos, f.foreshore_pos]

theorem qualified : b.At f.foreshore := by
  refine ⟨v.lawful.goal_at.1.trans_right v.goal_le, .of_le ?_⟩
  have e : 2*f.c.db < f.c.ω * 0.275 := by xpay f.c.y.pos []
  rw [Purse.wall, v.dial]
  zprice +sign [e, f.foreshore_exact, f.c.L_exact, f.c.L_pos]

theorem roi : range f ⊆ b.roi := by
  rw [v.door]
  exact fun _ h => ⟨(Fuzzy.of_le v.goal_le).trans h.1, h.2⟩

theorem wide : doorWide b.z.year (range f) := by
  rw [v.door]
  exact v.lawful.valid.door_wide v.qualified.1

theorem entrance : range f ⊆ b.door b.start := by
  rw [v.door]
  exact fun _ h => ⟨v.qualified.1.trans h.1, h.2⟩

theorem locality : b.blank.air.Locality (range f) := by
  rw [v.door]
  exact v.lawful.blank_locality (v.lawful.valid.locality v.qualified)

theorem chart_range {p} (h : p 2 ∈ f.anc) : f.c.b.pocketChart p ∈ range f :=
  f.anc_pocket v.valid h

theorem carriage : range f ⊆ b.carriage := fun _ h => v.lawful.roi_carriage (v.roi h)

theorem ground : range f ⊆ b.ground := fun _ h => b.carriage_ground (v.carriage h)

theorem work_iff {X} (h : X ∈ range f) :
    X ∈ (b.frame .emit).work ↔ Fuzzy (f.c.b.level X) f.c.bedTop := by
  rw [← f.anc_work_iff h, v.chance]
  rfl

theorem shelf : range f ⊆ Fan.frameShelf b.c := by
  rw [← v.chance]
  intro X h
  refine ⟨by linarith only [f.anc_pos h, f.c.L_pos], ?_⟩
  have hi := h.2.coeff (mul_nonneg (by norm_num) f.c.L_pos.le)
    (show (1:ℝ) < 201/200 by norm_num)
  rw [map_div₀, map_ofNat, map_ofNat] at hi
  linarith only [hi]

theorem venue {X} (h : X ∈ range f) (a) : b.blank.venue a X = b.cart X := by
  rw [v.lawful.valid.venue]
  exact v.lawful.venue_carriage (v.carriage h) _

theorem year_fee : b.z.year.x = f.c.f := v.fee
theorem year_menu : f.c.m.Next b.z.year.menu := v.pages

theorem unit :
    f.c.f * f.c.m.v 239 ≤ b.u ∧ b.u ≤ f.c.f * f.c.m.v 240.1 := by
  rw [House.u, Year.p, Fin.val_zero, pow_zero, mul_one]
  xpay f.c.y.pos [v.year_menu, v.year_fee]

theorem unit_pos : 0 < b.u := by xpay f.c.y.pos [v.unit]

theorem ticket : f.c.f * f.c.m.v 224.9 ≤ b.ticket := by
  xpay f.c.y.pos [v.pages, v.fee]

theorem w : b.blank.w = f.c.f * Design.c 190 :=
  v.lawful.valid.blank.w.trans (congrArg (· * (Design.c 190 : ℝ)) v.fee)

theorem account [Pict.Ledger] : b.Account :=
  Pict.Ledger.account v.lawful

end Site

namespace Base
variable {σ : Type} [Finite σ] {q : b.ListSlate .emit σ (Fin 2)}
variable {y : Panel b.blank σ (Fin 2)} (v : Base f b u q y)
include v

theorem cast : q.Cast := v.lawful.cast v.plan.ready

theorem fine [RawTheory] (k) : (q.take y k).Fine := v.cast.fine v.inc k

variable [Pict.Ledger]

theorem receipt :
    b.Receipt .emit (fun k => u.wind.metric (sky k)) q y :=
  v.account.slate.receipt v.plan v.inc

theorem gap {X} (h : X ∈ range f) (k) :
    Price (52*b.u) (q.R y k X - (q.take y k).F X) :=
  (v.account.slate.blank_cash v.plan v.inc).gap k X (v.roi h)

theorem F_price {t : ℝ} (e : Earn f b q y t) (ht : t ≤ 52*b.u) (k) :
    Raw.PriceOn (range f) t (q.take y k).F := by
  intro X h
  simpa using (e k X h).sub ((v.gap h k).mono ht)

theorem E_price [RawTheory] {t : ℝ} (e : Earn f b q y t) (ht : t ≤ 52*b.u) (k) :
    Raw.Above (range f) t (q.take y k).E := by
  have w := v.lawful.valid.blank_window (sky k) 0 _ v.entrance v.wide
  have g := (w.recover (q.take y k) rfl rfl (v.fine k) (v.cast.take_symm v.inc k)
    (v.receipt.warm k) t (v.F_price e ht k)).2
  rwa [min_eq_left (ht.trans (mul_le_mul_of_nonneg_right (by norm_num) v.unit_pos.le))] at g

/-- Beyond the station trim retains the input exactly. -/
theorem aft {X} (h : X ∈ range f) (aft : ¬ Fuzzy (f.c.b.level X) f.c.bedTop) (k) :
    q.R y k X = 0 ∧ q.g y k X = u.wind.metric (sky k) X := by
  have w := (v.work_iff h).not.mpr aft
  refine ⟨by_contra fun e => w (v.receipt.shape.fresh k e), ?_⟩
  have eq : q.g y k X = b.clean .emit (fun k => u.wind.metric (sky k)) k X :=
    sub_eq_zero.mp (by_contra fun e => w (v.receipt.fresh k e))
  rw [eq, House.clean, Frame.trim, Function.comp_apply,
    (b.frame .emit).trimX_off w, one_smul, add_sub_cancel]

theorem aft_cart {X} (h : X ∈ range f) (aft : ¬ Fuzzy (f.c.b.level X) f.c.bedTop) (k) :
    Price (f.c.f * f.c.m.v 233) (q.g y k X - b.ga X) := by
  rw [(v.aft h aft k).2, v.chance]
  exact v.ash.ga _ _ (v.shelf h)

theorem g_cart {X} (h : X ∈ range f) (k) :
    Price (f.c.f * f.c.m.v 224.9) (q.g y k X - b.cart X) := by
  rw [← v.lawful.venue_carriage (v.carriage h) (sky k)]
  exact (v.receipt.bed.price k X).mono v.ticket

theorem earn_zero : Earn f b q y 0 :=
  fun k X _ => v.receipt.price k X

end Base
end

/-!
## Passing to the pocket in the ancestry sector

ADS `demit`. Width and price tools at the widths used in Ward balances.
-/

section

open ZoomCalc Pict Ultra T.Glide Pouch
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway}

/-- Width before conversion. -/
abbrev entry (f : Gateway) := f.c.f * Design.c 195

/-- Tiny rate (covers repeated pocket conversions). -/
abbrev mist (f : Gateway) := 1e-22 * f.c.ω

abbrev Deck (f : Gateway) : Set K4 := {p | p 2 ∈ f.anc}

namespace Passage
variable (f)

abbrev toll := 1000 * geo f.c.y

theorem fog : 10 * toll f ≤ mist f := by xpay f.c.y.pos []
theorem positive : 0 < toll f := by xpay f.c.y.pos []
theorem lag : toll f ≤ width f := by xpay f.c.y.pos []
theorem slack : toll f + entry f ≤ width f := by xpay f.c.y.pos []
theorem start : 0 ≤ entry f := by xpay f.c.y.pos []

theorem toll_eq : toll f = 1e3 * geo f.c.y :=
  congrArg (· * _) (show (1000:ℝ) = 1e3 by norm_num)

variable (v : f.c.Valid)
include v

theorem domain : Deck f ⊆ Pouch.domain f.c.b :=
  fun _ h => v.regular.quiet_near (Door.quiet v.regular
    (by rw [Ann.x_atDepth _ v.regular.a.pos.ne']; exact v.halo_le (f.anc_halo h)))

variable [PouchTheory]

theorem chart : ShiftRate (toll f) (Deck f) f.c.b.pocketChart := by
  rw [toll_eq]
  exact (rates v.regular).chart.restrict (domain f v)

theorem mat : Rate (toll f) (Deck f) (matrix f.c.b) := by
  rw [toll_eq]
  exact (rates v.regular).matrix_rate.restrict (domain f v)

theorem imat : Rate (toll f) (Deck f) (fun u => (matrix f.c.b u)⁻¹) := by
  rw [toll_eq]
  exact (rates v.regular).minv_rate.restrict (domain f v)

theorem vol : Rate (toll f) (Deck f) (volJac f.c.b) := by
  rw [toll_eq]
  exact (rates v.regular).volJac_rate.restrict (domain f v)

theorem unit : Pos (toll f) f.c.b.pocketUnit := by
  rw [toll_eq]
  exact (rates v.regular).unit

theorem cov_price {u} (hu : u ∈ Deck f) {p m} (hm : Price p m) :
    Price (p - mist f) (cov f.c.b u m) := by
  have h := (mat f v).price hu
  have g : Price (-(2*toll f)) (((f.c.b.pocketUnit : KC)^2)⁻¹) := by
    zprice [(unit f v).inv]
  exact (g.smul ((((mat f v).transpose.price hu).mul hm).mul h)).mono
    (by linarith only [positive f, fog f])

theorem den_price {u} (hu : u ∈ Deck f) {p m} (hm : Price p m) :
    Price (p - mist f) (den f.c.b u m) := by
  have h := (imat f v).price hu
  exact (((vol f v).price hu).smul ((h.mul hm).mul ((imat f v).transpose.price hu))).mono
    (by linarith only [positive f, fog f])

end Passage

/-! ## Width -/

abbrev Belt (f : Gateway) : Set Spot := cylinder f.anc

omit [Request] [Design] [Forecast] in
theorem here_shift (ctrl) : ShiftRate 0 Set.univ (here ctrl) := by
  have i := ShiftRate.id (A := Spot) (U := Set.univ) le_rfl
  apply ShiftRate.pi
  rintro (j | j)
  · exact i.snd.fst.apply j
  · fin_cases j
    · exact i.fst
    · exact .const ctrl

namespace Passage

section
variable {A R : Type} [Arcs A] [Reps A R] [AddCommGroup A] [Prices A] [Module K A] [Cart A]
variable {U : Set A}

omit [Request] [Design] [Forecast] [Module K A] [Cart A] in
private theorem scale {w} {a : A → KC} {m : A → KM}
    (h : Adapted w U a) (k : Adapted w U m) :
    Adapted w U (fun z => a z • m z) :=
  Adapted.matrix fun i j => h.mul (k.entry i j)

variable [PouchTheory] [ArcTheory]
variable (f) (v : f.c.Valid) {p : A → K4} (s : ShiftRate 0 U p) (r : Set.MapsTo p U (Deck f))
include v s r

theorem scene : ShiftRate (toll f) U (fun z => f.c.b.pocketChart (p z)) := by
  simpa only [zero_add] using (chart f v).comp s r (positive f).le

theorem wrap_cov {m : A → KM} (h : Adapted (width f) U m) :
    Adapted (width f) U (fun z => cov f.c.b (p z) (m z)) := by
  have e := (mat f v).toAdapted.comp_shift s r (positive f).le
  rw [zero_add] at e
  have g := e.mono (lag f)
  exact scale (.const _) ((g.transpose.mul h).mul g)

theorem wrap_den {m : A → KM} (h : Adapted (width f) U m) :
    Adapted (width f) U (fun z => den f.c.b (p z) (m z)) := by
  have e := (imat f v).toAdapted.comp_shift s r (positive f).le
  have e' := (vol f v).toAdapted.comp_shift s r (positive f).le
  rw [zero_add] at e e'
  have g := e.mono (lag f)
  exact scale (e'.mono (lag f)) ((g.mul h).mul g.transpose)

end

variable (f)

theorem spot : ShiftRate 0 (Belt f) (fun z => z.2.2) :=
  (ShiftRate.id le_rfl).snd.snd

variable [PouchTheory] [ArcTheory] (v : f.c.Valid)
include v

theorem plug (ctrl : K) :
    ShiftRate (toll f) (Belt f)
      (fun z => (here ctrl z, f.c.b.pocketChart z.2.2)) :=
  (((here_shift ctrl).restrict (Set.subset_univ _)).mono (positive f).le).pair
    (scene f v (spot f) (fun _ h => h))

theorem plain {h} (k : Width (entry f) h) (ctrl : K) :
    Adapted (width f) (Belt f)
      (fun z => h (here ctrl z) (f.c.b.pocketChart z.2.2)) := by
  have w : Adapted (entry f) Set.univ (Function.uncurry h) :=
    ⟨k.lifts, fun _ _ => k.hol _⟩
  exact (w.comp_shift (plug f v ctrl) (Set.mapsTo_univ ..) (start f)).mono (slack f)

theorem field_width {h} (k : Width (entry f) h) (ctrl : K) :
    Adapted (width f) (Belt f) (field f h ctrl) :=
  wrap_cov f v (spot f) (fun _ h => h) (plain f v k ctrl)

theorem bill_width {h} (k : Width (entry f) h) (ctrl : K) :
    Adapted (width f) (Belt f) (bill f h ctrl) :=
  wrap_den f v (spot f) (fun _ h => h) (plain f v k ctrl)

end Passage

/-! ## Linearity -/

section
omit [Request] [Design] [Forecast]

variable (b : Ann K) (u : K4) (m n : KM)

theorem cov_sub : cov b u (m - n) = cov b u m - cov b u n := by
  rw [cov, mul_sub, sub_mul, smul_sub]; rfl

theorem den_sub : den b u (m - n) = den b u m - den b u n := by
  rw [den, mul_sub, sub_mul, smul_sub]; rfl

theorem den_zero : den b u 0 = 0 := by simp [den]

end
end

/-!
## Receipts in pocket coordinates

ADS `demit`. We prepare for the Ward-law calculations in the sector of
echo ancestry. The metric here is healthy, with inexpensive deviations
from nominal; lead estimates will need good prices compared to single
waves, not just the large powers used in the era studio. At the back the
metric is even closer to the anchor.
-/

open ZoomCalc Pict Ultra T.Glide Pouch Logic

variable [Request] [Design] [Forecast] [Zoom] {f : Gateway}

/-- Nominal pocket metric. -/
def nom (f : Gateway) : MF := fun p => (f.c.b.gPocket p).map (fun x : K => (x : KC))

omit [Request] [Design] [Forecast] in
theorem near_background {w : ℝ} (hw : 0 < w) {m n : KM}
    (h : Background w m) (s : n.IsSymm) (e : Price (5*w) (n-m)) :
    Background w n := by
  have g : PairPay (6*w) (-w) n m := {
    left := by
      simpa using (e.mono (show -w ≤ 5*w by linarith only [hw])).add h.price
    right := h.price
    diff := e.mono (by linarith only) }
  have t : High w (n.det.re - m.det.re) := by
    have p := (g.det hw.le).diff.re
    rw [KC.sub_re] at p
    exact p.high (by linarith only [hw])
  refine ⟨s, g.left, ?_, ?_⟩
  · have lt := (le_abs_self _).trans_lt (t.abs_lt h.lower)
    rw [abs_of_neg h.negative] at lt
    linarith only [lt]
  · simpa using h.lower.add t

omit [Request] [Design] [Forecast] in
private theorem det_real (m : Matrix (Fin 4) (Fin 4) K) :
    (m.map (fun x : K => (x : KC))).det.re = m.det := by
  rw [show (m.map (fun x : K => (x : KC))).det = (m.det : KC)
      from ((algebraMap K KC).map_det m).symm]
  simp

theorem mist_pos (f : Gateway) : 0 < mist f := by xpay f.c.y.pos []

theorem nom_rate (v : f.c.Valid) : Rate (geo f.c.y) (Deck f) (nom f) := by
  apply Rate.matrix
  intro i j
  have h := (v.regular.pocket_reg.entry i j).restrict
    (show Deck f ⊆ _ from fun _ => f.anc_band v)
  exact { lifts := h.lifts.ofK
          hol := fun p hp _ ha d => (h.hol p hp ha d).ofK
          val := fun p hp x hx => (h.val p hp x hx).ofK }

theorem nom_healthy_of_neg (v : f.c.Valid) {p} (hp : p ∈ Deck f)
    (n : (nom f p).det.re < 0) :
    Background (mist f) (nom f p) := by
  have e := f.anc_band v hp
  refine ⟨(v.regular.pocket_symm e).map _, ((nom_rate v).price hp).mono
    (by xpay f.c.y.pos []), n, ?_⟩
  rw [nom, det_real] at n ⊢
  have q : Price (-geo f.c.y) (f.c.b.gPocket p)⁻¹ := v.regular.pocket_inv_reg.price e
  have g : Price (-(mist f)) ((f.c.b.gPocket p)⁻¹).det := by
    exact q.detZ.mono (by rw [Fintype.card_fin]; norm_num; xpay f.c.y.pos [])
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at g
  zprice [g, n.ne]

omit [Request] [Design] [Forecast] in
theorem cov_symm (a : Ann K) (p) {m : KM} (s : m.IsSymm) :
    (cov a p m).IsSymm := by
  apply Matrix.IsSymm.smul
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    s, ← Matrix.mul_assoc]

variable {b : House} {u : Fan.Ash b.active} [PouchTheory]

namespace Site
variable (v : Site f b u)
include v

theorem sound {p} (h : p ∈ Deck f) : Sound f.c.b p :=
  Pouch.sound v.valid.regular (f.anc_band v.valid h)

theorem cart {p} (h : p ∈ Deck f) : Pouch.pull f.c.b b.cart p = nom f p := by
  unfold House.cart
  rw [← v.ann]
  exact (v.sound h).pull_cart

theorem nominal {p} (h : p ∈ Deck f) : Background (mist f) (nom f p) := by
  apply nom_healthy_of_neg v.valid h
  rw [← v.cart h]
  apply (v.sound h).pull_det
  rw [← v.venue (v.chart_range h) 0]
  exact (v.lawful.valid.blank.venue_background ..).negative

theorem ga_width [ArcTheory] : Adapted (width f) (Deck f) (ga f b) := by
  apply Passage.wrap_cov f v.valid (ShiftRate.id le_rfl) (Set.mapsTo_id _)
  have e : 0 ≤ b.track := by xpay b.c.y.pos []
  apply (v.lawful.ga_rate.toAdapted.comp_shift (Passage.chart f v.valid)
    (fun _ h => v.ground (v.chart_range h)) e).mono
  unfold House.track
  rw [← v.chance]
  xpay f.c.y.pos []

theorem ga_nom {p} (h : p ∈ Deck f) :
    Price (f.c.f * f.c.m.v 224) (ga f b p - nom f p) := by
  rw [← v.cart h]
  unfold ga Pouch.pull
  rw [← cov_sub]
  apply (Passage.cov_price f v.valid h
    (v.lawful.ga_close (v.ground (v.chart_range h)))).mono
  rw [← v.chance]
  xpay f.c.y.pos []

theorem ga_healthy {p} (h : p ∈ Deck f) :
    Background (mist f) (ga f b p) :=
  near_background (mist_pos f) (v.nominal h)
    (cov_symm _ _ (v.lawful.ga_symm (v.ground (v.chart_range h))))
    ((v.ga_nom h).mono (by xpay f.c.y.pos []))

end Site

namespace Base
variable {σ : Type} [Finite σ] {q : b.ListSlate .emit σ (Fin 2)}
variable {y : Panel b.blank σ (Fin 2)} (v : Base f b u q y)
variable [Pict.Ledger]
include v

theorem g_nom {z} (h : z ∈ Belt f) (ctrl) :
    Price (f.c.f * f.c.m.v 224) (g f b q y ctrl z - nom f z.2.2) := by
  rw [← v.cart h]
  unfold g field Pouch.pull
  rw [← cov_sub]
  exact (Passage.cov_price f v.valid h (v.g_cart (v.chart_range h) _)).mono
    (by xpay f.c.y.pos [])

theorem g_healthy {z} (h : z ∈ Belt f) (ctrl) :
    Background (mist f) (g f b q y ctrl z) :=
  near_background (mist_pos f) (v.nominal h)
    (cov_symm _ _ (v.receipt.bed.symm ..))
    ((v.g_nom h ctrl).mono (by xpay f.c.y.pos []))

theorem g_aft {z} (h : z ∈ Belt f) (a : ¬ Fuzzy (depth z) f.c.bedTop) (ctrl) :
    Price (0.9 * (f.c.f * f.c.m.v 233)) (g f b q y ctrl z - ga f b z.2.2) := by
  have w : ¬ Fuzzy (f.c.b.level (f.c.b.pocketChart z.2.2)) f.c.bedTop := by
    rw [f.anc_level_eq v.valid h]
    exact a
  unfold g field ga Pouch.pull
  rw [← cov_sub]
  exact (Passage.cov_price f v.valid h (v.aft_cart (v.chart_range h) w _)).mono
    (by xpay f.c.y.pos [])

omit [PouchTheory] in
theorem r_aft {z} (h : z ∈ Belt f) (a : ¬ Fuzzy (depth z) f.c.bedTop) (ctrl) :
    r f b q y ctrl z = 0 := by
  have w : ¬ Fuzzy (f.c.b.level (f.c.b.pocketChart z.2.2)) f.c.bedTop := by
    rw [f.anc_level_eq v.valid h]
    exact a
  unfold r bill pullDen
  rw [(v.aft (v.chart_range h) w _).1, den_zero]

omit [Pict.Ledger] in
theorem r_price {t} (e : Earn f b q y t) {z} (h : z ∈ Belt f) (ctrl) :
    Price (t - mist f) (r f b q y ctrl z) :=
  Passage.den_price f v.valid h (e _ _ (v.chart_range h))

variable [RawTheory]

omit [PouchTheory] in
theorem patch (k X) : Raw.Patch b.blank.w (q.g y k) X :=
  v.lawful.valid.blank.patch (v.fine k) (v.receipt.warm k) (v.cast.take_symm v.inc k) X

omit [PouchTheory] in
theorem metric (k X) : EE.Spot.IsMetricAt (q.g y k) X where
  nice := Cal.niceM_zoom.mpr ⟨_, (v.patch k X).hol⟩
  eventually_isSymm := Filter.Eventually.of_forall (v.receipt.bed.symm k)
  det_ne := by
    intro e
    simpa [e] using (v.patch k X).pos

theorem pocket_metric (k) {p} (h : p ∈ Deck f) :
    EE.Spot.IsMetricAt (Pouch.pull f.c.b (q.g y k)) p :=
  (v.sound h).pull_metric (v.metric ..)

variable [ArcTheory]

theorem g_width (ctrl) :
    Adapted (width f) (Belt f) (g f b q y ctrl) :=
  Passage.field_width f v.valid (v.receipt.bed.width.mono (by
    rw [← v.chance]
    xpay f.c.y.pos [])) _

theorem r_width (ctrl) :
    Adapted (width f) (Belt f) (r f b q y ctrl) :=
  Passage.bill_width f v.valid (v.receipt.shape.width.mono (by
    change b.blank.w ≤ _
    rw [v.w]
    xpay f.c.y.pos [])) _

end Base

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Wake
