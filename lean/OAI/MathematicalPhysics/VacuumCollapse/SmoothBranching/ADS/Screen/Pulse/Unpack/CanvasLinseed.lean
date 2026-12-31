module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasFoundation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CanvasDeliver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Channel.Transfer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Palette at a low plan

On the overlap of the matched core with the exterior, the spatial
cutoff used to define a full profile is removable without affecting
tangential localization: here both variables of the neck are available,
and we are well inside the center regime.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Unpack

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Wave Wave.Lab Echo Hear
open Echo.Rays (Dir)
open scoped Matrix

variable [Request] [Design] [Block] [Loom] {R : Range} {j : ℝ}

structure Quiet (R : Range) (j : ℝ) : Prop where
  valid : R.Valid j
  le : R.k ≤ c 130

omit [Loom] in
lemma tube_iff (z : KV 4) : z ∈ kTube ↔ krad (space z) ≤ 1 := by
  change space z ⬝ᵥ space z ≤ 1 ↔ _
  rw [← krad_sq]
  constructor <;> intro h <;> nlinarith [krad_nonneg (space z)]

omit [Loom] in
lemma sea_tube [KmanTheory] {w r : ℝ} : sea w r ⊆ kThick r kTube := by
  rintro z ⟨_, h|h⟩
  · exact ⟨_, (tube_iff z).mpr h, mem_kBall⟩
  refine ⟨pt (z 0) wallAngle (dirAt z), (tube_iff _).mpr ?_, ?_⟩
  · rw [krad_pt _ _ sector_wall wallAngle_pos, rho_wall]; norm_num
  change High _ (z - _)
  nth_rw 1 [← pt_at z]
  unfold pt
  rw [rho_angleAt, rho_wall, ← ktx_sub, sub_self, ← sub_smul]
  unfold rhoAt
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:K) ≠ 0), div_self (by norm_num : (2:K) ≠ 0)]
  apply High.ktx .zero
  zprice [(show High _ _ from h), exactPrice_ksph_val (dirAt z)]

namespace Quiet
variable (H : Quiet R j)
include H

lemma w₀ : 0 ≤ R.w := by zprice [H.valid.width_lo]
lemma k₂ : 2*R.k ≤ c 160 := by zprice [H.le]

lemma past {r : ℝ} : sea R.w r ⊆ R.pastScreen ftn := by
  intro z hz
  have l := (mem_sea.mp hz).1
  rw [mul_comm massUnit] at l
  change HaloLE _ (3 * massUnit) (rhoDisk z) at l
  have p : 0 < 3 * massUnit := by zprice +sign []
  refine ⟨l.pos p (by zprice [H.w₀]), ?_⟩
  have ll : Low (s 800) (rhoDisk z) := l.low p (by zprice []) (by zprice [H.w₀])
  rcases l with h|h
  · left; exact h
  · right; change High _ ((_ - 3 * massUnit) / _)
    zprice [h, ll]

lemma thru [KmanTheory] {r : ℝ} (hr : 2*R.k ≤ r) : sea R.w r ⊆ R.thru ftn :=
  fun _ hz => ⟨H.past hz, kThick_anti hr (sea_tube hz)⟩

lemma Ll (t : K) : Low R.k (R.P.s.L t) := by
  zprice +sign [H.valid.plan.strip.pos t, H.valid.plan.strip.floor t]

lemma Lp (t : K) : Price 0 (R.P.s.L t) := by
  refine Price.of_le ?_ (H.valid.plan.strip.pos t).le (H.valid.plan.strip.bound t)
  unfold Box.cap
  zprice []

lemma Llip (t t' : K) : valZ (t - t') ≤ valZ (R.P.s.L t - R.P.s.L t') := by
  zprice +sign [H.valid.plan.strip.lip t t', K.abs_sin_le_abs (t - t')]

lemma time_sub {t} : kBall (c 160) t ⊆ timeDisc R.P t := by
  intro t' h
  change High _ _ at h ⊢
  zprice [h,H.Ll t,H.le,H.valid.plan.tier.2]

lemma xRat_big {z} (h : 1 / 2 ≤ krad (space z)) :
    ¬ Price 0 (xRat R.P.s j z) := by
  unfold xRat b rhoDisk
  zprice +sign [h,H.Lp (z 0),H.Ll (z 0),H.valid.heat.1]

lemma xRat_small {z z'} (h : z' ∈ kBall (c 160) z) :
    Price 0 (xRat R.P.s j z') → Price 0 (xRat R.P.s j z) := by
  change High _ _ at h
  unfold xRat b
  change Price _ (rhoAt z' / _) → Price _ (rhoAt z / _)
  have ht : High (c 160) (z' 0 - z 0) := h.apply 0
  zprice [h,ht,H.Llip (z' 0) (z 0),val_rhoAt_sub z' z,H.Ll (z' 0),H.Ll (z 0),
    H.le,H.valid.heat.2]

lemma crop_eq {A : Type} [AddCommGroup A] [Module K A] (u : TField A) (θ) {z}
    (h : ¬ Price 0 (xRat R.P.s j z)) :
    crop R.P.s j u θ z = u θ z := by
  have : 1 < xRat R.P.s j z := by
    by_contra! e
    refine h (Price.one.of_le ?_ e)
    unfold xRat rhoDisk b
    have := H.valid.plan.strip.pos (z 0)
    exact div_nonneg (mul_nonneg (by norm_num) (krad_nonneg _))
      (mul_pos (by zprice +sign []) this).le
  unfold crop mask
  rw [K.smoothTransition.one_of_one_le (by linarith), one_smul]

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A B] {u : TField A} {v : ℝ}

lemma wide (hu : R.Full j v u) {z} (hz : z ∈ R.thru ftn)
    (h : ¬ Price 0 (xRat R.P.s j z)) (θ) :
    Hol (Function.uncurry u) (kBall (c 160) (θ,z)) := by
  rw [kBall_prod]
  suffices hol : Hol (Function.uncurry (crop R.P.s j u)) (kBall (c 160) θ ×ˢ kBall (c 160) z) by
    exact hol.congr fun _ hx => H.crop_eq _ _ (fun e => h (H.xRat_small hx.2 e))
  intro g hg hd
  obtain ⟨w,hw,zw⟩ := hz.2
  refine Cart.arc_iff.mpr fun i => (hu.bulk i).regular.hol (θ,w) ⟨trivial,hw⟩ hg ?_
  rw [kBall_prod]
  exact fun _ ht => ⟨kBall_anti H.k₂ (hd ht).1, kBall_eq zw ▸ kBall_anti H.k₂ (hd ht).2⟩

variable [HearTheory]

theorem through [KmanTheory] {g} (hg : R.Full j 0 g) : Through R.w g :=
  have sub := H.thru (r := c 170) (by zprice [H.le])
  { price := fun θ z hz => hg.price_thru H.valid (.inl rfl) θ z (sub hz)
    regular := (hg.regularZ H.valid).mono (Set.prod_mono_right sub)
    wall := fun θ z hz he => (H.wide hg (sub hz) (H.xRat_big he) θ).mono
      (kBall_anti (by zprice [])) }

lemma time (hu : R.Full j v u) {ν : Phase} (hν : Price 0 ν) {t x}
    (hx : ktx t x ∈ R.thru ftn) (θ) :
    Hol (fun y => stamp ν u θ (ktx y x)) (kBall (c 160) t) := by
  unfold stamp
  simp only [ktx_zero]
  by_cases h : Price 0 (xRat R.P.s j (ktx t x))
  · have he : space (ktx t x) = x := ksp_ktx t x
    have ht := hu.mantle.time _ ⟨hx.1,h⟩
    rw [ktx_zero,he] at ht
    refine (ht.mono H.time_sub).congr fun y hy => (hu.mantle.neutral _ ?_ _).symm
    have := H.valid.spot_time _ ⟨hx.1,h⟩ y
    rw [ktx_zero,he] at this
    exact this (H.time_sub hy)
  intro g hg hd
  have ha : Arc (fun z => θ + g z • ν) :=
    Phase.arc_iff.mpr fun i => (Arc.const (θ i)).add (hg.smul (Arc.const (ν i)))
  refine H.wide hu hx h (θ + t • ν)
    (ha.pair (hg.ktx (Arc.const x))) ?_
  rw [kBall_prod]
  intro z hz
  constructor
  · change High _ (_ - _)
    rw [add_sub_add_left_eq_sub, ← sub_smul]
    simpa using (show High _ _ from hd hz).smul_price hν
  · change High _ (ktx _ _ - ktx _ _)
    rw [← ktx_sub, sub_self]
    exact High.ktx (hd hz) .zero

omit [HearTheory] in
lemma lane_thru [KmanTheory] {x} (hx : x ∈ lane R.w) (t n) :
    pt t x n ∈ R.thru ftn :=
  H.thru (by zprice [H.le])
    (pt_mem_sea H.w₀ (by zprice []) (lane_voyage H.w₀ hx) t n)

lemma tiny {x} (hx : x ∈ voyage R.w (c 180)) (hp : Price (c 160) x) (t n) :
    pt t x n ∈ R.spot ftn j := by
  refine ⟨H.past (pt_mem_sea H.w₀ (by zprice []) hx t n), ?_⟩
  have a := voyage_afloat H.w₀ (by zprice []) hx
  change Price 0 (rhoAt _ / _)
  rw [rhoAt_pt t n a.sector a.pos, pt_time]
  zprice [hp,val_rho a.sector,H.valid.inv_b t,H.valid.heat.2,H.le]

lemma neck [Neck.NeckTheory] (e : R.T = 1) (hu : R.Full j v u) (ν θ t n) :
    Neck.Both neckGap (fun X => stamp ν u θ (pt t (angle (neckWidth*X)) n)) := by
  have hb := H.valid.b_pos t
  have hg : gapScale R.P.s ftn R.T j t =
      (neckWidth/b R.P.s j t) * burner⁻¹ * neckGap := by
    unfold gapScale neckGap
    rw [e]; change massUnit * _ / _ = _
    have := neckWidth_pos
    have := burner_pos
    field_simp
  have p : Price 0 (neckWidth/b R.P.s j t) := by
    unfold neckWidth
    zprice [H.valid.inv_b t,H.valid.heat.2,H.le]
  refine ((hu.mantle.neck t n).scale neckGap_ok hg (div_pos neckWidth_pos hb) p (by
    unfold burner; zprice [])).congr ?_
  intro X hX
  have hz := H.tiny (lane_voyage H.w₀ (neck_lane H.w₀ hX)) (by zprice [neck_high hX]) t n
  unfold stamp ray
  beta_reduce
  rw [hu.mantle.neutral _ hz]
  unfold pt
  rw [rho_angle, show b R.P.s j t * (neckWidth/b R.P.s j t*X) = neckWidth*X by field_simp]

end Quiet

omit [Loom] in
lemma polar_ear [KmanTheory] {p} {x y} (hx : Afloat x) (hy : y ∈ sector) (h : y ∈ relBall p x)
    {n n' : KS2} (hn : n' ∈ kBall p n) (t : K) :
    (rho y / 2) • n'.1 ∈ earDisc p (pt t x n) := by
  change High _ ((rhoAt _)⁻¹ • (_ - _))
  rw [pt_space,rhoAt_pt _ _ hx.sector hx.pos]
  rw [show (rho y / 2) • n'.1 - (rho x / 2) • n.1 =
    ((rho y - rho x)/2) • n'.1 + (rho x/2) • (n'.1 - n.1) by module]
  zprice [hx.rho_pos.ne',exactPrice_ksph_val n',
    (show High _ _ from hn),mem_relBall.mp ((rho_rel hx.sector hy).mpr h)]

structure Patch (R : Range) (j p : ℝ) (I : Set K) (x : K) : Prop where
  afloat : Afloat x
  nonneg : 0 ≤ p
  time : ∃ t ∈ I, I ⊆ timeDisc R.P t
  spot (t) : t ∈ I → ∀ y ∈ relBall p x, ∀ n, pt t y n ∈ R.spot ftn j
  width (t) : t ∈ I → ∀ n,
    p = R.w ∨ p = R.P.p ∧ High 0 (yRat ftn R.T (pt t x n))

namespace Patch
variable {I : Set K} {p : ℝ} {x : K}
variable (h : Patch R j p I x)
variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A B] {u : TField A} {v : ℝ}
variable [ArcTheory] [ElemTheory] [KmanTheory]
include h

lemma plain (hu : R.Full j v u) (n) :
    Hol (fun z => u 0 (pt z.1 z.2.1 z.2.2)) (I ×ˢ relBall p x ×ˢ kBall p n) := by
  apply hol_prod
  · intro t ht g hg hd
    have hol : Hol (fun y => u 0 (ktx (pt t x n 0) y)) (earDisc p (pt t x n)) := by
      have hs := h.spot t ht x self_relBall n
      rcases h.width t ht n with rfl|⟨rfl,hy⟩
      · exact hu.mantle.annulus _ hs
      · exact hu.mantle.wide _ hs hy
    rw [pt_time] at hol
    have sec {z} hz := sector_rel h.afloat.sector h.afloat.pos.ne' h.nonneg (hd (x := z) hz).1
    have a : Arc (fun z => rho (g z).1 / 2) := by
      simp only [div_eq_mul_inv]
      exact (hol_rho hg.fst @sec).mul (Arc.const _)
    exact hol (a.smul hg.snd.ksph_val)
      (fun z hz => polar_ear h.afloat (sec hz) (hd hz).1 (hd hz).2 t)
  · rintro ⟨y,n'⟩ hd
    obtain ⟨t, ht, sub⟩ := h.time
    have hol := hu.mantle.time _ (h.spot t ht y hd.1 n')
    rw [pt_space,pt_time] at hol
    exact hol.mono sub

lemma stamped (hu : R.Full j v u) (ν θ n) :
    Hol (fun z => stamp ν u θ (pt z.1 z.2.1 z.2.2)) (I ×ˢ relBall p x ×ˢ kBall p n) :=
  (h.plain hu n).congr fun _ hd =>
    (hu.mantle.neutral _ (h.spot _ hd.1 _ hd.2.1 _) _).symm

lemma circle (hr : R.Valid j) (hu : R.Full j v u) (ν θ n) :
    Hol (fun z => stamp ν u θ (pt z.1 z.2.1 (yaw R.Q z.2.2.1 z.2.2.2)))
      (I ×ˢ relBall p x ×ˢ kBall R.P.p 0 ×ˢ kBall p n) := by
  suffices hol : Hol (fun z => u 0 (pt z.2.1 z.2.2.1 (yaw R.Q z.1 z.2.2.2)))
      (kBall R.P.p 0 ×ˢ I ×ˢ relBall p x ×ˢ kBall p n) by
    intro g hg hd
    refine (hol (hg.snd.snd.fst.pair (hg.fst.pair (hg.snd.fst.pair hg.snd.snd.snd)))
      (fun _ hz => ⟨(hd hz).2.2.1, (hd hz).1, (hd hz).2.1, (hd hz).2.2.2⟩)).congr ?_
    exact fun _ hz => (hu.mantle.neutral _ (h.spot _ (hd hz).1 _ (hd hz).2.1 _) _).symm
  apply hol_prod
  · intro φ _ g hg hd
    have ha := Yaw.arc hr.axes.1 (Arc.const φ)
      (fun _ _ => by rw [sub_self]; exact .zero) hg.snd.snd
    exact h.plain hu (yaw R.Q φ n) (hg.fst.pair (hg.snd.fst.pair ha))
      (fun _ hz => ⟨(hd hz).1,(hd hz).2.1,Yaw.move hr.axes.1 (hd hz).2.2 φ⟩)
  · rintro ⟨t,y,n'⟩ hd
    have hol := hu.mantle.yaw _ (h.spot t hd.1 y hd.2.1 n')
    simp only [pt_space,pt_time,Matrix.mulVec_smul] at hol
    simp only [pt, Yaw.val hr.axes.1]
    exact hol

end Patch

namespace Quiet

variable [HearTheory] (H : Quiet R j)
include H

lemma cup {x} (hx : x ∈ cup R.w) (t) : Patch R j R.w (kBall (c 160) t) x where
  afloat := cup_afloat H.w₀ hx
  nonneg := H.w₀
  time := ⟨_,mem_kBall,H.time_sub⟩
  spot y _ _ hz :=
    let h := cup_stay H.w₀ hx hz
    H.tiny (cup_voyage H.w₀ h) (by zprice [cup_exact H.w₀ h]) y
  width _ _ _ := .inl rfl

lemma near {x} (hx : x ∈ near R.w) : Patch R j R.w (kBall (c 160) 0) x where
  afloat := near_afloat H.w₀ hx
  nonneg := H.w₀
  time := ⟨_,mem_kBall,H.time_sub⟩
  spot y _ _ hz :=
    let h := near_stay H.w₀ hx hz
    H.tiny (lane_voyage H.w₀ (near_lane H.w₀ h)) (by zprice [near_price H.w₀ h]) y
  width _ _ _ := .inl rfl

end Quiet

def Hub (R : Range) (j : ℝ) (x : K) : Prop := Price 0 (x / b R.P.s j 0)

omit [Loom] in
lemma dir (σ : Dir) : Price 0 σ.val := by
  cases σ
  · exact Price.one
  · exact Price.one.neg

namespace Quiet
variable (H : Quiet R j) {x : K}
include H

lemma p₀ : 0 ≤ R.P.p := by zprice [H.valid.plan.tier.1]

lemma hub_center (hh : Hub R j x) : Channel.Center R.P x := by
  unfold Hub b at hh
  unfold Channel.Center
  zprice [hh,H.Ll 0,H.valid.heat.1]

lemma hub_time (hh : Hub R j x) {t} (σ : Dir) (ht : Price (c 165) (t - σ.val*x)) :
    t ∈ timeDisc R.P 0 := by
  unfold Hub b at hh
  change High _ _
  zprice [hh,ht,H.Ll 0,H.le,H.valid.plan.tier.2,H.valid.heat.1,dir σ]

lemma hub_rel (hx : x ≠ 0) {y} (hy : y ∈ relBall R.P.p x) :
    Hub R j y ↔ Hub R j x := by
  unfold Hub
  constructor <;> zprice [hx,H.p₀,mem_relBall.mp hy]

lemma off (hh : ¬ Hub R j x) (a : Afloat x)
    {t} (σ : Dir) (ht : Price (c 165) (t - σ.val*x)) (n) :
    ¬ Price 0 (xRat R.P.s j (pt t x n)) := by
  change ¬ Price 0 (rhoAt _ / _)
  rw [rhoAt_pt _ _ a.sector a.pos,pt_time]
  unfold Hub b at hh
  unfold b
  zprice [hh,ht,H.Ll 0,H.Ll t,H.le,H.valid.heat.1,dir σ,H.Llip t 0,val_rho a.sector]

lemma hub_spot (hx : x ∈ far R.P) (hh : Hub R j x) {t} (ht : t ∈ timeDisc R.P 0) (n) :
    pt t x n ∈ R.spot ftn j := by
  have a := far_afloat H.p₀ hx
  refine ⟨H.past (pt_mem_sea H.w₀ (by zprice [])
    (lane_voyage H.w₀ (far_lane H.p₀ H.w₀ hx)) t n), ?_⟩
  change Price 0 (rhoAt _ / _)
  rw [rhoAt_pt _ _ a.sector a.pos,pt_time]
  unfold Hub b at hh
  unfold b
  change High _ _ at ht
  zprice [hh,ht,H.p₀,H.Llip t 0,H.Ll 0,H.Ll t,val_rho a.sector]

variable [Channel.Theory]

lemma hub_window (ho : GlyphOK R.P R.Q R.w) (hx : x ∈ far R.P) (hm : x ∉ Channel.middle R.P)
    {y} (hy : y ∈ Channel.window x ((reach R.P).rad x)) :
    Hub R j y ↔ Hub R j x := by
  rcases ho.ends hx hm with hc|he
  · have ne := (far_pos H.p₀ hx).ne'
    rw [GlyphOK.window_center hc ne] at hy
    exact H.hub_rel ne hy
  · exact iff_of_false (fun h => ho.good.not_center (ho.edge_stay hx he hy).2 (H.hub_center h))
      (fun h => ho.good.not_center he (H.hub_center h))

lemma hub_patch (e : R.T = 1) (ho : GlyphOK R.P R.Q R.w) (hx : x ∈ far R.P) (hh : Hub R j x) :
    Patch R j R.P.p (timeDisc R.P 0) x where
  afloat := far_afloat H.p₀ hx
  nonneg := H.p₀
  time := ⟨0, H.time_sub mem_kBall, .rfl⟩
  spot t ht _ hy := by
    have ne := (far_pos H.p₀ hx).ne'
    apply H.hub_spot _ ((H.hub_rel ne hy).mpr hh) ht
    have hc := H.hub_center hh
    exact (ho.center_stay hx hc ((GlyphOK.window_center hc ne).symm ▸ hy)).1
  width t _ n := by
    have a := far_afloat H.p₀ hx
    refine .inr ⟨rfl,?_⟩
    change High _ (massUnit * R.T / rhoAt _)
    rw [rhoAt_pt _ _ a.sector a.pos,e]
    zprice [far_low H.p₀ hx,val_rho a.sector]

end Quiet

/-! ## Restriction -/

structure Local (R : Range) (j : ℝ) (ν : Phase) extends Quiet R j where
  buffer : R.T = 1
  ok : GlyphOK R.P R.Q R.w
  rate : Price 0 ν

@[expose] def useTime {A : Type} (ν : Phase) (u : TField A) (t : Channel.Field K) : Channel.Field A :=
  fun θ x n => stamp ν u θ (pt (t θ x n) x n)

namespace Local

variable {ν : Phase} {σ : Dir} (H : Local R j ν)
include H

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A B] {u : TField A} {v : ℝ}

lemma width : Channel.Wide R.P (c 160) := H.ok.wide.mono (by zprice [])

lemma crop [Channel.Theory] [Channel.Transfer] [HearTheory] (hu : R.Full j v u)
    {t : Channel.Field K} (ht : Channel.Cool R.P σ (c 160) t)
    (hp : Channel.Cost (c 165) (track (c 160)) (fun θ x n => t θ x n - σ.val * x)) :
    Channel.Cool R.P σ (c 160) (useTime ν (crop R.P.s j u) t) := by
  have col := (Channel.Transfer.restrict hu.bulk H.valid.hot
      ⟨⟨_,H.valid.hot⟩, H.ok.present, H.ok.origin⟩ H.rate (ht.heat (some j))
      H.k₂ (w := c 165) (by zprice [H.le]) (fun θ x hx => hp θ x ⟨x,hx,mem_kBall⟩)).heat R.P.heat
  refine Channel.Color.congr col H.width.ready ?_
  intro θ x hx n
  unfold useTime pt
  rw [rho_half_eq (track_sector (by zprice []) hx)]

end Local

lemma phaseArc (θ : Phase) : Arc (fun _ => θ) := Phase.arc_iff.mpr fun _ => Arc.const _

namespace Local
variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B] {u : TField A} {v : ℝ}
variable {σ : Dir} {ν : Phase} (H : Local R j ν)
include H

lemma extend [Channel.Theory] {f g : Channel.Field A}
    (lift : LiftsOn f.flat (Channel.belt (far R.P))) (hg : Channel.Color R.P σ (reach R.P) g)
    (off : ∀ x ∈ far R.P, ¬ Hub R j x → ∀ θ n, f θ x n = g θ x n)
    (neutral : ∀ x ∈ far R.P, Hub R j x → ∀ θ θ' n, f θ x n = f θ' x n)
    (hub : ∀ x ∈ far R.P, Hub R j x → ∀ θ n, Hol (fun z => f θ z.1 z.2)
      (Channel.window x ((reach R.P).rad x) ×ˢ kBall R.P.p n)) :
    Channel.Color R.P σ (reach R.P) f := by
  have ready := H.ok.ready_aux
  have hol x (hx : x ∈ far R.P) (hm : x ∉ Channel.middle R.P) θ n : Hol (fun z => f θ z.1 z.2)
      (Channel.window x ((reach R.P).rad x) ×ˢ kBall R.P.p n) := by
    by_cases hh : Hub R j x
    · exact hub x hx hh θ n
    intro a ha hd
    refine (hg.hol_end ready x hx hm n ((phaseArc θ).pair ha)
      (fun _ ht => ⟨trivial,hd ht⟩)).congr ?_
    exact fun z ht => (off _ (ready.window_radius hx hm (hd ht).1).1
      (fun hy => hh ((H.hub_window H.ok hx hm (hd ht).1).mp hy)) θ _).symm
  refine Channel.Color.of_mid
    ((hg.mid ready).congr H.ok.good.ready_bare ?_) lift ?_ ?_ ?_
  · exact fun _ _ hx _ => (off _ (ready.sub hx) (fun h => hx.2.1 (H.hub_center h)) _ _).symm
  · intro x hx hm θ θ' n
    by_cases hh : Hub R j x
    · exact neutral x hx hh θ θ' n
    rw [off x hx hh, off x hx hh, hg.neutral x hx hm θ θ']
  · intro x hx hm θ n a ha hd
    exact hol x hx hm θ n ((Arc.const x).pair ha)
      (fun _ ht => ⟨Channel.self_mem_window .., hd ht⟩)
  · intro x hx hm θ n
    have hn : Arc (fun _ => n) := (Arc.const n.1)
    exact hol x hx hm θ n
      ((Arc.const x).add ((Arc.const _).mul Arc.id) |>.pair hn)
      (fun z ht => ⟨⟨z,ht,rfl⟩,mem_kBall⟩)

variable [Channel.Theory] [Channel.Transfer] [ArcTheory] [ElemTheory] [KmanTheory] [HearTheory]

lemma color (hu : R.Full j v u)
    {t : Channel.Field K} (ht : Channel.Cool R.P σ (c 160) t)
    (hp : Channel.Cost (c 165) (track (c 160)) (fun θ x n => t θ x n - σ.val * x))
    (lift : LiftsOn (useTime ν u t).flat (Channel.belt (far R.P))) :
    Channel.Color R.P σ (reach R.P) (useTime ν u t) := by
  have step : (c 160 : ℝ) ≤ c 180 := by zprice []
  have C := (ht.weaken step).mono H.ok.subreach_aux
  have time θ {x} (hx : x ∈ far R.P) n :=
    hp θ x (kThick_anti step (H.ok.far_track hx)) n
  have ready := H.ok.ready_aux
  refine H.extend lift (((H.crop hu ht hp).weaken step).mono H.ok.subreach_aux) ?_ ?_ ?_
  · intro x hx hh θ n
    exact (H.crop_eq _ _ (H.off hh (far_afloat H.p₀ hx) σ (time θ hx n) n)).symm
  · intro x hx hh θ θ' n
    unfold useTime
    rw [C.neutral x hx (H.hub_center hh).not_middle θ θ']
    have hz := H.hub_spot hx hh (H.hub_time hh σ (time θ' hx n)) n
    exact (hu.mantle.neutral _ hz _).trans (hu.mantle.neutral _ hz _).symm
  · intro x hx hh θ n a ha hd
    have hc := H.hub_center hh
    have ha' := C.hol_end ready x hx hc.not_middle n
      ((phaseArc θ).pair ha) (fun _ hz => ⟨trivial,hd hz⟩)
    refine (H.hub_patch H.buffer H.ok hx hh).stamped hu ν θ n (ha'.pair ha) ?_
    rw [← GlyphOK.window_center hc (far_pos H.p₀ hx).ne']
    intro z hz
    have hh' := (H.hub_window H.ok hx hc.not_middle (hd hz).1).mpr hh
    have hy := (ready.window_radius hx hc.not_middle (hd hz).1).1
    exact ⟨H.hub_time hh' σ (time θ hy (a z).2), hd hz⟩

variable [Neck.NeckTheory] [Neck.ExpansionTheory] [Neck.FamilyTheory]

lemma pull (hu : R.Full j v u)
    {t : Rail K} (hg : Glyph R.P R.Q R.w σ t)
    (ht : ∀ q, Price 0 q → Channel.Cool R.P σ (c 160) (t q))
    (hp : Due (track (c 160)) (c 165) (fun q θ x n => t q θ x n - σ.val * x)) :
    Glyph R.P R.Q R.w σ (fun q => useTime ν u (t q)) := by
  have lift : LiftsOn (Rail.eval (fun q => useTime ν u (t q))) (onboard (lane R.w)) := by
    have L := lifts_pt.comp (hg.lifts.pair LiftsOn.id.snd.snd)
      (fun _ h => ⟨trivial,(lane_afloat H.w₀ h.2).sector,trivial⟩)
    exact (hu.lifts H.valid (.inl rfl)).comp
      ((LiftsOn.id.snd.fst.add ((L.apply 0).smul (LiftsOn.const ν))).pair L)
      (fun _ h => ⟨trivial,H.lane_thru h.2 _ _⟩)
  have bound θ y x (hx : x ∈ lane R.w) n : Price v (stamp ν u θ (pt y x n)) :=
    hu.price_thru H.valid (.inl rfl) _ _ (H.lane_thru hx y n)
  have time {q} (hq : Price 0 q) θ {x} (hx : x ∈ lane R.w) n :
      t q θ x n ∈ kBall (c 160) (σ.val * x) :=
    (hp _ hq θ x (kThick_anti (by zprice []) (H.ok.lane_track hx)) n).high (by zprice [])
  have tn {q} (hq : Price 0 q) θ {x} (hx : x ∈ near R.w) n : t q θ x n ∈ kBall (c 160) 0 := by
    have e := time hq θ (near_lane H.w₀ hx) n
    change High _ _ at e ⊢
    zprice [e,near_price H.w₀ hx,dir σ]
  have hol θ y x (hx : x ∈ lane R.w) n :
      Hol (fun z => stamp ν u θ (pt z x n)) (kBall (c 160) y) :=
    H.time hu H.rate (H.lane_thru hx y n) θ
  constructor
  · exact ⟨v,fun _ _ _ _ hx _ => bound _ _ _ hx _⟩
  · exact fun i => lift.coord.apply i
  · intro q hq θ x hx n
    exact (hol θ (σ.val * x) x hx n).comp (hg.qhol _ hq θ x hx n) (fun _ hz =>
      time (by change High _ _ at hz; zprice [hq,hz]) θ hx n)
  · intro q hq
    exact H.color hu (ht q hq) (hp q hq)
      (lift.comp ((LiftsOn.const q).pair LiftsOn.id)
        (fun _ hx => ⟨hq,far_lane H.p₀ H.w₀ hx⟩))
  · intro q hq θ n
    refine Neck.both_substitute_disc
      (f := fun y X => stamp ν u θ (pt y (angle (neckWidth*X)) n)) (a := 0) (r := c 160)
      (fun _ _ => H.neck H.buffer hu ν θ _ n)
      (fun _ hX => hol θ 0 _ (neck_lane H.w₀ hX) n)
      ⟨v,fun _ _ _ hX => bound _ _ _ (neck_lane H.w₀ hX) n⟩ (hg.both q hq θ n) ?_
    intro X hX
    have e := time hq θ (neck_lane H.w₀ hX) n
    change High _ _ at e ⊢
    zprice [e,neck_high hX,dir σ]
  · intro q hq θ θ' x hx n
    change stamp _ _ _ _ = stamp _ _ _ _
    rw [hg.neutral q hq θ θ' x hx]
    have hz := (H.near hx).spot _ (tn hq θ' hx n) _ self_relBall n
    exact (hu.mantle.neutral _ hz _).trans (hu.mantle.neutral _ hz _).symm
  · intro q hq θ x hx n a ha hd
    exact (H.near hx).circle H.valid hu ν θ n
      ((hg.near_hol q hq θ x hx n ha hd).pair ha)
      (fun _ hz => ⟨tn hq θ (near_stay H.w₀ hx (hd hz).1) _, hd hz⟩)

lemma graph [GlyphTheory] (hu : R.Full j v u) {t : Channel.Field K} {α : K}
    (ht : Channel.Cool R.P σ (c 160) t)
    (hp : Channel.Cost (s 570) (track (c 160)) (fun θ x n => t θ x n - σ.val * x))
    (hα : Price (c 165) α) :
    Glyph R.P R.Q R.w σ (fun q => useTime ν u (fun θ x n => t θ x n + α*q)) := by
  refine H.pull hu (t := fun q θ x n => t θ x n + α*q) ?_ ?_ ?_
  · exact (Foundation.cool H.ok (ht.weaken (by zprice []))).add
      ((Glyph.const H.ok α).mul (Glyph.q H.ok) H.ok) H.ok
  · exact fun _ _ => ht.add (Channel.Color.const _ H.width.ready _) H.width.ready
  · intro q hq θ x hx n
    beta_reduce
    rw [add_sub_right_comm]
    zprice [hp θ x hx n,hα,hq]

end Local

section
variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B] {u : TField A} {v : ℝ}
variable [Channel.Theory] [Channel.Transfer] [ArcTheory] [ElemTheory] [KmanTheory]
  [HearTheory] [Neck.NeckTheory] [Neck.ExpansionTheory] [Neck.FamilyTheory] [GlyphTheory]

theorem linseed {S : Stage} {k}
    (hu : (Range.mk k S.P S.Q S.w 1).Full j v u)
    (hv : (Range.mk k S.P S.Q S.w 1).Valid j) (hk : k ≤ c 130) (hs : S.OK) :
    Linseed S u := by
  have H : Local (.mk k S.P S.Q S.w 1) j S.ν := ⟨⟨hv,hk⟩,rfl,hs.good,hs.rate⟩
  have sub := H.thru (r := c 180) (by zprice [H.le])
  have hf : Mass ftn := .inl rfl
  constructor
  · exact ⟨v,fun θ x hx => hu.price_thru hv hf θ x (sub hx)⟩
  · exact fun i => ((hu.lifts hv hf).coord.apply i).mono (Set.prod_mono_right sub)
  · have p := hu.perT hv hf
    exact ⟨fun _ hx => p.phase _ (sub hx), fun _ _ _ hx => p.time _ _ _ (sub hx)⟩
  · exact fun _ _ _ hx => hu.deck_thru hv hf _ _ _ (sub hx)
  · exact fun θ _ _ hx => H.time hu hs.rate (sub hx) θ
  · exact fun σ => H.graph hu (hs.cool σ) (fun _ _ hx _ => hs.price _ _ _ _ hx) (Price.mon _)
  · intro θ θ' t x n hx
    have hz := (H.cup hx t).spot t mem_kBall x self_relBall n
    exact (hu.mantle.neutral _ hz _).trans (hu.mantle.neutral _ hz _).symm
  · intro θ t x n hx a ha hd
    exact (H.cup hx t).circle hv hu S.ν θ n ((Arc.const t).pair ha)
      (fun _ hz => ⟨mem_kBall,hd hz⟩)

end

/-! ## Wall halo -/

omit [Loom] in section
variable {x : K}

lemma wall_voyage {w} : kBall (c 170) wallAngle ⊆ voyage w (c 170) := by
  intro x hx
  refine ⟨.inl ?_,.inr hx⟩
  change High _ _ at hx
  zprice +sign [hx,exactPrice_wallAngle,wallAngle_pos,exact_gate]

lemma wall_sector (hx : x ∈ kBall (c 170) wallAngle) : x ∈ sector :=
  track_sector (by zprice []) (track_stay track_wall hx)

lemma high_rho (hx : x ∈ kBall (c 170) wallAngle) : High (c 170) (rho x - 2) := by
  rw [← rho_wall]
  zprice [val_rho_sub (wall_sector hx) sector_wall,(show High _ _ from hx)]

lemma pt_wide (hx : x ∈ kBall (c 170) wallAngle) (t n) :
    1/2 ≤ krad (space (pt t x n)) := by
  rw [krad_pt _ _ (wall_sector hx)
    (voyage_afloat (w := 0) le_rfl (by zprice []) (wall_voyage hx)).pos]
  suffices 0 < rho x - 2 + 1 by linarith
  zprice +sign [high_rho hx]

lemma pt_wall [KmanTheory] (hx : x ∈ kBall (c 170) wallAngle) (t n) :
    pt t x n ∈ kBall (c 170) (pt t wallAngle n) := by
  change High _ (_ - _)
  unfold pt
  rw [rho_wall, ← ktx_sub, sub_self, ← sub_smul, ← sub_div]
  apply High.ktx .zero
  zprice [high_rho hx,exactPrice_ksph_val n]

end

namespace Quiet

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A B] {u : TField A} {v : ℝ}
variable (H : Quiet R j)
include H

lemma wall_thru [KmanTheory] {x} (hx : x ∈ kBall (c 170) wallAngle) (t n) :
    pt t x n ∈ R.thru ftn :=
  H.thru (by zprice [H.le]) (pt_mem_sea H.w₀ (by zprice []) (wall_voyage hx) t n)

lemma wall_radial [KmanTheory] [ArcTheory] [ElemTheory] (hu : R.Full j v u) (ν θ t n) :
    Hol (fun x => stamp ν u θ (pt t x n)) (kBall (c 170) wallAngle) := by
  have hol := H.wide hu (H.wall_thru mem_kBall t n) (H.xRat_big (pt_wide mem_kBall t n))
    (θ + t • ν)
  simp only [stamp,pt_time]
  intro a ha hd
  have hn : Arc (fun _ => n) := Arc.const n.1
  refine hol ((phaseArc _).pair (hol_pt ((Arc.const t).pair (ha.pair hn))
    (fun _ hz => ⟨trivial,wall_sector (hd hz),trivial⟩))) ?_
  rw [kBall_prod]
  exact fun _ hz => ⟨mem_kBall,kBall_anti (by zprice []) (pt_wall (hd hz) t n)⟩

lemma edge {x} (hx : x ∈ kBall (c 170) wallAngle) : Channel.Edge R.P x := by
  change Price _ ((wallAngle - x) / _)
  zprice [(show High _ _ from hx),H.Ll 0,H.le,H.valid.plan.tier.2]

end Quiet

namespace Local

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A B] {u : TField A} {v : ℝ}
variable {σ : Dir} {ν : Phase} (H : Local R j ν) [Channel.Theory] [Channel.Transfer] [HearTheory]
include H

lemma wall_angle (hu : R.Full j v u) {t x} (ht : t ∈ kBall (c 170) (σ.val * wallAngle))
    (hx : x ∈ kBall (c 170) wallAngle) (θ n) :
    Hol (fun n' => stamp ν u θ (pt t x n')) (kBall R.P.p n) ∧
    (∀ θ', stamp ν u θ (pt t x n) = stamp ν u θ' (pt t x n)) := by
  let d := t - σ.val * x
  have hd : Price (c 165) d := by
    unfold d
    rw [show t - σ.val * x = (t - σ.val * wallAngle) - σ.val * (x - wallAngle) by ring]
    zprice [(show High _ _ from ht),(show High _ _ from hx),dir σ]
  let f : Channel.Field K := fun _ y _ => σ.val * y + d
  have r := H.width.ready
  have hf : Channel.Cool R.P σ (c 160) f :=
    ((Channel.Color.const _ r _).mul (Channel.Color.radius σ r) r).add
      (Channel.Color.const _ r _) r
  have C := H.crop hu hf (fun _ _ _ _ => by simpa [f] using hd)
  have ht' θ n : useTime ν (Hear.crop R.P.s j u) f θ x n = stamp ν u θ (pt t x n) := by
    unfold useTime
    rw [show f θ x n = t by unfold f d; ring]
    exact H.crop_eq _ _ (H.xRat_big (pt_wide hx t n))
  have hw : x ∈ track (c 160) := kThick_anti (by zprice []) (track_stay track_wall hx)
  have hm := (H.edge hx).not_middle
  simp only [← ht']
  exact ⟨C.angle x hw hm θ n, fun _ => C.neutral x hw hm θ _ n⟩

lemma wall [KmanTheory] [ArcTheory] [ElemTheory] (hu : R.Full j v u) (σ : Dir) (n θ) :
    Hol (fun z => stamp ν u θ (pt z.1 z.2.1 z.2.2))
      (kBall (c 170) (σ.val * wallAngle) ×ˢ kBall (c 170) wallAngle ×ˢ kBall R.P.p n) :=
  hol_prod (fun _ ht => hol_prod (fun _ hx => (H.wall_angle hu ht hx θ n).1)
    (fun _ _ => H.wall_radial hu _ _ _ _))
    (fun z hz => (H.time hu H.rate (H.wall_thru hz.1 _ z.2) θ).mono
      (kBall_anti (by zprice [])))

end Local

/-! ## Reference graph -/

open WGeo

namespace Coat

variable [Channel.Theory] {P : Plan} {σ : Dir} {r : ℝ} {f : Channel.Field K}

lemma radial {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {g : Channel.Field A} (hf : Channel.Cool P σ r g) (hw : Channel.Wide P r)
    {x} (hx : x ∈ track r) (θ n) :
    Hol (fun y => g θ y n) (disc r x) := by
  intro a ha hd
  have hn : Arc (fun _ => n) := Arc.const n.1
  exact hf.hol hw.broad _ hx θ n ((phaseArc θ).pair (ha.pair hn))
    (fun _ hz => ⟨mem_kBall,hd hz,mem_kBall⟩)

lemma angle (hf : Channel.Cool P σ r f) (hw : Channel.Wide P r)
    {x} (hx : x ∈ track r) (θ n) :
    Hol (f θ x) (kBall (2*P.p) n) :=
  fun _ ha hd => hf.hol hw.broad _ hx θ n ((phaseArc θ).pair ((Arc.const _).pair ha))
    (fun _ hz => ⟨mem_kBall,mem_kBall,hd hz⟩)

lemma price_kR [KmanTheory] (hf : Channel.Cool P σ r f) (hw : Channel.Wide P r)
    {x} (hx : x ∈ track r) (θ) {c : K} {p : ℝ}
    (hp : ∀ n, Price p (f θ x n - c)) (i n) :
    Price (p - 2*P.p) (kRderiv i (f θ x) n) := by
  obtain ⟨k,hk,_⟩ := hw.width
  have hol := angle hf hw hx θ n
  have h := WidthOp.price (D := kRderiv i) (by zprice [hk.tier.1])
    (hol.sub (Hol.const c)) (fun _ _ => hp _) n mem_kBall
  have d := hasDifZ_pull_ks2 hol (kRframe i n)
  unfold kRderiv at h ⊢
  rw [(d.sub (HasDifZ.const c)).difZ] at h
  rw [d.difZ]
  simpa only [sub_zero,Nat.cast_one,one_mul] using h

lemma price_inv [ArcTheory] (hf : Channel.Cool P σ r f) (hw : Channel.Wide P r)
    (θ n) (hz : f θ 0 n = 0) {p} (hp : ∀ x ∈ track r, Price p (f θ x n))
    {x} (hx : x ∈ track r) : Price (p-r) (x⁻¹ * f θ x n) := by
  obtain rfl|hne := eq_or_ne x 0
  · rw [hz,mul_zero]; exact .zero
  by_cases h : High r x
  · obtain ⟨v,hv⟩ := exists_exact hne
    have e := (radial hf hw track_zero θ n).price_sub_disc
      (fun _ hy => hp _ (track_stay track_zero hy))
      (show High r (x-0) from by simpa) mem_kBall (show Price v (x-0) from by simpa using hv.price)
    rw [hz, sub_zero] at e
    zprice [hv,e]
  · zprice [h,hp x hx]

end Coat

omit [Loom] in section
lemma smul_cross (v w : KV 3) (c : K) : c • cross3 v w = cross3 (c • v) w := by
  funext i
  fin_cases i <;> simp [cross3,arr3] <;> ring

lemma price_cross {v w : KV 3} {p} (hv : Price p v) (hw : Price 0 w) :
    Price p (cross3 v w) := by
  refine price_pi_iff.mpr fun i => ?_
  have h i j : Price p (v i * w j) := by simpa using (hv.apply i).mul (hw.apply j)
  fin_cases i <;> exact (h _ _).sub (h _ _)

lemma arc_cross {v w : K → KV 3} (hv : Arc v) (hw : Arc w) :
    Arc (fun t => cross3 (v t) (w t)) := by
  refine arc_pi_iff.mpr fun i => ?_
  have h i j := (hv.apply i).mul (hw.apply j)
  fin_cases i <;> exact (h _ _).sub (h _ _)
end

lemma ready [Channel.Theory] [ArcTheory] [ElemTheory] [KmanTheory] [Neck.NeckTheory]
    {S : Stage} {g₀}
    (he : Era S.P S.ν g₀ S.G) (h : GlyphOK S.P S.Q S.w) (hr : Price 0 S.ν) :
    S.OK := by
  have hw : Channel.Wide S.P (c 160) := h.wide.mono (by zprice [])
  have cool (σ : Dir) : Channel.Cool S.P σ (c 160)
      (fun θ x n => S.G.face σ θ x n - σ.val * x) :=
    (he.cool σ).sub ((Channel.Color.const _ hw.ready _).mul
      (Channel.Color.radius σ hw.ready) hw.ready) hw.ready
  have cost (σ) := (cool σ).cost hw (fun _ _ hx _ => he.price _ _ _ _ hx)
  refine ⟨h,hr,he.start,he.plus,he.minus,he.match_cut,he.cool,
    fun σ => Foundation.cool h ((he.cool σ).weaken (by zprice [])),
    (fun σ θ _ _ hx => (cost σ θ _ hx _).mono (by zprice [])), ?_, ?_⟩
  · intro σ θ x n hx
    have p := (Coat.radial (cool σ) hw hx θ n).price_difZ_disc
      (fun _ hy => cost σ θ _ (track_stay hx hy) n) mem_kBall Price.one
    have d := HolAt.hasDifZ ⟨_,Coat.radial (he.cool σ) hw hx θ n⟩ 1
    rw [(d.sub ((HasDifZ.const σ.val).mul HasDifZ.id)).difZ, zero_mul, zero_add, mul_one] at p
    exact p.mono (by zprice [])
  · intro σ θ x n hx
    rw [KS2.grad,smul_cross]
    refine price_cross (price_pi_iff.mpr fun i => ?_) (exactPrice_ksph_val n).price
    have hz : kRderiv i (S.G.face σ θ 0) n = 0 := by
      unfold kRderiv
      simp only [he.start,difZ_const]
    exact (Coat.price_inv
      ((he.cool σ).kRderiv hw.ready ((he.cool σ).bounded hw) i) hw θ n hz
      (fun y hy => Coat.price_kR (he.cool σ) hw hy θ (cost σ θ y hy) i n) hx).mono
        (by zprice [h.tier.2])

omit [Loom] in
lemma wall_price [KmanTheory] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {p : ℝ} {f : K → A}
    (hol : Hol f (kBall (c 170) wallAngle))
    (hp : ∀ x ∈ kBall (c 170) wallAngle, x ≤ wallAngle → Price p (f x)) :
    ∀ x ∈ kBall (c 170) wallAngle, Price p (f x) :=
  (track_border (by zprice [])).through_right.price_of hol (fun _ h => hp _ h.1 h.2.2)

lemma wall_conormal [Channel.Theory] [ArcTheory] [ElemTheory]
    {P : Plan} {σ : Dir} {f : Channel.Field K} (hw : Channel.Wide P (c 160))
    (hf : Channel.Cool P σ (c 160) f) (θ n) :
    Hol (fun x => Glass.conormal (f θ) x n) (kBall (c 170) wallAngle) := by
  intro a ha hd
  have sec : Set.MapsTo a delta sector := fun _ ht => wall_sector (hd ht)
  have ds : Set.MapsTo a delta (disc (c 160) wallAngle) := fun _ ht =>
    kBall_anti (by zprice []) (hd ht)
  have rv : Arc (fun z => (Glass.radius (a z))⁻¹) := by
    have ar := (hol_rho ha sec).mul (Arc.const (2:K)⁻¹)
    have ep z (hz : z ∈ delta) : ExactPrice 0 (rho (a z) * (2:K)⁻¹) := by zprice [high_rho (hd (x := z) hz)]
    refine (ar.inv (fun _ ht => (ep _ ht).price) (ep _ zero_mem_delta).low).congr ?_
    intro z hz
    beta_reduce
    rw [← div_eq_mul_inv,rho_half_eq (sec hz)]
    rfl
  have hb := hf.bounded hw
  have dx := Coat.radial (hf.radialDeriv hw.broad hb) hw track_wall θ n ha ds
  have grad : Arc (fun z => KS2.grad (f θ (a z)) n) :=
    arc_cross (arc_pi_iff.mpr fun i =>
      Coat.radial (hf.kRderiv hw.ready hb i) hw track_wall θ n ha ds) (Arc.const n.1)
  have cos := ha.cos (fun _ hz => (sector_price (sec hz)).sub (sector_price (sec zero_mem_delta)))
  exact (Arc.const (-1:K)).ktx ((((Arc.const 1).add cos).mul dx).smul
    (Arc.const n.1) |>.add (rv.smul grad))

lemma defect [Channel.Theory] [Channel.Transfer] [ArcTheory] [ElemTheory] [KmanTheory]
    {S : Stage} {k : ℝ} {g₀ : LabTen} (hk : k ≤ c 130) (hv : S.P.Valid k)
    (hi : S.P.Bulk k (fun θ z => (g₀ θ z)⁻¹))
    (he : Era S.P S.ν g₀ S.G) (hs : S.OK) (σ θ x n) (hx : x ∈ lane S.w) :
    Price (10 * (s 800 : ℝ)) (S.G.residual S.ν g₀ σ θ x n) := by
  have hw : Channel.Wide S.P (c 160) := hs.good.wide.mono (by zprice [])
  have hol : Hol (fun y => S.G.residual S.ν g₀ σ θ y n) (kBall (c 170) wallAngle) := by
    have C := Channel.Transfer.restrict hi hv hs.good.good hs.rate (hs.cool σ)
      (by zprice [hk]) (w := s 570) (by zprice [hk])
      (fun _ _ hy _ => hs.price _ _ _ _ ⟨_,hy,mem_kBall⟩)
    intro a ha hd
    have xi := wall_conormal hw (hs.cool σ) θ n ha hd
    have inv := Coat.radial C hw track_wall θ n ha (fun _ ht =>
      kBall_anti (by zprice []) (hd ht))
    exact xi.bilinear (inv.bilinear xi (Matrix.mulVecBilin K K)) (dotProductBilin K K)
  have price y (hy : 0 < y) (e : y ≤ wallAngle) :=
    he.residual σ θ y n ⟨hy.le,e⟩ hy.ne'
  rcases hx.2 with e|e
  · exact price x (lane_afloat hs.good.w0 hx).pos e
  · exact wall_price hol (fun y hy => price y
      (voyage_afloat hs.good.w0 (by zprice []) (wall_voyage hy)).pos) x
      (kBall_anti (by zprice []) e)

/-! ## The overlapping sentinels -/

/-- To compare symbols through the far reaches, it suffices to compare
them on moderately large bands at both ends; the neck fills the gap.
At the wall itself we use continuation, so in fact get a slightly
larger through-domain. -/
lemma far_price [Neck.ExpansionTheory] [KmanTheory]
    {P : Plan} {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (hp : 0 ≤ P.p) {f : K → A} {p : ℝ}
    (hb : Neck.Both neckGap (fun X => f (angle (neckWidth * X))))
    (hw : Hol f (kBall (c 170) wallAngle))
    (ho : ∀ x ∈ far P, x ≤ wallAngle → Price (-(s 500 : ℝ)) (rho x)⁻¹ → Price p (f x))
    (hi : ∀ x ∈ far P, x ≤ wallAngle → Price (-(s 440 : ℝ)) (bodyR x) → Price p (f x)) :
    ∀ x ∈ far P ∪ kBall (c 170) wallAngle, Price p (f x) := by
  have wall := wall_price hw (fun x hx h => ho x
    (far_closed ⟨by
      change High _ _ at hx
      zprice +sign [hx,wallAngle_pos,exactPrice_wallAngle,exact_burn]
    , h⟩) h (by zprice [high_rho hx]))
  have belt : ∀ X ∈ Neck.belt neckGap, Price p (f (angle (neckWidth * X))) := by
    apply hb.sentinel
    · refine fun _ hq => ⟨1,zero_lt_one,fun X hX e =>
        (ho _ (far_closed (neck_interval hX)) (neck_interval hX).2 ?_).mono hq.le⟩
      rw [rho_angle]; unfold neckWidth
      zprice [e]
    · refine fun _ hq => ⟨1,zero_lt_one,fun X hX e =>
        (hi _ (far_closed (neck_interval hX)) (neck_interval hX).2 ?_).mono hq.le⟩
      rw [bodyR,rho_angle]; unfold neckWidth
      unfold neckGap neckWidth burner at e
      zprice [e]
  rintro x (hx|hx)
  · rcases hx.2 with e|e
    · by_cases h : Price (-(s 500 : ℝ)) (rho x)⁻¹
      · exact ho x hx e h
      by_cases h' : Price (-(s 440 : ℝ)) (bodyR x)
      · exact hi x hx e h'
      unfold bodyR at h'
      have a := far_afloat hp hx
      have z := belt _ (neck_of a.pos (by zprice [h,val_rho a.sector])
        (by zprice [h',val_rho a.sector]))
      rwa [mul_div_cancel₀ _ neckWidth_pos.ne', angle_rho a.sector] at z
    · exact wall x (kBall_anti (by zprice []) e)
  · exact wall x hx

/-- Cost and isotropy to the comparison accuracy. -/
structure Level (S : Stage) (g₀ g : LabTen) (x : K) : Prop where
  light (θ t n) : Price 0 (S.stain g₀ g θ t x n)
  uniform (θ t) (n : KS2) (θ' t') (n' : KS2)
    (O : KMat 3 3) (ho : Oᵀ * O = 1) (hd : O.det = 1) (hn : O *ᵥ n.1 = n'.1) :
    Price (s 425)
      (S.stain g₀ g θ' t' x n' - enlarge O * S.stain g₀ g θ t x n * (enlarge O)ᵀ)

namespace Quiet

lemma level [Neck.ExpansionTheory] [Neck.NeckTheory] [ArcTheory]
    [ElemTheory] [KmanTheory] [HearTheory]
    {S : Stage} {g₀ g : LabTen} (H : Quiet R j) (e : R.T = 1)
    (h₀ : R.Full j 0 g₀) (h : R.Full j 0 g)
    (ho : ∀ x ∈ far R.P, x ≤ wallAngle → Price (-(s 500 : ℝ)) (rho x)⁻¹ → Level S g₀ g x)
    (hi : ∀ x ∈ far R.P, x ≤ wallAngle → Price (-(s 440 : ℝ)) (bodyR x) → Level S g₀ g x) :
    ∀ x ∈ far R.P ∪ kBall (c 170) wallAngle, Level S g₀ g x := by
  have both θ t n : Neck.Both neckGap (fun X => S.stain g₀ g θ t (angle (neckWidth*X)) n) := by
    unfold Stage.stain bodyR
    simp only [rho_angle, div_eq_mul_inv]
    exact (((Neck.Both.const neckGap_ok neckWidth).mul (.id neckGap_ok)).mul
      (.const neckGap_ok massUnit⁻¹)).smul
      ((H.neck e h S.ν θ t n).sub (H.neck e h₀ S.ν θ t n))
  have hol θ t n : Hol (fun x => S.stain g₀ g θ t x n) (kBall (c 170) wallAngle) := by
    unfold Stage.stain bodyR
    simp only [div_eq_mul_inv]
    exact ((hol_rho.mono (fun _ hx => wall_sector hx)).mul (Hol.const massUnit⁻¹)).smul
      ((H.wall_radial h S.ν θ t n).sub (H.wall_radial h₀ S.ν θ t n))
  intro x hx
  constructor
  · intro θ t n
    exact far_price H.p₀ (f := fun x => S.stain g₀ g θ t x n) (both ..) (hol ..)
      (fun _ a b c => (ho _ a b c).light _ _ _) (fun _ a b c => (hi _ a b c).light _ _ _) x hx
  · intro θ t n θ' t' n' O i d hn
    refine far_price H.p₀ (f := fun x => S.stain g₀ g θ' t' x n' -
      enlarge O * S.stain g₀ g θ t x n * (enlarge O)ᵀ) ?_ ?_
      (fun _ a b c => (ho _ a b c).uniform _ _ _ _ _ _ O i d hn)
      (fun _ a b c => (hi _ a b c).uniform _ _ _ _ _ _ O i d hn) x hx
    · exact (both ..).sub (((Neck.Both.const neckGap_ok _).mul (both ..)).mul (.const neckGap_ok _))
    · exact (hol ..).sub (((Hol.const _).mul (hol ..)).mul (.const _))

end Quiet

/-! ## Delivery criterion -/

abbrev baseRange (S : Stage) (k : ℝ) (Q : KMat 3 3) : Range := ⟨k,S.P,Q,S.w,1⟩

lemma certify
    [Channel.Theory] [Channel.Transfer] [ArcTheory] [ElemTheory] [KmanTheory]
    [HearTheory] [Neck.NeckTheory] [Neck.ExpansionTheory] [Neck.FamilyTheory] [GlyphTheory]
    {S : Stage} {k Q g₀ g} {q : Pilot}
    (hv : (baseRange S k Q).Valid j) (hk : k ≤ c 130)
    (h₀ : (baseRange S k Q).Full j 0 g₀) (h : (baseRange S k Q).Full j 0 g)
    (hgi : S.P.Bulk k (fun θ z => (g₀ θ z)⁻¹))
    (close : ∀ θ z, z ∈ (baseRange S k Q).thru ftn → Price (s 570) (g₀ θ z - kBg z))
    (he : Era S.P S.ν g₀ S.G)
    (ok : GlyphOK S.P S.Q S.w) (rate : Price 0 S.ν) (pivot : High S.w (S.Q - Q))
    (ho : ∀ x ∈ far S.P, x ≤ wallAngle → Price (-(s 500 : ℝ)) (rho x)⁻¹ → Level S g₀ g x)
    (hi : ∀ x ∈ far S.P, x ≤ wallAngle → Price (-(s 440 : ℝ)) (bodyR x) → Level S g₀ g x)
    (model : ∀ θ t x n, x ∈ near S.w → Price (s 500) (S.on g θ t x n - S.shape q x n)) :
    Payload S g₀ g q := by
  have H : Local (baseRange S k Q) j S.ν := ⟨⟨hv,hk⟩,rfl,{ ok with ortho := hv.axes.1 },rate⟩
  have hs := ready he ok rate
  have glyph {u : LabTen} (hu : (baseRange S k Q).Full j 0 u) σ :
      Glyph S.P S.Q S.w σ (S.pull u σ pitch) :=
    (H.graph hu (hs.cool σ) (fun _ _ hx _ => hs.price _ _ _ _ hx)
      (α := pitch) (by unfold pitch; zprice [])).pivot H.ok ok.ortho pivot
  have level := H.level rfl h₀ h ho hi
  have cl θ t x n (hx : x ∈ lane S.w) : Price (s 570) (S.on g₀ θ t x n - kBg (pt t x n)) :=
    close _ _ (H.lane_thru hx t n)
  refine ⟨hs,glyph h,glyph h₀,cl, ?_, defect hk hv.plan hgi he hs,
    (fun _ _ x _ hx => (level x (.inl hx)).light _ _ _),
    (fun x hx => (level x (.inl hx)).uniform), model, H.wall h,
    (fun _ n θ _ _ _ hz => (H.wall_angle h hz.1 hz.2.1 θ n).2 _), ?_⟩
  · intro σ a ha θ x n hx
    let t := S.G.face σ θ x n
    let b := kBg (pt 0 x n)
    have hol : Hol (fun y => S.on g₀ θ y x n - b) (disc (c 160) t) :=
      (H.time h₀ rate (H.lane_thru hx t n) θ).sub (Hol.const b)
    have cost y : Price (s 570) (S.on g₀ θ y x n - b) := by
      simpa only [b,kBg,pt_space] using cl θ y x n hx
    have d : Price ((s 800 : ℝ) - s 470) ((t + pitch*a) - t) := by
      rw [add_sub_cancel_left]
      unfold pitch
      zprice [ha]
    have p := hol.price_sub_disc (fun y _ => cost y)
      (d.high (by zprice [])) mem_kBall d
    rw [sub_sub_sub_cancel_right] at p
    exact p.mono (by zprice [])
  · intro σ n θ t x hz
    have p := (level x (.inr hz.2.1)).light θ t n
    have close' : Price (s 570) (S.on g₀ θ t x n - kBg (pt t x n)) :=
      close _ _ (H.wall_thru hz.2.1 t n)
    rw [← sub_add_sub_cancel _ (S.on g₀ θ t x n)]
    refine Price.add ?_ close'
    unfold Stage.stain bodyR at p
    have ex : ExactPrice (-(s 800 : ℝ)) (rho x / massUnit) := by zprice [high_rho (x := x) hz.2.1]
    zprice [p,ex]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Unpack
