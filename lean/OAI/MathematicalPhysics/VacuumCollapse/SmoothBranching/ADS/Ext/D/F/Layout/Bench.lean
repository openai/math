module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout.LayoutBench
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Paraxial estimates

Second-order expansion of the rays at tangency. The rays, their
slope and their intercept are given by one parabola, up to a
cubic error in position and quadratic error in slope. We will use
this with zero axial pitch and positive curvature for D rays.

Also treats reading slope in the meridian frame, including
compatibility between parabolas at nearby seats.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout.Bench

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Set
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]
variable {c : Chance} (d : Bench c)

local notation "g" => c.b.gPocket
open Geo (MeridianTheory Short)

/-- Coefficient changing momentum tilt into slope. -/
def A : K := d.mtx⁻¹ 2 2 / d.h

/-- Curvature at the seat. -/
def k : K := connection g d.seat d.n₀ 2 / d.h^2

/-- Depth slope of the ray from r. -/
def V (z : Arg) : K := (d.arc z).2 2 / (d.arc z).2 3

namespace Good

variable {d} (v : d.Good)
include v

variable [MeridianTheory]

theorem gxx : ExactPrice 0 (d.mtx⁻¹ 2 2) :=
  ⟨Radar.inverse_price v.frame 2 2, Radar.inverse_radial v.frame⟩

theorem A_exact : ExactPrice 0 d.A := by
  simpa only [A, sub_zero] using v.gxx.div v.h_exact

variable [ArcTheory] [Short]

theorem X_diff {z} (hz : High (b c) z) :
    HasDifZ (fun y => d.X (z.1,y)) z.2 1 (d.V z) := by
  refine (((v.affine hz).fst.apply 2).sub (.const _)).congr_value ?_
  rw [sub_zero, V, div_eq_inv_mul]
  rfl

theorem V_hol : Hol d.V (pool (b c)) :=
  (v.arc_hol.snd.apply 2).div (v.arc_hol.snd.apply 3)
    (fun _ hz => ⟨v.arc_price hz 3, v.arc_fast hz⟩)

theorem V_price {z} (hz : High (b c) z) : Price 0 (d.V z) := by
  simpa only [V, sub_zero] using (v.arc_price hz 2).div (v.arc_fast hz)

theorem V_zero : d.V 0 = 0 := by
  simp [V, v.arc_zero, v.tangent]

theorem Vy : HasDifZ (fun y => d.V (0,y)) 0 1 (-d.k) := by
  have q := (v.affine High.zero).snd
  refine ((q.apply 2).div (q.apply 3) (v.arc_fast High.zero).ne_zero).congr_value ?_
  change (((d.arc 0).2 3)⁻¹ * -_ * (d.arc 0).2 3 - (d.arc 0).2 2 * _) /
    (d.arc 0).2 3 ^ 2 = _
  rw [v.arc_zero]
  simp only [v.tangent, zero_mul, sub_zero, k]
  change (d.h⁻¹ * -_ * d.h) / d.h^2 = _
  field_simp [v.speed.ne_zero]

theorem Vq : HasDifZ (fun q => d.V ((q,0),0)) 0 1 d.A := by
  have dn : HasDifZ (fun q => (d.arc ((q,0),0)).2) 0 1 (d.mtx⁻¹ *ᵥ ex) := by
    refine pool_congr (r := b c) High.zero
      (((HasDifZ.const d.mtx⁻¹).mulVecZ v.p_q).congr_value ?_) ?_
    · rw [Matrix.zero_mulVec, zero_add]
    · intro q hq
      rw [v.arc_launch (hq.pair High.zero), init]
      simp only [here_zero, mtx]
  refine ((dn.apply 2).div (dn.apply 3) (v.arc_fast High.zero).ne_zero).congr_value ?_
  change (_ * (d.arc 0).2 3 - (d.arc 0).2 2 * _) / (d.arc 0).2 3 ^ 2 = _
  rw [v.arc_zero]
  have g2 : (d.mtx⁻¹ *ᵥ ex) 2 = d.mtx⁻¹ 2 2 := by
    simp [Matrix.mulVec,ex]
  simp only [v.tangent, zero_mul, sub_zero, A, g2]
  change (_ * d.h) / d.h ^ 2 = _
  field_simp [v.speed.ne_zero]

theorem V_dif (q y) : difZ d.V 0 ((q,0),y) = d.A*q - d.k*y := by
  have h := pool_at v.V_hol High.zero
  have qd : d.A = difZ d.V 0 ((1,0),0) :=
    v.Vq.uniq (((HasDifZ.id.pair (.const 0)).pair (.const 0)).comp h)
  have yd : -d.k = difZ d.V 0 (0,1) :=
    v.Vy.uniq (((HasDifZ.const 0).pair HasDifZ.id).comp h)
  rw [show ((q,0),y) = q • (((1,0),0) : Arg) + y • (0,1) by
        ext <;> simp,
      h.difZ_dir_add, h.difZ_dir_smul, h.difZ_dir_smul, ← qd, ← yd, smul_eq_mul, smul_eq_mul]
  ring

theorem k_price : Price (-(b c)) d.k := by
  have hy : Hol (fun y => d.V (0,y)) (disc (b c) 0) := by
    rw [← pool_eq]
    exact v.V_hol.comp ((Hol.const _).pair Hol.id) (fun _ => High.zero.pair)
  have s := hy.price_difZ_disc (p := 0)
    (by rw [← pool_eq]; exact fun _ h => v.V_price (High.zero.pair h)) mem_disc_self Price.one
  simpa [v.Vy.difZ] using s

end Good

theorem b_pos (c : Chance) : 0 < b c := by
  unfold b step a
  have := w_pos c
  positivity

theorem cost_pos (c : Chance) : 0 < cost c := mul_pos (by norm_num) (b_pos c)

/-- Parabola term a q y - k y²/2. -/
def deltaX (q y : K) : K := (d.A*q - d.k/2*y)*y

theorem delta_hol (q) {S} : Hol (d.deltaX q) S :=
  ((Hol.const _).sub ((Hol.const _).mul Hol.id)).mul Hol.id

theorem delta_diff (q y) : HasDifZ (d.deltaX q) y 1 (d.A*q-d.k*y) := by
  refine (((HasDifZ.const _).sub
    ((HasDifZ.const (d.k/2)).mul HasDifZ.id)).mul HasDifZ.id).congr_value ?_
  ring

namespace Good
variable [MeridianTheory] [ArcTheory] [Short] {d} (v : d.Good)
include v

theorem V_error {t q r y} (ht : b c < t) (hq : Price t q)
    (hr : Price (2*t - b c) r) (hy : Price t y) :
    Price (2*t-2*b c) (d.V ((q,r),y) - (d.A*q-d.k*y)) := by
  have zr := ((hq.pair (hr.mono (by linarith only [ht]))).pair hy).high ht
  have z₀ := (hq.pair (Price.zero (A := K))).pair hy
  rw [← sub_add_sub_cancel _ (d.V ((q,0),y))]
  refine Price.add ?_ ?_
  · have dif : Price (2*t-b c) (((q,r),y) - ((q,0),y)) := by
      simp only [Prod.mk_sub_mk, sub_self, sub_zero]
      exact (Price.zero.pair hr).pair Price.zero
    exact (pool_gap v.V_hol (fun _ => v.V_price) zr (z₀.high ht) dif).mono (by linarith only)
  · have e := linear_error v.V_hol (fun _ => v.V_price) (z₀.high ht) z₀
    rw [v.V_zero, v.V_dif, sub_zero] at e
    exact e.mono (by linarith only)

omit [Request] [Design] [Forecast] [Short] [MeridianTheory] v in
theorem accumulate {F : K → K} {r p y} (h : Hol F (pool r))
    (hp : ∀ y, High r y → Price p (difZ F y 1)) (hy : High r y) :
    Price (p+r) (F y - F 0) := by
  rw [pool_eq] at h
  refine h.price_sub_disc_of_dir (fun u hu => ?_) (by rw [← pool_eq]; exact hy) mem_disc_self
  have hi := (h.at_disc hu).difZ_dir_smul y 1
  rw [smul_eq_mul, mul_one] at hi
  rw [sub_zero, hi, smul_eq_mul, mul_comm]
  rw [← pool_eq] at hu
  exact (hp u hu).mul hy.price

variable {t : ℝ} (ht : cost c < t) {q x r y : K} (hq : Price t q) (hy : Price t y)
include ht hq hy

theorem X_error (hr : Price (2*t-b c) r) :
    Price (3*t-cost c) (d.X ((q,r),y) - r - d.deltaX q y) := by
  unfold cost at ht ⊢
  have hb := b_pos c
  have bp : b c < t-b c := by linarith only [hb,ht]
  have qr : High (b c) (q,r) := (hq.high (by linarith only [hb,ht])).pair
    (hr.high (by linarith only [hb,ht]))
  let F (y : K) := d.X ((q,r),y) - d.deltaX q y
  have h : Hol F (pool (t-b c)) :=
    (v.X_hol.comp ((Hol.const _).pair Hol.id)
      (fun _ u => qr.pair (High.mono u bp.le))).sub (d.delta_hol _)
  have f0 : F 0 = r := by simp [F,deltaX,v.X_launch qr]
  rw [sub_right_comm]
  change Price _ (F y-r)
  rw [← f0, show 3*t-5*b c=2*(t-b c)-2*b c+(t-b c) by ring]
  refine accumulate h (fun u hu => ?_) (hy.high (by linarith only [hb]))
  have D := ((v.X_diff (qr.pair (hu.mono bp.le))).sub (d.delta_diff q u)).difZ
  change difZ F u 1 = _ at D
  rw [D]
  exact v.V_error bp (hq.mono (by linarith only [hb]))
    (hr.mono (by linarith only [hb])) hu.price

omit ht in
theorem delta_price :
    Price (2*t-b c) (d.deltaX q y) := by
  unfold deltaX
  zprice [hq,hy,v.k_price,v.A_exact,b_pos c]

theorem R_error (hx : Price (2*t-b c) x) :
    Price (3*t-cost c) (d.R ((q,x),y) - (x - d.deltaX q y)) := by
  have hb := b_pos c
  have bp : b c < t := by unfold cost at ht; linarith only [hb,ht]
  have z := ((hq.pair (hx.mono (by linarith only [bp]))).pair hy).high ht
  have r := hx.sub (v.delta_price hq hy)
  have xr := v.X_error ht hq hy r
  have hr := r.high (show 3*b c < _ by unfold cost at ht; linarith only [ht,hb])
  refine ((v.socket₃.basin z).price_fixed_iff hr).mpr ?_
  unfold residual; dsimp only
  convert xr.neg using 1
  ring

/-- Expansion of the generating function as a quadratic in the
tilt (the remainder is order four). This is for cancellation in
payment by moments. -/
theorem phase_error (h' : 2*cost c < t) (hx : Price (2*t-b c) x) :
    Price (4*t - 2*cost c)
      (d.G ((q,x),y) - (d.G ((0,x),y) + q * (x - d.deltaX (q/2) y))) := by
  have hb := b_pos c
  have bp : cost c < t-b c := by unfold cost at h' ⊢; linarith only [h',hb]
  have m {r : K} (hr : High (t-b c) r) : High (cost c) ((r,x),y) :=
    ((hr.mono bp.le).pair (hx.high (by linarith only [bp,ht,hb]))).pair (hy.high ht)
  let a := x + d.k/2*y^2
  let b₀ := d.A*y/2
  let F (r : K) := d.G ((r,x),y) - r*(a - b₀*r)
  have hf : Hol F (pool (t-b c)) :=
    (v.G_hol.comp ((Hol.id.pair (.const x)).pair (.const y)) (fun _ => m)).sub
      (Hol.id.mul ((Hol.const _).sub ((Hol.const _).mul Hol.id)))
  have hp (r) (hr : High (t-b c) r) :
      Price (3*(t-b c)-cost c) (difZ F r 1) := by
    have lift : HasDifZ (fun r => ((r,x),y)) r 1 ((1,0),0) :=
      (HasDifZ.id.pair (.const x)).pair (.const y)
    have d0 := lift.comp (pool_at v.G_hol (m hr))
    rw [v.dG (m hr)] at d0
    have diff : HasDifZ (fun r => d.G ((r,x),y)) r 1 (d.R ((r,x),y)) := by
      simpa using d0
    have e : difZ F r 1 = d.R ((r,x),y) - (x - d.deltaX r y) := by
      refine ((diff.sub (HasDifZ.id.mul
        ((HasDifZ.const a).sub ((HasDifZ.const b₀).mul HasDifZ.id)))).congr_value ?_).difZ
      unfold a b₀ deltaX; ring
    rw [e]
    exact v.R_error bp hr.price (hy.mono (by linarith only [hb]))
      (hx.mono (by linarith only [hb]))
  have e : d.G ((q,x),y) - (d.G ((0,x),y) + q * (x - d.deltaX (q/2) y)) = F q - F 0 := by
    unfold F a b₀ deltaX
    ring
  rw [e]
  exact (accumulate hf hp (hq.high (by linarith only [hb]))).mono
    (by unfold cost; linarith only [hb])

end Good

namespace Family

variable {I T : Type} [Reps I T] {S : Set I} {D : I → Bench c} (F : Family S D)
include F

theorem A : LiftsOn (fun i => (D i).A) S :=
  ((F.inv.apply 2).apply 2).div F.h (fun i h => (F.good i h).speed.ne_zero)

variable [MeridianTheory] [Short] [ArcTheory] [GenericTheory]

theorem V {z} (l : LiftsOn z S) (m : ∀ i ∈ S, High (b c) (z i)) :
    LiftsOn (fun i => (D i).V (z i)) S :=
  ((F.arc l m).snd.apply 2).div ((F.arc l m).snd.apply 3)
    (fun i h => ((F.good i h).arc_fast (m i h)).ne_zero)

theorem k [TransferTheory] [FilterTheory] : LiftsOn (fun i => (D i).k) S := by
  have t : LiftsOn (fun i => difZ (fun y => (D i).V (0,y)) 0 1) S := by
    refine LiftsOn.difZ_family (r := b c) (f := fun i y => (D i).V (0,y)) ?_ ?_
      (.const _) (.const _)
    · rw [← pool_eq]
      exact (F.reindex LiftsOn.id.fst (fun _ h => h.1)).V
        ((LiftsOn.const _).pair LiftsOn.id.snd) (fun _ h => High.zero.pair h.2)
    · intro i h
      rw [← pool_eq]
      exact (F.good i h).V_hol.comp ((Hol.const _).pair Hol.id)
        (fun _ => High.zero.pair)
  exact t.neg.congr (fun i h => by simp only [(F.good i h).Vy.difZ, neg_neg])

end Family

/-! ## Deck compatibility -/

def Scoped (c : Chance) (u : KV 4) : Prop :=
  High (1e3 * geo c.y) (u 2)

theorem scoped_band (v : c.Valid) {u} (hu : Scoped c u) : u ∈ c.b.pocketBand :=
  v.band_depth (High.mono hu (by linarith only [geo_pos c]))

theorem scoped_close (v : c.Valid) {u} (hu : Scoped c u) :
    Geo.Meridian.Close (g u) :=
  v.close_band (scoped_band v hu)

def Same (c : Chance) (u v : KV 4) : Prop :=
  v 2 = u 2 ∧ c.DeckY (v 3 - u 3)

theorem Same.mtx [PocketTheory] (v : c.Valid) {u u'} (hu : Scoped c u) (h : Same c u u') :
    g u' = g u := by
  obtain ⟨x,w,tw,y⟩ := h
  let a := slide (u' 0-u 0) (u' 1-u 1) u
  have ha : Scoped c a := by
    change High _ (u 2 + 0)
    rwa [add_zero]
  have E : u' = a + Pi.single 3 (c.b.a*w) := by
    ext i
    simp only [a, slide, Pi.add_apply]
    fin_cases i <;> simp [x, ← y]
  rw [E,v.regular.pocket_deck (scoped_band v ha) tw]
  exact v.regular.pocket_slide (scoped_band v hu) _ _

theorem Same.scoped {u u'} (h : Same c u u') (hu : Scoped c u) : Scoped c u' := by
  rw [Scoped,h.1]; exact hu

theorem Same.add {u u'} (h : Same c u u') (e) : Same c (u+e) (u'+e) :=
  ⟨by rw [Pi.add_apply, Pi.add_apply, h.1],
    by rw [Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub]; exact h.2⟩

theorem Same.dg [PocketTheory] [ArcTheory] (v : c.Valid) {u u'}
    (hu : Scoped c u) (h : Same c u u') (e) :
    difZ g u' e = difZ g u e := by
  have D {u₁} (p : Scoped c u₁) :
      HasDifZ (fun x => g (u₁ + x)) 0 e (difZ g u₁ e) := by
    have hol : HolAt g (u₁+0) := by
      rw [add_zero]
      exact ⟨_,v.regular.pocket_reg.hol _ (scoped_band v p)⟩
    have s : HasDifZ (fun x => u₁+x) 0 e e :=
      ((HasDifZ.const u₁).add HasDifZ.id).congr_value (zero_add _)
    exact (s.comp hol).congr_value (by rw [add_zero])
  exact pool_uniq (r := 1e3 * geo c.y) High.zero (D (h.scoped hu)) (D hu)
    (fun x hx => (h.add x).mtx v (High.add hu (hx.apply 2)))

/-! ## Aiming -/

open Geo hiding Vec
open Geo.Meridian

/-- Bench with signed direction and meridian tilt. -/
abbrev focus (c : Chance) (u : KV 4) (s : Bool) (z : K) : Bench c :=
  ⟨u, heading (c.b.gPocket u) s z⟩

/-- Zero axial pitch, D direction. -/
abbrev spot (c : Chance) (u : KV 4) : Bench c := focus c u true 0

variable {u : KV 4}

theorem direction [MeridianTheory] (v : c.Valid) (hu : Scoped c u)
    (s) {z} (hz : |z| ≤ 1e-4) : IsDirection (g u) s z :=
  MeridianTheory.isDirection (scoped_close v hu) s hz

theorem focus_good [MeridianTheory] (v : c.Valid) (hu : Scoped c u)
    (s) {z} (hz : |z| ≤ 1e-4) : (focus c u s z).Good := by
  have t := direction v hu s hz
  have e : (focus c u s z).n₀ = -forward (g u) s z := t.dual
  refine ⟨v, hu, ?_, t.leading, ?_, ?_, ?_⟩
  · intro i
    have mi : Price 0 (stdHeading s i : K) := by
      cases s <;> fin_cases i
      all_goals
        first | exact .zero | exact Price.one | exact Price.one.neg | exact Price.one.neg.neg
    have m := Price.one.of_abs_le ((t.bound i).trans (by norm_num))
    have h := m.add mi
    rw [sub_add_cancel] at h
    exact h
  · rw [e, dotProduct_neg]; exact neg_eq_zero.mpr t.null
  · rw [e, Pi.neg_apply, t.tangent, neg_zero]
  · rw [h, e, Pi.neg_apply]
    refine Low.of_abs_le (a := 1/2) (by zprice []) ?_
    rw [abs_of_pos (by norm_num : (0:K) < 1/2), abs_neg]
    have l := abs_le.mp (t.forward_bound 3)
    change _ ≤ _ - Meridian.sign s ∧ _ - Meridian.sign s ≤ _ at l
    cases s
    · change _ ≤ _ - 1 ∧ _ - 1 ≤ _ at l
      exact le_trans (by linarith only [l]) (le_abs_self _)
    · change _ ≤ _ - -1 ∧ _ - -1 ≤ _ at l
      exact le_trans (by linarith only [l]) (neg_le_abs _)

theorem spot_good [MeridianTheory] (v : c.Valid) (hu : Scoped c u) :
    (spot c u).Good := focus_good v hu true (by norm_num)

theorem Same.k [PocketTheory] [ArcTheory] (v : c.Valid) {u'}
    (hu : Scoped c u) (p : Same c u u') :
    (spot c u').k = (spot c u).k := by
  unfold Bench.k h n₀ Bench.mtx spot focus connection; dsimp only
  simp only [p.mtx v hu, p.dg v hu]

abbrev axes (d : Bench c) := frame d.mtx true
abbrev ruler (d : Bench c) := d.axes 2 3

section

variable [MeridianTheory] {I T : Type} [Reps I T] {S : Set I}

theorem family_focus (v : c.Valid)
    {U : I → KV 4} {z : I → K}
    (l : LiftsOn U S) (h : ∀ i ∈ S, Scoped c (U i))
    (s : Bool) (lz : LiftsOn z S) (hz : ∀ i ∈ S, |z i| ≤ 1e-4) :
    Family S (fun i => focus c (U i) s (z i)) := by
  refine ⟨v, fun i p => focus_good v (h i p) s (hz i p), l, ?_⟩
  have m := v.regular.pocket_reg.lifts.comp l (fun i p => scoped_band v (h i p))
  have f : LiftsOn (fun i => forward (g (U i)) s (z i)) S :=
    ⟨fun j => forward (m.model j) s (lz.model j), fun i p _ r =>
      MeridianTheory.reads_forward (m.models p r) (scoped_close v (h i p)) s (lz.models p r)⟩
  exact (m.mulVec f).neg

theorem Family.axes {D : I → Bench c} (F : Family S D) :
    LiftsOn (fun i => (D i).axes) S :=
  ⟨fun j => frame (F.mtx.model j) true, fun i p _ r =>
    MeridianTheory.reads_frame (F.mtx.models p r) (F.good i p).seat_close true⟩

end

/-! ## Coherence of parabola parameters -/

/-- Reference optics at a D spot. -/
def table (c : Chance) (u : KV 4) :=
  let l := spot c u
  (l.aim,l.h,l.ruler,l.k)

theorem Same.table [PocketTheory] [ArcTheory] (v : c.Valid) {u'}
    (hu : Scoped c u) (p : Same c u u') :
    table c u' = table c u := by
  have e := p.k v hu
  simp only [Bench.table,e]
  unfold ruler axes h n₀ Bench.mtx spot focus; dsimp only
  rw [p.mtx v hu]

namespace Good
variable [MeridianTheory] {d} (v : d.Good)
include v

theorem ruler_bound : |d.ruler - 1| ≤ 0.01 := v.frame.bound 2 3

theorem ruler_exact : ExactPrice 0 d.ruler := by
  refine ⟨v.frame.price 2 3, Low.of_abs_le (a := 1/2) (by zprice []) ?_⟩
  rw [abs_of_pos (by norm_num : (0:K)<1/2)]
  exact le_trans (by linarith only [(abs_le.mp v.ruler_bound).1]) (le_abs_self _)

variable [ArcTheory] [Short]

theorem hit_scoped {z} (hz : High (cost c) z) :
    Scoped c (d.hit z).1 := by
  rw [Scoped, ← sub_add_cancel ((d.hit z).1 2) (d.seat 2)]
  exact ((v.hit_change hz).fst.apply 2).add v.depth

theorem ref {z} (hz : High (cost c) z) :
    (spot c (d.hit z).1).Good :=
  spot_good v.valid (v.hit_scoped hz)

omit [Short] in
private theorem table_sub (S : Set (KV 4))
    (m : S ⊆ disc (geo c.y) d.seat) (r : ∀ z ∈ S, (spot c z).Good) :
    Hol (table c) S := by
  have gh := v.valid.regular.pocket_reg.hol _ v.seat_band
  have mh := gh.mono m
  have ih := (v.valid.regular.pocket_inv_reg.hol _ v.seat_band).mono m
  have ax : Hol (fun z => (spot c z).axes) S :=
    fun _ h p => MeridianTheory.arc_frame (mh h p)
      (fun _ ht => (r _ (p ht)).seat_close) true
  have fw : Hol (fun z => forward (g z) true 0) S :=
    fun _ h p => MeridianTheory.arc_forward (mh h p)
      (fun _ ht => (r _ (p ht)).seat_close) true (.const 0) (fun _ _ => by norm_num)
  have aim : Hol (fun z => (spot c z).aim) S := (mh.mulVecZ fw).neg
  have n : Hol (fun z => (spot c z).n₀) S := ih.mulVecZ aim
  have dif {f : KV 4 → KV 4} (hf : Hol f S) :
      Hol (fun z => difZ g z (f z)) S :=
    fun _ hu hd => gh.arc_difZ (.disc ..) hu (hf hu hd) (fun _ ht => m (hd ht))
  have e : Hol (fun z i =>
      T.Glide.pair (difZ g z (Pi.single i 1)) (spot c z).n₀ (spot c z).n₀ / 2) S :=
    hol_pi_iff.mpr fun i =>
      (n.dotZ ((dif (.const (Pi.single i 1))).mulVecZ n)).div (.const 2)
        (p := 0) (fun _ _ => by zprice [])
  have k0 := ih.mulVecZ (((dif n).mulVecZ n).sub e)
  have k1 := (k0.apply 2).div ((n.apply 3).pow 2)
    (p := 0) (fun z hz => by
      change ExactPrice _ ((spot c z).h ^ 2); zprice [(r z hz).h_exact])
  exact aim.pair ((n.apply 3).pair (((ax.apply 2).apply 3).pair k1))

theorem table_hol : Hol (fun z => table c (d.hit z).1) (pool (cost c)) :=
  (v.table_sub {u | u ∈ disc (geo c.y) d.seat ∧ (spot c u).Good}
    (fun _ h => h.1) (fun _ h => h.2)).comp v.hit_hol.fst (fun _ hz =>
      ⟨(v.hit_change hz).fst.mono (by linarith only [geo_pos c]), v.ref hz⟩)

theorem table_price {z} (hz : High (cost c) z) :
    Price (-b c) (table c (d.hit z).1) :=
  let r := v.ref hz
  let e := neg_nonpos.mpr (b_pos c).le
  ⟨r.price.mono e, r.h_exact.price.mono e, r.ruler_exact.price.mono e, r.k_price⟩

variable [PocketTheory] {z : Arg} {u : KV 4} (hz : High (cost c) z)
    (s : Same c (d.hit z).1 u)
include hz s

theorem gap {t} (p : Price t z) :
    Price (t-2*cost c) (table c u - table c d.seat) := by
  have k := pool_gap v.table_hol (fun _ => v.table_price) hz High.zero
    (show Price t _ by rw [sub_zero]; exact p)
  rw [v.hit_zero] at k
  rw [s.table v.valid (v.hit_scoped hz)]
  exact k.mono (by unfold cost; linarith only [b_pos c])

theorem hit_inverse : (g u)⁻¹ *ᵥ d.P z = d.n z := by
  rw [s.mtx v.valid (v.hit_scoped hz)]
  exact v.inverse hz

omit [PocketTheory] hz s

theorem P_gap {t} {z} (hz : High (cost c) z) (p : Price t z) :
    Price (t-cost c) (d.P z - d.aim) := by
  simpa only [zero_add,v.P_zero] using pool_gap v.P_hol (fun _ => v.P_price)
    hz High.zero (show Price t _ by rw [sub_zero]; exact p)

theorem n_gap {t} {z} (hz : High (cost c) z) (p : Price t z) :
    Price (t-cost c) (d.n z - d.n₀) := by
  simpa only [zero_add,v.n_zero] using pool_gap v.n_hol (fun _ => v.n_price)
    hz High.zero (show Price t _ by rw [sub_zero]; exact p)

end Good

/-! ## D meridian geometry -/

open Matrix

omit [Request] [Design] [Forecast] in
theorem conn_scale [ArcTheory] {G : KV 4 → KMat 4 4} (h : HolAt G u)
    (n : KV 4) (s : K) :
    connection G u (s • n) = s • s • connection G u n := by
  have k : (fun i => T.Glide.pair (difZ G u (Pi.single i 1)) (s • n) (s • n) / 2) =
      s • s • (fun i => T.Glide.pair (difZ G u (Pi.single i 1)) n n / 2) := by
    ext i
    simp only [T.Glide.pair, mulVec_smul, smul_dotProduct, dotProduct_smul, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [connection,k,h.difZ_dir_smul,smul_mulVec,mulVec_smul,
    ← smul_sub, ← smul_sub, mulVec_smul, mulVec_smul, connection]

abbrev screen (p : KV 4) := d.axesᵀ *ᵥ p

def stretch := -d.k * (d.h / d.ruler)

structure Tangent : Prop extends d.Good where
  lock : spot c d.seat = d

theorem tangent [MeridianTheory] (v : c.Valid) (hu : Scoped c u) :
    (spot c u).Tangent := ⟨spot_good v hu,rfl⟩

namespace Tangent
variable [MeridianTheory] {d} (v : d.Tangent)
include v

omit [MeridianTheory] in
theorem zeroYaw : d.aim = heading d.mtx true 0 :=
  (congrArg Bench.aim v.lock).symm

theorem axis : d.aim 1 = 0 := by
  rw [v.zeroYaw, (MeridianTheory.isDirection v.seat_close true (q := 0)
    (by norm_num)).axial, zero_mul]

theorem h_bound : |d.h-1| ≤ 0.01 := by
  have t := MeridianTheory.isDirection v.seat_close true (q := 0) (by norm_num)
  rw [h,n₀,v.zeroYaw,t.dual,Pi.neg_apply, ← abs_neg, neg_sub, sub_neg_eq_add,
    add_comm, ← sub_neg_eq_add]
  exact t.forward_bound 3

theorem curve [ArcTheory] (p : c.b.Pocket (d.seat 3 / c.b.a)) :
    |d.k-1| ≤ 1/10000 := by
  let n := d.h⁻¹ • d.n₀
  have e : d.mtx *ᵥ d.n₀ = d.aim := by
    rw [n₀, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr v.frame.g_det),one_mulVec]
  have m : g d.seat *ᵥ n = d.h⁻¹ • d.aim := by
    unfold n
    rw [mulVec_smul]
    exact congrArg (d.h⁻¹ • ·) e
  have e2 : connection g d.seat n 2 = d.k := by
    have h : HolAt g d.seat := ⟨_, v.valid.regular.pocket_reg.hol _ v.seat_band⟩
    unfold n
    rw [conn_scale h,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,k]
    ring
  rw [← e2]
  refine v.valid.regular.convex (v.valid.regular.quiet_near (v.valid.quiet_depth
    (v.depth.mono (by linarith only [geo_pos c])))) p n ?_ ?_ ?_ ?_
  · rw [T.Glide.pair,m,dotProduct_comm]
    unfold n
    rw [smul_dotProduct,dotProduct_smul,v.null,smul_zero,smul_zero]
  · rw [m,Pi.smul_apply,v.axis,smul_zero]
  · change d.h⁻¹ * d.n₀ 2 = 0
    rw [v.toGood.tangent, mul_zero]
  · exact inv_mul_cancel₀ v.speed.ne_zero

theorem long : d.screen d.aim 1 = 1 := by
  have e : d.aim = -(d.mtx *ᵥ (d.axes *ᵥ Pi.single 0 1)) := by
    rw [v.zeroYaw]
    have a : d.axes *ᵥ Pi.single 0 1 = forward d.mtx true 0 := by
      ext i
      rw [mulVec, dotProduct_single, mul_one]
      rfl
    rw [a]
    rfl
  have basis : d.axesᵀ * d.mtx * d.axes = nullGram := v.frame.basis
  rw [screen,e,mulVec_neg,mulVec_mulVec,mulVec_mulVec,basis,
    Pi.neg_apply,mulVec,dotProduct_single,mul_one]
  exact neg_neg _

omit [MeridianTheory] v in
theorem screen_axis {p : KV 4} (hp : p 1 = 0) : d.screen p 2 = 0 := by
  change (Geo.frame d.mtx true).col 2 ⬝ᵥ p = 0
  rw [Geo.frame_axial,smul_dotProduct,single_dotProduct,hp,mul_zero,smul_zero]

theorem radial (p : KV 4) : (d.mtx⁻¹ *ᵥ p) 2 = d.ruler * d.screen p 3 := by
  have row : (nullGram *ᵥ d.screen p) 3 = d.screen p 3 := by
    simp [mulVec,dotProduct,nullGram,Fin.sum_univ_four]
  have tangent (i) : i ≠ 3 → d.axes 2 i = 0 := v.frame.tangent i
  rw [v.frame.g_inv,← mulVec_mulVec,← mulVec_mulVec]
  change d.axes 2 ⬝ᵥ (nullGram *ᵥ d.screen p) = _
  rw [dotProduct,Finset.sum_eq_single_of_mem _ (Finset.mem_univ (3 : Fin 4)),row]
  exact fun i _ h => by rw [tangent i h,zero_mul]

end Tangent

namespace Good
variable [MeridianTheory] [ArcTheory] [Short] {d} (v : d.Good)
include v

theorem n_radial {t} (ht : cost c < t) {q x y}
    (hq : Price t q) (hx : Price (2*t-b c) x) (hy : Price t y) :
    Price (2*t - 2*cost c)
      (d.n ((q,x),y) 2 - d.h * (d.A*q - d.k*y)) := by
  have hb := b_pos c
  have bc : b c ≤ cost c := by unfold cost; linarith only [hb]
  let z := ((q,x),y)
  have p : Price t z := (hq.pair (hx.mono (by linarith only [ht,bc]))).pair hy
  have hz := p.high ht
  have r : Price (2*t-b c) (d.R z) := by
    have m := (v.R_error ht hq hy hx).mono (show 2*t-b c ≤ _ by linarith only [ht,hb])
    simpa only [z,sub_add_cancel] using m.add (hx.sub (v.delta_price hq hy))
  have err : Price (2*t-2*b c)
      (d.n z 2 / d.n z 3 - (d.A*q - d.k*y)) :=
    v.V_error (bc.trans_lt ht) hq r hy
  have speed : Price (t-cost c) (d.n z 3 - d.h) := v.n_gap hz p 3
  have e : Price (2*t-2*cost c)
      (d.n z 3 * (d.n z 2 / d.n z 3 - (d.A*q - d.k*y)) +
       (d.n z 3 - d.h)*(d.A*q - d.k*y)) := by
    zprice [v.n_price hz 3,err,speed,v.A_exact,hq,v.k_price,hy,hb,bc]
  rw [mul_sub, mul_div_cancel₀ _ (v.fast hz).ne_zero,
      sub_mul, ← add_sub_assoc, sub_add_cancel] at e
  exact e

end Good

/-- Reference-frame comparison with a point aligned by a deck shift. -/
structure ReadsRay (z : Arg) (u : KV 4) (p : ℝ) : Prop where
  ref : (spot c u).Tangent
  gap : Price p ((spot c u).h - d.h) ∧ Price p ((spot c u).ruler - d.ruler) ∧
    Price p ((spot c u).k - d.k)
  aim : Price p (d.P z - (spot c u).aim)
  speed : Price p (d.n z 3 - d.h)
  long : Price p ((spot c u).screen (d.P z) 1 - 1)
  axial : (spot c u).screen (d.P z) 2 = 0
  radial : d.n z 2 = (spot c u).ruler * (spot c u).screen (d.P z) 3

theorem Tangent.reads [MeridianTheory] [ArcTheory] [Short] [PocketTheory]
    {d : Bench c} (v : d.Tangent)
    {t} (ht : cost c < t) {z} (p : Price t z) (h : Same c (d.hit z).1 u) :
    d.ReadsRay z u (t - 2*cost c) := by
  have hz := p.high ht
  have s := tangent v.valid (h.scoped (v.hit_scoped hz))
  have a := v.gap hz h p
  unfold table at a; dsimp only at a
  rw [v.lock] at a
  have e : t - 2*cost c ≤ t - cost c := by linarith only [cost_pos c]
  have q : Price (t-2*cost c) (d.P z - (spot c u).aim) := by
    have q := (v.P_gap hz p).mono e
    rw [v.zeroYaw] at q
    have yaw : Price (t-2*cost c) ((spot c u).aim - heading d.mtx true 0) := a.1
    simpa only [sub_sub_sub_cancel_right] using q.sub yaw
  refine ⟨s, a.2, q, (v.n_gap hz p 3).mono e, ?_, ?_, ?_⟩
  · have ax : Price 0 (spot c u).axesᵀ := fun i j => s.frame.price j i
    have long : Price (t-2*cost c) ((spot c u).screen (d.P z - (spot c u).aim) 1) :=
      (ax.mulVec q 1).mono (by rw [zero_add])
    have k := s.long
    unfold screen at k long ⊢
    rwa [mulVec_sub, Pi.sub_apply, k] at long
  · exact Tangent.screen_axis ((v.P_axis hz).trans v.axis)
  · rw [← v.hit_inverse hz h]; exact s.radial _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout.Bench
