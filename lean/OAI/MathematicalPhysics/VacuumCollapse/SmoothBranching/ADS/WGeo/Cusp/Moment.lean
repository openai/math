module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreOscillator
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMoment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeTotal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.SpinCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp.Dice

/-! # Axial optical moments

ADS hgeo. Use the shutter and the circular calculation to give accuracy
*through* a cusp. At each relevant parameter, compare the optical
reading to a model using one quadrature of the transverse packet, and
track **differences** to second order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith

open Pack Wave.Mem ZoomCalc

open Filter
open scoped Topology

variable [Zoom]

/-! ## Testing the shutter -/

open Ultra in
/-- A bounded test, liftable on the support. -/
theorem lifts_test {A R : Type} [Reps A R] {μ : A → KC} {f : A → K} {a : ℝ}
    (hm : Lifts μ) (hf : LiftsOn f (Function.support μ))
    (hp : ∀ x, μ x ≠ 0 → Price a (f x)) :
    Lifts (fun x => f x • μ x) := by
  obtain ⟨m,hm⟩ := hm
  obtain ⟨g,hg⟩ := hf
  let b := a-1
  let cut : Hy (R → ℝ) := fun x => max (-stepR b) (min (stepR b) (g x))
  refine ⟨fun x => cut x • m x, ?_⟩
  intro x hx y hy
  have u := hm hx hy
  by_cases hs : μ x = 0

  · have hcut : Moderate (cut y) := by
      refine moderate_iff.mpr ⟨b, Ev.of_forall ?_⟩
      intro
      exact abs_le.mpr ⟨le_max_left .., max_le (neg_le_self (stepR_pos b).le) (min_le_left ..)⟩
    obtain ⟨v,hv⟩ := hcut.exists_value
    have t : f x • μ x = v • μ x := by rw [hs, smul_zero, smul_zero]
    dsimp only
    exact t.symm ▸ hv.smul u
  · have p := abs_le.mp (price_mon_all_iff.mp (hp x hs) b (sub_lt_self _ one_pos)).le
    have v := Reads.mon b
    have g := v.neg.max (v.min (hg hs hy))
    rw [min_eq_right p.2, max_eq_right p.1] at g
    exact g.smul u

private theorem zond_dim : Nat.card (Cart.Index Zond) = 8 := by
  change Nat.card ((_ ⊕ _) : Type) = _

  have h : Nat.card (Cart.Index Sp) = 4 := by
    change Nat.card (Σ _ : Fin 4, Unit) = _
    simp [Nat.card_eq_fintype_card]
  rw [Nat.card_sum, h]

def test (μ : Zond → KC) (f : Zond → K) : KC := ∫ᶻ W, f W • μ W

theorem Shutter.bound [IntegrationTheory]
    {r m n : ℝ} {p : Beacon} {ℓ : K} {U V : Screen} {μ : Zond → KC}
    (h : Shutter r m n ℓ p U V μ)
    {b : ℝ} {f : Zond → K} (hf : LiftsOn f (Function.support μ))
    (hp : ∀ x, μ x ≠ 0 → Price b (f x)) :
    Price (b - 9*n) (test μ f) := by
  rw [show b - 9*n = (b+-n) + (Nat.card (Cart.Index Zond) : ℝ) * -n by
    rw [zond_dim, Nat.cast_ofNat]; ring]
  refine price_volumeZ (lifts_test h.lifts hf hp) (fun x => ?_)
    (fun x hx => h.supp x fun e => hx (by rw [e, smul_zero]))
  by_cases hx : μ x = 0
  · rw [hx, smul_zero]; exact .zero
  exact (hp x hx).smul (h.price.apply x)

section

variable (μ : Zond → KC) (f g : Zond → K)

theorem test_const (c : K) :
    test μ (fun _ => c) = c • (∫ᶻ W, μ W) := integralZ_smul ..

theorem test_add :
    test μ (fun W => f W + g W) = test μ f + test μ g := by
  simp only [test, add_smul, integralZ_add]

theorem test_sub :
    test μ (fun W => f W - g W) = test μ f - test μ g := by
  simp only [test, sub_smul, integralZ_sub]

theorem test_mul (c : K) :
    test μ (fun W => c * f W) = c • test μ f := by
  simp only [test, mul_smul, integralZ_smul]

theorem test_congr {f g : Zond → K} (h : ∀ W, μ W ≠ 0 → f W = g W) :
    test μ f = test μ g := by
  refine integralZ_congr fun W _ => ?_
  by_cases hw : μ W = 0
  · rw [hw, smul_zero, smul_zero]
  rw [h W hw]

end

/-! ## Sending aperture losses to their lower bound -/

structure Run (r m : ℝ) (ℓ : K) (p : Beacon) (U V : Screen) : Prop where
  pitch : Pitch r m ℓ
  small : 10^100*m < r
  valid : p.Valid ℓ
  ket : Soft m U
  bra : Soft m V

structure Batch (r m n : ℝ) (ℓ : K) (p : Beacon) (U V : Screen) (μ : Zond → KC) : Prop
    extends Run r m ℓ p U V, Shutter r m n ℓ p U V μ where
  nnonneg : 0 ≤ n
  nsmall : 10^50*n < r

variable {r m n : ℝ} {ℓ : K} {p : Beacon} {U V : Screen} {μ : Zond → KC}

theorem Run.eventually_batch [ShutterTheory] (h : Run r m ℓ p U V) :
    ∀ᶠ n in 𝓝[>] (10^50*m), ∃ μ, Batch r m n ℓ p U V μ := by
  have b : 10^50*m < r/10^50 := by
    rw [lt_div_iff₀ (by positivity)]
    rw [mul_right_comm, ← pow_add]
    exact h.small
  filter_upwards [Ioo_mem_nhdsGT b] with n hn
  have s := (lt_div_iff₀' (by positivity)).mp hn.2
  obtain ⟨μ,hm⟩ := ShutterTheory.shutter h.pitch hn.1 s h.valid h.ket h.bra
  exact ⟨μ,h,hm,(mul_nonneg (by positivity) h.pitch.nonneg).trans hn.1.le,s⟩

theorem Run.eventually_zero [ShutterTheory] (h : Run r 0 ℓ p U V) :
    ∀ᶠ n in 𝓝[>] 0, ∃ μ, Batch r 0 n ℓ p U V μ := by
  simpa only [mul_zero] using h.eventually_batch

omit [Zoom] in
theorem loss_limit {A : Type} [Prices A] {a b c : ℝ} {x : A}
    (h : ∀ᶠ n in 𝓝[>] b, Price (a - c*n) x) : Price (a - c*b) x := by
  refine Price.close fun q hq => ?_
  have u : Tendsto (fun n => a - c*n) (𝓝[>] b) (𝓝 (a-c*b)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds))
  obtain ⟨_,hp,hlt⟩ := (h.and (u.eventually (eventually_gt_nhds hq))).exists
  exact hp.mono hlt.le

omit [Zoom] in
theorem loss_zero {A : Type} [Prices A] {a c : ℝ} {x : A}
    (h : ∀ᶠ n in 𝓝[>] (0 : ℝ), Price (a - c*n) x) : Price a x := by
  simpa only [mul_zero, sub_zero] using loss_limit h

omit [Zoom] in
theorem eventually_price {A : Type} [Prices A] (r : ℝ) (x : A) :
    ∀ᶠ n in 𝓝[>] (0 : ℝ), Price (r-n) x → Price r x := by
  by_cases hx : Price r x
  · exact Eventually.of_forall fun _ _ => hx
  have : ¬(∀ q < r, Price q x) := fun g => hx (Price.close g)
  push Not at this
  obtain ⟨q,hq,h⟩ := this
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hq)] with n hn hp
  exact absurd (hp.mono (le_sub_comm.mp hn.2.le)) h

/-! ## Model for first differences -/

/-- Absolute-value average in a quadrature. -/
def sweep (U V : Screen) (Q : Y × Y) (x : K) : KC :=
  ∫ᶻ z, |x + pairZ Q z| • kwig U V z

namespace Beacon

variable (p)

/-- Exact reading smoothed by shutter. -/
def reading (ℓ : K) (μ : Zond → KC) (u : Toss) : KC :=
  test μ fun W => p.score (p.patch ℓ u W)

def flat (U V : Screen) (u : Toss) : KC := p.score (p.base u) • kip2 V U

def offset (ℓ : K) (u : Toss) : K := p.δ (p.base u) / ℓ

open Classical in
/-- First-order model near Toss `t` (up to an additive constant). -/
def model (r : ℝ) (ℓ : K) (U V : Screen) (σ : K) (t u : Toss) : KC :=
  if Price r (p.δ (p.base t)) then
    p.intercept σ t u • kip2 V U +
      (p.kick (p.base t) * ℓ) • sweep U V (p.q t.2.2) (p.offset ℓ u)
  else p.side σ (p.base u) • kip2 V U

end Beacon

namespace Batch

variable (h : Batch r m n ℓ p U V μ)
include h

theorem s_pos : 0 < r - n := by
  refine sub_pos.mpr (lt_of_le_of_lt ?_ h.nsmall)
  exact le_mul_of_one_le_left h.nnonneg (one_le_pow₀ (by norm_num))

theorem s_le : r - n ≤ r := sub_le_self _ h.nnonneg

theorem move {W : Zond} (hw : μ W ≠ 0) : Price (r-n) (ℓ • W) :=
  h.pitch.price.price.smul (h.supp W hw)

theorem pay [IntegrationTheory] {a : ℝ} {f : Zond → K} {c : K}
    (hf : LiftsOn f (Function.support μ)) (hc : Price a c)
    (hp : ∀ x, μ x ≠ 0 → Price (a + (r-n)) (f x - c)) :
    Price (a + (r-n) - 9*n) (test μ f - c • kip2 V U) := by
  have g := h.bound (hf.sub (.const c)) hp
  rw [test_sub, test_const] at g
  apply g.sub_trans
  rw [← smul_sub]
  exact (hc.smul h.mass).mono (sub_le_self _ (mul_nonneg (by norm_num) h.nnonneg))

variable [ArcTheory] {t : Toss}

theorem safe (hs : p.Safe ℓ (p.base t)) {W : Zond} (hw : μ W ≠ 0) :
    p.Safe ℓ (p.patch ℓ t W) :=
  hs.move ((Beacon.patch_price (h.move hw)).high h.s_pos)

theorem lifts_score (hs : p.Safe ℓ (p.base t)) :
    LiftsOn (fun W => p.score (p.patch ℓ t W)) (Function.support μ) :=
  p.lifts_score (p.lifts_patch ..) (fun _ hw => h.safe hs hw)

theorem leading [ElemTheory] [IntegrationTheory] (hs : p.Safe ℓ (p.base t)) :
    Price (r - 10*n) (p.reading ℓ μ t - p.flat U V t) := by
  rw [show r - 10*n = 0 + (r-n) - 9*n by ring]
  refine h.pay (h.lifts_score hs) hs.score (fun _ hw => ?_)
  rw [zero_add]
  exact hs.lip h.s_pos (Beacon.patch_price (h.move hw))

end Batch

namespace Beacon.Fair

variable {t u : Toss} (h : p.Fair ℓ t)
include h

theorem exact_q (hr : 0 < r) (hx : Price r (p.δ (p.base t))) : ExactPrice 0 (p.q t.2.2) :=
  h.valid.exact_q h.clear ((h.price_defect hx).high hr)

theorem offset [ArcTheory] (hp : Pitch r m ℓ) (hx : Price r (p.δ (p.base t)))
    (hy : Price r (u-t)) : Price 0 (p.offset ℓ u) := by
  have e := (h.safe.roll_δ.lip hp.r_pos (base_sub hy)).add hx
  rw [sub_add_cancel] at e
  simpa only [sub_self, Beacon.offset] using e.div hp.price.low

end Beacon.Fair

namespace Batch

variable [ArcTheory] {t u : Toss} (h : Batch r 0 n ℓ p U V μ)
    (f : p.Fair ℓ t)
include h f

theorem wedge (hx : Price r (p.δ (p.base t))) (hy : Price r (u-t)) :
    Price (r-n) (test μ (p.wedge ℓ t u) - sweep U V (p.q t.2.2) (p.offset ℓ u)) :=
  h.marginal rfl (p.tip_launch h.valid.pos _) (f.exact_q h.pitch.r_pos hx)
    (phalf (price_hop f.clear.price).im.neg)
    (f.offset h.pitch hx hy)

/-- Accuracy through the crease. The extra slot condition is automatic
for `n` sufficiently small, for each fixed base Toss. -/
theorem accuracy [IntegrationTheory] [ElemTheory]
    {σ : K} (ht : Tilt r σ (p.δ (p.base t)))
    (hy : Price r (u-t)) (hd : Price (r-n) (p.δ (p.base t)) → Price r (p.δ (p.base t))) :
    Price (2*r-11*n) ((p.reading ℓ μ u - p.reading ℓ μ t) -
      (p.model r ℓ U V σ t u - p.model r ℓ U V σ t t)) := by
  rw [show 2*r-11*n = (r-n) + (r-n) - 9*n by ring,
      Beacon.reading, Beacon.reading, ← test_sub]
  have hs := f.safe.move ((Beacon.base_sub hy).high h.pitch.r_pos)
  have g := (h.lifts_score hs).sub (h.lifts_score f.safe)
  have tt := ht.mono h.s_le
  have yy := hy.mono h.s_le
  by_cases hx : Price r (p.δ (p.base t))
  case neg =>
    rw [Beacon.model, ite_eq_right hx, Beacon.model, ite_eq_right hx, ← sub_smul]
    refine h.pay g (f.lip h.s_pos tt yy) (fun _ hw => ?_)
    rw [← two_mul]
    exact f.exterior h.s_pos tt (mt hd hx) yy (h.move hw)
  have l := g.sub (LiftsOn.mul (.const (p.kick (p.base t) * ℓ))
    ((p.lifts_wedge ℓ t u).sub (p.lifts_wedge ℓ t t)))
  have e := h.pay l (f.lip_intercept h.s_pos tt yy) fun W hw => by
    rw [sub_sub, add_comm _ (p.intercept _ _ _ - _), ← two_mul]
    exact f.interior h.s_pos h.pitch.pos tt.price (hx.mono h.s_le) yy (h.move hw)
  rw [test_sub, test_mul] at e

  rw [test_sub μ (p.wedge ℓ t u), sub_right_comm _ ((p.kick (p.base t) * ℓ) • _ ), sub_sub] at e
  apply e.sub_trans
  rw [Beacon.model, ite_eq_left hx, Beacon.model, ite_eq_left hx, add_sub_add_comm,
    ← sub_smul, ← smul_sub, add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_comm]
  have k := pml f.safe.kick (h.pitch.price.price.mono h.s_le)
  exact (k.smul ((h.wedge f hx hy).sub (h.wedge f hx (by rw [sub_self]; exact .zero)))).mono
    (sub_le_self _ (mul_nonneg (by norm_num) h.nnonneg))

end Batch

/-! ## Removing the regulator -/

def Beacon.reg (p : Beacon) (ε : K) (x : Site) : K :=
  ∫ᶻ θ, ticket ε x.1.1 (p.D x) (p.B x) θ ∂circleZ

theorem Batch.reg [ArcTheory] [IntegrationTheory] [GenericTheory] [Jensen]
    (h : Batch r m n ℓ p U V μ)
    {t : Toss} (hs : p.Safe ℓ (p.base t))
    {a : ℝ} {ε : Zond → K} (he : LiftsOn ε (Function.support μ))
    (hp : ∀ W, μ W ≠ 0 → 0 < ε W) (hv : ∀ W, μ W ≠ 0 → Price a (ε W)) :
    Price (a - 9*n)
      (test μ (fun W => p.reg (ε W) (p.patch ℓ t W)) - p.reading ℓ μ t) := by
  rw [Beacon.reading, ← test_sub]
  have l := p.lifts_patch (S := Function.support μ) ℓ t
  refine h.bound (((lifts_avg (p.lifts_D l) (p.lifts_B l) he hp t.1)).sub (h.lifts_score hs))
    (fun W hw => ?_)
  have g := h.safe hs hw
  exact ticket_error (hp W hw) (hv W hw) _ g.roll_D.start g.low

/-! ## The exchange estimate -/

namespace Run

/-- Value exactly realized as a difference of two fair readings at every
shutter aperture being used. -/
structure Exchange (_h : Run r m ℓ p U V) (t u : Toss) (x : KC) : Prop where
  first : p.Fair ℓ t
  second : p.Fair ℓ u
  eq {n : ℝ} {μ : Zond → KC} : Batch r m n ℓ p U V μ →
    x = p.reading ℓ μ t - p.reading ℓ μ u

namespace Exchange

variable [ArcTheory] [IntegrationTheory] [ElemTheory] [ShutterTheory]
  {t u : Toss} {x : KC}

theorem leading {h : Run r m ℓ p U V} (e : h.Exchange t u x) :
    Price (r - 10*(10^50*m)) (x - (p.flat U V t - p.flat U V u)) := by
  apply loss_limit
  filter_upwards [h.eventually_batch] with s hs
  obtain ⟨_,g⟩ := hs
  rw [e.eq g, sub_sub_sub_comm]
  exact (g.leading e.first.safe).sub (g.leading e.second.safe)

variable {h : Run r 0 ℓ p U V}

theorem leading₀ (e : h.Exchange t u x) : Price r (x - (p.flat U V t - p.flat U V u)) := by
  simpa only [mul_zero, sub_zero] using e.leading

theorem accuracy (e : h.Exchange t u x)
    {α β : K} (ha : Tilt r α (p.δ (p.base t))) (hb : Tilt r β (p.δ (p.base u)))
    {t' u' : Toss} {x' : KC} (e' : h.Exchange t' u' x')
    (ht : Price r (t'-t)) (hu : Price r (u'-u)) :
    Price (2*r) (x' - x - ((p.model r ℓ U V α t t' - p.model r ℓ U V β u u') -
                           (p.model r ℓ U V α t t - p.model r ℓ U V β u u))) := by
  apply loss_zero (c := 11)
  filter_upwards [h.eventually_zero, eventually_price r (p.δ (p.base t)),
    eventually_price r (p.δ (p.base u))] with s hs d f
  obtain ⟨_,g⟩ := hs
  have z := (g.accuracy e.first ha ht d).sub (g.accuracy e.second hb hu f)
  rw [sub_sub_sub_comm, sub_sub_sub_comm (p.reading _ _ _),
    sub_sub_sub_comm (p.model _ _ _ _ _ _ _)] at z
  rwa [e'.eq g, e.eq g]

end Exchange

end Run

theorem Batch.read_eq [ArcTheory] [IntegrationTheory] [GenericTheory] [Jensen]
    (h : Batch r m n ℓ p U V μ)
    {t u : Toss} (ht : p.Fair ℓ t) (hu : p.Fair ℓ u)
    {x : KC} (approx : ∀ a b : ℝ, ∃ ε : Zond → K, LiftsOn ε (Function.support μ) ∧
      (∀ W, μ W ≠ 0 → 0 < ε W) ∧
      (∀ W, μ W ≠ 0 → Price b (ε W)) ∧
      Price a (x - test μ (fun W =>
        p.reg (ε W) (p.patch ℓ t W) - p.reg (ε W) (p.patch ℓ u W)))) :
    x = p.reading ℓ μ t - p.reading ℓ μ u := by
  apply eq_of_price
  intro a
  obtain ⟨ε,he,hp,hv,hx⟩ := approx a (a + 9*n)
  apply hx.sub_trans
  rw [test_sub, sub_sub_sub_comm]
  simpa only [add_sub_cancel_right] using
    (h.reg ht.safe he hp hv).sub (h.reg hu.safe he hp hv)

/-! ## The two optical tosses -/

namespace Beacon

def target (α : K) (Z : Zond) : Zond := (α • Z.1, Z.2)
def flash (c : K) (Z : Zond) : Toss := (c, det Z.1, det Z.1)
def echo (p : Beacon) (α : K) (Z : Zond) : Toss :=
  (0, det Z.1, p.tw (target α Z))

structure Free (p : Beacon) (α : K) (Z : Zond) : Prop where
  scale : Price 0 α
  price : Price 0 Z
  first : Low 0 Z.1
  center : Low 0 (p.tw (target α Z)).2
  away : Low 0 (p.residual (p.tw (target α Z)))

theorem price_det {s : ℝ} {z : Sp} (h : Price s z) : Price s (det z) :=
  .pair .zero (.pair (pml .I (price_modes.mpr h).snd)
    (pml Price.I.neg (price_modes.mpr h).fst))

theorem low_det {z : Sp} (h : Low 0 z) : Low 0 (det z).2 := by
  change Low 0 (KC.I * (modes z).2, -KC.I * (modes z).1)
  zprice [h, valZ_modes z]

variable {α c : K} {Z : Zond}

theorem Free.fair_flash (h : p.Free α Z) (v : p.Valid ℓ) (hc : Price 0 c) :
    p.Fair ℓ (flash c Z) := by
  have d := price_det h.price.fst
  refine ⟨v, .pair hc (.pair d d), d, low_det h.first, ?_⟩
  change Low 0 ((det Z.1).2 + p.β • (_ * (0 : Modes)))
  rw [mul_zero, smul_zero, add_zero]
  exact low_det h.first

theorem Free.fair_echo (h : p.Free α Z) (v : p.Valid ℓ) : p.Fair ℓ (p.echo α Z) :=
  let b := v.tw (.pair (psl h.scale h.price.fst) h.price.snd)
  ⟨v,.pair .zero (.pair (price_det h.price.fst) b), b, h.center, h.away⟩

theorem low_residual : Low 0 (p.residual (p.tw (target α Z))) ↔ p.apart α Z := by
  rw [residual_tw]
  suffices ∀ z : Sp, Low 0 (-bar (modes z)) ↔ Low 0 z from this _
  intro z
  change Low 0 (- (star (modes z).1, star (modes z).2)) ↔ _
  zprice [valZ_modes z]

theorem Free.apart (h : p.Free α Z) : p.apart α Z := low_residual.mp h.away

end Beacon

namespace Roll

variable {A : Type} [AddCommGroup A] [Prices A] [Arcs A] {x : A}
  {α c : A → K} {Z : A → Zond}

theorem det {f : A → Sp} (hf : Roll x f) :
    Roll x (fun y => Beacon.det (f y)) :=
  pair (const .zero) (((const .I).mul hf.modes.snd).pair
    ((const Price.I.neg).mul hf.modes.fst))

theorem tw (v : p.Valid ℓ) (hz : Roll x Z) : Roll x (fun y => p.tw (Z y)) :=
  let u := hz.fst.modes.bar
  u.pair (((const v.color).mul u).sub hz.snd.modes.bar)

theorem target (ha : Roll x α) (hz : Roll x Z) :
    Roll x (fun y => Beacon.target (α y) (Z y)) :=
  (ha.smul hz.fst).pair hz.snd

theorem flash (hc : Roll x c) (hz : Roll x Z) :
    Roll x (fun y => Beacon.flash (c y) (Z y)) :=
  hc.pair (hz.fst.det.pair hz.fst.det)

theorem echo (v : p.Valid ℓ) (ha : Roll x α) (hz : Roll x Z) :
    Roll x (fun y => p.echo (α y) (Z y)) :=
  pair (const .zero) (hz.fst.det.pair ((ha.target hz).tw v))

theorem residual (v : p.Valid ℓ) {b : A → Form} (hb : Roll x b) :
    Roll x (fun y => p.residual (b y)) :=
  hb.snd.add ((const v.radius.price).smul
    ((const (.pair .I Price.I.neg)).mul hb.fst))

end Roll

namespace Beacon

theorem Free.move [ArcTheory] (v : p.Valid ℓ)
    {α : K} {Z Z' : Zond} (h : p.Free α Z) (g : High 0 (Z'-Z)) : p.Free α Z' := by
  have i := Roll.id h.price
  have t := Roll.tw v ((Roll.const h.scale).target i)
  exact ⟨h.scale,i.price _ g,i.fst.low h.first g,t.snd.low h.center g,
    (t.residual v).low h.away g⟩

section

variable (p)

theorem tint_det (z : Sp) (W : Zond) (θ : K) :
    tintSq (p.sound (det z) W) θ = detSq (z, (axis θ W).1) := by
  rw [tintSq, ← sound_axis, ← spdet_eq]
  change (_ / 2 : KC).normSq = _ / 4
  sp_cut [zero_sub]; karith

theorem tint_tw (Y W : Zond) (θ : K) :
    tintSq (p.sound (p.tw Y) W) θ = (twX Y (axis θ W)).normSq := by
  rw [tintSq, ← sound_axis, ← twX_eq]

def kernel (ε c α : K) (Z W : Zond) : K :=
  detSq (Z.1,W.1)/2 *
    (c + K.log (ε^2 + detSq (Z.1,W.1))/2 -
      K.log (ε^2 + (twX (target α Z) W).normSq)/2)

theorem reg_sub (ε c α : K) (Z W : Zond) :
    p.reg ε (flash c Z, W) - p.reg ε (p.echo α Z, W) =
      ∫ᶻ θ, kernel ε c α Z (axis θ W) ∂circleZ := by
  rw [reg, reg, ← integralZ_sub]
  apply integralZ_congr
  intro θ _
  simp only [ticket, D, B, echo, flash, kernel, tint_tw, tint_det, zero_add, mul_sub]

theorem kernel_weight (ε L α : K) (Z W : Zond) :
    kernel ε (L + K.log α - 1) α Z W = weight ε L α Z W := by
  simp only [kernel, weight, target]
  congr 1
  karith

/-- AF reading at a probe, scaling the second component by α⁻¹. -/
def af (ℓ : K) (U V : Screen) (L α : K) (Z : Zond) : KC :=
  afOpt L (p.wave ℓ U) (p.wave ℓ V) (probe α Z)

end
end Beacon

namespace Run

open Beacon

variable (h : Run r m ℓ p U V) {L α : K}

theorem exchange_af [ArcTheory] [IntegrationTheory] [GenericTheory] [Jensen]
    (hl : Price 0 L) (ha : 0 < α) {Z : Zond} (hz : p.Free α Z) :
    h.Exchange (flash (L + K.log α - 1) Z) (p.echo α Z) (p.af ℓ U V L α Z) := by
  have ht := hz.fair_flash h.valid ((hl.add (.log α)).sub .one)
  have hu := hz.fair_echo h.valid
  refine ⟨ht,hu, fun g => g.read_eq ht hu (fun a b => ?_)⟩
  obtain ⟨c,hc⟩ := g.optics ⟨ha,hz.scale,hz.price,hz.first⟩ hz.apart hl a
  let ε := mon (max b c)
  refine ⟨fun _ => ε, .const _, fun _ _ => mon_pos _,
    fun _ _ => (Price.mon _).mono (le_max_left ..), ?_⟩
  simp only [patch, reg_sub, kernel_weight]
  exact hc ε (mon_pos _) ((Price.mon _).mono (le_max_right ..))

end Run

theorem Run.arc_af [ShutterTheory]
    (h : Run r 0 ℓ p U V) {L α : K} (hl : Price 0 L) (ha : 0 < α)
    {Z : K → Zond} (hw : Waver r Z) (hz : p.Free α (Z 0)) :
    Arc (fun t => p.af ℓ U V L α (Z t)) :=
  ShutterTheory.arc h.pitch h.valid h.ket h.bra hl hw ⟨ha,hz.scale,hz.price,hz.first⟩ hz.apart

/-! ## Position marginal and energy -/

theorem ofK_integralZ {A : Type} (m : MeasureZ A) (f : A → K) :
    KC.ofK (integralZ m f) = ∫ᶻ x, KC.ofK (f x) ∂m :=
  map_integralZ m f (Algebra.linearMap K KC)

theorem erg_smul (a : K) (x : Sp) : erg (a • x) = a^2 * erg x := by
  rw [erg_eq, pairZ_smul_left, pairZ_smul_right, erg_eq]; karith

theorem lifts_erg : Lifts erg := by
  rw [show erg = fun z => pairZ z z / 4 from funext erg_eq]
  exact (LiftsOn.id.pairZ .id).div (.const _) (fun _ _ => by norm_num)

theorem Batch.angular (h : Batch r m n ℓ p U V μ)
    (g : KS2 → K) (hl : Lifts (fun x => KC.ofK (erg x * g (Pack.dir x)))) :
    (∫ᶻ x, g (Pack.dir x) • erg x • kip (p.wave ℓ V x) (p.wave ℓ U x)) =
      test μ (fun W => ∫ᶻ θ,
        let x := (axis θ (p.post.center + ℓ • W)).1
        erg x * g (Pack.dir x) ∂circleZ) := by
  simp only [← mul_smul, mul_comm (g _) (erg _)]
  simp only [KC.smul_def]
  rw [h.position hl (fun _ _ => by rw [erg_phase, dir_phase]), ← integralZ_smul]
  refine integralZ_congr fun W _ => ?_
  rw [← ofK_integralZ, ← KC.smul_def, ← mul_smul, ← integralZ_const_mul]
  congr 1
  refine integralZ_congr fun θ _ => ?_
  rw [erg_smul, Pack.dir_smul (inv_ne_zero h.pitch.pos.ne'), inv_pow, mul_assoc,
    mul_inv_cancel_left₀ (pow_ne_zero 2 h.pitch.pos.ne')]

theorem total_modes (z : Sp) : total (modes z) = 2*erg z := by
  rw [erg_eq, pairZ_pi, Fin.sum_univ_four]
  sp_cut [pairZ_k, total, modes_eq]; karith

theorem Roll.erg [ArcTheory] {A : Type} [AddCommGroup A] [Prices A] [Arcs A]
    [Module K A] [Cart A] {x : A} {f : A → Sp} (h : Roll x f) :
    Roll x (fun y => erg (f y)) := by
  simpa only [total_modes, mul_div_cancel_left₀ _ (two_ne_zero : (2:K) ≠ 0)]
    using h.modes.total.half

namespace Beacon.Valid

theorem erg_center (v : p.Valid ℓ) : erg p.post.center.1 = p.f := by
  change erg p.post.Z = _
  rw [Post.Z, post_v, erg_smul, erg_eq, pairZ_pi, Fin.sum_univ_four]
  change (2 * p.c)^2 * _ = _
  rw [mul_pow, v.c_sq]
  sp_cut [pairZ_k]; karith

end Beacon.Valid

def Beacon.localE (p : Beacon) (ℓ : K) (W : Zond) : K :=
  erg (p.post.center + ℓ • W).1

theorem axis_erg (θ : K) (W : Zond) : erg (axis θ W).1 = erg W.1 :=
  erg_spin ..

def flux (x y : Rad) : KC := ∫ᶻ z, erg z • kip (y z) (x z)

namespace Batch

variable (h : Batch r m n ℓ p U V μ)

include h

theorem flux_eq : flux (p.wave ℓ U) (p.wave ℓ V) = test μ (p.localE ℓ) := by
  have hl : Lifts (fun x => KC.ofK (erg x * (fun _ => (1:K)) (Pack.dir x))) :=
    (lifts_erg.mul (.const _)).ofK
  simpa only [flux, Beacon.localE, one_smul, mul_one, axis_erg, circleZ_const]
    using! h.angular (fun _ => 1) hl

omit h in
theorem lifts_localE {S : Set Zond} : LiftsOn (p.localE ℓ) S :=
  (LiftsOn.add (.const _) (.smul (.const _) .id)).fst.post lifts_erg

variable [ArcTheory] {W : Zond}

theorem delta_E (hw : μ W ≠ 0) : Price (r-n) (p.localE ℓ W - p.f) := by
  rw [← h.valid.erg_center]
  exact (Roll.id h.valid.center).fst.erg.lip h.s_pos
    (by rw [add_sub_cancel_left]; exact h.move hw)

theorem exact_E (hw : μ W ≠ 0) : ExactPrice 0 (p.localE ℓ W) := by
  zprice [(h.delta_E hw).high h.s_pos, h.valid.freq]

theorem pos_E (hw : μ W ≠ 0) : 0 < p.localE ℓ W :=
  lt_of_le_of_ne (erg_nonneg _) (Ne.symm (h.exact_E hw).ne_zero)

end Batch

theorem Run.energy [ArcTheory] [IntegrationTheory] [ShutterTheory]
    (h : Run r m ℓ p U V) :
    Price (r - 10*(10^50*m)) (flux (p.wave ℓ U) (p.wave ℓ V) - p.f • kip2 V U) := by
  apply loss_limit
  filter_upwards [h.eventually_batch] with n hn
  obtain ⟨μ,g⟩ := hn
  rw [g.flux_eq, show r - 10*n = 0 + (r-n) - 9*n by ring]
  exact g.pay Batch.lifts_localE h.valid.freq.price
    (fun _ hw => (zero_add (r-n)).symm ▸ g.delta_E hw)

/-! ## Through reading -/

namespace Sea

open Wave

/-- Through kernel test in angular disintegration. -/
def current (ε : K) (n w : KS2) : K := Through.kernel ε (n.1 ⬝ᵥ w.1)

/-- Input to the limit defining `Through.oval`. -/
def depth (ε : K) (x y : Rad) (n : KS2) : KC :=
  ∫ᶻ w, current ε n w • mρ x y w ∂kProb2

def rise (ε E : K) := 2*K.sqrt E * ε

variable {ε : K}

private theorem hinges (he : 0 < ε) (x y : KS2) :
    ε^2 + (1 - x.1 ⬝ᵥ y.1) / 2 ≠ 0 ∧ ε^2 + (1 + x.1 ⬝ᵥ y.1) / 2 ≠ 0 := by
  have h (u : Fin 3 → K) : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  have a := h (x.1 + y.1)
  have b := h (x.1 - y.1)
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    dotProduct_comm y.1 x.1, x.2, y.2] at a b
  constructor <;> apply ne_of_gt <;> linarith only [a, b, pow_pos he 2]

theorem current_lifts (he : 0 < ε) (x : KS2) : Lifts (current ε x) := by
  have half {f : KS2 → K} (h : Lifts f) : Lifts (fun y => f y / 2) :=
    h.div (.const _) (fun _ _ => two_ne_zero)
  have d : Lifts (fun y : KS2 => x.1 ⬝ᵥ y.1) :=
    .sum (fun i _ => .mul (.const _) (LiftsOn.id.ksph_val.apply i))
  have u := (LiftsOn.const 1).sub d
  have v := (LiftsOn.const 1).add d
  have a := ((LiftsOn.const (ε^2)).add (half u)).log (fun y _ => (hinges he x y).1)
  have b := ((LiftsOn.const (ε^2)).add (half v)).log (fun y _ => (hinges he x y).2)
  exact u.mul ((half (a.sub b)).sub (.const _))

/-- A liftable sphere test gives a liftable energy-weighted test even across zero. -/
theorem energy_lifts [GenericTheory] {g : KS2 → K} (hg : Lifts g) :
    Lifts (fun x => KC.ofK (erg x * g (Pack.dir x))) := by
  simp only [mul_comm (erg _), KC.ofK_mul, ← KC.smul_def]
  obtain ⟨a,ha⟩ := ((compactZ_ksph 2).image hg).exists_price
  refine lifts_test lifts_erg.ofK ((liftsOn_dir.post hg).mono ?_) (fun _ _ =>
    ha _ ⟨_,Set.mem_univ _,rfl⟩)
  intro x hx hz
  exact hx (by dsimp only; rw [erg_eq_zero.mpr hz, KC.ofK_zero])

theorem depth_eq [MomentTheory] {x y : Rad}
    (hx : RadBand r x) (hy : RadBand r y) (he : 0 < ε) (w : KS2) :
    depth ε x y w = ∫ᶻ z, current ε w (Pack.dir z) • erg z • kip (y z) (x z) := by
  rw [depth]
  simp only [KC.smul_def (current ..)]
  exact (angVal_int (energyWt_angBand (kip_angBand hx hy))
    (current_lifts he w).ofK).symm

theorem current_eq (he : 0 < ε) {z : Sp} (hz : erg z = 1) (W : Zond) (hw : 0 < erg W.1) :
    erg W.1 * current ε (Pack.dir z) (Pack.dir W.1) =
      Beacon.kernel (rise ε (erg W.1)) (-1/2) 0 (z,-z) W := by
  have b : twX (Beacon.target 0 (z,-z)) W = spIP z W.1 / 2 := by
    simp only [Pack.twX_eq, Beacon.target, zero_smul, spIP_zero_left, spIP_neg_left,
      zero_sub, neg_neg]
  have half (x : KC) : (x / 2).normSq = x.normSq / 4 := by sp_cut [zero_sub]; karith
  have d (x : K) (hx : ε^2+x/2 ≠ 0) :
      K.log (rise ε (erg W.1)^2 + 8*1*erg W.1*x/4) =
      K.log (4*erg W.1) + K.log (ε^2+x/2) := by
    rw [← K.log_mul (mul_ne_zero (by norm_num) hw.ne') hx]
    congr 1
    rw [rise, mul_pow, mul_pow, K.sq_sqrt hw.le]
    karith
  obtain ⟨u,v⟩ := hinges he (Pack.dir z) (Pack.dir W.1)
  rw [Beacon.kernel, b, half]
  simp only [detSq, normSq_spIP, normSq_spdet, hz]
  rw [d _ u, d _ v, current, Through.kernel]
  karith

theorem limit_eq {f : K → KC} {x : KC}
    (h : ∀ a : ℝ, ∃ b : ℝ, ∀ ε : K, 0 < ε → Price b ε → Price a (f ε - x)) :
    Through.limitPos f = x := by
  let good (z : KC) := ∀ a : ℝ, ∃ b : ℝ, ∀ ε : K, 0 < ε → Price b ε → Price a (f ε - z)
  have t : good (Through.limitPos f) := Classical.epsilon_spec (p := good) ⟨x,h⟩
  apply eq_of_price
  intro a
  obtain ⟨b,hb⟩ := h a
  obtain ⟨c,hc⟩ := t a
  have d := Price.mon (max b c)
  exact (hc _ (mon_pos _) (d.mono (le_max_right ..))).sub_symm.sub_trans
    (hb _ (mon_pos _) (d.mono (le_max_left ..)))

end Sea

open Wave

def Beacon.across (p : Beacon) (ℓ : K) (U V : Screen) (x : KS2) : KC :=
  Through.oval (mρ (p.wave ℓ U) (p.wave ℓ V)) x

namespace Batch

open Sea Beacon

variable (h : Batch r m n ℓ p U V μ) [ArcTheory] [MomentTheory] [GenericTheory]
  {q : ℝ} (hu : RadBand q (p.wave ℓ U)) (hv : RadBand q (p.wave ℓ V))
  {z : Sp} (hz : erg z = 1)
include h hu hv hz

theorem depth_test {ε : K} (he : 0 < ε) :
    depth ε (p.wave ℓ U) (p.wave ℓ V) (Pack.dir z) =
    test μ (fun W =>
      p.reg (rise ε (p.localE ℓ W)) (p.patch ℓ (flash (-1/2) (z,-z)) W)
        - p.reg (rise ε (p.localE ℓ W)) (p.patch ℓ (p.echo 0 (z,-z)) W)) := by
  rw [depth_eq hu hv he, h.angular _ (energy_lifts (current_lifts he _))]
  refine test_congr μ fun W hw => ?_
  rw [patch, patch, reg_sub]
  refine integralZ_congr (fun θ _ => ?_)
  dsimp only
  rw [current_eq he hz _ (by rw [axis_erg]; exact h.pos_E hw), axis_erg, localE]

theorem across_eq [IntegrationTheory] [Jensen]
    (ht : p.Fair ℓ (flash (-1/2) (z,-z))) (he : p.Fair ℓ (p.echo 0 (z,-z))) :
    p.across ℓ U V (Pack.dir z) =
      p.reading ℓ μ (flash (-1/2) (z,-z)) - p.reading ℓ μ (p.echo 0 (z,-z)) := by
  apply limit_eq (f := fun ε => depth ε (p.wave ℓ U) (p.wave ℓ V) (Pack.dir z))
  intro a
  refine ⟨a + 9*n, fun ε hε hvε => ?_⟩
  rw [h.depth_test hu hv hz hε, test_sub, sub_sub_sub_comm]
  have l : LiftsOn (fun W => rise ε (p.localE ℓ W)) (Function.support μ) :=
    .mul (.mul (.const _) lifts_localE.sqrt) (.const _)
  have hp (W : Zond) (hw : μ W ≠ 0) : 0 < rise ε (p.localE ℓ W) :=
    mul_pos (mul_pos zero_lt_two (K.sqrt_pos.mpr (h.pos_E hw))) hε
  have pv (W : Zond) (hw : μ W ≠ 0) : Price (a+9*n) (rise ε (p.localE ℓ W)) :=
    pml (pml (.ofNat _) (by simpa only [zero_div] using (h.exact_E hw).price.sqrt)) hvε
  simpa only [add_sub_cancel_right] using
    (h.reg ht.safe l hp pv).sub (h.reg he.safe l hp pv)

end Batch

open Beacon in
theorem Run.exchange_across [ArcTheory] [MomentTheory] [GenericTheory]
    [IntegrationTheory] [Jensen] (h : Run r m ℓ p U V)
    {q : ℝ} (hu : RadBand q (p.wave ℓ U)) (hv : RadBand q (p.wave ℓ V))
    {z : Sp} (hz : erg z = 1) (hf : p.Free 0 (z,-z)) :
    h.Exchange (flash (-1/2) (z,-z)) (p.echo 0 (z,-z))
      (p.across ℓ U V (Pack.dir z)) :=
  let a := hf.fair_flash h.valid (phalf Price.one.neg)
  let b := hf.fair_echo h.valid
  ⟨a,b, fun g => g.across_eq hu hv hz a b⟩

/-! ## Sweeping across an absolute value -/

theorem sweep_scale (U V : Screen) (c : K) (Q : Y × Y) (x : K) :
    sweep U V (c • Q) (c*x) = |c| • sweep U V Q x := by
  simp only [sweep, pairZ_smul_left, ← mul_add, abs_mul, mul_smul, integralZ_smul]

namespace Soft

theorem norm [KIPTheory] (h : Soft 0 U) : Price 0 (knorm2 U) := by
  simpa only [mul_zero, zero_div, sub_zero, neg_zero] using h.band.price_knorm2 h.price

variable [IntegrationTheory]

theorem kip [KIPTheory] (hu : Soft 0 U) (hv : Soft 0 V) : Price 0 (kip2 U V) := by
  simpa only [add_zero] using
    hu.band.integrableZ.price_kip2 hv.band.integrableZ hu.norm hv.norm

variable [PhaseTheory] {Q : Y × Y}

theorem hol_sweep (hu : Soft 0 U) (hv : Soft 0 V) (hq : ExactPrice 0 Q) (x : K) :
    Hol (sweep U V Q) (disc 0 x) := by
  let w := kwig U V
  have hw : Band 0 w := hu.band.kwig hv.band
  let e := (pairZ Q Q)⁻¹ • Q
  let step (t : K) := (x-t) • e
  have d : pairZ Q e = 1 := by
    rw [pairZ_smul_right, inv_mul_cancel₀ (mt pairZ_self_eq_zero.mp hq.ne_zero)]
  have pe : Price 0 e := by
    simpa only [add_zero, neg_zero] using (low_pairZ_self.mpr hq.low).inv.smul hq.price
  have l (t : K) : Lifts (fun z => |t + pairZ Q z|) :=
    ((LiftsOn.const _).add (.pairZ (.const _) .id)).abs
  have g : sweep U V Q = fun t => ∫ᶻ z, |x + pairZ Q z| • w (z + step t) := by
    funext t
    rw [sweep, ← volumeZ_translate (step t) (hw.integrableZ.smul_left (l t))]
    refine integralZ_congr fun z _ => ?_
    dsimp only [step]
    rw [pairZ_add_right, pairZ_smul_right, d, mul_one,
      add_comm (pairZ ..), ← add_assoc, add_sub_cancel]
  rw [g]
  intro a ha hm
  refine arc_integralZ (fun z _ => ?_) fun _ _ =>
    (hw.softZ.translate _).integrableZ.smul_left (l _)
  apply Arc.smul (.const _)
  refine hw.hol z (.add (.const _) (.smul (.sub (.const _) ha) (.const _))) ?_
  intro t ht
  rw [mem_disc, add_sub_cancel_left]
  simpa only [add_zero] using (mem_disc.mp (hm ht)).sub_symm.smul_price pe

theorem price_sweep [KIPTheory] [ElemTheory]
    (hu : Soft 0 U) (hv : Soft 0 V) (hq : Price 0 Q) {x : K} (hx : Price 0 x) :
    Price 0 (sweep U V Q x) := by
  have w := hu.band.kwig hv.band
  have l : Lifts (fun z => |x + pairZ Q z|) :=
    ((LiftsOn.const _).add (.pairZ (.const _) .id)).abs
  have g := price_volumeZ (b := 0) (l.smul w.lifts) (fun z => ?_)
    (fun z hz => w.support z fun e => hz (by rw [e, smul_zero]))
  · simpa only [neg_zero, mul_zero, add_zero] using! g
  by_cases hz : kwig U V z = 0
  · rw [hz, smul_zero]; exact .zero
  have a := hu.band.softZ.price_kwig hv.band.softZ hu.norm hv.norm
  have b := hq.pairZ (w.support z hz)
  rw [neg_zero, add_zero] at b
  simpa only [add_zero] using (hx.add b).abs.smul (a.apply z)

theorem roll_sweep [KIPTheory] [ElemTheory]
    (hu : Soft 0 U) (hv : Soft 0 V) (hq : ExactPrice 0 Q) {x : K} (hx : Price 0 x) :
    Roll x (sweep U V Q) :=
  ⟨hu.hol_sweep hv hq _, fun _ g => hu.price_sweep hv hq.price ((Roll.id hx).price _ g)⟩

end Soft

/-! ### Wigner positivity on a linear observable -/

private theorem aim (x y : K) : ∃ a b : K, a^2 + b^2 = 1 ∧ a*y - b*x = 0 := by
  have e := K.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y))
  by_cases h : K.sqrt (x^2 + y^2) = 0
  · have : y^2 = 0 := by rw [h] at e; linarith only [e, sq_nonneg x, sq_nonneg y]
    exact ⟨1,0, by ring, by rw [sq_eq_zero_iff.mp this]; ring⟩
  · exact ⟨x / K.sqrt (x^2+y^2), y / K.sqrt (x^2+y^2),
      by rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 h), e],
      by ring⟩

theorem point (Q : Y × Y) : ∃ T, KUnitary T ∧ (T Q).2 = 0 := by
  choose a b e d using fun i => aim (Q.1 i) (Q.2 i)
  refine ⟨fun z => (fun i => a i*z.1 i + b i*z.2 i, fun i => a i*z.2 i - b i*z.1 i),
    ⟨fun v w => ?_, fun v w => ?_⟩, funext d⟩
  · simp only [pairZ_prod, pairZ_pi, pairZ_k, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (v.1 i * w.1 i + v.2 i * w.2 i) * e i
  · simp only [psPair, pairZ_pi, pairZ_k, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (v.1 i*w.2 i - v.2 i*w.1 i)*e i

section

variable [RotateTheory] [PhaseTheory] [ElemTheory] [LinChangeTheory] [IntegrationTheory]
  [GenericTheory] {Q : Y × Y} {f : K → K}

private theorem spot {u : Y → KC} (hu : SoftZ u)
    (hf : Lifts f) (hp : ∀ x, 0 ≤ f x) :
    ∃ c : K, 0 ≤ c ∧ (∫ᶻ z, f (pairZ Q z) • kwig u u z) = (c : KC) := by
  obtain ⟨T,h,d⟩ := point Q
  let v := kRotate T u
  have hv : SoftZ v := hu.kRotate h
  have i := (hv.kwig hv).integrableZ.smul_left
    ((LiftsOn.pairZ (.const (T Q)) .id).post hf)
  have e := h.orth.integralZ_comp i
  simp only [h.orth Q, v, hu.kwig_kRotate hu h] at e
  rw [e, volumeZ_prod i]
  refine ⟨∫ᶻ y, f (pairZ (T Q).1 y) • pairZ (v y) (v y), ?_, ?_⟩
  · apply integralZ_nonneg _ (fun y _ => mul_nonneg (hp _) (pairZ_self_nonneg _))
    exact (hv.integrableZ.comp (.pairZ .id .id) (pairZ_zero_left _)).smul_left
      ((LiftsOn.pairZ (.const _) .id).post hf)
  rw [ofK_integralZ]
  apply integralZ_congr
  intro y _
  simp only [pairZ_prod, d, pairZ_zero_left, add_zero, integralZ_smul]
  rw [hv.marginal_kwig hv, kip_self, smul_eq_mul, KC.ofK_mul, KC.smul_def]

theorem wigner_positive (Q : Y × Y) (hu : SoftZ U)
    (hf : Lifts f) (hp : ∀ x, 0 ≤ f x) :
    ∃ c : K, 0 ≤ c ∧ (∫ᶻ z, f (pairZ Q z) • kwig U U z) = (c : KC) := by
  choose c hc e using fun i => spot (Q := Q) (hu.apply i) hf hp
  refine ⟨_, Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hc i), ?_⟩
  rw [kwig_pi]
  simp only [Finset.sum_apply, Finset.smul_sum, integralZ_sum, e, KC.ofK_sum]

theorem sweep_real (hu : SoftZ U) (Q : Y × Y) (x : K) :
    ((sweep U U Q x).re : KC) = sweep U U Q x := by
  obtain ⟨_,_,e⟩ := wigner_positive Q hu
    (((LiftsOn.const x).add .id).abs) (fun _ => abs_nonneg _)
  rw [sweep, e, KC.ofK_re]

theorem sweep_upper [KIPTheory] (hu : SoftZ U) (Q : Y × Y) (x y : K) :
    (sweep U U Q x).re - (sweep U U Q y).re ≤ |x-y| * knorm2 U ^ 2 := by
  obtain ⟨_,hc,g⟩ := wigner_positive Q hu
    (LiftsOn.sub (.const |x-y|) (.sub ((LiftsOn.const x).add .id).abs
      ((LiftsOn.const y).add .id).abs))
    (fun z => sub_nonneg.mpr (by simpa only [add_sub_add_right_eq_sub]
      using abs_sub_abs_le_abs_sub (x+z) (y+z)))
  simp only [sub_smul, integralZ_sub, integralZ_smul] at g
  rw [hu.integralZ_kwig hu, hu.integrableZ.kip2_self] at g
  have e := congrArg KC.re g
  simp only [KC.sub_re, KC.smul_re, KC.ofK_re] at e
  exact sub_nonneg.mp (e.symm ▸ hc)

end

private theorem lim_bound {a b : K} {f : K → K} {l : Filter K} [NeBot l]
    (h : LimZ l f a) (g : ∀ t, |f t| ≤ b) : |a| ≤ b := by
  by_contra! e
  obtain ⟨p,hp⟩ := exists_low (sub_pos.mpr e).ne'
  obtain ⟨t,ht⟩ := (h (p+1)).exists
  have d := (ht.high (lt_add_one p)).abs_lt hp
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr e)] at d
  exact (abs_sub_abs_le_abs_sub a (f t)).not_gt (d.trans_le (sub_le_sub_left (g t) _))

theorem slope_bound {x a b : K} {f : K → K}
    (h : HasDifZ f x 1 a) (hb : 0 ≤ b) (g : ∀ y z, f y - f z ≤ |y-z| * b) :
    |a| ≤ b := by
  refine lim_bound h.limZ fun t => ?_
  rw [smul_eq_mul, abs_mul, abs_inv, smul_eq_mul, mul_one]
  by_cases ht : t = 0
  · simpa only [ht, abs_zero, inv_zero, zero_mul]
  rw [inv_mul_le_iff₀ (abs_pos.mpr ht)]
  have d := g (x+t) x
  have e := g x (x+t)
  rw [abs_sub_comm] at e
  rw [add_sub_cancel_left] at d e
  exact abs_sub_le_iff.mpr ⟨d,e⟩

def sweepD (U : Screen) (Q : Y × Y) (x : K) :=
  difZ (fun t => (sweep U U Q t).re) x 1

namespace Soft

variable [PhaseTheory] [ArcTheory] [IntegrationTheory] {Q : Y × Y}
  (hu : Soft 0 U) (hq : ExactPrice 0 Q)
include hu hq

theorem hasD (x : K) :
    HasDifZ (fun t => (sweep U U Q t).re) x 1 (sweepD U Q x) :=
  let h : HolAt (fun t => (sweep U U Q t).re) x :=
    ⟨0, fun _ ha hm => (hu.hol_sweep hu hq x ha hm).re⟩
  h.hasDifZ _

variable [RotateTheory] [ElemTheory] [LinChangeTheory] [GenericTheory]

theorem hasSweep (x : K) : HasDifZ (sweep U U Q) x 1 (sweepD U Q x : KC) := by
  have h := (hu.hasD hq x).linear (Algebra.linearMap K KC)
  exact h.congr (Eventually.of_forall (sweep_real hu.band.softZ Q))

variable [KIPTheory]

theorem boundD (x : K) : |sweepD U Q x| ≤ knorm2 U ^ 2 :=
  slope_bound (hu.hasD hq x) (sq_nonneg _) (sweep_upper hu.band.softZ Q)

theorem bias (x : K) :
    ∃ σ : K, |σ| ≤ 1 ∧ HasDifZ (sweep U U Q) x 1 (σ • kip2 U U) := by
  suffices ∃ σ : K, |σ| ≤ 1 ∧ sweepD U Q x = σ * knorm2 U ^ 2 by
    obtain ⟨σ,b,e⟩ := this
    refine ⟨σ,b, (hu.hasSweep hq x).congr_value ?_⟩
    rw [e, hu.band.integrableZ.kip2_self, KC.ofK_mul, KC.smul_def]
  have b := hu.boundD hq x
  rcases (sq_nonneg (knorm2 U)).eq_or_lt with e|e
  · exact ⟨0, by rw [abs_zero]; exact zero_le_one, by rw [zero_mul]; exact abs_nonpos_iff.mp (b.trans e.ge)⟩
  exact ⟨_, by rw [abs_div, abs_of_pos e, div_le_one e]; exact b,
    (div_mul_cancel₀ _ e.ne').symm⟩

end Soft

/-! ## Slopes -/

/-- Arc with increments small to order `s`. -/
structure Drift {A : Type} [Sub A] [Prices A] [Arcs A] (s : ℝ) (f : K → A) : Prop where
  arc : Arc f
  high {t : K} : t ∈ delta → High s (f t - f 0)

namespace Drift

theorem waver {Z : K → Zond} (h : Drift r Z) : Waver r Z := ⟨h.arc, fun _ => h.high⟩

variable {A B : Type} [AddCommGroup A] [Prices A] [Arcs A]
  [AddCommGroup B] [Prices B] [Arcs B] {f : K → A}

theorem mono (h : Drift r f) {s : ℝ} (g : s ≤ r) : Drift s f :=
  ⟨h.arc, fun ht => (h.high ht).mono g⟩

theorem pair {g : K → B} (h : Drift r f) (k : Drift r g) :
    Drift r (fun t => (f t, g t)) :=
  ⟨h.arc.pair k.arc, fun ht => (h.high ht).pair (k.high ht)⟩

variable [Module K A] [Cart A] [Module K B] [Cart B]

theorem const (x : A) : Drift r (fun _ => x) :=
  ⟨.const x, fun _ => by rw [sub_self]; exact .zero⟩

theorem base (p : Beacon) {t : K → Toss} (h : Drift r t) : Drift r (fun a => p.base (t a)) :=
  h.pair (const _)

theorem post [ArcTheory] (h : Drift r f) (hr : 0 ≤ r) {g : A → B} (k : Roll (f 0) g) :
    Drift r (fun t => g (f t)) := by
  have l := h.mono hr
  refine ⟨k.hol h.arc (fun _ => l.high), fun ht => ?_⟩
  simpa only [zero_add, sub_zero] using
    k.hol.high_sub_disc k.price (l.high ht) mem_disc_self (h.high ht)

end Drift

namespace Beacon

/-- Selecting a local slope (for diagonal readings). -/
structure Pick (p : Beacon) (r : ℝ) (ℓ : K) (U : Screen) (t : Toss) (σ : K) : Prop
    extends Tilt r σ (p.δ (p.base t)) where
  bias : Price r (p.δ (p.base t)) →
    HasDifZ (sweep U U (p.q t.2.2)) (p.offset ℓ t) 1 (σ • kip2 U U)

theorem Fair.pick [PhaseTheory] [ArcTheory] [IntegrationTheory] [KIPTheory]
    [RotateTheory] [ElemTheory] [LinChangeTheory] [GenericTheory]
    {t : Toss} (g : p.Fair ℓ t) (hr : 0 < r) (hu : Soft 0 U) :
    ∃ σ, p.Pick r ℓ U t σ := by
  by_cases hx : Price r (p.δ (p.base t))
  · obtain ⟨σ,h,e⟩ := hu.bias (g.exact_q hr hx) (p.offset ℓ t)
    exact ⟨σ, ⟨h,fun k => (k hx).elim⟩, fun _ => e⟩
  obtain ⟨σ,h⟩ := exists_tilt r _
  exact ⟨σ,h,fun k => (hx k).elim⟩

def correction (p : Beacon) (r : ℝ) (ℓ : K) (U : Screen) (t : Toss) (σ : K)
    (v : Toss) : KC :=
  p.model r ℓ U U σ t v - p.side σ (p.base v) • kip2 U U

theorem correction_in {t : Toss} (hx : Price r (p.δ (p.base t))) (hl : ℓ ≠ 0)
    (σ : K) (v : Toss) :
    p.correction r ℓ U t σ v =
    (p.kick (p.base t)*ℓ) • (sweep U U (p.q t.2.2) (p.offset ℓ v) -
      p.offset ℓ v • σ • kip2 U U) := by
  rw [correction, model, ite_eq_left hx, add_comm, add_sub_assoc, ← sub_smul, intercept,
    sub_right_comm, sub_self, zero_sub, neg_smul, ← sub_eq_add_neg, smul_sub,
    ← mul_smul, ← mul_smul, offset, mul_assoc _ ℓ,
    mul_div_cancel₀ _ hl, mul_comm σ, mul_assoc]

theorem Fair.drift_offset [ArcTheory] {t : K → Toss} (g : p.Fair ℓ (t 0))
    (hp : Pitch r 0 ℓ) (ht : Drift r t) : Drift 0 (fun s => p.offset ℓ (t s)) := by
  have d := (ht.base p).post hp.r_pos.le g.safe.roll_δ
  refine ⟨d.arc.div (.const ℓ) (fun _ _ => hp.price.price) hp.price.low, fun hs => ?_⟩
  rw [Beacon.offset, Beacon.offset, ← sub_div]
  simpa only [sub_self] using (d.high hs).div hp.price.low

theorem Pick.stationary [ArcTheory] [IntegrationTheory] [PhaseTheory]
    {t : K → Toss} {σ : K} (k : p.Pick r ℓ U (t 0) σ)
    (g : p.Fair ℓ (t 0)) (hp : Pitch r 0 ℓ) (hu : Soft 0 U) (ht : Drift r t) :
    Arc (fun s => p.correction r ℓ U (t 0) σ (t s)) ∧
    HasDifZ (fun s => p.correction r ℓ U (t 0) σ (t s)) 0 1 0 := by
  by_cases hx : Price r (p.δ (p.base (t 0)))
  case neg =>
    simp only [correction, model, ite_eq_right hx, sub_self]
    exact ⟨.const _, .const _⟩
  simp only [correction_in hx hp.pos.ne']
  have d := g.drift_offset hp ht
  have b := hu.hol_sweep hu (g.exact_q hp.r_pos hx) (p.offset ℓ (t 0))
  refine ⟨.smul (.const _) ((b d.arc (fun _ => d.high)).sub (d.arc.smul (.const _))), ?_⟩
  have e := d.arc.hasDifZ zero_mem_delta 1
  refine (((e.comp ⟨_,b⟩).sub (e.smul (.const _))).const_smul _).congr_value ?_
  rw [smul_zero, add_zero]
  have m := (k.bias hx).dir_smul (difZ (fun s => p.offset ℓ (t s)) 0 1)
  rw [smul_eq_mul, mul_one] at m
  rw [m.difZ, sub_self, smul_zero]

end Beacon

/-- Schwarz in difference form. -/
theorem dif_error [ArcTheory] {A : Type} [AddCommGroup A] [Prices A] [Arcs A]
    [Module K A] [Cart A] {f g : K → A} {b : A}
    (hf : Arc f) (hg : Arc g) (hd : HasDifZ g 0 1 b)
    (h : ∀ s ∈ delta, Price r (f s - f 0 - (g s - g 0))) :
    Price r (difZ f 0 1 - b) := by
  have e := (((hf.hasDifZ zero_mem_delta 1).sub (.const (f 0))).sub
    (hd.sub (.const (g 0)))).difZ
  rw [sub_zero, sub_zero] at e
  have z := ((hf.sub (.const _)).sub (hg.sub (.const _))).price_difZ h zero_mem_delta Price.one
  rwa [e, add_zero] at z

namespace Run

open Beacon

variable [ArcTheory] [IntegrationTheory] [ElemTheory] [ShutterTheory] [PhaseTheory]

/-- At a diagonal reading, one can compute first derivatives on the chosen
sides up to second order (for differentiations at the aperture scale). -/
theorem gradient (h : Run r 0 ℓ p U U) {f : K → KC} {t u : K → Toss}
    (hf : Arc f) (ht : Drift r t) (hu : Drift r u)
    (e : ∀ s ∈ delta, h.Exchange (t s) (u s) (f s))
    {α β : K} (a : p.Pick r ℓ U (t 0) α) (b : p.Pick r ℓ U (u 0) β) :
    Price (2*r) (difZ f 0 1 -
      difZ (fun s => p.side α (p.base (t s)) - p.side β (p.base (u s))) 0 1 • kip2 U U) := by
  have z := e 0 zero_mem_delta
  obtain ⟨ca,da⟩ := a.stationary z.first h.pitch h.ket ht
  obtain ⟨cb,db⟩ := b.stationary z.second h.pitch h.ket hu
  have hr := h.pitch.r_pos
  have x := (ht.base p).post hr.le (z.first.roll hr a.toTilt)
  have y := (hu.base p).post hr.le (z.second.roll hr b.toTilt)
  have g := x.arc.sub y.arc
  refine dif_error hf ((ca.sub cb).add (g.smul (.const (kip2 U U))))
    (((da.sub db).add ((g.hasDifZ zero_mem_delta 1).smul (.const _))).congr_value ?_)
    (fun s hs => ?_)
  · rw [sub_zero, zero_add, smul_zero, add_zero]
  · have norm (j : K) :
        p.correction r ℓ U (t 0) α (t j) - p.correction r ℓ U (u 0) β (u j) +
          (p.side α (p.base (t j)) - p.side β (p.base (u j))) • kip2 U U =
          p.model r ℓ U U α (t 0) (t j) - p.model r ℓ U U β (u 0) (u j) := by
      rw [correction, correction, sub_sub_sub_comm, ← sub_smul, sub_add_cancel]
    rw [norm, norm]
    exact z.accuracy a.toTilt b.toTilt (e s hs) (ht.high hs).price (hu.high hs).price

end Run

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp
