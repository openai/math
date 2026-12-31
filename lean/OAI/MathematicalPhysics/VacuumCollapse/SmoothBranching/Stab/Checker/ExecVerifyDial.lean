module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.StabPhiCross
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBoxCube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Error scales in verification

For the finite-net verification of Vq. At Fourier cutoff `n`, we budget
small errors by powers `fee a` of a basic negative power of the cutoff.
The trial step for testing linear responses is `fee 100`. Thus if e.g.
an error is small individually through `fee 130`, its normalized difference
can lose 100 in this accounting and still be small. At one place in the
verification an interpolation gain at **fractional** fee suffices: an
interpolation fraction of order $B/S$ against a high norm growing, at worst,
like the reciprocal of `floorCost`.

These are asymptotic estimates at fixed finite regularity parameters.
For computation using these estimates, as usual this order of quantifiers
is important: Fourier cutoff can be very large on the scale of all our
regularity costs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Checker

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Ultra.UPar

open Set Filter Ultra Ultra.Cross
open scoped Topology

structure Dial (θ : Turf) where
  n : ℕ
  deriving Inhabited

@[upar_def] def digits (θ : Turf) : ℕ := θ.S / 100000

@[upar_def] def tail (θ : Turf) : ℝ := θ.B / (100000 * θ.S : ℝ)

variable {θ : Turf}

lemma digits_pos (hv : θ.Valid) : 0 < digits θ := by
  unfold digits; upar at hv.tower

lemma tail_pos (hv : θ.Valid) : 0 < tail θ := by
  unfold tail; upar at hv.tower

lemma tail_lt (hv : θ.Valid) : tail θ < 1 / 10000 := by
  unfold tail; upar at hv.tower

namespace Dial

variable (d : Dial θ)

def tick : ℝ := ((d.n+1 : ℝ) ^ digits θ)⁻¹

def fee (a : ℝ) : ℝ := d.tick ^ a

abbrev probe : ℝ := d.fee 100

abbrev floorCost : ℝ := d.fee (tail θ)

lemma tick_pos : 0 < d.tick := by unfold tick; positivity
lemma tick_le : d.tick ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by simp))

lemma pos (a : ℝ) : 0 < d.fee a := Real.rpow_pos_of_pos d.tick_pos _

lemma anti : Antitone d.fee :=
  fun _ _ => Real.rpow_le_rpow_of_exponent_ge d.tick_pos d.tick_le

lemma zero : d.fee 0 = 1 := Real.rpow_zero _
lemma one : d.fee 1 = d.tick := Real.rpow_one _
lemma mul (a b : ℝ) : d.fee a * d.fee b = d.fee (a+b) := (Real.rpow_add d.tick_pos ..).symm

lemma neg (a : ℝ) : d.fee (-a) = (d.fee a)⁻¹ :=
  Real.rpow_neg d.tick_pos.le a

lemma mix (a b c : ℝ) :
    |d.fee a| ^ (1-c) * |d.fee b| ^ c = d.fee (a*(1-c)+b*c) := by
  rw [abs_of_pos (d.pos _), abs_of_pos (d.pos _), ← d.mul]
  simp only [fee, Real.rpow_mul d.tick_pos.le]

end Dial

variable {a b c : ℝ}

lemma fee_mono (d : Hy (Dial θ)) (hab : b ≤ a) :
    d.fee a ≲ d.fee b := .of_le (.of_forall (d.pos _).le) (.of_forall (d.anti hab))

lemma fee_reduce (d : Hy (Dial θ)) (ha : 0 ≤ a) : d.fee a ≲ 1 := by
  simpa only [Dial.zero] using fee_mono d ha

lemma fee_mul (d : Hy (Dial θ)) (hab : c ≤ a+b) :
    d.fee a * d.fee b ≲ d.fee c := by
  simpa only [Dial.mul] using fee_mono d hab

lemma fee_last (d : Hy (Dial θ)) (hab : 0 ≤ a+b) :
    d.fee a * d.fee b ≲ 1 := by
  simpa only [Dial.mul] using fee_reduce d hab

lemma fee_step (d : Hy (Dial θ)) (ha : 0 ≤ a) :
    Step (d.fee a) :=
  .of_forall ⟨d.pos a, (d.anti ha).trans (le_of_eq d.zero)⟩

lemma probe_step (d : Hy (Dial θ)) : Step d.probe := fee_step d (by norm_num)

structure Late (d : Hy (Dial θ)) : Prop where
  valid : θ.Valid
  big : Tendsto (fun i => (@d i).n) uf atTop

namespace Late

variable {d : Hy (Dial θ)}

lemma tiny (hd : Late d) (ha : 0 < a) : d.fee a ≺ 1 := by
  have hbase : Tendsto (fun i => ((@d i).n:ℝ) + 1) uf atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hd.big)
  have ht : Tendsto (fun i => (@d i).tick) uf (𝓝 0) :=
    ((tendsto_pow_atTop (digits_pos hd.valid).ne').comp hbase).inv_tendsto_atTop

  rw [← little_one_iff, little_iff_isLittleO, Asymptotics.isLittleO_one_iff]
  simpa only [Dial.fee, Real.zero_rpow ha.ne'] using ht.rpow_const (.inr ha.le)

lemma floor_tiny (hd : Late d) : d.floorCost ≺ 1 :=
  hd.tiny (tail_pos hd.valid)

lemma probe_tiny (hd : Late d) : d.probe ≺ 1 :=
  hd.tiny (by norm_num)

lemma lower (hd : Late d) (h : b < a) : d.fee a ≺ d.fee b := by
  have := (hd.tiny (sub_pos.mpr h)).mul_bound (.refl (d.fee b))
    (.of_forall (d.pos _).ne')
  simpa only [Dial.mul, sub_add_cancel, one_mul] using this

lemma geometric (hd : Late d) (a : ℝ) {x : ℝ} (hx : |x| < 1) :
    x^(d.n+1) ≲ d.fee a := by
  obtain ⟨m,hm⟩ := exists_nat_gt a
  refine Bound.trans ?_ (fee_mono d hm.le)
  have hn : Tendsto (fun i => (@d i).n+1) uf atTop :=
    (tendsto_add_atTop_nat 1).comp hd.big
  have hz : ((d.n:ℝ)+1)^(digits θ*m) * x^(d.n+1) ≺ 1 := by
    rw [← little_one_iff, little_iff_isLittleO, Asymptotics.isLittleO_one_iff]
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_pow_const_mul_const_pow_of_abs_lt_one (digits θ*m) hx).comp hn
  exact ((Bound.refl (d.fee (m:ℝ))).mul hz.bound).congr (.of_forall (by
    intro i
    rw [Dial.fee, Real.rpow_natCast, Dial.tick, inv_pow, ← pow_mul,
      inv_mul_cancel_left₀ (by positivity)])) (.of_forall (mul_one _))

lemma linear (hd : Late d) : (d.n:ℝ)+2 ≲ d.fee (-1) := by
  apply Bound.of_at 2
  apply Ev.of_forall
  intro i
  rw [abs_of_nonneg (by positivity), abs_of_pos (d.pos _), d.neg, d.one,
    Dial.tick, inv_inv]
  have h : (d.n:ℝ)+1 ≤ ((d.n:ℝ)+1) ^ digits θ :=
    le_self_pow₀ (by simp) (digits_pos hd.valid).ne'
  linarith only [h, Nat.cast_nonneg (α := ℝ) d.n]

end Late

/-! ## Rectangular bounds

The horizontal step `h` is an error measured in low norm, independent
of the precision to which the residuals are calculated. The vertical
step is the probe. Taking horizontal step one instead (`wide`) gives
cheaper estimates.
-/

abbrev Dial.rect (d : Dial θ) (h : ℝ) : Box := two h d.probe
abbrev Dial.wide (d : Dial θ) : Box := d.rect 1

structure ScalePair (d : Hy (Dial θ)) (h : Hy ℝ) : Prop extends Late d where
  step : Step h
  size : d.floorCost ≲ h

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {p : Hy (Gauge E)} {x : HC E}
variable {d : Hy (Dial θ)} {h r : Hy ℝ}

theorem wide_bound (hp : EvValid p)
    (base : c00 x ≲g[p] r)
    (other : c10 x ≲g[p] r)
    (rise : d.probe⁻¹ • (c01 x - c00 x) ≲g[p] r)
    (rise' : d.probe⁻¹ • (c11 x - c10 x) ≲g[p] r) :
    x ≲g[p.box d.wide] r := by
  apply (hp.two_iff Step.one (probe_step d)).mpr
  simp only [inv_one, one_smul]
  exact ⟨base, hp.sub other base, rise, hp.sub rise' rise⟩

namespace ScalePair

lemma inv (s : ScalePair d h) :
    h⁻¹ ≲ d.fee (-tail θ) := by
  simp only [Dial.neg]
  exact s.size.inv_rev (.of_forall (d.pos _).ne')

lemma squeeze (s : ScalePair d h) (hp : EvValid p)
    (hx : x ≲g[p.box d.wide] d.fee a)
    (ha : b ≤ -tail θ+a) :
    x ≲g[p.box (d.rect h)] d.fee b := by
  have upd (y : Hy E) (hy : y ≲g[p] d.fee a) :
      h⁻¹ • y ≲g[p] d.fee b :=
    (hp.smul (Budget.base.of_bound s.inv) hy).trans_base (fee_mul d ha)
  have ab := fee_mono d (show b ≤ a by linarith only [ha, tail_pos s.valid])
  have c := (hp.two_iff Step.one (probe_step d)).mp hx
  simp only [inv_one, one_smul] at c
  exact (hp.two_iff s.step (probe_step d)).mpr
    ⟨c.1.trans_base ab, upd _ c.2.1, c.2.2.1.trans_base ab, upd _ c.2.2.2⟩

lemma narrow (s : ScalePair d h) (hp : EvValid p)
    (hx : x ≲g[p.box d.wide] 1) :
    x ≲g[p.box (d.rect h)] d.fee (-tail θ) :=
  s.squeeze hp (a := 0) (by simpa only [Dial.zero]) (by simp)

lemma corners (s : ScalePair d h) (hp : EvValid p)
    (u : c00 x ≲g[p] d.fee a)
    (v : c10 x ≲g[p] d.fee a)
    (w : c01 x ≲g[p] d.fee a)
    (z : c11 x ≲g[p] d.fee a)
    (ha : b ≤ a - 101) :
    x ≲g[p.box (d.rect h)] d.fee b := by
  refine s.squeeze hp (a := a - 100) ?_ (by linarith only [ha, tail_lt s.valid])

  have upd (y : Hy E) (hy : y ≲g[p] d.fee a) :
      d.probe⁻¹ • y ≲g[p] d.fee (a-100) := by
    simp only [Dial.probe, ← Dial.neg]
    exact (hp.smul .rfl hy).trans_base (fee_mul d (by linarith only))
  have ab := fee_mono d (show a-100 ≤ a by linarith only)
  exact wide_bound hp (u.trans_base ab) (v.trans_base ab)
    (upd _ (hp.sub w u)) (upd _ (hp.sub z v))

lemma vertices (s : ScalePair d h) (hp : EvValid p)
    (hv : ∀ t : Hy (Finset ℕ), Ev (t ⊆ (d.rect h).axes) →
      vertex t x ≲g[p] d.fee a)
    (ha : b ≤ a - 101) :
    x ≲g[p.box (d.rect h)] d.fee b :=
  s.corners hp
    (hv ∅ (.of_forall (by intro _; exact Finset.empty_subset _)))
    (hv {0} (.of_forall (by intro _; change ({0} : Finset ℕ) ⊆ {0,1}; decide)))
    (hv {1} (.of_forall (by intro _; change ({1} : Finset ℕ) ⊆ {0,1}; decide)))
    (hv {0,1} (.of_forall (by intro _; exact Subset.rfl)))
    ha

end ScalePair

/-! ## Interpolating smoothness -/

variable {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
variable {m n : ℕ} {f : Hy (A → E)}

lemma fee_blend {t : ℝ} (hp : EvValid p)
    (lo : f ≲g[p.cube 0 univ] d.fee a)
    (hi : f ≲g[p.cube n univ] d.fee b)
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hm : m ≤ (n : ℝ)*t)
    (hc : c ≤ a*(1-t) + b*t) :
    f ≲g[p.cube m univ] d.fee c := by
  have k := hp.cube_interpolate (.const n) lo (by simpa only [zero_add] using hi)
    (.of_forall ht) (.of_forall hm)
  simp only [zero_add, Dial.mix] at k
  exact k.trans_base (fee_mono d hc)

lemma fee_blend_box {B : Hy Box} {g : HC (A → E)} {t : ℝ} (hp : EvValid p)
    (lo : g ≲g[(p.cube 0 univ).box B] d.fee a)
    (hi : g ≲g[(p.cube n univ).box B] d.fee b)
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hm : m ≤ (n : ℝ)*t)
    (hc : c ≤ a*(1-t) + b*t) :
    g ≲g[(p.cube m univ).box B] d.fee c :=
  (hp.cube _ _).box_iff.mpr fun _ he =>
    fee_blend hp (lo.face_coeff he) (hi.face_coeff he) ht hm hc

/-- Main scale (thousandths of `S`). -/
@[upar_def]
def bar (θ : Turf) (k : ℕ) : ℕ := k * θ.S / 1000

/-- Boost scale (`S` plus tenths of `B`). -/
@[upar_def]
def boost (θ : Turf) (k : ℕ) : ℕ := θ.S + k * θ.B / 10

/-- Vertex error small in a wide range. -/
lemma vertex_cube_gain (hv : θ.Valid) (hp : EvValid p)
    (lo : f ≲g[p.cube 0 univ] d.fee 160)
    (hi : f ≲g[p.cube (bar θ 750) univ] 1) :
    f ≲g[p.cube (bar θ 20) univ] d.fee 150 :=
  fee_blend (b := 0) (t := 0.05) hp lo (by simpa only [Dial.zero] using hi)
    (by norm_num) (by upar at hv.tower) (by norm_num)

/-- Wide high + vertex sup small imply rectangular error still small
through most of the differentiability range. -/
lemma ScalePair.rect_cube_gain (s : ScalePair d h) (hp : EvValid p) {g : HC (A → E)}
    (lo : ∀ t : Hy (Finset ℕ), Ev (t ⊆ (d.rect h).axes) →
      vertex t g ≲g[p.cube 0 univ] d.fee 160)
    (hi : g ≲g[(p.cube (bar θ 750) univ).box d.wide] 1) :
    g ≲g[(p.cube (bar θ 700) univ).box (d.rect h)] d.fee 1 :=
  fee_blend_box hp (s.vertices (hp.cube _ _) lo (b := 59) (by norm_num))
    (s.narrow (hp.cube _ _) hi)
    (t := 0.95) (by norm_num) (by upar at s.valid.tower) (by upar at s.valid.tower)

open Ground

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {u : Hy (Ground G)}

lemma fee_iso_blend {t : ℝ}
    (lo : u ≲g[Iso 0 univ] d.fee a)
    (hi : u ≲g[Iso n univ] d.fee b)
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hm : m ≤ (n : ℝ)*t)
    (hc : c ≤ a*(1-t) + b*t) :
    u ≲g[Iso m univ] d.fee c :=
  fee_blend (f := u.uncurry) Gauge.ofNorm_valid.evValid lo hi ht hm hc

lemma vertex_iso_gain (hv : θ.Valid)
    (lo : u ≲g[Iso 0 univ] d.fee 160)
    (hi : u ≲g[Iso (bar θ 750) univ] 1) :
    u ≲g[Iso (bar θ 20) univ] d.fee 150 :=
  vertex_cube_gain (f := u.uncurry) hv Gauge.ofNorm_valid.evValid lo hi

lemma ScalePair.rect_iso_gain (s : ScalePair d h) {v : HC (Ground G)}
    (lo : ∀ t : Hy (Finset ℕ), Ev (t ⊆ (d.rect h).axes) →
      vertex t v ≲g[Iso 0 univ] d.fee 160)
    (hi : v ≲g[(Iso (bar θ 750) univ).box d.wide] 1) :
    v ≲g[(Iso (bar θ 700) univ).box (d.rect h)] d.fee 1 := by
  have w := s.vertices Iso_valid.evValid lo (b := 59) (by norm_num)
  have q := s.narrow Iso_valid.evValid hi
  exact Iso_valid.evValid.box_iff.mpr fun _ he =>
    fee_iso_blend (w.face_coeff he) (q.face_coeff he)
      (t := 0.95) (by norm_num) (by upar at s.valid.tower) (by upar at s.valid.tower)

open Micro
variable {j : ℕ} {r₁ r₂ r₃ : ℝ}

private lemma WS_mix {T : Set ℝ} {v : Ground G} {A B t : ℝ}
    (lo : WS r₁ j T v A)
    (hi : WS r₂ j T v B)
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hr : r₃ ≤ (1-t)*r₁+t*r₂) :
    WS r₃ j T v (A^(1-t) * B^t) := by
  refine WS_of_le ?_ hr le_rfl
  refine ⟨mul_nonneg (Real.rpow_nonneg lo.1 _) (Real.rpow_nonneg hi.1 _), ?_⟩
  intro β hβ k hk hk'
  have h := TorBall.interp (lo.2 β hβ k hk hk') (hi.2 β hβ k hk hk') ht
  have hs := β.step_pos β.axes
  rw [mix_sob, Real.mul_rpow lo.1 hs.le, Real.mul_rpow hi.1 hs.le,
    mul_mul_mul_comm, ← Real.rpow_add hs, sub_add_cancel, Real.rpow_one] at h
  exact h

variable {T : Hy (Set ℝ)}

lemma fee_WS_blend {t : ℝ}
    (lo : u ≲g[WS r₁ j T] d.fee a)
    (hi : u ≲g[WS r₂ j T] d.fee b)
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hr : r₃ ≤ (1-t)*r₁+t*r₂)
    (hc : c ≤ a*(1-t) + b*t) :
    u ≲g[WS r₃ j T] d.fee c := by
  have ww (z : ℝ) : EvValid (WS (E := G) z j T) := Ev.of_forall WS_valid
  obtain ⟨A, ha, lo⟩ := (ww r₁).bound_iff.mp lo
  obtain ⟨B, hb, hi⟩ := (ww r₂).bound_iff.mp hi
  refine GBound.trans_base ((ww r₃).bound_iff.mpr ?_) (fee_mono d hc)

  refine ⟨A^(1-t) * B^t, by positivity, (lo.and hi).mono ?_⟩
  intro i hi
  have h := WS_mix hi.1 hi.2 ht hr
  rw [Real.mul_rpow ha.le (abs_nonneg _), Real.mul_rpow hb.le (abs_nonneg _),
    mul_mul_mul_comm, d.mix, ← abs_of_pos (d.pos (a*(1-t)+b*t))] at h
  exact h

/-- Last interpolation: recovering a high spatial norm costs a
fraction of the already small boost in regularity, but suffices for
renewal. Here we use that the probe, itself calibrated by the main scale,
is a *power* of the minimum distance scale allowed in the argument,
with exponent large compared with `S/B`. -/
lemma ScalePair.boost_gain (s : ScalePair d h) {w : HC (Ground G)}
    (lo : ∀ t : Hy (Finset ℕ), Ev (t ⊆ (d.rect h).axes) →
      vertex t w ≲g[WS 10 0 T] d.fee 120)
    (hi : w ≲g[(WS (boost θ 7) 0 T).box (d.rect h)] d.fee (-tail θ)) :
    w ≲g[(WS (boost θ 5) 0 T).box (d.rect h)] 1 := by
  have ww (z : ℝ) : EvValid (WS (E := G) z 0 T) := Ev.of_forall WS_valid
  have low := s.vertices (ww _) lo (b := 19) (by norm_num)
  apply (ww _).box_iff.mpr
  intro _ he
  simpa only [Dial.zero] using fee_WS_blend (r₃ := boost θ 5) (c := 0) (t := 1 - tail θ)
    (low.face_coeff he) (hi.face_coeff he)
    ⟨by upar at s.valid.tower, by upar at s.valid.tower⟩
    (by upar at s.valid.tower) (by upar at s.valid.tower)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [RegAPI] [ParaExtraAPI]

/-- Sup error on the chamber suffices: for canonical quantities uniformly
bounded through enough fixed spatial orders, get a global sup bound at the
cost of a few digits. -/
lemma fee_chamber {st : Stencil 3} {O : Set (V 3)} (ho : st.Inward O)
    {v : Hy (Ground F)}
    (canon : Ev (∀ t ∈ T, st.extendPhys O (v t) = v t))
    (lo : v ≲g[RgOn 0 0 T O] d.fee 170)
    (hi : v ≲g[WS 100 0 T] 1) :
    v ≲g[Iso 0 T] d.fee 160 := by
  have w (z : ℝ) : EvValid (WS (E := F) z 0 T) := Ev.of_forall WS_valid
  have low : v ≲g[WS 0 0 T] d.fee 170 := by
    have r : EvValid (RgOn (E := F) 0 0 T O) := Ev.of_forall RgOn_valid
    obtain ⟨M,m,lo⟩ := r.bound_iff.mp lo
    obtain ⟨B,b,p⟩ := st.tor_canon_local (E := F)
    refine (w _).bound_iff.mpr ⟨B*M,mul_pos b m,((canon.and lo).and hi.mem).mono ?_⟩
    rintro i ⟨⟨can,l⟩,C,c⟩
    rw [mul_assoc]
    refine WS_zero_iff.mpr ⟨mul_nonneg b.le l.1,fun t ht =>
      p ho ⟨C,WS_apply (WS_of_le c (by norm_num) le_rfl) ht⟩ (can t ht) l.1
        fun _ hx => RgOn_eval l ht hx⟩

  have mid : v ≲g[WS ((↑(0:ℕ) : ℝ)+2) 0 T] d.fee 160 :=
    fee_WS_blend (t := 0.05) low (r₂ := 100) (b := 0) (by simpa only [Dial.zero] using hi)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨M,m,mid⟩ := (w _).bound_iff.mp mid
  obtain ⟨B,b,p⟩ := WS_rg (E := F) 0
  have z : EvValid (Iso (E := F) 0 T) := Ev.of_forall Iso_valid
  refine z.bound_iff.mpr ⟨B*M,mul_pos b m,mid.mono ?_⟩
  intro i h
  simpa only [pow_zero, one_mul, mul_assoc] using Rg_iso (p h)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Checker
