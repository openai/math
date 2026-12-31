module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density.Transit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Scales
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# The short-step gas parametrix

* Construction by cutoff, split and finite ray integrals
* `Ctx.Recipe.relative`: relative gas variation by branch integrals
* `Ctx.Recipe.cost`: residual estimate (independent of split width)
* `Ctx.Recipe.run_est`: support and size using the work budget
* ``Ctx.fill``: short-step gas lemma
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density

set_option autoImplicit false
set_option synthInstance.maxSize 512

open scoped Accelerate FastCLM
open Switchboard
open SmoothStep

open scoped Price

open Set Filter Topology Function Red Real

/-! ## Relative brightness variations -/

namespace Color
variable {c : Color} {d : ℕ} {k : ℕ∞}

def pre (A : c.V →L[ℝ] c.V) : c.Scalar →L[ℝ] c.Scalar :=
  (ContinuousLinearMap.compL ℝ c.V c.V ℝ).flip A

theorem IsGas.plain {f : c.Spectrum d} (hf : c.IsGas k 0 f) {a : ℝ} (ha : 0 < a) (t z) :
    f (squeeze t a z) = pre (c.phase t) (f z) := by
  rw [hf.scale ha, pow_zero, one_smul]; rfl

theorem IsGas.times {f : c.Spectrum d} (hf : c.IsGas k 0 f) {w} (b : PhasePt d → ℝ)
    (r : ∀ z, Live z → CAt k b z ∨ f =ᶠ[𝓝 z] 0)
    (e : ∀ t a, 0 < a → ∀ z, b (squeeze t a z) = a⁻¹ ^ w * b z) :
    c.IsGas k w (fun z => b z • f z) where
  zero hn := by rw [hf.zero hn, smul_zero]
  reg {z} hz := by
    rcases r z hz with r | r
    · exact r.smul (hf.reg hz)
    · apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
      filter_upwards [r] with w e
      rw [e, Pi.zero_apply, smul_zero]
  scale {a} ha t z := by rw [e t a ha, hf.plain ha, mul_smul]; rfl

theorem IsGas.lit {w} {f : c.Spectrum d} (hf : c.IsGas k w f) :
    c.IsGas k 0 (lit w f) where
  zero := hf.lit_dead
  reg hz := hz.lit (hf.reg hz)
  scale ha t z := by rw [hf.lit_squeeze ha, pow_zero, one_smul]

theorem Rotates.lit {f : c.Spectrum 4} (hf : c.Rotates f) (w) :
    c.Rotates (lit w f) := by
  intro q hq z hz
  rw [Density.lit, Density.lit, hf hq hz, whirl, Spin.len_act_of_mem hq]; rfl

end Color

namespace Ctx
variable (s : Ctx) {c : Color}

/-- Brightness variation from a relative variation. -/
def changeB (f : c.Spectrum 4) : c.Spectrum 4 := fun z => s.b z.1 z.2 • f z

def inject (z : PhasePt 3) : RayPt := (X.cons 0 z.1, z.2)

def changeL (f : c.Spectrum 4) : c.Spectrum 3 :=
  fun z => (1/2:ℝ) • s.β z.1 z.2 • f (inject z)

variable {f : c.Spectrum 4}

theorem lit_change (z) : lit 4 (s.changeB f) z = s.brightness z • f z :=
  smul_smul ..

theorem launch_change (x p) :
    s.changeB f (X.cons 0 x, p) = (2*s.β x p) • s.changeL f (x, p) := by
  simp only [changeB, changeL, inject, s.launch]
  module

theorem rotates_change (hr : c.Rotates f) : c.Rotates (s.changeB f) := by
  intro q hq z hp
  rw [changeB, hr hq hp, whirl, s.b_rot hq hp]; rfl

theorem live_inject {z : PhasePt 3} : Live (inject z) ↔ Live z := by
  have e : X.cons 0 z.1 = 0 ↔ z.1 = 0 :=
    ⟨fun h => by simpa using congrArg X.tail h, fun h => by rw [h, X.cons_zero_zero]⟩
  simp [Live, inject, e]

theorem inject_sq (t a z) : inject (squeeze t a z) = squeeze t a (inject z) := by
  simp only [inject, squeeze, ← X.cons_smul, mul_zero]

section
variable (hf : c.IsGas (s.k 7) 0 f)
include hf

theorem changeB_gas : c.IsGas (s.k 7) 4 (s.changeB f) := by
  apply hf.times (uncurry s.b)
    (fun _ hz => .inl ((s.b_reg.reg _ _ hz.1 hz.2).lower (s.le 7 30)))
  intro t a ha z
  exact (congrFun (s.b_css _ (exp_pos _)) _).trans (s.b_reg.hom _ _ _ ha)

theorem changeL_gas : c.IsGas (s.k 7) 2 (s.changeL f) := by
  have i : Reg (s.k 7) inject := by unfold Reg inject; fun_prop
  have h : c.IsGas (s.k 7) 0 (f ∘ inject) := {
    zero := fun hn => hf.zero (mt live_inject.mp hn)
    reg := fun hz => (hf.reg (live_inject.mpr hz)).comp _ i.at'
    scale := fun ha t z => by simp only [comp_apply, inject_sq, hf.scale ha] }
  refine (h.times (uncurry s.β)
    (fun _ hz => .inl ((s.β_reg.reg _ _ hz.1 hz.2).lower (s.le 7 30))) ?_).smul (1/2)
  intro t a ha z
  exact (congrFun (s.β_css _ (exp_pos _)) _).trans (s.β_reg.hom _ _ _ ha)

theorem carry_change {z} (hz : Live z) {d : c.Scalar}
    (hd : HasDerivAt (fun t => f (s.flow t z)) d 0) :
    lit 4 (s.carry (s.changeB f)) z = s.brightness z • d := by
  have r := s.changeB_gas hf
  have ec : s.carry (s.changeB f) z = s.b z.1 z.2 • d := by
    apply ContinuousLinearMap.ext; intro v
    have hn := s.flow_live hz 0
    have p := s.wild.tr_flow hz 0 (((r.regular v).diff (s.low 1 7)) hn.1 hn.2)
    let test := c.test (s.changeB f) v
    let q (w : RayPt) := (len w.1)⁻¹ ^ 2 * test w.1 w.2
    change HasDerivAt (fun t => q (s.flow t z))
      ((len (s.flow 0 z).1)⁻¹ ^ 2 * tr s.g test (s.flow 0 z).1 (s.flow 0 z).2) 0 at p
    have vder : HasDerivAt (fun t => f (s.flow t z) v) (d v) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt _ hd
    have e : (fun t => q (s.flow t z)) =
        fun t => s.raw z * f (s.flow t z) v := by
      funext t
      change (len _)⁻¹ ^ 2 * (s.b _ _ * f (s.flow t z) v) = _
      rw [s.b_flow hz, raw, ← mul_assoc, ← mul_assoc, ← mul_pow, div_eq_mul_inv,
        inv_mul_cancel_left₀ (s.flow_live hz t).lenX.ne']
    rw [e, s.flow_zero hz] at p
    change c.test (s.carry (s.changeB f)) v z.1 z.2 = s.b z.1 z.2 * d v
    rw [s.test_carry r]
    apply mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero hz.lenX.ne'))
    exact (p.unique (vder.const_mul _)).trans (mul_assoc ..)
  rw [lit, ec]
  exact smul_smul ..
end

/-! ## Finite ray integration -/

def alongRay (f : c.Spectrum 4) (z : RayPt) (u : ℝ) := f (s.flow u z)

open Classical in
def tank (T : ℝ) (f : c.Spectrum 4) : c.Spectrum 4 :=
  fun z => if Live z then ∫ u in 0..T, s.alongRay f z u else 0

variable {z : RayPt}

theorem tank_eq (hz : Live z) (T) (f : c.Spectrum 4) :
    s.tank T f z = ∫ u in 0..T, s.alongRay f z u := by rw [tank, ite_eq_left hz]

section
variable (hf : c.IsGas (s.k 7) 0 f)
include hf

theorem along_reg (hz : Live z) (u) :
    CAt (s.k 7) (uncurry (fun u z => s.alongRay f z u)) (u, z) :=
  (hf.reg (s.flow_live hz u)).comp (u, z) ((s.flow_reg hz u).lower (s.le 7 29))

theorem along_cont (hz : Live z) : Continuous (s.alongRay f z) :=
  continuous_iff_continuousAt.mpr fun u =>
    (s.along_reg hf hz u).continuousAt.comp (f := fun t => (t, z))
      (continuousAt_id.prodMk continuousAt_const)

theorem tank_pre {w : RayPt} (k : Live w ↔ Live z)
    {T} (A : c.V →L[ℝ] c.V)
    (e : Live z → ∀ u ∈ uIcc 0 T, s.alongRay f w u = Color.pre A (s.alongRay f z u)) :
    s.tank T f w = Color.pre A (s.tank T f z) := by
  by_cases hz : Live z
  · rw [s.tank_eq hz, s.tank_eq (k.mpr hz),
      intervalIntegral.integral_congr (e hz)]
    exact (Color.pre A).intervalIntegral_comp_comm ((s.along_cont hf hz).intervalIntegrable ..)
  · rw [tank, tank, ite_eq_right hz, ite_eq_right (mt k.mp hz), map_zero]

theorem tank_reg (T) : c.IsGas (s.k 7) 0 (s.tank T f) where
  zero hn := by rw [tank, ite_eq_right hn]
  reg {z} hz := by
    apply (reg_integral 0 T (s.along_reg hf hz)).congr_of_eventuallyEq
    exact hz.ev.mono fun _ h => s.tank_eq h T f
  scale ha t z := by
    rw [pow_zero, one_smul]
    refine s.tank_pre hf (live_squeeze ha t) (c.phase t) (fun hz u _ => ?_)
    rw [alongRay, s.flow_squeeze hz ha, hf.plain ha]
    rfl

theorem tank_rotates (hr : c.Rotates f) {T : ℝ}
    (hsupp : T ≤ 0 ∨ ∀ w, w.1 ∉ through → f w = 0) :
    c.Rotates (s.tank T f) := by
  intro q hq z hp
  refine s.tank_pre hf (live_whirl hq) (c.act q) (fun hz u hu => ?_)
  unfold alongRay
  by_cases k : (s.flow u z).1 ∈ through
  · rw [s.flow_whirl hz hq hp k, hr hq k]; rfl
  rcases hsupp with ht | h
  · rw [uIcc_of_ge ht] at hu
    exact False.elim (k (s.barrier_closed hz hp hu.2))
  rw [h _ k, h _ (mt (s.through_of_flow_whirl hz hq hp) k), map_zero]

theorem tank_der (hz : Live z) (T) :
    HasDerivAt (fun t => s.tank T f (s.flow t z))
      (s.alongRay f z T - f z) 0 := by
  have e (t) :
      s.tank T f (s.flow t z) = ∫ u in 0..T, s.alongRay f z (u + t) := by
    rw [s.tank_eq (s.flow_live hz t)]
    apply intervalIntegral.integral_congr; intro u _
    exact congrArg f (s.flow_add hz u t).symm
  simp only [e]
  simpa only [alongRay, s.flow_zero hz] using! slide_der T (s.along_cont hf hz)
end

theorem signed_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ} (hs : Sign σ) {T} (ht : 0 < T) {g : ℝ → E} (hg : Continuous g) :
    ∃ u ∈ Ioo 0 T, ‖∫ t in 0..-(σ*T), g t‖ ≤ pace u * ‖g (-(σ*u))‖ := by
  rcases hs with rfl | rfl
  · simp only [one_mul]
    obtain ⟨u, hu, h⟩ := pace_bound ht (f := fun u => g (-u)) (hg.comp continuous_neg)
    rw [intervalIntegral.integral_comp_neg, neg_zero,
      intervalIntegral.integral_symm, norm_neg] at h
    exact ⟨u, hu, h⟩
  · simp only [neg_one_mul, neg_neg]
    exact pace_bound ht hg

/-! ## Source cutoff and long-time error -/

/-- Cutoff on normalized brightness. -/
def shade (θ : ℝ) (z : RayPt) := step θ (2*θ) (s.brightness z)

def factor (θ : ℝ) (z : RayPt) := s.shade θ z / s.brightness z

/-- Source per unit brightness with dark cutoff. -/
def clean (g : c.Spectrum 4) (θ : ℝ) : c.Spectrum 4 :=
  fun z => s.factor θ z • lit 4 g z

theorem shade_mem (θ z) : s.shade θ z ∈ Icc 0 1 := step_mem ..

variable {g : c.Spectrum 4} {θ : ℝ}

theorem factor_zero (ht : 0 < θ) (k : s.brightness z ≤ θ) : s.factor θ z = 0 := by
  rw [factor, shade, step_zero (by price) k, zero_div]

theorem clean_zero (ht : 0 < θ) (k : s.brightness z ≤ θ) : s.clean g θ z = 0 := by
  rw [clean, s.factor_zero ht k, zero_smul]

theorem brightness_clean (ht : 0 < θ) (z : RayPt) :
    s.brightness z • s.clean g θ z = s.shade θ z • lit 4 g z := by
  rw [clean, smul_smul, factor]
  by_cases hn : s.brightness z = 0
  · rw [hn, zero_mul, shade, hn, step_zero (by price) ht.le]
  rw [mul_div_cancel₀ _ hn]

theorem ev_dark (ht : 0 < θ) (hz : Live z) (hn : s.brightness z = 0) :
    ∀ᶠ w in 𝓝 z, s.brightness w ≤ θ :=
  (s.brightness_reg hz).continuousAt.eventually (ge_mem_nhds (by rwa [hn]))

theorem factor_reg (ht : 0 < θ) (hz : Live z) : CAt (s.k 7) (s.factor θ) z := by
  have r := (s.brightness_reg hz).lower (s.le 7 30)
  by_cases hn : s.brightness z = 0
  · apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    exact (s.ev_dark ht hz hn).mono fun _ k => s.factor_zero ht k
  exact ((step_contDiff θ (2*θ)).comp_contDiffAt z r).div r hn

theorem clean_reg (hg : c.IsGas (s.k 7) 4 g) (ht : 0 < θ) :
    c.IsGas (s.k 7) 0 (s.clean g θ) :=
  hg.lit.times (s.factor θ) (fun _ hz => .inl (s.factor_reg ht hz)) (by
    intro t a ha z
    simp [factor, shade, s.lit_b ha])

theorem clean_rotates (hr : c.Rotates g) (θ : ℝ) : c.Rotates (s.clean g θ) := by
  rintro q hq ⟨x, p⟩ hp
  rw [clean, hr.lit 4 hq hp, factor, shade, s.brightness_whirl hq hp]; rfl

/-- Threshold budget for dropping the dark source. -/
def Cut (g : c.Spectrum 4) (r θ : ℝ) :=
  ∀ z, Live z → s.brightness z ≤ 2*θ → ‖lit 4 g z‖ ≤ r

/-- Time budget to make endpoint errors small. -/
def Long (g : c.Spectrum 4) (r θ T : ℝ) :=
  ∀ z, Live z → ∀ t : ℝ, |t| = T →
    ‖s.brightness z • s.clean g θ (s.flow t z)‖ ≤ r

theorem cut_exists (hg : c.IsGas (s.k 7) 4 g)
    (dark : ∀ z, s.brightness z = 0 → g z = 0)
    {r : ℝ} (hr : 0 < r) : ∃ θ, 0 < θ ∧ s.Cut g r θ := by
  apply Ev.const_iff.mp
  refine Ev.exists_iff.mpr ⟨smallSeq, Ev.and (Ev.all smallSeq_pos) ?_⟩
  suffices Ev (∀ u ∈ unitSet 4, s.brightness u ≤ 2 * smallSeq → ‖g u‖ * c.phaseCost ≤ r) by
    refine this.mono fun k z hz h => ?_
    obtain ⟨u, hu, t, a, ha, rfl⟩ := hz.unit
    rw [s.lit_b ha] at h
    apply (hg.lit_le ha t u).trans
    rw [lit_unit hu.2]
    exact k u hu h
  rw [Ev.forall_iff]; intro u
  rw [Ev.imp_iff]; intro hu
  rw [Ev.imp_iff]; intro h
  obtain ⟨u₀, k, cu⟩ := exists_cv_mem (unit_compact _) hu
  have live := unit_live k
  have d : s.brightness u₀ ≤ 0 :=
    le_of_tendsto_of_tendsto (cu.post (s.brightness_reg live).continuousAt)
      ((Bound.const 2).mul_tiny smallSeq_tiny).cv h
  have t0 : Tiny (g u) := by
    have c := cu.post (hg.reg live).continuousAt
    rwa [dark u₀ (d.antisymm (s.brightness_nonneg _))] at c
  exact (t0.norm.mul (Bound.const c.phaseCost)).cv.ev (ge_mem_nhds hr)

theorem shrink {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (v : c.Scalar) :
    ‖a • v‖ ≤ ‖v‖ := by
  rw [norm_smul, Real.norm_of_nonneg ha.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ha.2

theorem complement {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) : 1-a ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr ha.2, sub_le_self _ ha.1⟩

theorem cut_est (ht : 0 < θ) {r} (hr : 0 ≤ r) (cut : s.Cut g r θ) (hz : Live z) :
    ‖lit 4 g z - s.brightness z • s.clean g θ z‖ ≤ r := by
  rw [s.brightness_clean ht]
  rcases le_total (s.brightness z) (2*θ) with h | h
  · have k := (shrink (complement (s.shade_mem θ z)) (lit 4 g z)).trans (cut z hz h)
    rwa [sub_smul, one_smul] at k
  · rw [shade, step_one (by price) h, one_smul, sub_self, norm_zero]; exact hr

theorem long_exists (hg : c.IsGas (s.k 7) 4 g) (ht : 0 < θ)
    {r : ℝ} (hr : 0 < r) : ∃ T > 0, s.Long g r θ T := by
  obtain ⟨M, hM⟩ := (s.clean_reg hg ht).bound
  let N := max M 1
  have n : 0 < N := zero_lt_one.trans_le (le_max_right ..)
  obtain ⟨T, pos, h⟩ := s.endpoint_small (lt_min ht (div_pos hr n))
  refine ⟨T, pos, fun z hz t e => ?_⟩
  rcases h z hz t e.ge with l | l
  · rw [norm_smul, Real.norm_of_nonneg (s.brightness_nonneg z)]
    have b := hM (s.flow t z)
    rw [lit, pow_zero, one_smul] at b
    exact (mul_le_mul_of_nonneg_left (b.trans (le_max_left ..)) (s.brightness_nonneg z)).trans
      ((le_div_iff₀ n).mp (le_min_iff.mp l.le).2)
  · rw [s.clean_zero ht (le_min_iff.mp l.le).1, smul_zero, norm_zero]
    exact hr.le

/-! ## Sign split -/

open Classical in
/-- Fraction assigned to the backward branch.
Only needed on occupied directions; assign outside those by zero for symmetry. -/
def negative (δ : ℝ) (z : RayPt) :=
  if z.1 ∈ through ∧ s.brightness z ≠ 0 then step 0 δ (-s.vel z) else 0

def mask (δ σ : ℝ) (z : RayPt) :=
  if σ = 1 then 1 - s.negative δ z else s.negative δ z

theorem mask_mem (δ σ z) : s.mask δ σ z ∈ Icc (0 : ℝ) 1 := by
  have k : s.negative δ z ∈ Icc (0 : ℝ) 1 := by
    unfold negative
    split
    · exact step_mem ..
    · exact left_mem_Icc.mpr zero_le_one
  unfold mask
  split
  · exact complement k
  · exact k

theorem mask_support (hp : z.1 ∉ through) (δ) : s.mask δ (-1) z = 0 := by
  rw [mask, ite_eq_right (by norm_num), negative, ite_eq_right (fun h => hp h.1)]

theorem mask_partition (δ z) : s.mask δ 1 z + s.mask δ (-1) z = 1 := by
  rw [mask, ite_eq_left rfl, mask, ite_eq_right (by norm_num), sub_add_cancel]

theorem mask_direction (hp : z.1 ∈ through) (ho : s.brightness z ≠ 0)
    {δ σ} (hd : 0 < δ) (hs : Sign σ) (hn : s.mask δ σ z ≠ 0) :
    -δ ≤ σ * s.vel z := by
  by_contra! bad
  apply hn
  rw [mask, negative, ite_eq_left (And.intro hp ho)]
  rcases hs with rfl | rfl
  · rw [ite_eq_left rfl, step_one hd (by price), sub_self]
  · rw [ite_eq_right (by norm_num), step_zero hd (by price)]

theorem negative_reg (ho : s.brightness z ≠ 0) {δ : ℝ} (hd : 0 < δ) :
    CAt (s.k 7) (s.negative δ) z := by
  by_cases hp : z.1 ∈ through
  · have hz := s.live ho
    have hx := s.occupied_tail hp ho
    have r := (s.vel_reg hz hx).lower (s.le 7 29)
    rcases lt_or_ge (s.level z) s.p.c with hy | hy
    · -- Strictly inside
      have k : z.1 ∈ s.earlier s.p.d :=
        (s.earlier_iff hx).mpr ((hy.trans s.shape.c_lt).trans s.shape.lt_d)
      apply ((step_contDiff 0 δ).comp_contDiffAt z r.neg).congr_of_eventuallyEq
      filter_upwards [continuousAt_fst ((s.open_earlier _).mem_nhds k),
        (s.brightness_reg hz).continuousAt.eventually_ne ho] with w hw h
      have p : w.1 ∈ through := by rw [s.through_eq]; exact s.earlier_past hw
      rw [negative, ite_eq_left ⟨p, h⟩]; rfl
    · -- Velocity positive
      apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
      filter_upwards [r.continuousAt.eventually (le_mem_nhds (s.exterior_pos hp ho hy))]
        with w hw
      simp [negative, step_zero hd (neg_nonpos.mpr hw)]
  · apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst (closed_through.isOpen_compl.mem_nhds hp)] with w hw
    rw [negative, ite_eq_right (fun h => hw h.1)]

theorem mask_reg (ho : s.brightness z ≠ 0) {δ : ℝ} (hd : 0 < δ) (σ) :
    CAt (s.k 7) (s.mask δ σ) z := by
  unfold mask
  split
  · exact contDiffAt_const.sub (s.negative_reg ho hd)
  · exact s.negative_reg ho hd

theorem mask_eq {w : RayPt} (hp : w.1 ∈ through ↔ z.1 ∈ through)
    (hb : s.brightness w = s.brightness z)
    (hv : Live z → z.1.tail ≠ 0 → z.1 ∈ through → s.vel w = s.vel z) (δ σ) :
    s.mask δ σ w = s.mask δ σ z := by
  have h : s.negative δ w = s.negative δ z := by
    unfold negative
    by_cases a : z.1 ∈ through ∧ s.brightness z ≠ 0
    · have b : w.1 ∈ through ∧ s.brightness w ≠ 0 := by rwa [hp, hb]
      rw [ite_eq_left a, ite_eq_left b, hv (s.live a.2) (s.occupied_tail a.1 a.2) a.1]
    · rw [ite_eq_right a, ite_eq_right (by rwa [hp, hb])]
  rw [mask, h]; rfl

theorem mask_squeeze {d : ℝ} (hd : 0 < d) (δ σ t z) :
    s.mask δ σ (squeeze t d z) = s.mask δ σ z := by
  refine s.mask_eq ?_ (s.lit_b hd t z) (fun hz hx _ => s.vel_squeeze hz hx hd t) δ σ
  rw [s.through_eq]
  exact s.smul_past (exp_pos _)

theorem mask_whirl (hp : z.1 ∈ through) {q : X 4} (hq : len q = 1) (δ σ) :
    s.mask δ σ (whirl q z) = s.mask δ σ z :=
  s.mask_eq (w := whirl q z) (z := z) (act_through hq) (s.brightness_whirl hq hp z.2)
    (fun hz hx _ => s.vel_whirl hz hx hp hq) δ σ

/-! ## Assembly of the gas parametrix -/

/-- Parameter bundle. The threshold θ can be chosen first,
then the horizon T, then the split width δ. -/
structure Recipe (s : Ctx) (c : Color) where
  h : c.Field
  a : ℝ
  θ : ℝ
  T : ℝ
  δ : ℝ
  reg : c.IsField (s.k 8) h
  quiet : s.Quiet a h
  positive : 0 < θ
  time : 0 < T
  width : 0 < δ

end Ctx

namespace Ctx.Recipe
variable {s} {c} (p : Recipe s c)

abbrev g := s.adv p.h

def base := s.clean p.g p.θ

def branch (σ : ℝ) : c.Spectrum 4 :=
  fun z => s.mask p.δ σ z • p.base z

def run (σ) := s.tank (-(σ*p.T)) (p.branch σ)

/-- Relative brightness variation. The forward branch's integral
uses times from 0 to -T (thus with a minus); the backward
branch uses times from 0 to T. -/
def relative : c.Spectrum 4 := p.run 1 + p.run (-1)

theorem relative_val (z) : p.relative z = p.run 1 z + p.run (-1) z := rfl

variable {z : RayPt} {σ : ℝ}

theorem base_reg : c.IsGas (s.k 7) 0 p.base :=
  s.clean_reg (s.adv_reg p.reg) p.positive

theorem branch_reg (σ) : c.IsGas (s.k 7) 0 (p.branch σ) := by
  apply p.base_reg.times (s.mask p.δ σ)
  · intro z hz
    by_cases hn : s.brightness z = 0
    · right
      exact (s.ev_dark p.positive hz hn).mono fun _ k => s.clean_zero p.positive k
    · exact .inl (s.mask_reg hn p.width σ)
  · intro t a ha z
    rw [s.mask_squeeze ha, pow_zero, one_mul]

theorem branch_rot (σ) : c.Rotates (p.branch σ) := by
  have r : c.Rotates p.base := s.clean_rotates (s.adv_rotates p.reg) p.θ
  intro q hq z hp
  rw [branch, s.mask_whirl hp hq, r hq hp]
  rfl

theorem branch_support (hn : z.1 ∉ through) : p.branch (-1) z = 0 := by
  rw [branch, s.mask_support hn, zero_smul]

theorem run_reg (σ) : c.IsGas (s.k 7) 0 (p.run σ) :=
  s.tank_reg (p.branch_reg σ) _

theorem run_rot (hs : Sign σ) : c.Rotates (p.run σ) := by
  apply s.tank_rotates (p.branch_reg σ) (p.branch_rot σ)
  rcases hs with rfl | rfl
  · left; simpa using p.time.le
  · right; exact fun _ => p.branch_support

theorem relative_reg : c.IsGas (s.k 7) 0 p.relative :=
  (p.run_reg _).add (p.run_reg _)

theorem relative_rot : c.Rotates p.relative :=
  (p.run_rot plus).add (p.run_rot minus)

def endTerm (σ : ℝ) (z) := s.alongRay (p.branch σ) z (-(σ*p.T))

theorem relative_der (hz : Live z) :
    HasDerivAt (fun t => p.relative (s.flow t z))
      (p.endTerm 1 z + p.endTerm (-1) z - p.base z) 0 := by
  have b : p.base z = p.branch 1 z + p.branch (-1) z := by
    rw [branch, branch, ← add_smul, s.mask_partition, one_smul]
  have d (σ) : HasDerivAt (fun t => p.run σ (s.flow t z))
      (p.endTerm σ z - p.branch σ z) 0 :=
    s.tank_der (p.branch_reg σ) hz _
  rw [b, add_sub_add_comm]
  exact (d 1).add (d (-1))

def take (σ) (z : RayPt) (u : ℝ) :=
  s.brightness z • s.alongRay (p.branch σ) z (-(σ*u))

theorem residual_eq (hz : Live z) :
    lit 4 (s.residual p.h (s.changeB p.relative)) z =
      (lit 4 p.g z - s.brightness z • p.base z) +
      (p.take 1 z p.T + p.take (-1) z p.T) := by
  have e := s.carry_change p.relative_reg hz (p.relative_der hz)
  rw [lit, residual, Pi.add_apply, smul_add]
  change lit 4 p.g z + lit 4 (s.carry _) z = _
  rw [e, smul_sub, smul_add]
  unfold endTerm take
  abel

theorem take_le_base (σ z u) :
    ‖p.take σ z u‖ ≤ ‖s.brightness z • p.base (s.flow (-(σ*u)) z)‖ := by
  rw [take, alongRay, branch, smul_comm]
  exact shrink (s.mask_mem ..) _

theorem cost {r : ℝ} (hr : 0 ≤ r) (cut : s.Cut p.g (r/3) p.θ)
    (long : s.Long p.g (r/3) p.θ p.T) (z : RayPt) :
    ‖lit 4 (s.residual p.h (s.changeB p.relative)) z‖ ≤ r := by
  by_cases hz : Live z
  · have end_cost (σ) (hs : Sign σ) : ‖p.take σ z p.T‖ ≤ r/3 :=
      (p.take_le_base ..).trans (long z hz _ (by rw [abs_neg, hs.duration p.time.le]))
    rw [p.residual_eq hz]
    exact (norm_add_le ..).trans ((add_le_add
      (s.cut_est p.positive (by positivity) cut hz)
      ((norm_add_le ..).trans (add_le_add (end_cost _ plus) (end_cost _ minus)))).trans
        (by price))
  · rw [(s.residual_reg p.reg (s.changeB_gas p.relative_reg)).lit_dead hz, norm_zero]
    exact hr

theorem transit_of_branch {w : RayPt} (hw : Live w)
    {y u} (hy : y ≤ s.p.d) (hu : 0 ≤ u) (hs : Sign σ)
    (high : (s.flow (σ*u) w).1 ∈ s.past y)
    (hn : p.branch σ w ≠ 0) :
    s.Transit p.a y p.δ σ w u ∧ p.θ ≤ s.brightness w := by
  have stop : (s.flow (σ*u) w).1 ∈ through := by
    rw [s.through_eq]
    exact s.past_mono hy high
  have start : w.1 ∈ through := by
    rcases hs with rfl | rfl
    · rw [← s.undo hw (1*u)]
      exact s.barrier_closed (s.flow_live hw _) stop (by simpa)
    · exact by_contra (fun k => hn (p.branch_support k))
  rw [branch] at hn
  have mask : s.mask p.δ σ w ≠ 0 := fun h => hn (by rw [h, zero_smul])
  have nb : p.base w ≠ 0 := fun h => hn (by rw [h, smul_zero])
  have ht := lt_of_not_ge (fun h => nb (s.clean_zero p.positive h))
  have occ := (p.positive.trans ht).ne'
  have lo : w.1 ∉ s.earlier p.a := by
    intro k
    apply nb
    rw [base, clean, lit, g, s.adv_quiet p.reg p.quiet (s.earlier_past k), smul_zero, smul_zero]
  exact ⟨⟨occ, start, stop, lo, high, hu, hs, s.mask_direction start occ p.width hs mask⟩, ht.le⟩

section
variable {l y τ : ℝ} (hy : y ≤ s.p.d)
  (width : s.Width l p.a y p.g τ p.θ p.T p.δ)
include hy width

/-- Apply finite-width bounds at normalized source. -/
theorem envelope_ne (hz : Live z) (high : z.1 ∈ s.past y) (hs : Sign σ)
    {u} (hu : u ∈ Icc 0 p.T) (hn : s.alongRay (p.branch σ) z (-(σ*u)) ≠ 0) :
    z.1 ∉ s.past l ∧ pace u * ‖p.take σ z u‖ ≤ τ := by
  obtain ⟨w, k, t, d, hd, es⟩ := (s.flow_live hz (-(σ*u))).unit
  have live := unit_live k
  have ed := (s.redo hz (σ*u)).symm
  rw [es, s.flow_squeeze live hd] at ed
  have slot (b) : z.1 ∈ s.past b ↔ (s.flow (σ*u) w).1 ∈ s.past b := by
    rw [ed]
    exact s.smul_past (exp_pos _)
  have ne : p.branch σ w ≠ 0 := fun h =>
    hn (by rw [alongRay, es, (p.branch_reg σ).plain hd, h, map_zero])
  obtain ⟨tr, ht⟩ := p.transit_of_branch live hy hu.1 hs ((slot y).mp high) ne
  obtain ⟨lo, budget⟩ := width _ _ _ k tr hu.2 ht
  refine ⟨mt (slot l).mp lo, le_trans ?_ budget.le⟩
  apply (mul_le_mul_of_nonneg_left (p.take_le_base ..) (pace_nonneg u)).trans
  have b : s.brightness z =
      amp w (s.flow (σ*u) w) * s.brightness (squeeze t d w) := by
    rw [ed, s.lit_b hd, s.lit_b hd, s.propagate live]
  rw [es, b, mul_smul, base, s.brightness_clean p.positive, norm_smul,
    Real.norm_of_nonneg (amp_pos live (s.flow_live live _)).le, ← mul_assoc, work,
    mul_assoc (s.gain _ _ _)]
  apply mul_le_mul_of_nonneg_left _ (s.gain_nonneg live σ u)
  exact (shrink (s.shade_mem ..) _).trans ((s.adv_reg p.reg).lit_le hd t w)

variable (ht : 0 ≤ τ)
include ht

/-- If a branch integral contributes, one sample suffices to
control its value and where it can land. -/
theorem run_est (hs : Sign σ) (high : z.1 ∈ s.past y) :
    ‖s.brightness z • p.run σ z‖ ≤ τ ∧
      (z.1 ∈ s.past l → p.run σ z = 0) := by
  by_cases zero : p.run σ z = 0
  · simpa [zero] using ht
  have hz : Live z := by_contra fun h => zero ((p.run_reg σ).zero h)
  obtain ⟨u, hu, h⟩ := signed_bound hs p.time (s.along_cont (p.branch_reg σ) hz)
  rw [← s.tank_eq hz, ← run] at h
  have hn : s.alongRay (p.branch σ) z (-(σ*u)) ≠ 0 := by
    intro e
    rw [e, norm_zero, mul_zero] at h
    exact (norm_pos_iff.mpr zero).not_ge h
  obtain ⟨lo, e⟩ := p.envelope_ne hy width hz high hs (Ioo_subset_Icc_self hu) hn
  refine ⟨le_trans ?_ e, fun k => (lo k).elim⟩
  rw [norm_smul, take, norm_smul, mul_left_comm (pace u)]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem small (high : z.1 ∈ s.past y) :
    ‖lit 4 (s.changeB p.relative) z‖ ≤ τ + τ := by
  rw [s.lit_change, p.relative_val, smul_add]
  apply (norm_add_le ..).trans
  exact add_le_add (p.run_est hy width ht plus high).1 (p.run_est hy width ht minus high).1

theorem ready (hl : l ≤ y) (ha : l ≤ p.a) {r} (hr : 0 ≤ r)
    (cut : s.Cut p.g (r/3) p.θ) (long : s.Long p.g (r/3) p.θ p.T) :
    s.Ready l r p.h (s.changeB p.relative) (s.changeL p.relative) where
  metric := p.reg
  gas := s.changeB_gas p.relative_reg
  rotates := s.rotates_change p.relative_rot
  launch := s.changeL_gas p.relative_reg
  launch_eq := s.launch_change
  quiet := s.defect_quiet p.reg (p.quiet.mono ha) (fun z lo => by
    have high := s.past_mono hl lo
    rw [changeB, p.relative_val, (p.run_est hy width ht plus high).2 lo,
      (p.run_est hy width ht minus high).2 lo, add_zero, smul_zero])
  cost := p.cost hr cut long
end

end Ctx.Recipe

namespace Ctx
variable (s : Ctx) {c : Color}

/-- Fill in the gas variation and launch for a short-step metric pulse,
to any requested budget of transport error. Gas variation infinitesimal
up to the step endpoint. -/
public theorem fill {l : ℋ ℝ} {y : ℝ} (hy : y ≤ s.p.d) (short : Short l y)
    {h : ℋ c.Field} (p : s.Pulse l y h) {r : ℋ ℝ} (hr : Ev (0 < r)) :
    ∃ (f : ℋ (c.Spectrum 4)) (u : ℋ (c.Spectrum 3)),
      Ev (s.Ready l r h f u) ∧
      ∀ z : ℋ RayPt, Ev (z.1 ∈ s.past y) → Tiny (lit 4 f z) := by
  obtain ⟨τ, t, i⟩ := s.ideal short hy p
  have e : Ev (∃ f u, s.Ready l r h f u ∧
      ∀ z : RayPt, z.1 ∈ s.past y → ‖lit 4 f z‖ ≤ τ + τ) := by
    evt [hr, p.ok, short.lt, i] with hr ok hl i
    obtain ⟨hh, a, ha, q⟩ := ok
    have h3 : 0 < r/3 := by positivity
    have g := s.adv_reg hh
    obtain ⟨θ, ht, cut⟩ := s.cut_exists g (fun _ => s.adv_dark hh s.b_nonneg) h3
    obtain ⟨T, hT, long⟩ := s.long_exists g ht h3
    obtain ⟨δ, hd, w⟩ := s.persist g i.2 ha ht T
    let p : s.Recipe c := ⟨h, a, θ, T, δ, hh, q, ht, hT, hd⟩
    exact ⟨_, _, p.ready hy w i.1 hl.le ha.le hr.le cut long, fun _ => p.small hy w i.1⟩
  obtain ⟨f, e⟩ := Ev.exists_iff.mp e
  obtain ⟨u, e⟩ := Ev.exists_iff.mp e
  refine ⟨f, u, e.mono And.left, fun z hz => Tiny.of_le (t.add t) ?_⟩
  evt [e, hz]
  exact e.2 z hz

end Ctx

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density
