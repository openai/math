module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignEg
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearWaveDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierUltraDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Regularity ascent

For the rough part of the Hg packet argument. We need a functional
analytic lemma. Write `D j` for dual wave weights. Suppose T is a
column of operators bounded at every level, **lower** bounded at
each level k ≤ j ≤ J. If V fits level J and T V fits level k, then
V fits level k. One of the operators may instead gain regularity
and have no assumption on T V.

We take the limiting level j where V is known in all levels j+ε.
Then B=1−δT*T is contractive at j and bounded at every level.
V=BV+f with f regular at j or, if j≠k, slightly better.
Vector interpolation shows Bⁿ f summable at j (or slightly
better). The same interpolation for (Bⁿ)* applied to coordinate
functionals shows that V is given by the Neumann series.

Also an ascent lemma for the conormal part: gain a high level from dual
flow plus exterior regularity and powers decay with some loss.
Finally a propagation and division calculus for finite conormal order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped FilterAll RealArith
section

open Micro Set Filter
open scoped Topology

section

variable {I R : Type} [Fintype R]

/-- A finite family of operators is bounded below jointly. -/
def Detect (w : Wt I) (T : R → Op I I) : Prop :=
  ∃ c > 0, ∀ x, Fits w x → c * (wnorm w x)^2 ≤ ∑ i, (wnorm w (T i x))^2

/-- Normal operator. -/
def normal (w : Wt I) (T : R → Op I I) : Op I I :=
  ∑ i, wadj w w (T i) ∘ₗ T i

variable {w : Wt I} {T : R → Op I I}

lemma maps_normal (h : ∀ i, Maps w w (T i)) : Maps w w (normal w T) :=
  Maps.sum fun i _ => (h i).wadj.comp (h i)

lemma energy (h : ∀ i, Maps w w (T i)) {x} (hx : Fits w x) (δ : ℝ) :
    (wpair w (δ • normal w T x) x).re = δ * ∑ i, (wnorm w (T i x))^2 := by
  rw [normal, LinearMap.sum_apply, wpair_eq, LinearMap.map_smul_of_tower, pair_rsmul_left]
  rw [map_sum, pair_sum_left, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← wpair_eq, LinearMap.comp_apply, (h i).wpair_wadj_left hx ((h i).ap hx),
    ((h i).ap hx).wpair_self, Complex.ofReal_re]

def step (w : Wt I) (T : R → Op I I) (δ : ℝ) : Op I I :=
  LinearMap.id - δ • normal w T

lemma Detect.contract (hd : Detect w T) (h : ∀ i, Maps w w (T i)) :
    ∃ δ r : ℝ, 0 < r ∧ r < 1 ∧ Bd w w (step w T δ) r := by
  obtain ⟨c, hc, hl⟩ := hd
  obtain ⟨B, hb⟩ := maps_normal h
  have he (a b : ℝ) (hp : 0 < b) : ∀ᶠ t in 𝓝 (0:ℝ), t * a < b :=
    (continuousAt_id.mul continuousAt_const).eventually (gt_mem_nhds (by simpa))
  obtain ⟨δ, hδ, hs, hr⟩ :=
    ((frequently_gt_nhds _).and_eventually
      ((he (B^2) c hc).and (he c 2 (by norm_num)))).exists
  have hp : 0 < 1 - δ*c/2 := by rarith [hr]
  refine ⟨δ, _, hp, by rarith [hδ * hc], Bd.of_unit_ball fun x hx => ?_⟩
  have hy := (hb.ap hx.fits.self).rsmul δ
  rw [abs_of_pos hδ] at hy
  apply ((hx.fits.sub hy.fits).ball_iff.mpr _)
  apply le_of_sq_le_sq _ hp.le
  rw [hx.fits.wnorm_sub_sq hy.fits, energy h hx.fits]
  refine le_trans (b := (1 - δ*c/2)^2 * (wnorm w x)^2) ?_ ?_
  · rarith [sq_le_sq₀ (wnorm_nonneg _ _) hy.nonneg |>.mpr hy.wnorm_le,
      hl x hx.fits * hδ, hs * hδ * sq_nonneg (wnorm w x),
      sq_nonneg (δ*c*wnorm w x)]
  · exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (wnorm_nonneg _ _) hx.wnorm_le)

variable {z : Wt I} {b : Op I I} {x : Arr I} {r : ℝ}

lemma pow_bd (h : Bd w w b r) : ∀ n : ℕ, Bd w w (b^n) (r^n)
  | 0 => by rw [pow_zero, pow_zero]; exact Bd.id
  | n+1 => by rw [pow_succ, pow_succ]; exact (pow_bd h n).comp h

/-- Interpolate decaying operators on fixed vectors only. -/
lemma interp_decay {u : ℕ → Op I I} {s : ℝ} (hr : 0 < r) (h1 : r < 1) (hs : 0 < s)
    (hw : ∀ n, Bd w w (u n) (r^n)) (hz : ∀ n, Bd z z (u n) (s^n)) :
    ∃ θ ∈ Ioc (0:ℝ) 1, ∃ q ∈ Ico (0:ℝ) 1, ∀ x, Fits w x → Fits z x →
      ∃ C : ℝ, ∀ n, Ball (w.mix z θ) (u n x) (q ^ n * C) := by
  have hc : Continuous (fun t : ℝ => r^(1-t) * s^t) :=
    ((Real.continuous_const_rpow hr.ne').comp (continuous_const.sub continuous_id)).mul
      (Real.continuous_const_rpow hs.ne')
  obtain ⟨θ, hθ, hθ', hq⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually
    ((eventually_le_nhds zero_lt_one).and ((hc.tendsto 0).eventually
      (gt_mem_nhds (a := 1) (by simpa))))).exists
  refine ⟨θ, ⟨hθ, hθ'⟩, r^(1-θ) * s^θ, ⟨by positivity, hq⟩, ?_⟩
  intro x hx hy
  refine ⟨(wnorm w x)^(1-θ) * (wnorm z x)^θ, fun n => ?_⟩
  rw [mul_pow, mul_mul_mul_comm, Real.rpow_pow_comm hr.le, Real.rpow_pow_comm hs.le,
    ← Real.mul_rpow (pow_nonneg hr.le _) (wnorm_nonneg _ _),
    ← Real.mul_rpow (pow_nonneg hs.le _) (wnorm_nonneg _ _)]
  exact ((hw n).ap hx.self).interp ((hz n).ap hy.self) ⟨hθ.le, hθ'⟩

lemma weak_decay (hr : 0 < r) (h1 : r < 1)
    (hw : Bd w w b r) (hz : Maps z z b) (hx : Fits z x)
    (h : ∀ θ ∈ Ioc (0:ℝ) 1, Fits ((w⁻¹).mix (z⁻¹) θ)⁻¹ x) :
    Tendsto (fun n : ℕ => (b ^ n) x) atTop (𝓝 0) := by
  obtain ⟨s, hs⟩ := hz
  have hp := pow_bd (hs.mono (le_max_left s 1))
  obtain ⟨θ, hθ, q, hq, hdec⟩ := interp_decay hr h1 (lt_max_of_lt_right zero_lt_one)
    (fun n => (pow_bd hw n).adj) (fun n => (hp n).adj)
  apply tendsto_pi_nhds.mpr
  intro i
  obtain ⟨A, ha⟩ := hdec (unit i) (ball_unit ..).fits (ball_unit ..).fits
  obtain ⟨B, hb⟩ := h θ hθ
  refine squeeze_zero_norm (a := fun n => q ^ n * A * B) (fun n => ?_) ?_
  · rw [← pair_unit_left (x := (b^n) x), ← (hp n).maps.pair_adj_left hx (ball_unit ..).fits]
    exact (ha n).pair_le' hb
  · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.1 hq.2).mul_const A).mul_const B

lemma summed {a : ℕ → ℝ}
    (ht : Tendsto (fun n : ℕ => (b ^ n) x) atTop (𝓝 0))
    (hs : Summable a) (ha : ∀ n, Ball w ((b^n) (x - b x)) (a n)) : Fits w x := by
  have hi : Tendsto (fun n : ℕ => x - (b ^ n) x) atTop (𝓝 x) := by
    simpa only [sub_zero] using ht.const_sub x
  refine (Ball.of_tendsto₂ hi hs.hasSum.tendsto_sum_nat (Eventually.of_forall fun n => ?_)).fits
  induction n with
  | zero =>
    rw [pow_zero, Module.End.one_apply, sub_self, Finset.range_zero, Finset.sum_empty]
    exact Ball.zero
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ, Module.End.mul_apply,
      ← sub_add_sub_cancel x ((b^n) x), ← map_sub]
    exact ih.add (ha n)

lemma neumann (hr : 0 < r) (h1 : r < 1)
    (hw : Bd w w b r) (hz : Maps z z b)
    (ht : Tendsto (fun n : ℕ => (b ^ n) x) atTop (𝓝 0))
    (h : Fits w (x - b x)) (h' : Fits z (x - b x)) :
    ∃ θ ∈ Ioc (0:ℝ) 1, Fits (w.mix z θ) x := by
  obtain ⟨s, hs⟩ := hz
  obtain ⟨θ, hθ, q, hq, hdec⟩ := interp_decay hr h1 (lt_max_of_lt_right zero_lt_one)
    (pow_bd hw) (pow_bd (hs.mono (le_max_left s 1)))
  obtain ⟨A, ha⟩ := hdec _ h h'
  exact ⟨θ, hθ, summed ht ((hasSum_geometric_of_lt_one hq.1 hq.2).summable.mul_right A) ha⟩

end

section
variable {I R : Type}

abbrev D (j : ℝ) : Wt (WaveIdx 3 I) :=
  (waveWt j)⁻¹

lemma D_anti : Antitone (D (I := I)) :=
  fun _ _ h i => inv_anti₀ ((waveWt _).pos i) (waveWt_mono h i)

lemma pmix (j k θ : ℝ) :
    (waveWt (I := I) (n := 3) j).mix (waveWt k) θ = waveWt ((1-θ)*j + θ*k) := by
  refine Wt.ext' ?_
  rintro ⟨p, _|_, i⟩
  · exact congrArg (fun w : Wt (Λ 3) => w p) (mix_sob ..)
  · rw [waveWt_true, show (1-θ)*j + θ*k - 1 = (1-θ)*(j-1) + θ*(k-1) by ring]
    exact congrArg (fun w : Wt (Λ 3) => w p) (mix_sob ..)

lemma D_mix (j k θ : ℝ) :
    (D (I := I) j).mix (D k) θ = D ((1-θ)*j + θ*k) := by
  rw [D, D, D, ← pmix]
  refine Wt.ext' fun i => ?_
  rw [Wt.mix_apply, Wt.inv_apply, Wt.inv_apply, Wt.inv_apply, Wt.mix_apply,
    Real.inv_rpow (Wt.nonneg ..), Real.inv_rpow (Wt.nonneg ..), mul_inv]

lemma D_shift (j d : ℝ) : vsob d * D (I := I) j = D (j - d) := by
  rw [D,D, show j - d = -d + j by ring, ← vsob_mul_waveWt, vsob_neg, mul_inv, inv_inv]

lemma D_reflect (j k : ℝ) :
    D (I := I) k * (D j * D j)⁻¹ = (D (2*j-k))⁻¹ := by
  have e : D (I := I) j = vsob (k-j) * D k := by rw [D_shift, sub_sub_cancel]
  have e' : D (I := I) (2*j-k) = vsob (k-j) * D j := by
    rw [D_shift, show j - (k-j) = 2*j-k by ring]
  rw [e',e]
  generalize vsob .. = v
  rw [mul_inv, ← mul_assoc, mul_inv, mul_comm v⁻¹, mul_inv]
  simp [mul_comm, mul_left_comm]

abbrev Data (I : Type) := Arr (WaveIdx 3 I)
abbrev DataOp (I : Type) := Op (WaveIdx 3 I) (WaveIdx 3 I)

variable [Fintype R] {T : R → DataOp I} {x : Data I} {j : ℝ}

omit [Fintype R] in
lemma maps_wadj (h : ∀ i k, Maps (D k) (D k) (T i)) (i : R) (k : ℝ) :
    Maps (D k) (D k) (wadj (D j) (D j) (T i)) := by
  obtain ⟨c, hb⟩ := h i (2*j-k)
  refine ⟨c, ?_⟩
  rw [wadj, bd_weightOp_comp_iff, bd_comp_weightOp_iff, div_eq_mul_inv, D_reflect]
  exact hb.adj

lemma gain (h : ∀ i k, Maps (D k) (D k) (T i))
    (hd : Detect (D j) T) (hx : ∀ l > j, Fits (D l) x)
    {k : ℝ} (hk : k ≤ j) (he : ∀ i, Fits (D k) (T i x)) :
    ∃ θ ∈ Ioc (0:ℝ) 1, Fits (D ((1-θ)*j + θ*k)) x := by
  obtain ⟨δ, r, hr, h1, hb⟩ := hd.contract (fun i => h i j)
  let b := step (D j) T δ
  have hm (l) : Maps (D l) (D l) b :=
    Maps.id.sub ((Maps.sum fun i _ => (maps_wadj h i l).comp (h i l)).rsmul δ)
  have ht := weak_decay hr h1 hb (hm (j+1)) (hx _ (lt_add_one j)) fun θ hθ => by
    rw [D, D, inv_inv, inv_inv, pmix]
    apply hx
    rarith [hθ.1]
  have hf : Fits (D k) (x - b x) := by
    unfold b step
    rw [LinearMap.sub_apply, LinearMap.id_apply, sub_sub_cancel, LinearMap.smul_apply,
      normal, LinearMap.sum_apply]
    exact (Fits.sum fun i _ => (maps_wadj h i _).ap (he i)).rsmul δ
  simpa only [D_mix] using neumann hr h1 hb (hm k) ht (hf.wmono (D_anti hk)) hf

theorem ascent {k J : ℝ} (hle : k ≤ J)
    (h : ∀ i l, Maps (D l) (D l) (T i)) (hd : ∀ j ∈ Icc k J, Detect (D j) T)
    (hx : Fits (D J) x)
    (he : ∀ l, k ≤ l → Fits (D (l+1)) x → ∀ i, Fits (D l) (T i x)) :
    Fits (D k) x := by
  let S := {j | k ≤ j ∧ Fits (D j) x}
  have hs : J ∈ S := ⟨hle, hx⟩
  have ne : S.Nonempty := ⟨_, hs⟩
  have hb : k ∈ lowerBounds S := fun _ hj => hj.1
  let j := sInf S
  have hlo : k ≤ j := le_csInf ne hb
  have hhi (l) (hl : l ∈ S) : j ≤ l := csInf_le ⟨_,hb⟩ hl
  have ha (l) (hl : j < l) : Fits (D l) x :=
    let ⟨_, hz, hz'⟩ := exists_lt_of_csInf_lt ne hl
    hz.2.wmono (D_anti hz'.le)
  let m := max k (j-1/2)
  have hm : m ≤ j := max_le hlo (by rarith)
  obtain ⟨θ, ⟨ht, ht'⟩, he⟩ := gain h (hd j ⟨hlo, hhi J hs⟩) ha hm
    (he m (le_max_left ..) (ha _ (by rarith [show j-1/2 ≤ m from le_max_right ..])))
  have hi := hhi _ ⟨(le_max_left _ _ : k ≤ m).trans (by rarith [hm * ht']), he⟩
  have hm' : j ≤ m := by
    by_contra! hg
    rarith [hg * ht, hi]
  have hj := (le_max_iff.mp hm').resolve_right (by rarith)
  exact he.wmono (D_anti (by rarith [hj, ht * hm]))

open Ultra

/-- Three-member test family: defect, exterior, and soft term. -/
def tests (T X : DataOp I) : Fin 3 → DataOp I
  | 0 => T
  | 1 => X
  | _ => weightOp (vsob (-1))

/-- No-defect criterion at level j for a limiting sequence. -/
def Ward (j : ℝ) (T X : Hy (DataOp I)) : Prop :=
  ∀ (R : Hy ℝ) (x : Hy (Data I)),
    OBall Budget.base (D j) x R → RBall Budget.base.Little (D (j+1)) x R →
    RBall Budget.base.Little (D j) (T x) R → RBall Budget.base.Little (D j) (X x) R →
    RBall Budget.base.Little (D j) x R

namespace Ward

variable {T X : Hy (DataOp I)}

lemma soft (j : ℝ) (x : Data I) (r : ℝ) :
    Ball (D j) (weightOp (vsob (-1)) x) r ↔ Ball (D (j+1)) x r := by
  rw [ball_weightOp_iff, mul_comm, D_shift, sub_neg_eq_add]

lemma control (hw : Ward j T X) {x : Hy (Data I)} (hx : Ev (Fits (D j) x))
    {r : Hy ℝ} (ht : OBall Budget.base (D j) (T x) r)
    (he : OBall Budget.base (D j) (X x) r)
    (hl : OBall Budget.base (D (j+1)) x r) :
    wnorm (D j) x ≲ r := by
  by_contra hn
  have hs : r ≺ wnorm (D j) x := hn
  have hg := Budget.little_base.mpr hs.little
  have hb := hw (wnorm (D j) x) x (RBall.of_ball (filter_all _ => (¡hx).self))
    (hl.trans_rel hg) (ht.trans_rel hg) (he.trans_rel hg)
  exact (Budget.little_base.mp hb.norm).strict hs.nz Bound.rfl

lemma detect {t s : DataOp I} (hw : Ward j t s)
    (hm : ∀ i, Maps (D j) (D j) (tests t s i)) : Detect (D j) (tests t s) := by
  let g (x : Data I) := ∑ i, (wnorm (D j) (tests t s i x))^2
  obtain ⟨c, hc, hh⟩ := uniformizeBound (Fits (D j)) (wnorm (D j)) (fun x => √(g x)) (by
    intro x hx
    have hb (i) : Ev (Ball (D j) (tests t s i x) √(g x)) := by
      filter_upwards [hx] with _ hx
      apply ((hm i).ap hx).ball_iff.mpr
      exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i =>
        (wnorm (D j) (tests t s i x))^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    exact hw.control hx (RBall.of_ball (hb 0)) (RBall.of_ball (hb 1))
      (RBall.of_ball (filter_all _ => (soft ..).mp (¡(hb 2)))))
  refine ⟨(c ^ 2)⁻¹, by positivity, fun x hx => ?_⟩
  have a := ev_const.mp hh x hx
  rw [abs_of_nonneg (wnorm_nonneg ..), abs_of_nonneg (Real.sqrt_nonneg _)] at a
  rw [inv_mul_le_iff₀ (sq_pos_of_pos hc)]
  refine (pow_le_pow_left₀ (wnorm_nonneg ..) a 2).trans ?_
  rw [mul_pow, Real.sq_sqrt (by unfold g; positivity)]

/-- Ascend over a warded interval. -/
lemma restore {t s : DataOp I} {k J : ℝ} (hle : k ≤ J)
    (ht : ∀ l, Maps (D l) (D l) t) (hs : ∀ l, Maps (D l) (D l) s)
    (hw : ∀ j ∈ Icc k J, Ward j t s)
    (hx : Fits (D J) x) (hd : Fits (D k) (t x)) (he : s x = 0) :
    Fits (D k) x := by
  have hm (i l) : Maps (D l) (D l) (tests t s i) := by
    match i with
    | 0 => exact ht l
    | 1 => exact hs l
    | 2 => exact (Bd.of_unit_ball (c := 1) fun y hy =>
        (soft ..).mpr (hy.wmono (D_anti (le_add_of_nonneg_right zero_le_one)))).maps
  refine ascent hle hm (fun j hj => (hw j hj).detect (hm · j)) hx ?_
  intro l hl hlx i
  match i with
  | 0 => exact hd.wmono (D_anti hl)
  | 1 => change Fits (D l) (s x); rw [he]; exact Fits.zero
  | 2 => exact ((soft ..).mpr hlx.self).fits

lemma interp_tiny {u : Hy (Arr I)} {w z : Wt I} {r : Hy ℝ} {θ : ℝ}
    (hw : OBall Budget.base w u r) (hz : RBall Budget.base.Little z u r)
    (hθ : θ ∈ Ioc (0:ℝ) 1) :
    RBall Budget.base.Little (w.mix z θ) u r := by
  obtain ⟨a, hx, ha⟩ := hw
  obtain ⟨b, hy, hb⟩ := hz
  obtain ⟨C, hc, hca⟩ := Budget.bound_base.mp ha
  refine ⟨_, filter_all _ => Ball.interp (¡hx) (¡hy) ⟨hθ.1.le, hθ.2⟩, Budget.little_base.mpr ?_⟩
  intro ε hε
  obtain ⟨δ, hp, hδ⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually
    (((Real.continuousAt_rpow_const 0 θ (.inr hθ.1.le)).const_mul
      (C ^ (1-θ))).eventually (gt_mem_nhds (a := ε) (by simpa [hθ.1.ne'])))).exists
  filter_upwards [hx, hy, hca, Budget.little_base.mp hb hp] with _ hx hy ha hb
  have h₁ := Ball.nonneg hx
  have h₂ := Ball.nonneg hy
  rw [abs_of_nonneg (by positivity)]
  refine le_trans (c := ε * |r|) (b := (C * |r|)^(1-θ) * (δ * |r|)^θ) ?_ ?_
  · have : 0 ≤ 1-θ := sub_nonneg.mpr hθ.2
    have := hθ.1
    gcongr
    · exact (le_abs_self _).trans ha
    · exact (le_abs_self _).trans hb
  · rw [Real.mul_rpow hc.le (abs_nonneg _), Real.mul_rpow hp.le (abs_nonneg _),
      mul_mul_mul_comm, ← Real.rpow_add_of_nonneg (abs_nonneg _) (sub_nonneg.mpr hθ.2) hθ.1.le,
      sub_add_cancel, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right hδ.le (abs_nonneg _)

lemma price (hw : Ward j T X) {x : Hy (Data I)} (hx : Ev (Fits (D j) x))
    {J : ℝ} (hj : j+1 ≤ J) {r : Hy ℝ} (ht : OBall Budget.base (D j) (T x) r)
    (he : Ev (X x = 0)) (hl : OBall Budget.base (D J) x r) :
    OBall Budget.base (D j) x r := by
  apply RBall.iff.mpr
  refine ⟨hx, Budget.bound_base.mpr ?_⟩
  by_contra hn
  have hs : r ≺ wnorm (D j) x := hn
  have hg := Budget.little_base.mpr hs.little
  have hv : OBall Budget.base (D j) x (wnorm (D j) x) :=
    RBall.of_ball (filter_all _ => (¡hx).self)
  have hpos : 0 < J-j := by rarith [hj]
  have hθ : (J-j)⁻¹ ∈ Ioc (0:ℝ) 1 := ⟨by positivity, inv_le_one_of_one_le₀ (by rarith [hj])⟩
  have hb := hw _ x hv (by
    rw [show j + 1 = (1-(J-j)⁻¹)*j + (J-j)⁻¹*J by rarith [inv_mul_cancel₀ hpos.ne'], ← D_mix]
    exact interp_tiny hv (hl.trans_rel hg) hθ)
    (ht.trans_rel hg) (RBall.zero.congr (filter_all _ => (¡he).symm))
  exact (Budget.little_base.mp hb.norm).strict hs.nz Bound.rfl

end Ward

/-! ## Representing a real functional on arrays -/

namespace Signal

variable (v : Arr I →ₗ[ℝ] ℝ)

/-- Array dual to a real-linear observation. -/
def read : Arr I := fun i => ⟨v (unit i), v (Complex.I • unit i)⟩

lemma read_fin {y : Arr I} (hy : FinSupp y) : (pair (read v) y).re = v y := by
  suffices ∀ c : ℂ, (pair (read v) (c • y)).re = v (c • y) by simpa using this 1
  refine hy.induction (fun y => ∀ c : ℂ, (pair (read v) (c • y)).re = v (c • y)) ?_ ?_ ?_ ?_
  · simp
  · intro i c
    rw [pair_smul_right, pair_unit_right, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      mul_neg, sub_neg_eq_add]
    change c.re * v _ + c.im * v _ = _
    rw [← smul_eq_mul, ← smul_eq_mul c.im, ← map_smul, ← map_smul, ← map_add]
    congr 1
    rw [← Complex.coe_smul (x := c.re), ← Complex.coe_smul (x := c.im), smul_smul,
      ← add_smul, Complex.re_add_im]
  · intro c y ih
    simpa only [smul_smul] using (fun z => ih (z*c))
  · intro y y' hy hy' c
    rw [smul_add, pair_add_right, Complex.add_re, map_add, hy, hy']

lemma reproduces {w : Wt I} {C : ℝ} (h : ∀ y r, Ball w y r → |v y| ≤ C * r) :
    Ball (w⁻¹) (read v) C ∧ ∀ y, Fits w y → (pair (read v) y).re = v y := by
  have hb : Ball (w⁻¹) (read v) C := by
    refine Ball.of_dual_re fun y hy h1 => ?_
    rw [inv_inv] at h1
    rw [← conj_pair, Complex.conj_re, read_fin v hy]
    exact (le_abs_self _).trans (by simpa using h y 1 h1)
  refine ⟨hb, fun y hy => ?_⟩
  by_contra! he
  obtain ⟨ε, hp, hε⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually
    ((continuousAt_const.mul continuousAt_id).eventually
      (gt_mem_nhds (show 2*C*0 < |(pair (read v) y).re - v y| by
        rw [mul_zero]; exact abs_pos.mpr (sub_ne_zero.mpr he))))).exists
  obtain ⟨s, hs⟩ := hy.tail hp
  apply not_le.mpr hε
  change _ ≤ 2*C*ε
  rw [← projOp_add_compl s y, pair_add_right, map_add, Complex.add_re,
    read_fin v (FinSupp.proj_finset ..), add_sub_add_left_eq_sub,
    mul_assoc, two_mul]
  exact (abs_sub ..).trans (add_le_add
    ((Complex.abs_re_le_norm _).trans (hb.pair_le hs)) (h _ ε hs))

end Signal

open scoped ComplexConjugate

/-- Defect of twist covariance. Here u acts forward. -/
def defect (u : DataOp I) (z : ℂ) : DataOp I :=
  conj z • LinearMap.id - adj u

lemma pair_defect {u : DataOp I} (hu : Maps (waveWt j) (waveWt j) u)
    (z : ℂ) (hx : Fits (D j) x) {y} (hy : Fits (waveWt j) y) :
    pair (defect u z x) y = pair x (z • y - u y) := by
  rw [defect, LinearMap.sub_apply, pair_sub_left, LinearMap.smul_apply, LinearMap.id_apply,
    pair_smul_left, starRingEnd_self_apply, hu.pair_adj_left hy hx, pair_sub_right, pair_smul_right]

lemma maps_defect {u : DataOp I} (hu : Maps (waveWt j) (waveWt j) u) (z : ℂ) :
    Maps (D j) (D j) (defect u z) :=
  (Maps.id.smul _).sub hu.adj

/-- Representative array of a reading at a given high level H. -/
def Repr (H : ℝ) (x : Data I) (v : Data I → ℝ) : Prop :=
  Fits (D H) x ∧ ∀ y, Fits (waveWt H) y → (pair x y).re = v y

namespace Repr

variable {H : ℝ} {v : Data I → ℝ}

lemma pair_full (h : Repr H x v) {y} (hy : Fits (waveWt H) y) :
    pair x y = ⟨v y, -v (Complex.I • y)⟩ := by
  rw [← h.2 y hy, ← h.2 _ (hy.smul _), pair_smul_right, Complex.I_mul_re, neg_neg]

lemma defect_ball (h : Repr H x v) {u : DataOp I} (hu : Maps (waveWt H) (waveWt H) u)
    {z : ℂ} {C : ℝ}
    (hd : ∀ y, Fits (waveWt H) y → Ball (waveWt j) y 1 → v (z • y - u y) ≤ C) :
    Ball (D j) (defect u z x) C := by
  refine Ball.of_dual_re fun y hy hb => ?_
  rw [D, inv_inv] at hb
  have hf := hy.fits (waveWt H)
  rw [← conj_pair, Complex.conj_re, pair_defect hu z h.1 hf, h.2 _ ((hf.smul _).sub (hu.ap hf))]
  exact hd y hf hb

lemma killed (h : Repr H x v) {m : DataOp I} (hm : Maps (waveWt H) (waveWt H) m)
    (hv : ∀ y, Fits (waveWt H) y → v (m y) = 0) :
    adj m x = 0 := by
  have hb : Ball (D H) (adj m x) 0 := by
    refine Ball.of_dual_re fun y hy _ => ?_
    have hf := hy.fits (waveWt H)
    rw [← conj_pair, Complex.conj_re, hm.pair_adj_left hf h.1, h.2 _ (hm.ap hf), hv y hf]
  exact hb.eq_zero

lemma bound (h : Repr H x v) {B C : ℝ} (hb : Ball (D j) x B)
    {y} (hy : Fits (waveWt H) y) (hc : Ball (waveWt j) y C) :
    |v y| ≤ B * C := by
  rw [← h.2 _ hy]
  exact (Complex.abs_re_le_norm _).trans (hb.pair_le hc)

end Repr
end

/-! ## Dual renewal across a seam

Analysis on a single sign generator. Everything here is ordinary.
-/

section

variable {K : Type} {L : TrajOp K K} {P : ℝ} {u v : Wt K}

/-- Period map implemented by a matrix. On compatible levels this
is independent of the weight parameter. -/
def transfer (P : ℝ) (L : TrajOp K K) (u : Wt K) :=
  liftK (mat (wpFlow (fixedQ u) 0 P L))

variable {c d : ℝ}

lemma transfer_lower (hu : WP (fixedQ u) 0 P L c) (hv : WP (fixedQ v) 0 P L d)
    (hle : v ≤ u) : transfer P L u = transfer P L v := by
  unfold transfer
  congr 1
  funext j i
  exact congrFun (hu.flow_eq_of_le hv hle (ball_unit u i).fits).symm j

lemma transfer_indep (hu : WP (fixedQ u) 0 P L c) (hv : WP (fixedQ v) 0 P L d)
    (hle : u ≤ v ∨ v ≤ u) : transfer P L u = transfer P L v :=
  hle.elim (fun h => (transfer_lower hv hu h).symm) (transfer_lower hu hv)

lemma transfer_bd (hu : WP (fixedQ u) 0 P L c) :
    Bd u u (transfer P L u) c :=
  hu.flow_bd.test.liftK

lemma transfer_eq (hu : WP (fixedQ u) 0 P L c) {x} (hx : Fits u x) :
    transfer P L u x = wpFlow (fixedQ u) 0 P L x :=
  hu.flow_bd.maps.liftK_mat hx

lemma transfer_end (hu : WP (fixedQ u) 0 P L c) {x} {y}
    (hy : TrajSol (fixedQ u) 0 P L x 0 y) :
    transfer P L u x = y P := by
  rw [transfer_eq hu _, hu.flow_eq hy]
  rw [← hy.init]
  exact pg_eval hy.mem hu.left

lemma transfer_pow {H W : Op K K} (hu : WP (fixedQ u) 0 P L c)
    (hH : Maps u u H) (hW : Maps u u W)
    (n : ℕ) {x} (hx : Fits u x) :
    ((W ∘ₗ transfer P L u ∘ₗ H)^n) x = ((W ∘ₗ wpFlow (fixedQ u) 0 P L ∘ₗ H)^n) x := by
  induction n generalizing x with
  | zero => rw [pow_zero, pow_zero]
  | succ n ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, transfer_eq hu (hH.ap hx)]
    exact ih (hW.ap (hu.flow_bd.maps.ap (hH.ap hx)))

end

variable {I : Type} {P : ℝ}

abbrev TV (I : Type) := Traj (Λ 3 × I)
abbrev Op3 (I J : Type) := FOp 3 I J
abbrev Fam (I J : Type) := ℝ → Op3 I J

def Slab (P : ℝ) := Icc 0 P

abbrev Reg (P l : ℝ) (y : TV I) :=
  (wpg (Slab P) (vsob l)).mem y

lemma Reg.mono {l l' : ℝ} {y : TV I} (h : Reg P l y) (hle : l' ≤ l) : Reg P l' y :=
  wpg_mem_mono h (vsob_mono hle)

lemma Reg.add {l : ℝ} {y z : TV I} (h : Reg P l y) (h' : Reg P l z) : Reg P l (y+z) :=
  (wpg_valid ..).add_mem h h'

lemma Reg.fits {l : ℝ} {y : TV I} (h : Reg P l y) {t} (ht : t ∈ Slab P) :
    Fits (vsob l) (y t) :=
  pg_eval h ht

abbrev Orders (P d : ℝ) {J : Type} (a : Fam I J) :=
  ∀ l : ℝ, MapsOn (Slab P) (vsob l) (vsob (l-d)) a

def negAdj (g : Fam I I) : Fam I I := fun t => -adj (g t)

lemma Orders.negAdj {d} {g : Fam I I} (h : Orders P d g) : Orders P d (negAdj g) := by
  intro l
  obtain ⟨c, hc⟩ := h (-(l-d))
  rw [show -(l-d)-d = -l by ring, vsob_neg, vsob_neg] at hc
  exact ⟨c, fun t ht => by simpa [Packet.negAdj] using (hc t ht).adj.neg⟩

/-- Weak equation including the endpoints. -/
def Eqn (P : ℝ) (g : Fam I I) (y f : TV I) :=
  PathDerivOn (Slab P) y (instant g y + f)

variable {g : Fam I I} {y z f e : TV I} {l l' : ℝ}

lemma Eqn.sol (hy : Eqn P g y f) (h : Reg P l y) :
    TrajSol (fixedQ (vsob l)) 0 P (instant g) (y 0) f y :=
  ⟨h, rfl, hy⟩

lemma Eqn.duality (hg : Orders P 1 g)
    (hy : Eqn P g y f) (hy' : Reg P l y)
    (hz : Eqn P (negAdj g) z e) (hz' : Reg P (2-l) z)
    (hf : Reg P (l-1) f) (he : Reg P (2-l-1) e)
    {t} (ht : t ∈ Slab P) :
    HasDerivWithinAt (fun s => pair (y s) (z s))
      (pair (f t) (z t) + pair (y t) (e t)) (Slab P) t := by
  have hi : (vsob (n := 3) (I := I) (2-l-1))⁻¹ = vsob (l-1) := by
    rw [← vsob_neg, show -(2-l-1) = l-1 by ring]
  have h := PathDerivOn.pair (w := vsob (2-l-1)) hy (convex_Icc ..) hz
    (by rw [hi]; exact ((hg _).ap (wpg_fitsOn hy')).add (wpg_fitsOn hf))
    (((hg.negAdj _).ap (wpg_fitsOn hz')).add (wpg_fitsOn he)) ht
    (by rw [hi]; exact (hy'.fits ht).vmono (by rarith))
    ((hz'.fits ht).vmono (by rarith))
  rw [Pi.add_apply, Pi.add_apply, pair_add_left, pair_add_right,
    instant_apply, instant_apply, negAdj, LinearMap.neg_apply, pair_neg_right,
    ((hg l).maps ht).pair_adj (hy'.fits ht) (by
      rw [← hi, inv_inv]; exact (hz'.fits ht).vmono (by rarith)),
    add_add_add_comm, add_neg_cancel, zero_add] at h
  exact h

/-- Slab well-posedness at all levels. -/
def Regular (P : ℝ) (g : Fam I I) :=
  ∀ j : ℝ, ∃ c, WP (fixedQ (vsob j)) 0 P (instant g) c

lemma Eqn.upgrade (hy : Eqn P g y f) (hw : Regular P g) (hl : Reg P l y)
    (hle : l ≤ l') (hf : Reg P l' f) (h0 : Fits (vsob l') (y 0)) :
    Reg P l' y := by
  obtain ⟨_, hlo⟩ := hw l
  obtain ⟨_, hhi⟩ := hw l'
  obtain ⟨v, hv⟩ := hhi.ex h0 hf
  exact pg_congr hv.mem (hlo.unique (hv.wmono (vsob_mono hle)) (hy.sol hl))

namespace Regular

def flow (P : ℝ) (g : Fam I I) : Op3 I I :=
  transfer P (instant g) (vsob 0)

lemma flow_eq (hw : Regular P g) (l : ℝ) :
    flow P g = transfer P (instant g) (vsob l) :=
  transfer_indep (hw 0).choose_spec (hw l).choose_spec
    ((le_total 0 l).imp (vsob_mono ·) (vsob_mono ·))

lemma maps (hw : Regular P g) (l : ℝ) :
    Maps (vsob l) (vsob l) (flow P g) := by
  rw [hw.flow_eq l]
  exact (transfer_bd (hw l).choose_spec).maps

end Regular

/-- Duhamel in dual form, source at higher regularity. -/
lemma Eqn.dual_end (hy : Eqn P g y f) (hg : Orders P 1 g)
    (hw : Regular P (negAdj g)) (hl : Reg P l y) (hle : l ≤ l') (hf : Reg P l' f) :
    Fits (vsob l') (y 0 - adj (Regular.flow P (negAdj g)) (y P)) := by
  obtain ⟨A, hfa⟩ := wpg_fitsOn hf
  obtain ⟨C, hlo⟩ := hw (-l')
  obtain ⟨_, hhi⟩ := hw (2-l)
  refine ⟨A * (C * 1) * ‖P - 0‖, Ball.of_dual' fun x hx hb => ?_⟩
  obtain ⟨z,hz⟩ := hhi.ex (hx.fits _) hhi.pgValid.zero_mem
  have hlow := hlo.bound_zero (hz.wmono (vsob_mono (by rarith [hle]))) (by
    rw [← vsob_neg] at hb; exact hb)
  rw [pair_sub_left, (hw.maps (2-l)).pair_adj_left (hx.fits _) (by
      rw [← vsob_neg]; exact (hl.fits hhi.right).vmono (by rarith)),
    hw.flow_eq (2-l), transfer_end hhi hz, ← hz.init, norm_sub_rev]
  refine (convex_Icc 0 P).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => hy.duality hg hl hz.deriv hz.mem (hf.mono (by rarith [hle]))
      (wpg_valid ..).zero_mem ht) ?_ hhi.left hhi.right
  intro t ht
  rw [Pi.zero_apply, pair_zero_right, add_zero]
  exact (hfa t ht).pair_le' (by rw [← vsob_neg]; exact hlow.bound t ht)

def Stable (T : Op3 I I) := ∀ l, Maps (vsob l) (vsob l) T

variable {T : Op3 I I}

lemma Stable.adj (h : Stable T) : Stable (adj T) := by
  intro l
  simpa only [vsob_neg, inv_inv] using (h (-l)).adj

lemma Stable.comp {T' : Op3 I I} (h : Stable T) (h' : Stable T') : Stable (T ∘ₗ T') :=
  fun l => (h l).comp (h' l)

lemma Stable.pow (h : Stable T) : ∀ n : ℕ, Stable (T^n)
  | 0 => by rw [pow_zero]; exact fun _ => Maps.id
  | n+1 => by rw [pow_succ]; exact (h.pow n).comp h

lemma Stable.adj_comp {T' : Op3 I I} (h : Stable T) (h' : Stable T')
    {x} (hx : Fits (vsob l) x) :
    Micro.adj (T ∘ₗ T') x = Micro.adj T' (Micro.adj T x) :=
  (h (-l)).adj_comp (h' _) (by rwa [vsob_neg, inv_inv])

lemma Stable.adj_pow (h : Stable T) {x} (hx : Fits (vsob l) x) :
    ∀ n : ℕ, Micro.adj (T ^ n) x = ((Micro.adj T) ^ n) x
  | 0 => by
    rw [pow_zero, pow_zero]
    change Micro.adj LinearMap.id x = x
    funext i
    rw [← pair_unit_left (x := Micro.adj _ _),
      (Maps.id (w := (vsob l)⁻¹)).pair_adj (ball_unit ..).fits (by rwa [inv_inv]),
      LinearMap.id_apply, pair_unit_left]
  | n+1 => by
    rw [pow_succ, pow_succ']
    exact ((h.pow n).adj_comp h hx).trans (congrArg _ (h.adj_pow hx n))

/-- Summable powers, with loss. -/
def PowSum (s t : ℝ) (T : Op3 I I) : Prop :=
  ∃ c : ℕ → ℝ, Summable c ∧ ∀ n, Bd (vsob s) (vsob t) (T^n) (c n)

lemma PowSum.adj (hp : PowSum l l' T) (h : Stable T) :
    PowSum (-l') (-l) (adj T) := by
  obtain ⟨c,hc,hb⟩ := hp
  refine ⟨c,hc,fun n => ?_⟩
  exact (show Bd _ _ (Micro.adj (T^n)) (c n) from by rw [vsob_neg, vsob_neg]; exact (hb n).adj).congr
    (fun x hx => h.adj_pow hx n)

lemma PowSum.twist (hp : PowSum l l' T) {ζ : ℂ} (hz : ‖ζ‖ = 1) :
    PowSum l l' (ζ • T) := by
  obtain ⟨c,hc,hb⟩ := hp
  refine ⟨c,hc,fun n => ?_⟩
  rw [smul_pow]
  simpa [hz] using (hb n).smul (ζ^n)

lemma PowSum.use_decay (hp : PowSum l l' T) {x} (hx : Fits (vsob l) x) :
    ∃ c : ℕ → ℝ, Summable c ∧ ∀ n, Ball (vsob l') ((T^n) x) (c n) :=
  let ⟨_,hc,hb⟩ := hp
  ⟨_, hc.mul_right _, fun n => (hb n).ap hx.self⟩

lemma PowSum.gain (hp : PowSum l l' T) {k k'} (hq : PowSum k k' T)
    {x} (hx : Fits (vsob l) x) (hd : Fits (vsob k) (x - T x)) : Fits (vsob k') x := by
  obtain ⟨_,hs,ha⟩ := hq.use_decay hd
  obtain ⟨_,ht,hb⟩ := hp.use_decay hx
  refine summed (WTendsto.of_ball (w := vsob l') ht.tendsto_atTop_zero
    (Eventually.of_forall fun n => ?_)).tendsto hs ha
  rw [sub_zero]
  exact hb n

/-- Masked powers of a WP period map computed at the start level. -/
def Masked (P : ℝ) (g : Fam I I) (m h : Op3 I I) (j : ℝ) :=
  PowSum j (j-1/100)
    (m ∘ₗ wpFlow (fixedQ (vsob j)) 0 P (instant g) ∘ₗ h)

lemma Masked.pow {m h : Op3 I I} {j : ℝ} (hp : Masked P g m h j)
    (hw : Regular P g) (hm : Stable m) (hh : Stable h) :
    PowSum j (j-1/100) (m ∘ₗ Regular.flow P g ∘ₗ h) := by
  obtain ⟨c,hs,hc⟩ := hp
  rw [hw.flow_eq j]
  exact ⟨_,hs,fun n => (hc n).congr (fun _ hx =>
    (transfer_pow (hw j).choose_spec (hh j) (hm j) n hx).symm)⟩

/-- Dual renewal lemma to raise regularity up to level l.

* generator g for y, with WP both ways (i.e., g and −g*);
* source and seam jump one-hundredth better than desired;
* spatial mask m on primal; (1−m*) y at the terminal slice good;
* high pass h on primal, complement smoothing (here a few orders suffice);
* decaying masked powers in the two required ranges.

See Hg for renewal on adjoint signs. -/
lemma renew (hy : Eqn P g y f) (hg : Orders P 1 g)
    (hd : Regular P g) (hw : Regular P (negAdj g))
    (hy₀ : Reg P (-1) y)
    (hl : 0 ≤ l) (hf : Reg P (l+1/100) f)
    {ζ : ℂ} (hz : ‖ζ‖ = 1)
    (hj : Fits (vsob (l+1/100)) (y P - ζ • y 0))
    {m h : Op3 I I} (hm : Stable m) (hh : Stable h)
    (he : Fits (vsob (l+1/100)) (y P - adj m (y P)))
    (hr : Maps (vsob (-1)) (vsob (l+1/100)) (LinearMap.id - adj h))
    (hp : Masked P (negAdj g) m h 2)
    (hq : Masked P (negAdj g) m h (-l)) :
    Reg P l y := by
  let U := Regular.flow P (negAdj g)
  have hu : Stable U := hw.maps
  let A := m ∘ₗ U ∘ₗ h
  have ha : Stable A := hm.comp (hu.comp hh)
  have h₁ := ((hp.pow hw hm hh).adj ha).twist hz
  have h₂ := ((hq.pow hw hm hh).adj ha).twist hz
  rw [show -(-l - 1/100) = l + 1/100 by ring, neg_neg] at h₂
  have hyP := hy₀.fits (hd 0).choose_spec.right
  have heq : Fits (vsob (l+1/100)) (y 0 - adj U (y P)) :=
    hy.dual_end hg hw hy₀ (by rarith [hl]) hf
  have hend : Fits (vsob l) (y P) := by
    refine h₁.gain h₂ (hyP.vmono (by rarith)) ?_
    rw [LinearMap.smul_apply, hm.adj_comp (hu.comp hh) hyP,
      hu.adj_comp hh ((hm.adj _).ap hyP),
      ← sub_add_sub_cancel _ (ζ • y 0), ← smul_sub]
    refine hj.add (Fits.smul ?_ ζ)
    rw [← sub_add_sub_cancel _ (adj U (y P))]
    refine heq.add ?_
    rw [← sub_add_sub_cancel _ (adj U (adj m (y P))), ← map_sub]
    exact ((hu.adj _).ap he).add (hr.ap ((hu.adj _).ap ((hm.adj _).ap hyP)))
  refine hy.upgrade hd hy₀ (by rarith [hl]) (hf.mono (by rarith)) ?_
  rw [← sub_add_cancel (y 0) (adj U (y P))]
  exact (heq.vmono (by rarith)).add ((hu.adj _).ap hend)

end

/-!
## Finite conormal order

The regularity argument for the seam packet in Hg. Ordinary levels.
Use a finite family of order 1 generators (characteristic on the lifted
horizon). A trajectory has m slots at level l if it is in level l, and
applying any generator leaves m−1 slots at level l−.03.

We show stability under pseudodifferential operators, propagation by
a transport with twisted seam data, and an abstract division gain.
-/

open scoped Extensions.Matrix

open Micro Ultra Set Filter Matrix
open scoped Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {I J K : Type} {P : ℝ}

/-- Continuous path of operators with order d. -/
structure Family (P d : ℝ) (A : Fam I J) : Prop where
  cont : EntryContinuousOn (Slab P) A
  orders : Orders P d A

def compose (A : Fam J K) (B : Fam I J) : Fam I K := fun t => A t ∘ₗ B t

lemma instant_comp (A : Fam J K) (B : Fam I J) (y : TV I) :
    instant (compose A B) y = instant A (instant B y) := rfl

lemma instant_add (A B : Fam I J) (y : TV I) :
    instant (A+B) y = instant A y + instant B y := rfl

lemma instant_sub (A B : Fam I J) (y : TV I) :
    instant (A-B) y = instant A y - instant B y := rfl

variable {d e l : ℝ} {A : Fam I J} {B : Fam J K} {y : TV I}

lemma Family.apply [Finite I] (h : Family P d A) (hy : Reg P l y) :
    Reg P (l-d) (instant A y) :=
  ((h.orders l).ap (wpg_fitsOn hy)).wpg_mem
    (h.cont.cont (h.orders (l-1)) (compactWt_vsob (by rarith)) hy)

lemma Family.comp [Finite J] (hb : Family P e B) (ha : Family P d A) :
    Family P (e+d) (compose B A) where
  cont := hb.cont.comp ha.cont (hb.orders 0) (ha.orders (d+1)) (compactWt_vsob (by rarith))
  orders l := by
    rw [show l-(e+d) = l-d-e by ring]
    exact (hb.orders _).comp (ha.orders _)

lemma Family.mono (ha : Family P d A) (h : d ≤ e) : Family P e A :=
  ⟨ha.cont, fun l => (ha.orders l).wmono le_rfl (vsob_mono (by rarith [h]))⟩

lemma orders_of_uniform
    (h : ∀ t : Hy ℝ, Ev (t ∈ Slab P) → OrdOp Budget.base d (A t)) : Orders P d A := by
  intro l
  obtain ⟨n, hn⟩ := uniformize
    (fun n t => t ∈ Slab P → Bd (vsob l) (vsob (l-d)) (A t) n)
    (filter_all _ => fun t _ _ hle hb ht => (hb ht).mono (Nat.cast_le.mpr hle)) (by
      intro t
      by_cases ht : Ev (t ∈ Slab P)
      · obtain ⟨C, hc, hb⟩ := h t ht (l-d)
        obtain ⟨c, he⟩ := bound_one_iff.mp (Budget.bound_base.mp hc)
        obtain ⟨n, hn⟩ := exists_nat_gt c
        rw [sub_add_cancel] at hb
        exact ⟨n, filter_all _ => fun _ =>
          (¡hb).mono ((le_abs_self _).trans ((¡he).trans hn.le))⟩
      · exact ⟨0, filter_all _ => fun h => ((¡(ev_not.mpr ht)) h).elim⟩)
  exact ⟨_, ev_const.mp hn⟩

/-- Uniform pseudodifferential family on the slab. -/
structure Psi [Fintype I] [Fintype J] (P d : ℝ) (A : Fam I J) : Prop where
  cont : EntryContinuousOn (Slab P) A
  op (t : Hy ℝ) (ht : Ev (t ∈ Slab P)) : Ps Budget.base d (A t)

/-- Uniform pseudodifferential family, keeping symbol to some precision. -/
structure Q [Fintype I] [Fintype J] (P d r : ℝ) (a : ℝ → MSym 3 I J) (A : Fam I J) : Prop where
  cont : EntryContinuousOn (Slab P) A
  op (t : Hy ℝ) (ht : Ev (t ∈ Slab P)) : Quant Budget.base d r (a t) (A t) true

section
variable [Fintype I] [Fintype J] [Fintype K] [QuantAPI]

lemma Q.psi {a r} (ha : Q P d r a A) : Psi P d A :=
  ⟨ha.cont, fun t ht => (ha.op t ht).ps⟩

lemma Psi.family (ha : Psi P d A) : Family P d A :=
  ⟨ha.cont, orders_of_uniform (fun t ht => (ha.op t ht).ord)⟩

lemma Psi.comp (hb : Psi P e B) (ha : Psi P d A) : Psi P (e+d) (compose B A) :=
  ⟨(hb.family.comp ha.family).cont, fun t ht => (hb.op t ht).comp (ha.op t ht)⟩

lemma Psi.mono (ha : Psi P d A) (h : d ≤ e) : Psi P e A :=
  ⟨ha.cont, fun t ht => (ha.op t ht).order h⟩

lemma Psi.comm [DecidableEq I] [DecidableEq J] (ha : Psi P d A)
    {u : ℝ → PS 3 → ℂ} {S : Fam I I} {T : Fam J J}
    (hs : Q P e (99/100) (fun t z => u t z • 1) S)
    (ht : Q P e (99/100) (fun t z => u t z • 1) T) :
    Psi P (e+d-99/100) (compose T A - compose A S) :=
  ⟨(ht.psi.comp ha).cont.sub (ha.comp hs.psi).cont,
   fun t h => (ha.op t h).comm (a := u t) (ht.op t h) (hs.op t h)⟩

lemma Q.comp {b a} (hb : Q P e (99/100) b B) (ha : Q P d (99/100) a A) :
    Q P (e+d) (99/100) (fun t z => b t z * a t z) (compose B A) :=
  ⟨(hb.psi.comp ha.psi).cont, fun t ht => (hb.op t ht).comp (ha.op t ht)⟩

end

/-- The conormal operators. `D` stacks four generators, simultaneously.
Built at every finite fiber dimension so iteration involves no reshuffling. -/
structure Rig where
  D (I : Type) [Fintype I] [DecidableEq I] : Fam I (Fin 4 × I)
  D' (I : Type) [Fintype I] [DecidableEq I] : Fam I (Fin 4 × I)
  a : Fin 4 → ℝ → PS 3 → ℂ

namespace Rig

def slot (r : Rig) (i : Fin 4) (I : Type) [Fintype I] [DecidableEq I] : Fam I I :=
  fun t => bpr i ∘ₗ r.D I t

/-- m steps, level l. -/
def CM (r : Rig) (P : ℝ) {I : Type} [Fintype I] [DecidableEq I] :
    ℕ → ℝ → TV I → Prop
  | 0, l, y => Reg P l y
  | m+1, l, y => Reg P l y ∧ ∀ i : Fin 4,
      r.CM P m (l-3/100) (instant (r.slot i I) y)

/-- Basic requirements for generator calculus. -/
structure Valid (r : Rig) (P : ℝ) : Prop where
  family (I : Type) [Fintype I] [DecidableEq I] : Psi P 1 (r.D I)
  derivative (I : Type) [Fintype I] [DecidableEq I] : Family P 1 (r.D' I)
  dt (I : Type) [Fintype I] [DecidableEq I] :
    EntryDerivOn (Slab P) (r.D I) (r.D' I)
  seam (I : Type) [Fintype I] [DecidableEq I] : r.D I P = r.D I 0
  scalar (i) (I : Type) [Fintype I] [DecidableEq I] :
    Q P 1 (99/100) (fun t z => r.a i t z • 1) (r.slot i I)

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {r : Rig} {m : ℕ} {s : ℝ} {z : TV I}

lemma CM.reg (h : r.CM P m l y) : Reg P l y := by
  cases m <;> rw [CM] at h
  exact h
  exact h.1

lemma CM.slot (h : r.CM P (m+1) l y) (i) :
    r.CM P m (l-3/100) (instant (r.slot i I) y) := by
  rw [CM] at h; exact h.2 i

lemma CM.prev (h : r.CM P (m+1) l y) : r.CM P m l y := by
  induction m generalizing l y with
  | zero => simpa only [CM] using h.reg
  | succ m ih =>
    rw [CM]
    exact ⟨h.reg, fun i => ih (h.slot i)⟩

lemma CM.weaken (h : r.CM P m l y) {k : ℕ} (hk : k ≤ m) : r.CM P k l y := by
  induction m, hk using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih h.prev

lemma CM.lo (h : r.CM P m l y) (hle : s ≤ l := by rarith) : r.CM P m s y := by
  induction m generalizing y l s with
  | zero => simpa only [CM] using h.reg.mono hle
  | succ m ih =>
    rw [CM]
    exact ⟨h.reg.mono hle, fun i => ih (h.slot i) (by rarith [hle])⟩

lemma CM.add (hy : r.CM P m l y) (hz : r.CM P m l z) : r.CM P m l (y+z) := by
  induction m generalizing y z l with
  | zero => simpa only [CM] using hy.reg.add hz.reg
  | succ m ih =>
    rw [CM]
    refine ⟨hy.reg.add hz.reg, fun i => ?_⟩
    rw [map_add]
    exact ih (hy.slot i) (hz.slot i)

lemma CM.sum {ι : Type*} {s : Finset ι} {f : ι → TV I}
    (h : ∀ i ∈ s, r.CM P m l (f i)) : r.CM P m l (∑ i ∈ s, f i) := by
  refine Finset.sum_induction f (r.CM P m l) (fun _ _ => CM.add) ?_ h
  clear h f
  induction m generalizing l with
  | zero => rw [CM]; exact (wpg_valid ..).zero_mem
  | succ m ih =>
    rw [CM]
    exact ⟨(wpg_valid ..).zero_mem, fun i => by rw [map_zero]; exact ih⟩

lemma CM.congr (h : r.CM P m l y) (he : EqOn y z (Slab P)) : r.CM P m l z := by
  induction m generalizing l y z with
  | zero => rw [CM]; exact pg_congr h.reg he
  | succ m ih =>
    rw [CM]
    exact ⟨pg_congr h.reg he, fun i =>
      ih (h.slot i) fun {t} ht => by rw [instant_apply, instant_apply, he ht]⟩

lemma CM.smul (hy : r.CM P m l y) (c : ℂ) : r.CM P m l (c • y) := by
  induction m generalizing y l with
  | zero =>
    rw [CM]
    exact (fixedQ_good ..).pg_smul_mem c hy.reg
  | succ m ih =>
    rw [CM]
    exact ⟨(fixedQ_good ..).pg_smul_mem c hy.reg, fun i => by
      rw [map_smul]
      exact ih (hy.slot i)⟩

lemma CM.sub (hy : r.CM P m l y) (hz : r.CM P m l z) : r.CM P m l (y-z) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ z]
  exact hy.add (hz.smul _)

variable [QuantAPI]

lemma CM.apply (h : r.CM P m l y) (hr : r.Valid P) (ha : Psi P d A) :
    r.CM P m (l-d) (instant A y) := by
  induction m generalizing d A l y with
  | zero =>
    rw [CM]
    exact ha.family.apply h.reg
  | succ m ih =>
    rw [CM]
    refine ⟨ha.family.apply h.reg, fun i => ?_⟩
    have h₁ := ih (h.slot i) ha
    have h₂ := ih h.prev (ha.comm (hr.scalar i I) (hr.scalar i J))
    rw [instant_sub, instant_comp, instant_comp] at h₂
    rw [← sub_add_cancel (instant _ _) (instant A (instant (r.slot i I) y))]
    exact CM.add h₂.lo h₁.lo

end Rig

section Blocks

/- Constant block projection and inclusion at symbol level. -/

open Classical in
def row (k : K) (I : Type) : Matrix I (K × I) ℂ :=
  of fun i p => if p = (k, i) then 1 else 0

def col (k : K) (I : Type) : Matrix (K × I) I ℂ :=
  of fun p i => (unit k p.1) * (unit p.2 i)

variable [Fintype I] [Fintype J] [Fintype K]

lemma q_mul [QuantInputAPI] (a : Matrix J I ℂ) {q : ℝ} (hq : 0 ≤ q) :
    Quant Budget.base 0 q (n := 3) (fun _ => a) (mmulOp fun _ => a) true := by
  refine Quant.freqMul (f := fun _ => a) (proxySym_classic ?_) hq
  refine ⟨fun _ => .of_forall (fun _ => TPer.const _), fun z _ j _ => JetAt.const ?_⟩
  simpa using Budget.bound_base.mpr (Bound.const ‖a‖)

omit [Fintype J] in
lemma row_mul (k : K) (A : Matrix (K × I) J ℂ) i j :
    (row k I * A) i j = A (k,i) j := by
  classical
  simp [mul_apply, row]

lemma bpr_row (k : K) :
    (bpr k : Op3 (K × I) I) = mmulOp (fun _ => row k I) := by
  classical
  refine LinearMap.ext fun x => vecAt_ext fun n => ?_
  rw [vecAt_mmulOp]
  funext i
  simp [mulVec, dotProduct, row, vecAt_apply, bpr_apply]

omit [Fintype K] in
lemma binj_col (k : K) :
    (binj k : Op3 I (K × I)) = mmulOp (fun _ => col k I) := by
  classical
  refine LinearMap.ext fun x => vecAt_ext fun n => ?_
  rw [vecAt_mmulOp]
  funext p
  simp [mulVec, dotProduct, col, vecAt_apply, binj_apply, mul_assoc, ← Finset.mul_sum]
  simp [unit_apply]

lemma q_bpr [QuantInputAPI] (k : K) {q : ℝ} (hq : 0 ≤ q := by rarith) :
    Quant Budget.base 0 q (n := 3) (fun _ => row k I) (bpr k) true := by
  rw [bpr_row]
  exact q_mul _ hq

lemma q_binj [QuantInputAPI] (k : K) {q : ℝ} (hq : 0 ≤ q := by rarith) :
    Quant Budget.base 0 q (n := 3) (fun _ => col k I) (binj k) true := by
  rw [binj_col]
  exact q_mul _ hq

lemma Q.bpr [QuantInputAPI] (k : K) {q : ℝ} (hq : 0 ≤ q := by rarith) :
    Q P 0 q (fun _ _ => row k I) (fun _ => bpr k) :=
  ⟨.const _, fun _ _ => q_bpr k hq⟩

lemma Q.binj [QuantInputAPI] (k : K) {q : ℝ} (hq : 0 ≤ q := by rarith) :
    Q P 0 q (fun _ _ => col k I) (fun _ => binj k) :=
  ⟨.const _, fun _ _ => q_binj k hq⟩

end Blocks

namespace Rig

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {r : Rig} {m : ℕ} {s : ℝ}

lemma CM.stack [QuantAPI] (h : r.CM P (m+1) l y) (hr : r.Valid P) :
    r.CM P m (l-3/100) (instant (r.D I) y) := by
  have he : instant (r.D I) y =
      ∑ i, instant (fun _ => binj i) (instant (r.slot i I) y) := by
    funext t
    rw [Finset.sum_apply]
    exact (sum_binj_bpr _).symm
  rw [he]
  exact CM.sum fun i _ => ((h.slot i).apply hr (Q.binj i (q := 0)).psi).lo

lemma cm_stack [QuantAPI] (h : Reg P l y) (hr : r.Valid P)
    (hs : r.CM P m (l-3/100) (instant (r.D I) y)) : r.CM P (m+1) l y := by
  rw [CM]
  exact ⟨h, fun i => (hs.apply hr (Q.bpr i (q := 0)).psi).lo⟩

lemma cm_of_reg (hr : r.Valid P)
    [QuantAPI] (h : Reg P (l+m) y) : r.CM P m l y := by
  induction m generalizing l y with
  | zero =>
    rw [CM]
    simpa only [Nat.cast_zero, add_zero] using h
  | succ m ih =>
    rw [CM]
    rw [Nat.cast_succ] at h
    refine ⟨h.mono (by rarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]), fun i => ih ?_⟩
    exact ((hr.scalar i I).psi.family.apply h).mono (by rarith)

end Rig

/-! ## Propagation -/

/-- Abstract class of sign generators augmented by conormal couplings.
`count` records how many generators were applied.

`allowed` is exterior regularity at the terminal seam. -/
structure Chain where
  rig : Rig
  P : ℝ
  use {I : Type} [Fintype I] [DecidableEq I] (count : ℕ) (g : Fam I I) : Prop
  allowed {I : Type} [Fintype I] [DecidableEq I] (y : FSeq 3 I) : Prop

namespace Chain

variable (c : Chain) [Fintype I] [DecidableEq I]

def defectOp (g : Fam I I) (g' : Fam (Fin 4 × I) (Fin 4 × I)) : Fam I (Fin 4 × I) :=
  fun t => c.rig.D' I t + interFlux (g t) (g' t) (c.rig.D I t)

/-- Basic chain assumptions: a coupling construction (extend);
a base, zero-slot estimate from renewal on one sign. -/
structure Works : Prop where
  valid : c.rig.Valid c.P
  allowed_step {I : Type} [Fintype I] [DecidableEq I] (y : FSeq 3 I) :
    c.allowed y → c.allowed (c.rig.D I c.P y)
  orders {I : Type} [Fintype I] [DecidableEq I] {n} {g : Fam I I} :
    n ≤ 4 → c.use n g → Orders c.P 1 g
  extend {I : Type} [Fintype I] [DecidableEq I] {n} {g : Fam I I} :
    n < 4 → c.use n g →
    ∃ g', c.use (n+1) g' ∧ Psi c.P (2/100) (c.defectOp g g')
  base {I : Type} [Fintype I] [DecidableEq I] {n} {g : Fam I I} {l} {y f : TV I} {ζ : ℂ} :
    n ≤ 4 → c.use n g → l ∈ Icc (0:ℝ) (12/100) → ‖ζ‖ = 1 →
    Eqn c.P g y f → Reg c.P (-1) y → Reg c.P (l+1/100) f → c.allowed (y c.P) →
    Fits (vsob (l+1/100)) (y c.P - ζ • y 0) → Reg c.P l y

variable {c} [QuantAPI]
variable {n m : ℕ} {g : Fam I I} {g' : Fam (Fin 4 × I) (Fin 4 × I)}
variable {y f : TV I}

lemma stack_eqn (hc : c.Works) (hg : Orders c.P 1 g) (he : Eqn c.P g y f)
    (hy : Reg c.P (-1) y) (hf : Reg c.P (-1) f) :
    Eqn c.P g' (instant (c.rig.D I) y)
      (instant (c.rig.D I) f + instant (c.defectOp g g') y) := by
  have hm := (hc.valid.family I).family.orders (-1-1)
  refine ((hc.valid.dt I).apply (convex_Icc ..) hm ((hc.valid.derivative I).orders _) he
    (wpg_fitsOn (hy.mono (by rarith)))
    (((hg _).ap (wpg_fitsOn hy)).add (wpg_fitsOn (hf.mono (by rarith))))).congr_deriv ?_
  intro t _
  simp only [Pi.add_apply, instant_apply, map_add, defectOp, interFlux, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.comp_apply]
  abel

lemma propagate (hc : c.Works) (hp : 0 ≤ c.P)
    (hcnt : n + m ≤ 4) (hu : c.use n g)
    (lo : m * (3/100 : ℝ) ≤ l) (hi : l ≤ 12/100)
    {ζ : ℂ} (hz : ‖ζ‖ = 1)
    (he : Eqn c.P g y f) (hy : Reg c.P (-1) y)
    (hf : c.rig.CM c.P m (l+1/100) f) (ha : c.allowed (y c.P))
    (hj : Fits (vsob (l+1/100 + m)) (y c.P - ζ • y 0)) :
    c.rig.CM c.P m l y := by
  induction m generalizing I n l with
  | zero =>
    rw [Rig.CM]
    rw [Nat.cast_zero, zero_mul] at lo
    rw [Nat.cast_zero, add_zero] at hj
    exact hc.base (by omega) hu ⟨lo,hi⟩ hz he hy hf.reg ha hj
  | succ m ih =>
    rw [Nat.cast_succ] at lo hj
    have hl : 0 ≤ l := by rarith [lo, (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    have small := ih (by omega) hu (by rarith [lo]) hi he hy hf.prev ha
      (hj.vmono (by rarith))
    obtain ⟨g', hu', hdef⟩ := hc.extend (by omega) hu
    have hD := (hc.valid.family I).family
    refine Rig.cm_stack small.reg hc.valid (ih (by omega) hu' (by rarith [lo])
      (by rarith [hi]) (stack_eqn hc (hc.orders (by omega) hu) he hy
        (hf.reg.mono (by rarith [hl])))
      ((hD.apply small.reg).mono (by rarith [hl])) ?_ (hc.allowed_step _ ha) ?_)
    · exact Rig.CM.add (hf.stack hc.valid).lo (small.apply hc.valid hdef).lo
    · rw [instant_apply, instant_apply, ← hc.valid.seam, ← map_smul, ← map_sub]
      exact (((hD.orders _).maps (right_mem_Icc.mpr hp)).ap hj).vmono (by rarith)

end Chain

/-! ## Division gains -/

section Central
variable {n : ℕ} [Fintype I]

lemma central_diff (f : MSym n I I) (M : Matrix I I ℂ) (hf : ∀ s, f s * M = M * f s)
    (s v : PS n) :
    fderiv ℝ f s v * M = M * fderiv ℝ f s v := by
  by_cases hd : DifferentiableAt ℝ f s
  · let R := (LinearMap.mulRight ℝ M).toContinuousLinearMap
    let L := (LinearMap.mulLeft ℝ M).toContinuousLinearMap
    have h := R.hasFDerivAt.comp s hd.hasFDerivAt
    rw [show R ∘ f = L ∘ f by ext z : 1; exact hf z] at h
    exact DFunLike.congr_fun (h.unique (L.hasFDerivAt.comp s hd.hasFDerivAt)) v
  · simp [fderiv_zero_of_not_differentiableAt hd]

lemma bracket_central (a b : MSym n I I)
    (ha : ∀ s (M : Matrix I I ℂ), a s * M = M * a s) (z : PS n) :
    pbracket a b z = -pbracket b a z := by
  rw [pbracket, pbracket, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [neg_sub]
  exact congrArg₂ _ (central_diff a _ (ha · _) _ _) (central_diff a _ (ha · _) _ _)

lemma weyl_sym [DecidableEq I] (a : PS n → ℂ) (b : MSym n I I) (z : PS n) :
    let u := fun t => a t • (1 : Matrix I I ℂ)
    (2:ℂ)⁻¹ • (weylProd u b z + weylProd b u z) = a z • b z := by
  dsimp
  rw [weylProd, weylProd, add_add_add_comm, bracket_central _ b (by simp),
    smul_neg, neg_add_cancel, add_zero, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
    ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

end Central

structure Q₂ [Fintype I] [Fintype J] (P d : ℝ) (a : ℝ → MSym 3 I J) (A : Fam I J)
    : Prop extends Q P d (198/100) a A where
  jet (t : Hy ℝ) (ht : Ev (t ∈ Slab P)) :
    HighJet Budget.base (199/200) (1/200) d 2 (a t)

section
variable [Fintype I] [Fintype J] [Fintype K] [QuantAPI]
variable {a c : ℝ → MSym 3 I J} {b : ℝ → MSym 3 J K} {q : ℝ}

lemma Q.zero (hq : 0 ≤ q := by rarith) :
    Q P d q (I := I) (J := J) 0 0 :=
  ⟨.const _, fun _ _ => Quant.zero hq⟩

lemma Q.gain (ha : Q P d q a A) (q' : ℝ)
    (hle : q' ≤ q := by rarith) (hn : 0 ≤ q' := by rarith) : Q P d q' a A :=
  ⟨ha.cont, fun t ht => (ha.op t ht).gain _ hle hn⟩

lemma Q.add (ha : Q P d q a A) {C} (hc : Q P d q c C) :
    Q P d q (a+c) (A+C) :=
  ⟨ha.cont.add hc.cont, fun t ht => (ha.op t ht).add (hc.op t ht)⟩

lemma Q.sub (ha : Q P d q a A) {C} (hc : Q P d q c C) :
    Q P d q (a-c) (A-C) :=
  ⟨ha.cont.sub hc.cont, fun t ht => (ha.op t ht).sub (hc.op t ht)⟩

lemma Q.smul (ha : Q P d q a A) (z : ℂ) :
    Q P d q (z • a) (z • A) :=
  ⟨ha.cont.smul continuousOn_const, fun t ht => (ha.op t ht).smul_const z⟩

lemma Q.sum {ι : Type*} {s : Finset ι}
    {A : ι → Fam I J} {a : ι → ℝ → MSym 3 I J} (ha : ∀ i ∈ s, Q P d q (a i) (A i))
    (hq : 0 ≤ q := by rarith) : Q P d q (∑ i ∈ s, a i) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact Q.zero hq
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (ha _ (Finset.mem_insert_self ..)).add
      (ih fun j hj => ha _ (Finset.mem_insert_of_mem hj))

lemma Q.congr (ha : Q P d q a A)
    (he : ∀ t ∈ Slab P, ∀ z, z.2 ≠ 0 → a t z = c t z) :
    Q P d q c A := by
  refine ⟨ha.cont, fun t ht => (ha.op t ht).congrHigh fun z hz => ?_⟩
  filter_upwards [ht, (Budget.strict_base.mp hz).lt] with _ ht hn
  refine he t ht z fun h => ?_
  rw [h, brk_zero] at hn
  exact lt_irrefl _ hn

lemma Q.cancel (ha : Q P d q a A) {C} (hc : Q P d q a C) :
    Psi P (d-q) (A-C) := by
  have h := ha.sub hc
  rw [sub_self] at h
  exact ⟨h.cont, fun t ht => (h.op t ht).psZero⟩

lemma Q₂.product2 (hb : Q₂ P e b B) (ha : Q₂ P d a A) :
    Q P (e+d) (198/100) (fun t => weylProd (b t) (a t)) (compose B A) :=
  ⟨(hb.toQ.psi.comp ha.toQ.psi).cont, fun t ht =>
    (hb.op t ht).comp₂ (ha.op t ht) (hb.jet t ht) (ha.jet t ht)⟩

/-- Weyl anticommutator, no lower order bracket symbol. -/
lemma Q₂.symmetric [DecidableEq I] {b : ℝ → MSym 3 I I}
    {a : ℝ → PS 3 → ℂ} {A B : Fam I I}
    (ha : Q₂ P d (fun t z => a t z • 1) A) (hb : Q₂ P e b B) :
    Q P (d+e) (198/100) (fun t z => a t z • b t z)
      ((2:ℂ)⁻¹ • (compose A B + compose B A)) := by
  have h := hb.product2 ha
  rw [add_comm e d] at h
  exact (((ha.product2 hb).add h).smul _).congr fun _ _ _ _ => weyl_sym ..

end

namespace Rig

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {r : Rig} {m : ℕ} {a : ℝ → MSym 3 I J}
variable [QuantAPI]

lemma CM.transfer (hy : r.CM P m l y) (hr : r.Valid P)
    {q} (ha : Q P d q a A) {C} (hc : Q P d q a C)
    {s : ℝ} (hle : s ≤ l-(d-q)) (hg : r.CM P m s (instant C y)) :
    r.CM P m s (instant A y) := by
  have h := hy.apply hr (ha.cancel hc)
  rw [instant_sub] at h
  rw [← sub_add_cancel (instant _ _) (instant C y)]
  exact (h.lo hle).add hg

/-- Symbol division with quantizable quotients. -/
def Factor (r : Rig) (P d : ℝ) (a : ℝ → MSym 3 I J) :=
  ∃ (b : Fin 4 → ℝ → MSym 3 I J) (B : Fin 4 → Fam I J),
    (∀ i, Q P (d-1) (99/100) (b i) (B i)) ∧
      ∀ t ∈ Slab P, ∀ z, z.2 ≠ 0 →
        a t z = ∑ i, r.a i t z • b i t z

lemma CM.one (hy : r.CM P (m+1) l y) (hr : r.Valid P)
    (ha : Q P d (99/100) a A) (hf : r.Factor P d a) :
    r.CM P m (l-d+97/100) (instant A y) := by
  obtain ⟨b, B, hb, he⟩ := hf
  have h := Q.sum (s := Finset.univ) (fun i _ => (hb i).comp (hr.scalar i I))
  rw [sub_add_cancel] at h
  refine hy.prev.transfer hr ha (h.congr ?_) (by rarith) ?_
  · intro t ht z hz
    rw [he t ht z hz, Finset.sum_apply, Finset.sum_apply]
    simp only [Matrix.mul_smul, Matrix.mul_one]
  · rw [map_sum, LinearMap.sum_apply]
    exact CM.sum fun i _ => ((hy.slot i).apply hr (hb i).psi).lo

lemma CM.one_slot (hy : r.CM P (m+1) l y) (hr : r.Valid P)
    (i) {A : Fam I I} (ha : Q P 1 (99/100) (fun t z => r.a i t z • 1) A) :
    r.CM P m (l-3/100) (instant A y) :=
  hy.prev.transfer hr ha (hr.scalar i I) (by rarith) (hy.slot i)

lemma CM.two (hy : r.CM P (m+2) l y) (hr : r.Valid P)
    {A : Fam I I} {a : ℝ → MSym 3 I I}
    (ha : Q P d (198/100) a A)
    {D : Fin 4 → Fam I I}
    (hd : ∀ i, Q₂ P 1 (fun t z => r.a i t z • 1) (D i))
    {b : Fin 4 → ℝ → MSym 3 I I} {B : Fin 4 → Fam I I}
    (hb : ∀ i, Q₂ P (d-1) (b i) (B i))
    (he : ∀ t ∈ Slab P, ∀ z, z.2 ≠ 0 →
      a t z = ∑ i, r.a i t z • b i t z)
    (hf : ∀ i, r.Factor P (d-1) (b i)) :
    r.CM P m (l-d+194/100) (instant A y) := by
  have h := Q.sum (s := Finset.univ) (fun i _ => (hd i).symmetric (hb i))
  rw [add_sub_cancel] at h
  refine hy.prev.prev.transfer hr ha (h.congr ?_) (by rarith) ?_
  · intro t ht z hz
    rw [he t ht z hz, Finset.sum_apply, Finset.sum_apply]
  rw [map_sum, LinearMap.sum_apply]
  apply CM.sum
  intro i _
  rw [map_smul, LinearMap.smul_apply, instant_add, instant_comp, instant_comp]
  have db := (hb i).toQ.gain (99/100)
  have dd := (hd i).toQ.gain (99/100)
  apply CM.smul
  apply CM.add
  · exact ((hy.one hr db (hf i)).one_slot hr i dd).lo
  · exact ((hy.one_slot hr i dd).one hr db (hf i)).lo

end Rig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet
