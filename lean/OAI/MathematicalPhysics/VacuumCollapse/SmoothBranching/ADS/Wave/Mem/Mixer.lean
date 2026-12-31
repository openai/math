module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveCircleMode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFEdgeCLog
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Stack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShadow
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Primary horizontal mode theory

Reflecting proof (ADS hcell). Static regularity from
the horizontal tests. Reduction to shadow matrices, synthesis including
a high grid tail, and construction of bounded inverse kernels. Main
results here are `Mixer.Faders.Calibrated.standard` and
`Mixer.Faders.patch`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Mixer

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow

/-!
## Fourier kernels on the grid

A quadratic-decay multiplier gives a
bounded convolution kernel. For convergence in the price filtration,
synthesize increasing boxes. Estimate the grid tails using the potential
`k ↦ k / (N + |k|)`.
-/

section
open ZoomCalc

variable [Zoom]

private def gain (N k : K) := k / (N + |k|)

private theorem gain_sub {N k : K} (hN : 0 < N) (hk : IntK k) :
    gain N (k+1) - gain N k = N / ((N + |k+1|) * (N + |k|)) := by
  unfold gain
  rw [div_sub_div _ _ (by positivity) (by positivity)]
  congr 1
  rcases le_or_gt 0 k with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by positivity)]
    ring
  · rw [abs_of_neg h, abs_of_nonpos (hk.add_one_le .zero h)]
    ring

private theorem sum_control [IntegrationTheory] [GenericTheory] {f : K → KC}
    (hf : LiftsOn f gridZ.set) {B N : K} (hB : 0 ≤ B) (hN : 1 ≤ N)
    (box : ∀ k, IntK k → f k ≠ 0 → |k| ≤ B)
    (bound : ∀ k, IntK k → KC.abs (f k) ≲ₖ (N+|k|)⁻¹ ^ 2) :
    KC.abs (integralZ gridZ f) ≲ₖ N⁻¹ := by
  have h0 := zero_lt_one.trans_le hN
  let a := -B.floor
  let b := B.floor+1
  let μ := gridBoxZ a (b-1)
  rw [gridZ_eq_gridBoxZ (a := a) (b := b-1) hf ?_]
  swap
  · intro k hk hn
    have hi := cartInt_k.mp hk
    rw [mem_gridBoxZ_set_k]
    refine ⟨hi, ?_⟩
    simp only [a, b, add_sub_cancel_right, neg_le]
    have hb := abs_le'.mp (box k hi hn)
    exact ⟨hi.neg.le_floor_iff.mpr hb.2, hi.le_floor_iff.mpr hb.1⟩
  have ha : a ≤ b := by
    have hn : (0 : K) ≤ B.floor := IntK.zero.le_floor_iff.mpr hB
    exact (neg_nonpos.mpr hn).trans (add_nonneg hn zero_le_one)
  let X := KC.abs (integralZ μ f)
  change X ≲ₖ N⁻¹
  by_contra h
  have hl : LiftsOn f μ.set := hf.mono (fun k hk =>
    cartInt_k.mpr (mem_gridBoxZ_set_k.mp hk).1)
  have lg : Lifts (gain N) := LiftsOn.id.div (.add (.const _) (.abs .id)) fun _ _ => by positivity
  have nn : 0 ≤ X := KC.abs_nonneg _
  have pos : 0 < X := by kgrow [nn, h]
  apply lt_irrefl X
  calc
    X ≤ ∫ᶻ k, KC.abs (f k) ∂μ := norm_integralZ_le_integralZ_norm hl.integrableZ
    _ ≤ ∫ᶻ k, (X/4) * (gain N (k+1) - gain N k) ∂μ := by
      refine integralZ_mono hl.norm.integrableZ
        ((LiftsOn.const _).mul (((LiftsOn.id.add (.const _)).post lg).sub (lg.restrict _))).integrableZ ?_
      intro k hk
      have hi := (mem_gridBoxZ_set_k.mp hk).1
      rw [gain_sub h0 hi]
      kgrow [pos, hN, bound k hi, h]
    _ = (X/4) * (gain N b - gain N a) := by
      rw [integralZ_const_mul]
      congr 1
      exact gridBoxZ_telescope (IntK.floor _).neg ((IntK.floor _).add .one) ha (lg.restrict _)
    _ < X := by
      have step (k) : |gain N k| ≤ 1 := by
        unfold gain
        rw [abs_div, abs_of_pos (by positivity : 0 < N + |k|), div_le_one (by positivity)]
        exact le_add_of_nonneg_left h0.le
      have lt : gain N b - gain N a < 4 := by linarith only [(abs_le.mp (step b)).2, (abs_le.mp (step a)).1]
      calc
        _ < (X/4)*4 := mul_lt_mul_of_pos_left lt (by positivity)
        _ = X := by ring

private def taper (j : K → KC) (A k : K) : KC :=
  (max 0 (min 1 (A + 1 - |k|))) • j k

private theorem taper_eq (j : K → KC) {A k : K} (h : |k| ≤ A) : taper j A k = j k := by
  have le : 1 ≤ A+1-|k| := by linarith only [h]
  rw [taper, min_eq_left le, max_eq_right zero_le_one, one_smul]

private theorem taper_box {j : K → KC} {A k : K} (h : taper j A k ≠ 0) : |k| ≤ A+1 := by
  by_contra! bad
  apply h
  rw [taper, max_eq_left, zero_smul]
  exact (min_le_right ..).trans (sub_nonpos_of_le bad.le)

private theorem taper_decay {j : K → KC} {k : K} (h : (j k).abs ≲ₖ (1+|k|)⁻¹ ^ 2) (A : K) :
    (taper j A k).abs ≲ₖ (1+|k|)⁻¹ ^ 2 := by
  unfold taper
  kgrow [h]

private theorem taper_lift {j : K → KC} (h : LiftsOn j gridZ.set) (A : K) :
    LiftsOn (taper j A) gridZ.set :=
  ((LiftsOn.const _).max (.min (.const _) (.sub (.const _) (.abs .id)))).smul h

private theorem taper_grid (j : K → KC) (A : K) : GridSupportZ (taper j A) :=
  let ⟨p, hp⟩ := exists_price (A+1)
  ⟨p, fun _ _ h => hp.of_abs_le ((taper_box h).trans (le_abs_self _))⟩

open Filter

variable [IntegrationTheory] [GenericTheory] [FourierTheory]

theorem kernel_exists {j : K → KC}
    (hl : LiftsOn j gridZ.set)
    (hb : ∀ k, IntK k → (j k).abs ≲ₖ (1+|k|)⁻¹ ^ 2) :
    ∃ f : K → KC, Lifts f ∧ PeriodicAngle f ∧ (∀ θ, (f θ).abs ≲ₖ 1) ∧
      ∀ k, IntK k → modeZ f k = j k := by
  let r (n : ℕ) : K := mon (-n)
  have hr (n) : 1 ≤ r n := by
    unfold r
    kgrow [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  let F (n : ℕ) := synthAngle (taper j (r n))
  have hF (n) : Lifts (F n) := lifts_synthAngle (taper_lift hl _) (taper_grid ..)
  have bound (n θ) : (F n θ).abs ≲ₖ 1 := by
    unfold F
    rw [synthAngle_apply, ← inv_one (G := K)]
    apply sum_control _ (show 0 ≤ r n + 1 by linarith only [hr n]) le_rfl
    · intro k _ hn
      apply taper_box (j := j)
      intro he
      apply hn
      rw [he, smul_zero]
    · intro k hk
      rw [smul_eq_mul, KC.abs_mul, KC.abs_phase, one_mul]
      exact taper_decay (hb k hk) _
    · exact ((LiftsOn.id.mul (.const _)).phase.mul (taper_lift hl _))
  have tail (p : ℝ) {n m : ℕ} (hn : p ≤ n) (hm : p ≤ m) (θ : K) :
      Price p (F n θ - F m θ) := by
    let N := min (r n) (r m)
    have hN : 1 ≤ N := le_min (hr n) (hr m)
    suffices (F n θ - F m θ).abs ≲ₖ N⁻¹ by
      have hprice : Price p N⁻¹ := by unfold N r; kgrow [hn, hm]
      kgrow [this, hprice]
    unfold F
    rw [synthAngle_apply, synthAngle_apply, ← integralZ_sub]
    simp only [← smul_sub]
    apply sum_control _
      (show 0 ≤ max (r n + 1) (r m + 1) from le_max_of_le_left (by linarith only [hr n])) hN
    · intro k _ hn
      by_cases he : taper j (r n) k = 0
      · apply le_max_of_le_right
        apply taper_box (j := j)
        intro he'
        apply hn
        rw [he, he', sub_self, smul_zero]
      · exact le_max_of_le_left (taper_box he)
    · intro k hk
      rw [smul_eq_mul, KC.abs_mul, KC.abs_phase, one_mul]
      by_cases hs : |k| ≤ N
      · rw [taper_eq _ (hs.trans (min_le_left ..)), taper_eq _ (hs.trans (min_le_right ..)), sub_self]
        kgrow []
      · kgrow [taper_decay (hb k hk) (r n), taper_decay (hb k hk) (r m), hs, hN]
    · exact (LiftsOn.id.mul (.const _)).phase.mul ((taper_lift hl _).sub (taper_lift hl _))
  have cau (θ) : PriceCauchy (fun n => F n θ) := by
    intro p
    obtain ⟨n, hn⟩ := exists_nat_ge p
    exact ⟨n, fun _ hi _ hj => tail p (hn.trans (Nat.cast_le.mpr hi)) (hn.trans (Nat.cast_le.mpr hj)) θ⟩
  choose f conv using fun θ => (cau θ).complete
  have limit (p : ℝ) {n : ℕ} (hn : p ≤ n) (θ : K) : Price p (f θ - F n θ) := by
    apply (conv θ).sub_price
    filter_upwards [eventually_ge_atTop n] with m hm
    exact tail p (hn.trans (Nat.cast_le.mpr hm)) hn θ
  have lf : Lifts f := by
    refine LiftsOn.limit fun p => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge p
    exact ⟨F n, hF n, fun θ _ => (limit p hn θ).sub_symm⟩
  refine ⟨f, lf, ?_, ?_, ?_⟩
  · intro x k hk
    apply (conv _).uniq
    have per (n) : PeriodicAngle (F n) := periodicAngle_synthAngle _
    simp only [per _ x hk]
    exact conv x
  · intro θ
    have he := limit 1 (show (1 : ℝ) ≤ (1 : ℕ) by simp) θ
    suffices ((f θ - F 1 θ) + F 1 θ).abs ≲ₖ 1 by simpa only [sub_add_cancel] using this
    kgrow [he, bound 1 θ]
  intro k hk
  apply eq_of_price
  intro p
  obtain ⟨q, hq⟩ := exists_price k
  obtain ⟨n, hn⟩ := exists_nat_gt (max p (-q))
  rw [max_lt_iff] at hn
  have hk' : |k| ≤ r n := by unfold r; kgrow [hn.2, hq]
  have hmode : modeZ (F n) k = j k :=
    (modeZ_synthAngle (taper_lift hl _) (taper_grid ..) hk).trans (taper_eq _ hk')
  rw [← hmode, ← modeZ_sub]
  exact price_modeZ ((lf.sub (hF n)).restrict _) (fun θ _ => limit _ hn.1.le θ) _

open scoped ComplexConjugate

omit [IntegrationTheory] [GenericTheory] [FourierTheory] in
theorem conj_mode (f : K → KC) (k : K) :
    conj (modeZ f (-k)) = modeZ (fun θ => conj (f θ)) k := by
  rw [modeZ, modeZ, conj_integralZ]
  refine integralZ_congr fun θ _ => ?_
  rw [smul_eq_mul, map_mul, KC.conj_phase, neg_neg, neg_mul, smul_eq_mul]

/-- Mode at `k`, viewed as a functional on real-valued signals. -/
def listen (k : K) : (K → K) →ₗ[K] KC where
  toFun f := modeZ (fun θ => KC.ofK (f θ)) k
  map_add' f g := by
    simp only [Pi.add_apply, KC.ofK_add]
    exact modeZ_add _ _ _
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, KC.ofK_mul, RingHom.id_apply, KC.smul_def]
    exact modeZ_smul _ _ _

theorem radio_exists {j : K → KC}
    (hl : LiftsOn j gridZ.set)
    (hb : ∀ k, IntK k → (j k).abs ≲ₖ (1+|k|)⁻¹ ^ 2)
    (hr : ∀ k, IntK k → conj (j (-k)) = j k) :
    ∃ f : K → K, Lifts f ∧ PeriodicAngle f ∧ (∀ θ, f θ ≲ₖ 1) ∧
      ∀ k, IntK k → listen k f = j k := by
  obtain ⟨f, lf, pf, bf, cf⟩ := kernel_exists hl hb
  have eq : (fun θ => conj (f θ)) = f := by
    apply modeZ_inj lf.conj (pf.post _) lf pf
    intro k hk
    rw [← conj_mode, cf _ hk.neg, hr _ hk, cf _ hk]
  have eq' : (fun θ => KC.ofK (f θ).re) = f := by
    funext θ
    have hm : -(f θ).im = (f θ).im := by
      rw [← KC.conj_im]
      exact congrArg KC.im (congrFun eq θ)
    ext
    · exact KC.ofK_re _
    · rw [KC.ofK_im]
      linarith only [hm]
  refine ⟨_, lf.re, pf.post KC.re, fun θ => ?_, fun k hk => ?_⟩
  · kgrow [bf θ]
  · change modeZ _ k = _
    rw [eq', cf _ hk]

end

/-!
## Regularity from standard modes

The Green multiplier for a weakly smoothing
matrix symbol. Check nonsingularity in shadow only on *standard*
modes; the high grid tail is controlled by decay. For an identity
perturbation 1+B, we keep the term -B as is. This leaves an extra
power of B on the Green kernel.
-/

section
open ZoomCalc

open scoped ComplexConjugate
variable [Zoom]

theorem stable_iff (x : K) : x ≲ₖ 1 ↔ Limited x := by
  rw [kbound_one_iff]
  exact ⟨fun ⟨_, h⟩ => .of_bound h, fun h => let ⟨_, g⟩ := h.bound; ⟨_, g.le⟩⟩

theorem quiet_iff (x : K) : x ≺ₖ 1 ↔ Shadows x 0 := by
  rw [kstrict_one_iff, shadows_zero_iff]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Conditions on the symbol `B` (perturbation to identity).
Real operator ⇔ reflection symmetry in modes.
Decay measures smoothing of order one. -/
structure Standard (B : K → Matrix I I KC) : Prop where
  lifted (i j) : LiftsOn (fun k => B k i j) gridZ.set
  real {k} : IntK k → ∀ i j, conj (B (-k) i j) = B k i j
  decay {k} : IntK k → ∀ i j, (B k i j).abs ≲ₖ (1+|k|)⁻¹
  good (n : ℤ) : ∃ H, Shadows (1+B n) H ∧ H.det ≠ 0

/-- The well-behaved part of the Green operator. -/
def boost (B : K → Matrix I I KC) (k : K) : Matrix I I KC :=
  (1+B k)⁻¹ * (B k * B k)

theorem unity (I : Type) [DecidableEq I] :
    Shadows (1 : Matrix I I KC) (1 : Matrix I I ℂ) := by
  refine shadows_matrix_iff.mpr fun i j => ?_
  rw [Matrix.one_apply, Matrix.one_apply]
  split
  · exact .one
  · exact .zero

namespace Standard

variable {B : K → Matrix I I KC} (h : Standard B)
include h

theorem sound {k} (hk : IntK k) :
    ∃ H, Shadows (1+B k) H ∧ H.det ≠ 0 := by
  by_cases small : k ≲ₖ 1
  · obtain ⟨n, rfl⟩ := ((stable_iff _).mp small).exists_int hk
    exact h.good n
  refine ⟨1, shadows_matrix_iff.mpr fun i j => ?_, by rw [Matrix.det_one]; exact one_ne_zero⟩
  have tiny : (B k i j).abs ≺ₖ 1 := by kgrow [h.decay hk i j, small]
  have zero := shadows_norm_zero_iff.mp ((quiet_iff _).mp tiny)
  simpa only [Matrix.add_apply, add_zero] using ((unity I).entry i j).add zero

theorem det {k} (hk : IntK k) : (1+B k).det ≠ 0 := by
  obtain ⟨H, sh, ne⟩ := h.sound hk
  have det : Shadows (1+B k).det H.det :=
    (Reads.rep _).det.shadows ((continuous_id.matrix_det.tendsto H).comp (sh (.rep _)))
  exact det.ne_zero ne

theorem bounded {k} (hk : IntK k) (i j) : ((1+B k)⁻¹ i j).abs ≲ₖ 1 := by
  obtain ⟨H, sh, ne⟩ := h.sound hk
  have c : ContinuousAt Ring.inverse H.det := by
    simp_rw [funext (Ring.inverse_eq_inv (G₀ := ℂ))]
    exact continuousAt_inv₀ ne
  have inv : Shadows (1+B k)⁻¹ H⁻¹ :=
    ((Reads.rep _).inv_mat (h.det hk)).shadows
      ((continuousAt_matrix_inv H c).tendsto.comp (sh (.rep _)))
  exact (stable_iff _).mpr (inv.entry i j).norm.limited

theorem lift_inv :
    LiftsOn (fun k => (1+B k)⁻¹) gridZ.set := by
  have l : LiftsOn (fun k => 1+B k) gridZ.set := by
    change LiftsOn (fun k i j => _ + B k i j) gridZ.set
    exact .pi fun i => .pi fun j => .add (.const _) (h.lifted i j)
  exact ⟨fun k => (l.model k)⁻¹, fun k hk _ x => (l.models hk x).inv_mat (h.det (cartInt_k.mp hk))⟩

theorem boost_real {k} (hk : IntK k) (i j) :
    conj (boost B (-k) i j) = boost B k i j := by
  have one : (1 : Matrix I I KC).map conj = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  have eq : (B (-k)).map conj = B k := Matrix.ext (h.real hk)
  have eq' : (1+B (-k)).map conj = 1+B k := by
    rw [Matrix.map_add _ (map_add _), one, eq]
  have inv : ((1+B (-k))⁻¹).map conj = (1+B k)⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    rw [← eq', ← Matrix.map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.det hk.neg)), one]
  change ((boost B (-k)).map conj) i j = _
  rw [boost, boost, Matrix.map_mul, Matrix.map_mul, inv, eq]

theorem boost_lift (i j) : LiftsOn (fun k => boost B k i j) gridZ.set := by
  have l : LiftsOn (fun k i j => (1+B k)⁻¹ i j) gridZ.set := h.lift_inv
  simp only [boost, Matrix.mul_apply]
  exact .sum fun _ _ => ((l.apply i).apply _).mul (.sum fun _ _ => (h.lifted _ _).mul (h.lifted _ _))

omit h in
theorem sum_abs {D : Type} {s : Finset D} {f : D → KC} {x : K}
    (hx : ∀ i ∈ s, (f i).abs ≲ₖ x) : (∑ i ∈ s, f i).abs ≲ₖ x :=
  Finset.sum_induction f (fun z => z.abs ≲ₖ x) (fun _ _ hy hz => by kgrow [hy, hz]) (by kgrow []) hx

theorem boost_decay {k} (hk : IntK k) (i j) :
    (boost B k i j).abs ≲ₖ (1+|k|)⁻¹ ^ 2 := by
  simp only [boost, Matrix.mul_apply]
  apply sum_abs
  intro a _
  rw [KC.abs_mul]
  apply (h.bounded hk i a).mul_left
  apply sum_abs
  intro c _
  rw [KC.abs_mul, pow_two]
  exact (h.decay hk a c).mul (h.decay hk c j)

theorem boost_eq {k} (hk : IntK k) :
    1-B k+boost B k = (1+B k)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [boost, mul_add, ← mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.det hk)),
    one_mul, add_mul, one_mul, mul_sub, mul_one]
  abel

theorem radio [IntegrationTheory] [GenericTheory] [FourierTheory] :
    ∃ g : I → I → K → K, ∀ i j, Lifts (g i j) ∧ (∀ θ, g i j θ ≲ₖ 1) ∧
      ∀ k, IntK k → listen k (g i j) = boost B k i j := by
  choose g hg using fun i j => radio_exists (h.boost_lift i j)
    (fun _ hk => h.boost_decay hk i j) (fun _ hk => h.boost_real hk i j)
  exact ⟨g, fun i j => ⟨(hg i j).1, (hg i j).2.2⟩⟩

end Standard

end

/-!
## Even-mode response signals

Convolution on the even-sector signals;
root offset enters only as an angle.
-/

section
open ZoomCalc

variable [Zoom]

def Balanced (f : K → K) : Prop :=
  PeriodicAngle f ∧ Lifts f ∧ ∀ x, f (x+K.pi) = f x

/-- Convolution. -/
def echo (g f : K → K) (x : K) :=
  ∫ᶻ t, g t * f (x-t) ∂circleZ

/-- Difference-of-log convolution (mean removed). -/
def response (a : K) (f : K → K) :=
  let f' := fun x => f x - integralZ circleZ f
  hitLog K.pi f' - hitLog a f'

/-- Multiplier filter for nonzero even modes (on lattice). -/
def notch (k : K) : KC :=
  (min 1 |k|) * ((1+KC.phase (k*K.pi))/2)

/-- Relevant multiplier. -/
def gainAt (a k : K) : KC :=
  (coefHitLog K.pi k - coefHitLog a k) * notch k

theorem gap {k : K} (hk : IntK k) (h : k ≠ 0) : 1 ≤ |k| := by
  rcases lt_or_gt_of_ne h with s | s
  · rw [abs_of_neg s]
    simpa only [zero_add] using IntK.zero.add_one_le hk.neg (neg_pos.mpr s)
  · rw [abs_of_pos s]
    simpa only [zero_add] using IntK.zero.add_one_le hk s

namespace Balanced

variable {f g : K → K}

theorem const (c : K) : Balanced fun _ => c :=
  ⟨.const _, .const _, fun _ => rfl⟩

theorem add (hf : Balanced f) (hg : Balanced g) : Balanced (f+g) :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun x => congrArg₂ (·+·) (hf.2.2 x) (hg.2.2 x)⟩

theorem sub (hf : Balanced f) (hg : Balanced g) : Balanced (f-g) :=
  ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, fun x => congrArg₂ (·-·) (hf.2.2 x) (hg.2.2 x)⟩

theorem smul (hf : Balanced f) (c : K) : Balanced (c • f) :=
  ⟨(PeriodicAngle.const c).smul hf.1, (LiftsOn.const c).smul hf.2.1,
   fun x => congrArg (c • ·) (hf.2.2 x)⟩

theorem sum {D : Type} [Fintype D] {X : D → K → K} (h : ∀ d, Balanced (X d)) :
    Balanced (∑ d, X d) :=
  Finset.sum_induction X Balanced (fun _ _ => add) (const 0) (fun d _ => h d)

theorem eq [FourierTheory] [IntegrationTheory] (hf : Balanced f) (hg : Balanced g)
    (h : ∀ k, IntK k → listen k f = listen k g) : f = g :=
  let e := modeZ_inj hf.2.1.ofK (hf.1.post _) hg.2.1.ofK (hg.1.post _) h
  funext fun x => KC.ofK_injective (congrFun e x)

private theorem shift {x y : K} (hxy : ∀ t, f (x-t) = f (y-t)) :
    echo g f x = echo g f y ∧ ∀ a, hitLog a f x = hitLog a f y := by
  simp only [echo, hitLog, hxy, implies_true, and_self]

theorem hit [CLogTheory] (hf : Balanced f) (a : K) : Balanced (hitLog a f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x k hk
    exact (shift (g := f) (fun t => by rw [add_sub_right_comm, hf.1 _ hk])).2 a
  · exact lifts_hitLog ((LiftsOn.snd .id).post hf.2.1) (.const _) .id
  · intro x
    exact (shift (g := f) (fun t => by rw [add_sub_right_comm, hf.2.2])).2 a

theorem response_bal [CLogTheory] (hf : Balanced f) (a : K) : Balanced (response a f) :=
  ((hf.sub (const _)).hit _).sub ((hf.sub (const _)).hit _)

theorem hit_mode [CLogTheory] (hf : Balanced f) (a : K) {k} (hk : IntK k) :
    listen k (hitLog a f) = coefHitLog a k * listen k f := by
  have e (x) :
      KC.ofK (hitLog a f x) = hitLog a (fun θ => KC.ofK (f θ)) x := by
    simp only [hitLog, clog, coe_integralZ, smul_eq_mul, KC.ofK_mul, KC.smul_def]
  change modeZ (fun θ => KC.ofK (hitLog a f θ)) k = _
  rw [funext e]
  exact modeZ_hitLog hk (hf.1.post _) hf.2.1.ofK _

variable [IntegrationTheory]

theorem response_mode [CLogTheory] (hf : Balanced f) (a : K) {k} (hk : IntK k) :
    listen k (response a f) = gainAt a k * listen k f := by
  have hb := hf.sub (const (integralZ circleZ f))
  let c := fun _ : K => integralZ circleZ f
  rw [response, gainAt]
  change listen k (hitLog _ (f-c) - hitLog _ (f-c)) = _
  rw [map_sub, hb.hit_mode _ hk, hb.hit_mode _ hk, ← sub_mul, mul_assoc]
  congr 1
  rw [map_sub]
  by_cases h : k = 0
  · subst k
    change modeZ _ 0 - modeZ (fun _ => KC.ofK (integralZ circleZ f)) 0 = _
    rw [modeZ_at_zero, modeZ_at_zero, circleZ_const, coe_integralZ, sub_self]
    simp [notch]
  have hc : listen k c = 0 := modeZ_const_of_ne hk h (KC.ofK (integralZ circleZ f))
  rw [hc, sub_zero, notch, min_eq_left (gap hk h), KC.ofK_one, one_mul]
  have trans : listen k f = KC.phase (k*K.pi) * listen k f := by
    have e := modeZ_translate (hf.1.post KC.ofK) hf.2.1.ofK K.pi hk
    simp only [hf.2.2] at e
    exact e
  rw [div_mul_eq_mul_div, add_mul, one_mul, ← trans]
  ring

variable [GenericTheory]

theorem echo_bal (hf : Balanced f) (hg : Lifts g) : Balanced (echo g f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x k hk
    exact (shift (fun t => by rw [add_sub_right_comm, hf.1 _ hk])).1
  · exact .integralZ_finite (((LiftsOn.snd .id).post hg).mul
      (((LiftsOn.fst .id).sub (.snd .id)).post hf.2.1))
  · intro x
    exact (shift (fun t => by rw [add_sub_right_comm, hf.2.2])).1

theorem echo_mode (hf : Balanced f) (hg : Lifts g) {k} (hk : IntK k) :
    listen k (echo g f) = listen k g * listen k f := by
  change modeZ _ k = modeZ _ k * _
  simp only [modeZ, echo, coe_integralZ, smul_eq_mul, KC.ofK_mul, ← integralZ_const_mul_c]
  rw [integralZ_swap_finite, ← integralZ_mul_const_c]
  · refine integralZ_congr fun y _ => ?_
    have t : (∫ᶻ x, KC.phase (-(k*x)) * KC.ofK (f (x-y)) ∂circleZ) =
        KC.phase (-(k*y)) * listen k f := by
      simp only [sub_eq_add_neg, ← mul_neg k y]
      exact modeZ_translate (hf.1.post KC.ofK) hf.2.1.ofK (-y) hk
    simp only [mul_left_comm _ (KC.ofK (g y)), integralZ_const_mul_c, t]
    ring
  · exact ((LiftsOn.const _).mul (.fst .id)).neg.phase.mul
      (((LiftsOn.snd .id).post hg).ofK.mul
        ((((LiftsOn.fst .id).sub (.snd .id)).post hf.2.1).ofK))

end Balanced

open scoped ComplexConjugate

theorem gain_real (a k : K) : conj (gainAt a (-k)) = gainAt a k := by
  have clap (b k) : conj (coefClog b (-k)) = coefClog b k := by
    simp only [coefClog, KC.smul_def, abs_neg, map_mul, KC.conj_ofK, KC.conj_phase, neg_mul, neg_neg]
  have hit (b) : conj (coefHitLog b (-k)) = coefHitLog b k := by
    simp only [coefHitLog, map_sub, map_div₀, map_add, show -k-1 = -(k+1) by ring,
      show -k+1 = -(k-1) by ring, clap, map_ofNat]
    rw [add_comm (coefClog b _)]
  simp only [gainAt, map_mul, map_sub, hit, notch, map_div₀, map_add, map_one,
    map_ofNat, KC.conj_ofK, KC.conj_phase, neg_mul, neg_neg, abs_neg]

theorem gain_lift (a : K) : LiftsOn (gainAt a) gridZ.set := by
  have clap (b) : LiftsOn (coefClog b) gridZ.set := by
    have c : LiftsOn (fun k : K => (2*|k|)⁻¹) gridZ.set := by
      refine ((LiftsOn.const 1 |>.min (.abs .id)).div
        (.mul (.const 2) (.max (.const 1) (.abs .id)))
        (fun k _ => mul_ne_zero (by norm_num) ((zero_lt_one.trans_le (le_max_left ..)).ne'))).congr ?_
      intro k hk
      dsimp only
      by_cases h : k = 0
      · simp [h]
      · rw [min_eq_left (gap (cartInt_k.mp hk) h), max_eq_right (gap (cartInt_k.mp hk) h), one_div]
    exact c.neg.smul (LiftsOn.id.mul (.const _)).neg.phase
  have hit (b) : LiftsOn (coefHitLog b) gridZ.set := by
    have r := (clap b).comp (U := gridZ.set) (.sub .id (.const 1))
      (fun _ hk => cartInt_k.mpr ((cartInt_k.mp hk).sub .one))
    have s := (clap b).comp (U := gridZ.set) (.add .id (.const 1))
      (fun _ hk => cartInt_k.mpr ((cartInt_k.mp hk).add .one))
    exact (clap b).sub ((r.add s).div (.const _) (fun _ _ => by norm_num))
  exact ((hit K.pi).sub (hit a)).mul
    ((LiftsOn.const _ |>.min (.abs .id)).ofK.mul
      (((LiftsOn.const _).add (LiftsOn.id.mul (.const _)).phase).div (.const _) (fun _ _ => by norm_num)))

theorem gain_decay (a : K) {k} (hk : IntK k) : (gainAt a k).abs ≲ₖ (1+|k|)⁻¹ := by
  have clap (b) {x} (hx : IntK x) : (coefClog b x).abs ≲ₖ (1+|x|)⁻¹ := by
    unfold coefClog
    by_cases h : x = 0
    · kgrow [h]
    · kgrow [gap hx h]
  have hit (b) : (coefHitLog b k).abs ≲ₖ (1+|k|)⁻¹ := by
    have lb : 1+|k| ≲ₖ 1+|k-1| := by
      kgrow [show k-1+1 = k by ring]
    have rb : 1+|k| ≲ₖ 1+|k+1| := by
      kgrow [show k+1-1 = k by ring]
    unfold coefHitLog
    kgrow [lb, rb, clap b hk, clap b (hk.sub .one), clap b (hk.add .one)]
  unfold gainAt notch
  kgrow [hit K.pi, hit a]

end

/-!
## Horizontal shadow calculation

From the static horizontal matrix to
mode regularity.
-/

open ZoomCalc

open WGeo WStable.HorizontalTest

variable [Zoom]

private theorem phase_int (x : K) (n : ℤ) : KC.phase (n*x) = KC.phase x ^ n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, KC.phase_add,
      ih, zpow_add₀ (KC.phase_ne_zero x), zpow_one]
  | pred k ih =>
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, KC.phase_sub,
      ih, zpow_sub₀ (KC.phase_ne_zero x), zpow_one]

private theorem phase_pow {x : K} {w : ℂ} (hw : Shadows (KC.phase x) w)
    (n : ℤ) : Shadows (KC.phase x ^ n) (w ^ n) := by
  have h : ‖w‖ = 1 := (show Shadows (1 : K) ‖w‖ by simpa using hw.norm).uniq .one
  have hn : w ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)
  cases n with
  | ofNat n => simpa using hw.pow n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc]
    exact (hw.pow _).inv (pow_ne_zero _ hn)

private theorem hit_shadow {a : K} {w : ℂ} (hw : Shadows (KC.phase (-a)) w) (n : ℤ) :
    Shadows (coefHitLog a n) (WStable.HorizontalTest.hit w n) := by
  have clap (n : ℤ) : Shadows (coefClog a n) (coeff w n) := by
    rw [coefClog, coeff, ← mul_neg, phase_int, KC.smul_def]
    by_cases hz : n = 0
    · simp only [hz, Int.cast_zero, abs_zero, mul_zero, inv_zero, neg_zero, KC.ofK_zero,
        Complex.ofReal_zero, zero_mul]
      exact .zero
    have nz : 2*|(n:ℝ)| ≠ 0 :=
      mul_ne_zero (by norm_num) (abs_ne_zero.mpr (by exact_mod_cast hz))
    exact ((((Shadows.ofNat 2).mul (Shadows.intCast n).abs).inv nz).neg.ofK).mul (phase_pow hw n)
  rw [coefHitLog, WStable.HorizontalTest.hit,
    show (n:K)-1 = ((n-1:ℤ):K) by simp, show (n:K)+1 = ((n+1:ℤ):K) by simp]
  exact (clap n).sub (((clap _).add (clap _)).div (.ofNat _) (by norm_num))

open Classical in
private theorem notch_int (n : ℤ) :
    notch n = if Even n ∧ 2 ≤ |n| then 1 else 0 := by
  by_cases hz : n = 0
  · subst n
    simp [notch]
  rw [notch, phase_int, KC.phase_pi, min_eq_left (gap (.intCast n) (by exact_mod_cast hz)),
    KC.ofK_one, one_mul]
  by_cases hn : Even n
  · have ha : 2 ≤ |n| := by rcases hn with ⟨m, rfl⟩; rw [le_abs]; omega
    rw [ite_eq_left ⟨hn, ha⟩, hn.neg_one_zpow]
    norm_num
  · rw [ite_eq_right (fun h => hn h.1), (Int.not_even_iff_odd.mp hn).neg_one_zpow]
    norm_num

/-- Coefficient data. The off-diagonal phase centers matter also through
their effect on neighboring frequencies (1−cos factor). -/
structure Faders (N : ℕ) where
  coeff : Fin N → Fin N → K
  angle : Fin N → Fin N → K

namespace Faders

variable {N : ℕ} (F : Faders N)

/-- Shadow agreement against a raw primary pattern and its tests. -/
structure Calibrated (p : WGeo.Pattern N) : Prop where
  wind (i) : p.R i * p.wind i ≠ 0
  clear : StaticClear p
  coeff (i j) : Shadows (F.coeff i j) (2 * p.m j / (p.R i * p.wind i))
  angle (i j) : Shadows (KC.phase (-(F.angle i j))) (center (p.T i - p.T j) (p.R i + p.R j))

def symbol (k : K) : Matrix (Fin N) (Fin N) KC :=
  Matrix.of fun i j => KC.ofK (F.coeff i j) * gainAt (F.angle i j) k

namespace Calibrated

variable {F} {p : WGeo.Pattern N}

private theorem good (cal : F.Calibrated p) (n : ℤ) :
    ∃ H, Shadows (1 + F.symbol n) H ∧ H.det ≠ 0 := by
  by_cases he : Even n ∧ 2 ≤ |n|
  swap
  · have e : F.symbol n = 0 := by
      refine Matrix.ext fun i j => ?_
      rw [symbol, Matrix.of_apply, gainAt, notch_int, ite_eq_right he, mul_zero, mul_zero, Matrix.zero_apply]
    rw [e, add_zero]
    exact ⟨1, unity _, by rw [Matrix.det_one]; exact one_ne_zero⟩
  let d (i) : ℂ := (p.R i * p.wind i : ℝ)
  have nd (i) : d i ≠ 0 := Complex.ofReal_ne_zero.mpr (cal.wind i)
  refine ⟨Matrix.diagonal (fun i => (d i)⁻¹) * matrix p n, ?_, ?_⟩
  · refine shadows_matrix_iff.mpr fun i j => ?_
    rw [Matrix.diagonal_mul, matrix, Matrix.of_apply, mul_add, Matrix.add_apply]
    refine Shadows.add ?_ ?_
    · rw [Matrix.one_apply]
      split
      · rw [show ((p.R i * p.wind i : ℝ) : ℂ) = d i from rfl, inv_mul_cancel₀ (nd i)]
        exact .one
      · rw [Complex.ofReal_zero, mul_zero]
        exact .zero
    · rw [symbol, Matrix.of_apply, gainAt, notch_int, ite_eq_left he, mul_one, ← mul_assoc]
      refine Shadows.mul ?_ ?_
      · simpa only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
          div_eq_inv_mul, d] using (cal.coeff i j).ofK
      · have phase : Shadows (KC.phase (-K.pi)) (-1 : ℂ) := by
          rw [KC.phase_neg, KC.phase_pi, inv_neg, inv_one]
          exact Shadows.one.neg
        exact (hit_shadow phase n).sub (hit_shadow (cal.angle i j) n)
  · rw [Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (nd i)) (cal.clear n he.1 he.2)

theorem standard (cal : F.Calibrated p) : Standard F.symbol where
  lifted i j := .mul (.const _) (gain_lift _)
  real _ i j := by simp only [symbol, Matrix.of_apply, map_mul, KC.conj_ofK, gain_real]
  decay hk i j := by
    rw [symbol, Matrix.of_apply, KC.abs_mul]
    exact ((stable_iff _).mpr (cal.coeff i j).ofK.norm.limited).mul_left (gain_decay _ hk)
  good := cal.good

end Calibrated

abbrev Track (N : ℕ) := Fin N → K → K
abbrev Patch (N : ℕ) := Fin N → Fin N → K → K

def drive (x : Track N) : Track N :=
  fun i => ∑ j, F.coeff i j • response (F.angle i j) (x j)

def foldback (g : Patch N) (x : Track N) : Track N :=
  fun i => ∑ j, echo (g i j) (x j)

def reverse (g : Patch N) (x : Track N) :=
  x - F.drive x + foldback g x

def sound (k : K) : Track N →ₗ[K] Fin N → KC where
  toFun x i := listen k (x i)
  map_add' x y := funext fun i => map_add (listen k) (x i) (y i)
  map_smul' c x := funext fun i => map_smul (listen k) c (x i)

variable [IntegrationTheory] [CLogTheory]
open scoped Matrix

theorem mode_drive {x} (hx : ∀ i, Balanced (x i)) {k} (hk : IntK k) :
    sound k (F.drive x) = F.symbol k *ᵥ sound k x := by
  funext i
  change listen k (F.drive x i) = ∑ j, F.symbol k i j * listen k (x j)
  rw [drive, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, (hx j).response_mode _ hk, KC.smul_def, symbol, Matrix.of_apply, mul_assoc]

/-- The patched kernel, and two-sided inverter on the required signals. -/
theorem patch [GenericTheory] [FourierTheory] (std : Standard F.symbol) :
    ∃ g : Patch N, (∀ i j, Lifts (g i j) ∧ ∀ θ, g i j θ ≲ₖ 1) ∧
      ∀ x : Track N, (∀ i, Balanced (x i)) →
        F.reverse g (x + F.drive x) = x ∧
        F.reverse g x + F.drive (F.reverse g x) = x := by
  obtain ⟨g, hg⟩ := std.radio
  let bal (x : Track N) := ∀ i, Balanced (x i)
  let step (x) := x + F.drive x
  have drive {x} (hx : bal x) : bal (F.drive x) := fun _ =>
    .sum fun j => ((hx j).response_bal _).smul _
  have s {x} (hx : bal x) : bal (step x) := fun i => (hx i).add (drive hx i)
  have r {x} (hx : bal x) : bal (F.reverse g x) := fun i =>
    ((hx i).sub (drive hx i)).add (.sum fun j => (hx j).echo_bal (hg i j).1)
  have st {x} (hx : bal x) {k} (hk : IntK k) :
      sound k (step x) = (1+F.symbol k) *ᵥ sound k x := by
    unfold step
    rw [map_add, F.mode_drive hx hk, Matrix.add_mulVec, Matrix.one_mulVec]
  have rev {x} (hx : bal x) {k} (hk : IntK k) :
      sound k (F.reverse g x) = (1+F.symbol k)⁻¹ *ᵥ sound k x := by
    rw [reverse, map_add, map_sub, F.mode_drive hx hk, ← std.boost_eq hk,
      Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    congr 1
    funext i
    change listen k (foldback g x i) = ∑ j, boost F.symbol k i j * listen k (x j)
    rw [foldback, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hx j).echo_mode (hg i j).1 hk, (hg i j).2.2 k hk]
  have eq {x y} (hx : bal x) (hy : bal y)
      (e : ∀ k, IntK k → sound k x = sound k y) : x = y :=
    funext fun i => (hx i).eq (hy i) fun k hk => congrFun (e k hk) i
  have u {k} (hk : IntK k) := isUnit_iff_ne_zero.mpr (std.det hk)
  refine ⟨g, fun i j => ⟨(hg i j).1, (hg i j).2.1⟩, fun x hx =>
    ⟨eq (r (s hx)) hx (fun k hk => ?_), eq (s (r hx)) hx (fun k hk => ?_)⟩⟩
  · rw [rev (s hx) hk, st hx hk, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (u hk), Matrix.one_mulVec]
  · rw [st (r hx) hk, rev hx hk, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (u hk), Matrix.one_mulVec]

end Faders

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Mixer
