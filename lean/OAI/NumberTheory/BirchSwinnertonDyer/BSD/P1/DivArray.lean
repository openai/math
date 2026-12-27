module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.EnergyDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Spectral
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Complex.Circle
import OAI.NumberTheory.BirchSwinnertonDyer.Bounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Group.Integral


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter
open scoped Topology

/-! ## ℓ² helpers -/

section

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]

theorem l2_iff {x : ∀ i, E i} : Memℓp x 2 ↔ Summable (fun i ↦ ‖x i‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num)]
  simp

lemma l2_hasSum (x : lp E 2) : HasSum (fun i ↦ ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  simpa using lp.hasSum_norm (by norm_num) x

lemma l2_tendsto {α : Type*} {l : Filter α} {X : α → lp E 2} {x : lp E 2} {b : ι → ℝ}
    (hb : Summable b) (h : ∀ᶠ t in l, ∀ i, ‖X t i‖ ^ 2 ≤ b i)
    (ht : ∀ i, Tendsto (fun t ↦ X t i) l (𝓝 (x i))) :
    Tendsto X l (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  suffices Tendsto (fun t ↦ ‖X t - x‖ ^ 2) l (𝓝 0) by simpa using this.sqrt
  simp_rw [← (l2_hasSum _).tsum_eq]
  rw [← tsum_zero (α := ℝ) (β := ι)]
  refine tendsto_tsum_of_dominated_convergence
    ((hb.add (l2_hasSum x).summable).mul_left 2) (fun i ↦ ?_) ?_
  · simpa using ((ht i).sub_const (x i)).norm.pow 2
  · filter_upwards [h] with t ht'
    intro i
    change ‖‖X t i - x i‖ ^ 2‖ ≤ 2 * (b i + ‖x i‖ ^ 2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ..) 2).trans ?_
    nlinarith [ht' i, sq_nonneg (‖X t i‖ - ‖x i‖)]

lemma l2_exists_limit {α : Type*} {l : Filter α} [l.NeBot] {X : α → lp E 2}
    {x : ∀ i, E i} {b : ι → ℝ}
    (hb : Summable b) (h : ∀ᶠ t in l, ∀ i, ‖X t i‖ ^ 2 ≤ b i)
    (ht : ∀ i, Tendsto (fun t ↦ X t i) l (𝓝 (x i))) :
    ∃ y : lp E 2, (∀ i, y i = x i) ∧ Tendsto X l (𝓝 y) :=
  ⟨⟨x, l2_iff.mpr (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun i ↦ le_of_tendsto ((ht i).norm.pow 2) (h.mono fun _ hx ↦ hx i)) hb)⟩,
    fun _ ↦ rfl, l2_tendsto hb h ht⟩

variable (p : ι → Prop) [DecidablePred p]

def l2Cut (x : lp E 2) : lp E 2 :=
  ⟨fun i ↦ if p i then x i else 0, (lp.memℓp x).mono' (by intro; split <;> simp)⟩

lemma continuous_l2Cut : Continuous (l2Cut (E := E) p) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) (fun x y ↦ ?_)).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  apply lp.norm_mono (by norm_num)
  intro i
  change ‖(if p i then x i else 0) - (if p i then y i else 0)‖ ≤ ‖x i - y i‖
  split <;> simp

end

/-! ## Signed form -/

open Common MeasureTheory
open scoped Matrix.Norms.Frobenius

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

abbrev DivIndex := Irr Gal(K/ℚ) × ℝ

def DivArray : Type := lp (fun i : DivIndex K ↦ i.1.Mat) 2

variable {K}

namespace DivIndex

def coeff (i : DivIndex K) : ℝ := signedOrder i.1 (center i.2)

def weight (i : DivIndex K) : ℝ := √(|i.coeff| / 2)

lemma weight_sq (i : DivIndex K) : i.weight ^ 2 = |i.coeff| / 2 := Real.sq_sqrt (by positivity)

lemma weight_pos {i : DivIndex K} (h : i.coeff ≠ 0) : 0 < i.weight :=
  Real.sqrt_pos.mpr (by positivity)

def parity (i : DivIndex K) : ℝ := if i.coeff < 0 then -1 else 1

lemma parity_abs (i : DivIndex K) : i.parity * |i.coeff| = i.coeff := by
  unfold parity
  split
  · rw [abs_of_neg (by assumption)]
    ring
  · rw [abs_of_nonneg (le_of_not_gt (by assumption)), one_mul]

end DivIndex

namespace DivArray

variable (K) in
abbrev Model := lp (fun i : DivIndex K ↦ i.1.Mat) 2

instance : NormedAddCommGroup (DivArray K) :=
  inferInstanceAs (NormedAddCommGroup (Model K))

open scoped HilbertSchmidt in
instance : InnerProductSpace ℂ (DivArray K) :=
  inferInstanceAs (InnerProductSpace ℂ (Model K))

instance : InnerProductSpace ℝ (DivArray K) := InnerProductSpace.complexToReal

def toLp (X : DivArray K) : Model K := X

def eval (X : DivArray K) (i : DivIndex K) : i.1.Mat := X.toLp i

instance : CoeFun (DivArray K) (fun _ ↦ ∀ i : DivIndex K, i.1.Mat) :=
  ⟨eval⟩

section
omit [IsGalois ℚ K]

variable (X Y : DivArray K) (i : DivIndex K)

lemma zero_apply : (0 : DivArray K) i = 0 := rfl
lemma add_apply : (X + Y) i = X i + Y i := rfl
lemma sub_apply : (X - Y) i = X i - Y i := rfl
lemma smul_apply (a : ℝ) : (a • X) i = a • X i := rfl
lemma csmul_apply (a : ℂ) : (a • X) i = a • X i := rfl

lemma norm_apply_le : ‖X i‖ ≤ ‖X‖ := lp.norm_apply_le_norm (by norm_num) X.toLp i

def evalCLM : DivArray K →L[ℂ] i.1.Mat :=
  LinearMap.mkContinuous {
    toFun := fun X ↦ X i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
  } 1 (fun X ↦ (norm_apply_le X i).trans (one_mul _).ge)

lemma sum_apply {α : Type*} (s : Finset α) (f : α → DivArray K) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := map_sum (evalCLM i) f s

lemma ext {X Y : DivArray K} (h : ∀ i, X i = Y i) : X = Y :=
  lp.ext (f := X.toLp) (g := Y.toLp) (funext h)

lemma hasSum_norm : HasSum (fun i ↦ ‖X i‖ ^ 2) (‖X‖ ^ 2) := l2_hasSum X.toLp

lemma norm_mono {X Y : DivArray K} (h : ∀ i, ‖X i‖ ≤ ‖Y i‖) : ‖X‖ ≤ ‖Y‖ :=
  lp.norm_mono (x := X.toLp) (y := Y.toLp) (by norm_num) h

lemma tendsto {α : Type*} {l : Filter α} {X : α → DivArray K}
    {x : DivArray K} {b : DivIndex K → ℝ}
    (hb : Summable b) (h : ∀ᶠ t in l, ∀ i, ‖X t i‖ ^ 2 ≤ b i)
    (ht : ∀ i, Tendsto (fun t ↦ X t i) l (𝓝 (x i))) :
    Tendsto X l (𝓝 x) :=
  l2_tendsto (X := fun t ↦ (X t).toLp) (x := x.toLp) hb h ht

lemma exists_limit {α : Type*} {l : Filter α} [l.NeBot] {X : α → DivArray K}
    {x : ∀ i : DivIndex K, i.1.Mat} {b : DivIndex K → ℝ}
    (hb : Summable b) (h : ∀ᶠ t in l, ∀ i, ‖X t i‖ ^ 2 ≤ b i)
    (ht : ∀ i, Tendsto (fun t ↦ X t i) l (𝓝 (x i))) :
    ∃ y : DivArray K, (∀ i, y i = x i) ∧ Tendsto X l (𝓝 y) :=
  l2_exists_limit (X := fun t ↦ (X t).toLp) hb h ht

end

def negProj (X : DivArray K) : DivArray K :=
  l2Cut (fun i ↦ i.coeff < 0) X.toLp

private lemma continuous_negProj : Continuous (negProj (K := K)) :=
  by exact continuous_l2Cut (fun i : DivIndex K ↦ i.coeff < 0) (E := fun i ↦ i.1.Mat)

lemma negProj_apply (X : DivArray K) (i : DivIndex K) :
    negProj X i = if i.coeff < 0 then X i else 0 := rfl

def q (X : DivArray K) : ℝ :=
  ‖X‖ ^ 2 - 2 * ‖negProj X‖ ^ 2

lemma continuous_q : Continuous (q (K := K)) :=
  (continuous_norm.pow 2).sub (continuous_const.mul (continuous_negProj.norm.pow 2))

lemma hasSum_q (X : DivArray K) :
    HasSum (fun i : DivIndex K ↦ i.parity * ‖X i‖ ^ 2) (q X) := by
  unfold q
  refine ((hasSum_norm X).sub ((hasSum_norm (negProj X)).mul_left 2)).congr_fun
    (fun i ↦ ?_)
  change i.parity * _ = ‖X i‖ ^ 2 - 2 * ‖if i.coeff < 0 then X i else 0‖ ^ 2
  unfold DivIndex.parity
  split
  · ring
  · simp

lemma q_smul (c : ℝ) (X : DivArray K) : q (c • X) = c^2 * q X := by
  refine (hasSum_q _).unique (((hasSum_q X).mul_left (c^2)).congr_fun fun i ↦ ?_)
  change i.parity * ‖c • X i‖ ^ 2 = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_left_comm]

lemma q_neg (X : DivArray K) (h : ∀ i : DivIndex K, 0 ≤ i.coeff → X i = 0) (hne : X ≠ 0) :
    q X < 0 := by
  rw [q, show negProj X = X from ext (fun i ↦ by
    change (if i.coeff < 0 then X i else 0) = X i
    split
    · rfl
    · exact (h i (le_of_not_gt (by assumption))).symm)]
  linarith [show 0 < ‖X‖ ^ 2 by positivity]

/-! ## Action of phases -/

omit [IsGalois ℚ K]

def phase (z : ℝ → Circle) (X : DivArray K) : DivArray K :=
  ⟨fun i ↦ (z i.2 : ℂ) • X i,
   (lp.memℓp X.toLp).mono' (fun i ↦ by rw [norm_smul, Circle.norm_coe, one_mul]; exact le_rfl)⟩

lemma phase_apply (z : ℝ → Circle) (X : DivArray K) (i : DivIndex K) :
    phase z X i = (z i.2 : ℂ) • X i := rfl

lemma norm_phase_apply (z : ℝ → Circle) (X : DivArray K) (i : DivIndex K) :
    ‖phase z X i‖ = ‖X i‖ := by rw [phase_apply, norm_smul, Circle.norm_coe, one_mul]

lemma phase_sub (z : ℝ → Circle) (X Y : DivArray K) : phase z (X-Y) = phase z X - phase z Y :=
  ext (fun i ↦ by rw [phase_apply, sub_apply, smul_sub, sub_apply, phase_apply, phase_apply])

lemma norm_phase (z : ℝ → Circle) (X : DivArray K) : ‖phase z X‖ = ‖X‖ :=
  le_antisymm (norm_mono fun i ↦ (norm_phase_apply z X i).le)
    (norm_mono fun i ↦ (norm_phase_apply z X i).ge)

lemma dist_phase (z : ℝ → Circle) (X Y : DivArray K) : dist (phase z X) (phase z Y) = dist X Y := by
  rw [dist_eq_norm, ← phase_sub, norm_phase, dist_eq_norm]

lemma continuous_phase (X : DivArray K) : Continuous (fun z ↦ phase z X) := by
  refine continuous_iff_continuousAt.mpr fun z ↦ tendsto X.hasSum_norm.summable
    (Eventually.of_forall fun w i ↦ by rw [norm_phase_apply]) (fun i ↦ ?_)
  simp only [phase_apply]
  exact ((continuous_subtype_val.comp (continuous_apply _)).tendsto z).smul tendsto_const_nhds

/-- Phases for time translation. -/
def shiftPhase (t : ℝ) (y : ℝ) : Circle := Circle.exp (y*t)

lemma shiftPhase_coe (t y : ℝ) :
    (shiftPhase t y : ℂ) = Complex.exp (Complex.I*y*t) := by
  rw [shiftPhase, Circle.coe_exp, Complex.ofReal_mul, mul_comm _ Complex.I, mul_assoc]

lemma shiftPhase_add (s t : ℝ) : shiftPhase (s+t) = shiftPhase s * shiftPhase t := by
  funext y
  simp [shiftPhase, mul_add]

end DivArray

/-! ## Summable coefficient weight -/

/-- Weighted majorant used for the decay of Fourier matrices. -/
def DivIndex.decay (d : Irr Gal(K/ℚ) → ℝ) (i : DivIndex K) : ℝ :=
  (i.weight * (d i.1 / (1 + |i.2|))) ^ 2

lemma DivIndex.decay_summable (d : Irr Gal(K/ℚ) → ℝ) : Summable (DivIndex.decay d) := by
  apply (summable_prod_of_nonneg (f := DivIndex.decay d) (fun i ↦ sq_nonneg _)).mpr
  refine ⟨fun r ↦ ?_, (hasSum_fintype _).summable⟩
  refine (((signedOrder_summable r).comp_injective center_injective).mul_right
    (d r ^ 2 / 2)).congr (fun y ↦ ?_)
  rw [decay, mul_pow, div_pow, weight_sq, coeff]
  dsimp only [Function.comp_def]
  rw [center_im]
  ring

/-! ## Fourier arrays -/

def packetAt (f : Gal(K/ℚ) → ℝ → ℝ) (i : DivIndex K) : i.1.Mat :=
  i.weight • fourier i.1 f (center i.2)

open scoped Classical in
variable (K) in
/-- Weighted packet of the balanced signal, as a square-integrable array.
We default to zero if square integrability fails. -/
def packet (f : Gal(K/ℚ) → ℝ → ℝ) : DivArray K :=
  if h : Memℓp (packetAt f) 2 then ⟨packetAt f,h⟩ else 0

lemma norm_packetAt_le {f : Gal(K/ℚ) → ℝ → ℝ} (d : Irr Gal(K/ℚ) → ℝ) (i : DivIndex K)
    (h : ‖fourier i.1 f (center i.2)‖ ≤ d i.1 / (1 + |i.2|)) :
    ‖packetAt f i‖ ^ 2 ≤ i.decay d := by
  have hw : 0 ≤ i.weight := Real.sqrt_nonneg _
  rw [packetAt, norm_smul, Real.norm_of_nonneg hw]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h hw) 2

namespace BVSignal

section
variable {J : Type*} {f h : J → ℝ → ℝ}

lemma of_bvTest (hf : BVTest f) : BVSignal f := ⟨hf.integrable, hf.bv⟩

lemma add (hf : BVSignal f) (hh : BVSignal h) : BVSignal (f+h) :=
  ⟨fun g ↦ (hf.integrable g).add (hh.integrable g), fun g ↦ (hf.bv g).add (hh.bv g)⟩

lemma smul (hf : BVSignal f) (c : ℝ) : BVSignal (c • f) :=
  ⟨fun g ↦ (hf.integrable g).smul c, fun g ↦ (hf.bv g).const_smul c⟩

lemma shift (hf : BVSignal f) (t : ℝ) : BVSignal (fun g x ↦ f g (x - t)) :=
  ⟨fun g ↦ (hf.integrable g).comp_add_right (-t),
   fun g ↦ (hf.bv g).comp_mono (fun _ _ h ↦ sub_le_sub_right h t)⟩

end

variable {f h : Gal(K/ℚ) → ℝ → ℝ}

lemma packet_l2 (hf : BVSignal f) : Memℓp (packetAt f) 2 := by
  choose A hA using fun g ↦ (hf.bv g).exists_variationBound
  obtain ⟨C,hC⟩ := (Set.finite_range A).bddAbove
  let := Fintype.ofFinite Gal(K/ℚ)
  let d := fun r : Irr Gal(K/ℚ) ↦ √r.d *
    ((Nat.card Gal(K/ℚ) : ℝ)⁻¹ * (∑ g, ∫ x, ‖f g x‖) + C)
  exact l2_iff.mpr (Summable.of_nonneg_of_le (fun i ↦ sq_nonneg _)
    (fun i ↦ norm_packetAt_le d i (norm_fourier_center_le_div _ hf.integrable
      (fun g ↦ (hA g).mono (hC (Set.mem_range_self g))) _)) (DivIndex.decay_summable d))

lemma packet_apply (hf : BVSignal f) (i : DivIndex K) :
    packet K f i = i.weight • fourier i.1 f (center i.2) := by
  rw [packet, _root_.dite_eq_left hf.packet_l2]
  rfl

lemma packet_add (hf : BVSignal f) (hh : BVSignal h) :
    packet K (f+h) = packet K f + packet K h :=
  DivArray.ext fun i ↦ by
    rw [DivArray.add_apply, hf.packet_apply, hh.packet_apply,
      (hf.add hh).packet_apply, fourier_add_center _ hf.integrable hh.integrable, smul_add]

lemma packet_smul (hf : BVSignal f) (c : ℝ) :
    packet K (c • f) = c • packet K f :=
  DivArray.ext fun i ↦ by
    rw [DivArray.smul_apply, hf.packet_apply, (hf.smul c).packet_apply,
      fourier_smul, smul_comm]

open DivArray in
lemma packet_shift (hf : BVSignal f) (t : ℝ) :
    packet K (fun g x ↦ f g (x - t)) = phase (shiftPhase t) (packet K f) :=
  DivArray.ext fun i ↦ by
    rw [phase_apply, hf.packet_apply, (hf.shift t).packet_apply,
      shiftPhase_coe, fourier_shift, smul_comm]
    rw [center, add_sub_cancel_left]

lemma packet_hasSum_norm (hf : BVSignal f) :
    HasSum (fun i : DivIndex K ↦ |i.coeff| * ‖fourier i.1 f (center i.2)‖ ^ 2 / 2)
      (‖packet K f‖ ^ 2) :=
  (DivArray.hasSum_norm _).congr_fun fun i ↦ by
    rw [hf.packet_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, i.weight_sq]
    ring

lemma packet_hasSum_q (hf : BVSignal f) :
    HasSum (fun i : DivIndex K ↦ i.coeff * ‖fourier i.1 f (center i.2)‖ ^ 2 / 2)
      (packet K f).q :=
  (DivArray.hasSum_q _).congr_fun fun i ↦ by
    rw [hf.packet_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, i.weight_sq,
      ← mul_assoc i.parity, ← mul_div_assoc, i.parity_abs]
    ring

lemma packet_q_of_location (hf : BVSignal f)
    (hloc : ∀ (r : Irr Gal(K/ℚ)) (s : ℂ), signedOrder r s ≠ 0 → s.re = 1 / 2) :
    (packet K f).q = weil K f := by
  rw [weil_of_location K f hloc, ← hf.packet_hasSum_q.tsum_eq,
    hf.packet_hasSum_q.summable.tsum_prod, tsum_fintype]
  simp only [DivIndex.coeff, tsum_div_const, ← Finset.sum_div]

lemma packet_norm_of_mult (hf : BVSignal f)
    (hm : ∀ (r : Irr Gal(K/ℚ)) (y : ℝ), (mult r y : ℤ) = signedOrder r (center y)) :
    ‖packet K f‖ ^ 2 = spectralEnergy K f := by
  rw [spectralEnergy, ← hf.packet_hasSum_norm.tsum_eq,
    hf.packet_hasSum_norm.summable.tsum_prod, tsum_fintype]
  simp [DivIndex.coeff, tsum_div_const, ← Finset.sum_div, ← hm]

end BVSignal

namespace BVTest

open BVSignal

variable {f h : Gal(K/ℚ) → ℝ → ℝ}

lemma packet_apply (hf : BVTest f) (i : DivIndex K) :
    packet K f i = i.weight • fourier i.1 f (center i.2) :=
  (of_bvTest hf).packet_apply i

lemma packet_add (hf : BVTest f) (hh : BVTest h) :
    packet K (f+h) = packet K f + packet K h :=
  (of_bvTest hf).packet_add (of_bvTest hh)

lemma packet_smul (hf : BVTest f) (c : ℝ) : packet K (c • f) = c • packet K f :=
  (of_bvTest hf).packet_smul c

lemma packet_sum {ι : Type*} {s : Finset ι} {f : ι → Gal(K/ℚ) → ℝ → ℝ}
    (hf : ∀ i ∈ s, BVTest (f i)) :
    packet K (∑ i ∈ s, f i) = ∑ i ∈ s, packet K (f i) :=
  DivArray.ext fun i ↦ by
    rw [DivArray.sum_apply, (BVTest.sum hf).packet_apply, fourier_sum hf, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ ((hf j hj).packet_apply i).symm

end BVTest

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
