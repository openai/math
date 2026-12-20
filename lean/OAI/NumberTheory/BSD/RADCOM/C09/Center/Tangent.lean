module

public import OAI.NumberTheory.BSD.RADCOM.C09.Center.Moving
public import OAI.NumberTheory.BSD.RADCOM.C09.Center.Peak
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.CostProfile
import OAI.NumberTheory.BSD.RADCOM.C09.Center.Recover
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrating a tangent bound

Apply peak data to the base problem; then form an incident probe problem
in large units, by scaling the base problem first. For each layer projection
on the probe, apply the upper tangent bound to the projected problem. This
uses dominated convergence via width secant estimates.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Sky

open Filter MeasureTheory
open scoped Topology

variable {G : QGroup} {a : ℕ} {ι : Type} [Fintype ι]

public structure Tangent (S : Sky G a) (B : Edges ι Packet) (r : ι → ℕ)
  extends UpperTest
    (fun x : Edges ι Packet × (ι → ℝ) => x.1.coeff a x.2) (fun x => x.1.err r)
    (fun x => S.v (B + x.1) x.2) where

public lemma centered (S : Sky G a) [S.BaseLaw] (B : Edges ι Packet)
    {r : ι → ℕ} (hr : r.Injective) :
    IsCentered
      (fun x : Edges ι Packet × (ι → ℝ) => x.1.coeff a x.2) (fun x => x.1.err r)
      (fun x => S.v (B + x.1) x.2) (S.center B) where
  nonneg _ := Edges.err_nonneg ..
  bounded D s := by
    obtain ⟨u,hu⟩ := ((isCompact_closedBall D s).image
      (continuous_budget.comp (continuous_widths a))).bddAbove
    refine ⟨0, u, fun x hx => ⟨S.v_nonneg .., (S.v_budget ..).trans ?_⟩⟩
    exact hu ⟨_,hx.le,by simp [Edges.widths_coeff _ S.pos]⟩
  exists_seq D := by
    have h := Edges.centering_recover S.pos hr D
    exact ⟨fun n => (Edges.recover r D n, widths a D),h.coeff,h.err⟩
  limit D x hd he := S.isCenter B D (r := r) (A := fun n => (x n).1) ⟨he,hd⟩

namespace Tangent

variable {S : Sky G a} {B : Edges ι Packet} {r : ι → ℕ} (T : Tangent S B r)

@[expose] public section

def k (n : ℕ) := (T.x n).2

def bg (n : ℕ) := B + (T.x n).1

def vol (n : ℕ) := S.v (T.bg n) (T.k n)

def loge (n : ℕ) := Real.log (T.step n)

def weight (n : ℕ) := Real.exp (∑ _ : ι, T.loge n)

/-- Base background in large units. -/
def big (n : ℕ) := (T.bg n).rescale (fun _ => -T.loge n)

def actual (b : ι → ℝ) (n : ℕ) :=
  (T.step n)⁻¹ • T.k n + b + (T.big n).fee

def baseV (C : Edges ι Packet) (v : ι → ℝ) (n : ℕ) :=
  S.v (T.bg n + C.rescale (fun _ => T.loge n)) (T.k n + T.step n • v)

def slope (C : Edges ι Packet) (v : ι → ℝ) (n : ℕ) :=
  (T.baseV C v n - T.vol n) / T.step n

def bound (C : Edges ι Packet) (v : ι → ℝ) :=
  T.lin (C.coeff a v) + T.N * C.err r

def probeV (W : ℝ) (b : ι → ℝ) (p : ι → Profile G) (n : ℕ) :=
  S.raw (((T.big n).profile G).aug p) (vaug (T.actual b n) W)

def phi (W : ℝ) (b : ι → ℝ) (p : ι → Profile G) (n : ℕ) :=
  ((W - ∑ i, (p i).mass) * T.vol n - T.weight n * T.probeV W b p n) / T.step n

lemma exp_loge (n : ℕ) : Real.exp (T.loge n) = T.step n :=
  Real.exp_log (T.step_pos n)

lemma recover_big (n : ℕ) : (T.big n).rescale (fun _ => T.loge n) = T.bg n := by
  unfold big
  rw [Edges.rescale_rescale]
  convert Edges.rescale_zero' _ using 2
  ext; simp

lemma slope_le (C : Edges ι Packet) (v : ι → ℝ) :
    T.slope C v ≤ᵃ[atTop] (fun _ => T.bound C v) := by
  let A n := C.rescale (fun _ => T.loge n)
  have half n : (T.loge n + T.loge n)/2 = T.loge n := by ring
  have hd n : (A n).coeff a (T.step n • v) = T.step n • C.coeff a v := by
    apply HMat.ext_apply; intro i j
    simp [Edges.coeff_apply,A,half,T.exp_loge,smul_add]
  have he n : (A n).err r = T.step n * C.err r := by
    simp [Edges.err_eq,A,Finset.mul_sum,half,T.exp_loge,mul_add]
  let y n := ((T.x n).1 + A n, (T.x n).2 + T.step n • v)
  unfold bound slope baseV vol k bg
  simpa only [y, A, add_assoc] using T.tangent (C.coeff a v) (C.err r) y
    (fun n => by simp [y,Edges.coeff_add,hd]) (fun n => by simp [y,he])

end

/-! ### Dominated convergence for an upper estimate -/

lemma ale_integral {μ : Measure ℝ} [IsFiniteMeasure μ] (hi : Integrable id μ)
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (h : ∀ x, (fun n => f n x) ≤ᵃ[atTop] (fun _ => g x))
    {c : ℝ} (hb : ∀ᶠ n in atTop, ∀ x, f n x - f n 0 ≤ |x| * c) :
    (fun n => ∫ x, f n x ∂μ) ≤ᵃ[atTop] (fun _ => ∫ x, g x ∂μ) := by
  let F n x := max (f n x - g x) 0
  have hF n : Integrable (F n) μ := ((hf n).sub hg).sup (integrable_const _)
  have ht : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x => max (|x| * c + (g 0 + 1) - g x) 0)
    · exact .of_forall fun n => (hF n).aestronglyMeasurable
    · filter_upwards [hb,h 0 1 one_pos] with n hn hn'
      refine .of_forall fun x => ?_
      unfold F
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le_max (by linarith [hn x]) le_rfl
    · exact (((hi.abs.mul_const c).add (integrable_const _)).sub hg).sup (integrable_const _)
    · exact .of_forall fun x => (h x).tendsto_max_zero
  rw [integral_zero] at ht
  refine ht.ale.mono_sub' fun n => ?_
  rw [sub_zero, ← integral_sub (hf _) hg]
  exact integral_mono ((hf n).sub hg) (hF n) (fun x => le_max_left ..)

variable [S.BaseLaw]

public lemma k_lim : Tendsto T.k atTop (𝓝 (widths a T.point)) := by
  unfold k
  simpa only [Function.comp_def, Edges.widths_coeff _ S.pos] using
    ((continuous_widths a).tendsto _).comp T.coeff_lim

omit [Fintype ι] in
lemma atOne_mul (i : ι) (s t : ℝ) : atOne i (s*t) = s • atOne i t := by
  funext j; by_cases h : j = i <;> simp [h]

variable (C : Edges ι Packet) (v : ι → ℝ) (i : ι)

lemma slope_abs (n : ℕ) (x : ℝ) :
    |T.slope C (v+atOne i x) n - T.slope C v n| ≤
      |x| * budget (verase (T.k n + T.step n • v) i) := by
  unfold slope baseV
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (T.step_pos n),
    div_le_iff₀ (T.step_pos n), smul_add, ← atOne_mul, ← add_assoc]
  have h := (S.widthFn_v (T.bg n + C.rescale (fun _ => T.loge n))).secant_abs
    (T.k n + T.step n • v) i (T.step n * x) 0
  rw [atOne_zero, add_zero, sub_zero, abs_mul, abs_of_pos (T.step_pos n)] at h
  exact h.trans (le_of_eq (by ring))

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

lemma integrable_slope (hi : Integrable id μ) (n : ℕ) :
    Integrable (fun x => T.slope C (v+atOne i x) n) μ := by
  have hc : Continuous (fun x => T.slope C (v+atOne i x) n) := by
    unfold slope baseV
    refine (((S.continuous_v _).comp ?_).sub continuous_const).div_const _
    fun_prop
  refine ((hi.abs.mul_const (budget (verase (T.k n + T.step n • v) i))).add
    (integrable_const |T.slope C v n|)).mono' hc.aestronglyMeasurable
      (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  rw [← sub_add_cancel (T.slope C (v+atOne i x) n) (T.slope C v n)]
  exact (abs_add_le ..).trans
    (add_le_add_left (T.slope_abs C v i n x) _)

@[expose] public def diagFee (i : ι) := T.lin (wdiag a (atOne i 1))

lemma integral_slope (hi : Integrable id μ) :
    (fun n => ∫ x, T.slope C (v+atOne i x) n ∂μ) ≤ᵃ[atTop]
      (fun _ => μ.real Set.univ * T.bound C v + (∫ x, x ∂μ) * T.diagFee i) := by
  rw [show μ.real Set.univ * T.bound C v + (∫ x, x ∂μ) * T.diagFee i =
      ∫ x, T.bound C v + x * T.diagFee i ∂μ from by
    rw [integral_add (integrable_const _) (show Integrable (fun x => x * T.diagFee i) μ
      from hi.mul_const _), integral_mul_const, integral_const, smul_eq_mul]]
  have ht : Tendsto (fun n => budget (verase (T.k n + T.step n • v) i)) atTop
      (𝓝 (budget (verase (widths a T.point + (0:ℝ) • v) i))) :=
    ((continuous_budget.comp (continuous_verase i)).tendsto _).comp
      (T.k_lim.add (T.step_lim.smul tendsto_const_nhds))
  obtain ⟨c,hc⟩ := ht.isBoundedUnder_le
  apply ale_integral hi (T.integrable_slope C v i hi)
    ((integrable_const _).add (hi.mul_const _)) _ (c := c)
  · exact Eventually.mono (eventually_map.mp hc) fun n hn x => by
      rw [atOne_zero, add_zero]
      exact (le_abs_self _).trans ((T.slope_abs C v i n x).trans
        (mul_le_mul_of_nonneg_left hn (abs_nonneg _)))
  · intro x
    have he : atOne i x = x • atOne i 1 := by rw [← atOne_mul, mul_one]
    refine (T.slope_le C _).trans (ALE.const (le_of_eq ?_))
    unfold bound diagFee
    rw [Edges.coeff_shift, he, wdiag_smul, map_add, map_smul, smul_eq_mul]
    dsimp only [Pi.add_apply,id_eq]
    ring

lemma scale_raw (b : ι → ℝ) (n : ℕ) (x : ℝ) :
    T.weight n *
      S.raw ((T.big n).profile G + C.profile G) (T.actual b n + atOne i x)
        = T.step n * T.slope C (b-C.fee + atOne i x) n + T.vol n := by
  unfold slope baseV weight
  rw [mul_div_cancel₀ _ (T.step_pos n).ne', sub_add_cancel, ← Edges.profile_add,
    S.raw_profile, ← S.v_scale, Edges.rescale_add, T.recover_big]
  congr 1
  unfold actual
  rw [Edges.fee_add]
  funext j
  simp only [T.exp_loge,Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have := (T.step_pos n).ne'
  field_simp; ring

public lemma layer (hoff : C.erase i = 0) (b : ι → ℝ)
    (p p' : ι → Profile G) (hp : ∀ j, S.regular (p j)) (hp' : S.regular (p' i))
    (hsame : ∀ j, j ≠ i → p' j = p j) (hle : p i ≤ p' i)
    (hrect : ∀ j, j ≠ i → (p j).Rect ((C i j).profile G) (p' i - p i))
    {W : ℝ} (hW : (p' i).mass < W) :
    (fun n => T.phi W b p' n - T.phi W b p n)
      ≤ᵃ[atTop] (fun _ => ((p' i).mass - (p i).mass) * T.bound C (b - C.fee) +
        (S.price W (p' i) - S.price W (p i)) * T.diagFee i) := by
  obtain ⟨hf,hm,hi,hprice⟩ := Basic.layer_law (hp i) hp' hle hW
  rw [← hprice, ← hm]
  refine ALE.trans (ALE.of_forall fun n => ?_) (T.integral_slope C (b-C.fee) i hi)
  have hreg (A : Edges ι Packet) : (A.profile G).All S.regular :=
    fun _ _ => Basic.regular_profile _
  have hproj := Layered.project i _ _ (hreg (T.big n)) (C.profile_lsc G)
    (by rw [← Edges.profile_add]; exact hreg _)
    (by rw [← Edges.profile_erase, hoff, Edges.profile_zero])
    p p' hp hp' hsame hle hrect (T.actual b n) hW
  have hproj' := mul_le_mul_of_nonneg_left hproj
    (show 0 ≤ T.weight n from (Real.exp_pos _).le)
  rw [← integral_const_mul] at hproj'
  simp only [T.scale_raw] at hproj'
  rw [integral_add ((T.integrable_slope C (b-C.fee) i hi n).const_mul _)
    (integrable_const _), integral_const_mul, integral_const, smul_eq_mul, hm] at hproj'
  have he : (∑ j, (p' j).mass) - (∑ j, (p j).mass) = (p' i).mass - (p i).mass := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · intro j _ hj; rw [hsame j hj, sub_self]
    · simp
  rw [← he] at hproj'
  unfold phi probeV
  rw [← sub_div, div_le_iff₀' (T.step_pos n)]
  linarith only [hproj']

end Tangent
end OAI.NumberTheory.BSD.RADCOM.C09.Sky
