module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Reel
public import OAI.NumberTheory.Langlands.BlochKato.SR.Skate
import OAI.NumberTheory.Langlands.BlochKato.SR.Mesh.Gauge
import OAI.NumberTheory.Langlands.BlochKato.SR.Coat
import OAI.NumberTheory.Langlands.BlochKato.SR.Cell

/-! # Reels over a short interval of common translations -/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands
open Age Mesh Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}

structure PressThin (R : Spectrum ι) (T k l δ n : ℝ) where
  K : ℝ
  nn : 0 ≤ K
  ssl : 0 ≤ T
  size : Sized (Fintype.card R.Color) T K k l δ n
  band : Coat.Band R (step δ n) K

namespace PressThin
variable {T k l δ n t : ℝ}
variable (P : PressThin R T k l δ n)

abbrev J (_P : PressThin R T k l δ n) := Fin (count δ n) × R.Color

lemma card : Fintype.card P.J ≤ Real.exp (2*δ*n) := by
  simp only [J, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact P.size.size

def pitch (_P : PressThin R T k l δ n) (t : ℝ) (i : Fin (count δ n)) :=
  (5.5-l)*n + 3*(i.val * step δ n) + t

lemma narrow (ht : |t| ≤ n/8) (i) :
    (5-l)*n + step δ n ≤ P.pitch t i ∧ P.pitch t i ≤ (6-l)*n - step δ n := by
  have a : (i.val : ℝ) + 1 ≤ count δ n := by exact_mod_cast i.isLt
  have b := mul_le_mul_of_nonneg_right a P.size.pos.le
  rw [P.size.span] at b
  have c : 0 ≤ (i.val : ℝ) * step δ n := mul_nonneg (Nat.cast_nonneg _) P.size.pos.le
  obtain ⟨ht,ht'⟩ := abs_le.mp ht
  unfold pitch
  constructor <;> linarith [P.size.pos]

def f (t : ℝ) (j : P.J) : Age R.G :=
  T • Skate.roll (P.pitch t j.1) (P.band.f j.2)

lemma tile (t) (j) : R.Tile (P.f t j) := Skate.tile (P.band.tile _) P.ssl _

lemma place {j z} (hz : P.f t j z ≠ 0) :
    |z.1.toAdd + -P.pitch t j.1| ≤ step δ n := by
  rw [add_comm]
  exact P.band.pitch _ _ (Skate.roll_ne hz)

lemma sep (t) (i j) (h : (i : Fin (count δ n)) < j) :
    P.pitch t i + 3*step δ n ≤ P.pitch t j := by
  have a : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
  have b := mul_le_mul_of_nonneg_right a P.size.pos.le
  unfold pitch
  linarith

lemma disjoint (t) (i j) (hne : i ≠ j) (z) : P.f t i z = 0 ∨ P.f t j z = 0 := by
  by_contra! h
  obtain ⟨a,b⟩ := abs_le.mp (P.place h.1)
  obtain ⟨c,d⟩ := abs_le.mp (P.place h.2)
  rcases lt_trichotomy i.1 j.1 with hlt|he|hgt
  · linarith [P.sep t _ _ hlt, P.size.pos]
  · have ci := Skate.roll_ne h.1
    rw [he] at ci
    have ne : i.2 ≠ j.2 := fun e => hne (Prod.ext he e)
    exact Skate.roll_ne h.2 ((P.band.disjoint _ _ ne _).resolve_left ci)
  · linarith [P.sep t _ _ hgt, P.size.pos]

def F (t : ℝ) := ∑ j, P.f t j

lemma shift (t) : P.F t = Skate.roll t (P.F 0) := by
  rw [F,F,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [f,f,map_smul,Skate.roll_add]
  simp only [pitch, add_zero]

lemma scalar (t) : (P.F t).Scalar := by
  rw [F, Fintype.sum_prod_type]
  simp only [f, ← Finset.smul_sum, ← map_sum]
  intro z
  simp only [Age.smul_apply, Age.sum_apply]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by
    simpa only [one_smul] using Skate.scalar P.band.scalar 1 (P.pitch t i) z)

lemma volume (t) : V (P.F t) = T/100*n := by
  rw [F, map_sum, Fintype.sum_prod_type]
  simp only [f, Skate.slot, ← Finset.mul_sum, P.band.volume,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [P.size.span]
  ring

variable (ht : |t| ≤ n/8)
include ht

lemma range {j z} (hz : P.f t j z ≠ 0) :
    1 ≤ D l n * rt z ∧ rt z ≤ R₀ l n := by
  obtain ⟨a,b⟩ := P.narrow ht j.1
  obtain ⟨c,d⟩ := abs_le.mp (P.place hz)
  unfold rt D R₀
  rw [← Real.exp_add, Real.one_le_exp_iff, Real.exp_le_exp]
  constructor <;> linarith

lemma cell (s : Finset P.J) : Cell R (D l n) (price T P.K l δ n)
    (∑ j ∈ s, P.f t j) := by
  have T0 := P.ssl
  have := P.nn
  have := P.size.pos
  have d : 0 < D l n := Real.exp_pos _
  have c : 0 ≤ cost T P.K l δ n := by unfold cost; positivity
  refine Cell.pack (fun j => ?_) c (mul_le_mul_of_nonneg_right P.card c) s
  refine ⟨(P.tile t j).nonneg, fun _ hz => (P.range ht hz).1,
    (P.tile t j).test, fun z => ?_⟩
  have vp : 0 < vol (-P.pitch t j.1) := vol_pos _
  rw [f, Skate.cost (P.band.tile _), abs_mul, abs_of_nonneg (by positivity)]
  unfold cost
  gcongr
  · unfold vol D
    exact Real.exp_le_exp.mpr (by linarith [(P.narrow ht j.1).1])
  · exact P.band.cost ..

lemma tax {z} (hz : rt z ≤ R₀ l n) (s : Finset P.J) :
    |R.M.r (∑ j ∈ s, P.f t j) z| ≤ Real.exp (2*n) := by
  have vm : V (∑ j ∈ s, P.f t j) ≤ T/100*n := by
    rw [← P.volume t, F]
    exact V_mono (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => (P.tile t j).nonneg))
  exact ((P.cell ht s).tax vm hz).trans P.size.tax

lemma reel : ∃ A : Reel R l δ T (T/100) n, A.F = Skate.roll t (P.F 0) := by
  classical
  have c := count_pos δ (lt_of_lt_of_le zero_lt_one P.size.length)
  have : Nonempty (Fin (count δ n)) := ⟨⟨_,c⟩⟩
  refine ⟨⟨P.J, P.card, P.f t, P.tile t, P.disjoint t, P.F t, rfl,
    fun j => -P.pitch t j.1, ?_, fun _ => Skate.color (P.band.color _) T _,
    fun _ _ hz => (P.place hz).trans P.size.fine, ?_, ?_, ?_, P.volume t⟩, P.shift t⟩
  · intro j
    obtain ⟨a,b⟩ := P.narrow ht j.1
    constructor <;> linarith [P.size.pos]
  · intro j z
    rw [f, Skate.thick]
    exact mul_le_of_le_one_right P.ssl (P.band.thick _ _)
  · intro j z hz
    have tx := P.tax ht (P.range ht hz).2
    refine ⟨by simpa using tx {j}, tx _, ?_⟩
    rw [F, ← Finset.sum_erase_add _ _ (Finset.mem_univ j), add_sub_cancel_right]
    exact tx _
  · exact (P.cell ht Finset.univ).mass.trans
      (show D l n ^ 2 * V (P.F t) ≤ _ by rw [P.volume]; exact P.size.mass)

omit ht in
lemma norm (hk : 0 ≤ k) : ‖R.M.vec (P.F 0)‖ ≤ Real.exp (k*n) := by
  have np : 0 < n := by linarith [P.size.length]
  have e : ‖R.M.vec (P.F 0)‖^2 ≤ Real.exp (k*n) :=
    (P.cell (show |(0:ℝ)| ≤ n/8 by rw [abs_zero]; positivity) Finset.univ).energy.trans
      (show D l n * price T P.K l δ n * V (P.F 0) ≤ _ by
        rw [P.volume]; exact P.size.energy)
  have ge : 1 ≤ Real.exp (k*n) := Real.one_le_exp_iff.mpr (by positivity)
  nlinarith

end PressThin

public lemma reel_interval (R : Spectrum ι) {T k l δ : ℝ} (hT : 0 ≤ T)
    (hk : 0 ≤ k) (hle : l ≤ k) (hd : 0 < δ) (tiny : δ ≤ 1/100) :
    ∀ᶠ n : ℝ in atTop, ∃ F : Age R.G, F.Scalar ∧ ‖R.M.vec F‖ ≤ Real.exp (k*n) ∧
      ∀ t : ℝ, |t| ≤ n/8 → ∃ A : Reel R l δ T (T/100) n, A.F = Skate.roll t F := by
  obtain ⟨K,hK,b⟩ := Coat.band R
  filter_upwards [sizes (Fintype.card R.Color) T K hle hd tiny] with n H
  obtain ⟨band⟩ := b _ H.pos H.small
  let P : PressThin R T k l δ n := ⟨K,hK,hT,H,band⟩
  exact ⟨_, P.scalar 0, P.norm hk, fun _ ht => P.reel ht⟩

end OAI.NumberTheory.Langlands.BlochKato.SR
