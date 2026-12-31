module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Globe
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Lever

/-! # The scale operation in Globe

Cost bookkeeping for Lever (via unary composition).
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Filter

namespace Globe

variable (G : Globe)

/-- Integral lever. -/
def lever (a : ℝ) (L : ℕ) : G.S := Lever.build G.op a L

/-- Archimedean charge coefficient. -/
def leverFee (a : ℝ) (L : ℕ) : ℝ :=
  (3 * G.rate 1 + G.rate (2 ^ L)) * aperture (Lever.x a)

theorem leverFee_nonneg (a : ℝ) (L : ℕ) : 0 ≤ G.leverFee a L :=
  mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (G.penRates.nonneg _))
    (G.penRates.nonneg _)) (aperture_pos _).le

/-- Words on one marker, outermost command first. -/
def say (x : ℕ) (w : List (Nib Intpt)) : G.S := (w.map (G.op x)).prod

def cost (x : ℕ) (w : List (Nib Intpt)) : ℝ := (w.map (G.charge x)).sum

theorem say_cons (x n w) : G.say x (n :: w) = G.op x n * G.say x w := by simp [say]
theorem cost_cons (x n w) : G.cost x (n :: w) = G.charge x n + G.cost x w := by simp [cost]

theorem cost_nonneg (x w) : 0 ≤ G.cost x w := by
  induction w with
  | nil => exact le_rfl
  | cons n w ih =>
    rw [cost_cons]
    exact add_nonneg (G.charge_nonneg _ _) ih

theorem pays_say (x w) : G.pays (G.say x w) (G.cost x w • Pin.H) := by
  induction w with
  | nil => simpa only [say,cost,List.map_nil,List.prod_nil,List.sum_nil,zero_smul] using G.pays_one
  | cons n w ih =>
    rw [cost_cons,say_cons,add_smul]
    exact G.pays_mul (G.pays_op x n) ih

open Lever (w tile lo span x)

/-- One word. -/
def script (a : ℝ) (L i : ℕ) (t : ℝ) : List (Nib Intpt) :=
  [.put ((tile a).lo i) (w a), .read 0 (w a), .read (2^L) (w a),
   .put (lo a) (span a), .read 1 (w a), .read 0 t]

theorem lever_eq (a : ℝ) (L : ℕ) : G.lever a L =
    ∑ i ∈ Finset.range 20,
      (G.say (x a) (script a L i ((tile a).hi i)) -
       G.say (x a) (script a L i ((tile a).lo i))) := by
  unfold lever Lever.build Tile.repeatOp
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Tile.recv,Tile.clip, Tile.send,Tile.e,say,script,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_sub,mul_assoc,mul_one]
  rfl

theorem cost_script (a : ℝ) (L i : ℕ) (t : ℝ) :
    G.cost (x a) (script a L i t) = G.leverFee a L := by
  simp only [cost,script,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    charge,Nib.center,G.penRates.zero,leverFee]
  ring

theorem pays_lever (a : ℝ) (L : ℕ) :
    G.pays (G.lever a L) (G.leverFee a L • Pin.H) := by
  rw [G.lever_eq]
  refine G.pays_sum _ _ fun i _ => G.pays_sub ?_ ?_
  · simpa only [G.cost_script] using G.pays_say (x a) (script a L i ((tile a).hi i))
  · simpa only [G.cost_script] using G.pays_say (x a) (script a L i ((tile a).lo i))

private theorem dyadic : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, G.rate (2 ^ L) ≤ C * (L+1) := by
  obtain ⟨C,hc,h⟩ := G.penRates.growth
  obtain ⟨N,hn⟩ := Filter.eventually_atTop.mp (h 0)
  let D := ∑ i ∈ Finset.range N, G.rate (2 ^ i)
  have hd : 0 ≤ D := Finset.sum_nonneg (fun _ _ => G.penRates.nonneg _)
  have hp : 0 < C * Real.log 2 := mul_pos hc (Real.log_pos (by norm_num))
  refine ⟨D + C * Real.log 2, add_pos_of_nonneg_of_pos hd hp, fun L => ?_⟩
  by_cases hL : L < N
  · have h1 : G.rate (2 ^ L) ≤ D :=
      Finset.single_le_sum (fun i _ => G.penRates.nonneg (2 ^ i)) (Finset.mem_range.mpr hL)
    exact h1.trans ((le_add_of_nonneg_right hp.le).trans
      (le_mul_of_one_le_right (add_nonneg hd hp.le) (by simp)))
  · have h1 := hn (2 ^ L) ((le_of_not_gt hL).trans (Nat.lt_two_pow_self).le)
    rw [zero_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat, Real.log_pow] at h1
    rw [mul_comm (L : ℝ) _,← mul_assoc] at h1
    exact h1.trans (mul_le_mul (le_add_of_nonneg_left hd) (le_add_of_nonneg_right zero_le_one)
      (Nat.cast_nonneg _) (add_nonneg hd hp.le))

theorem leverFee_growth :
    ∃ C : ℝ, 0 < C ∧ ∀ a, 0 < a → ∀ L, G.leverFee a L ≤ C * a * (L+1) := by
  obtain ⟨C,hc,h⟩ := G.dyadic
  have hr : 0 ≤ 3 * G.rate 1 := mul_nonneg (by norm_num) (G.penRates.nonneg _)
  refine ⟨(21/10) * (3 * G.rate 1 + C),
    mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hr hc),fun a ha L => ?_⟩
  have hb : 3 * G.rate 1 + G.rate (2 ^ L) ≤ (3 * G.rate 1 + C) * (L+1) := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right hr (by simp)) (h L)
  exact (mul_le_mul hb (Lever.aperture_bound ha).2
    (aperture_pos _).le (mul_nonneg (add_nonneg hr hc.le) (by positivity))).trans_eq (by ring)

end Globe

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
