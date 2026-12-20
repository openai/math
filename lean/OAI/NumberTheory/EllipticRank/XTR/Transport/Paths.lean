module
public import OAI.NumberTheory.EllipticRank.XTR.BaseSpec

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

open ScaleSeq

abbrev shelf := Scale.of (Cloud 685000000) (Cloud_below (by decide))
@[trop_trigger Scale.v] theorem shelf_cmp :
    shelf.Mod (Cloud 685000000) ∧ (shelf.v ≼ₐ[Cloud 685000000] 1) :=
  (Scale.v_of _ _).symm

@[internal] def Script (K : NSA.Obj.{0}) (n : ℕˢ) : NSA.Obj := ★(Fin n → K)
namespace Script

variable {K : NSA.Obj.{0}} {n : ℕˢ} (k : K)

instance [h : HFinite K] : HFinite (Script K n) := by standardize with h; infer_instance

@[internal] def constant : Script K n := ★(fun _ => k)
@[internal] def keep (t : ℕˢ) (w : Script K n) : Script K n :=
  ★(fun i => if i.val < t then w i else k)
@[internal] def read (t : ℕˢ) (w : Script K n) : K :=
  ★(if h : t < n then w ⟨t,h⟩ else k)

theorem extend (w : Script K n) {t} (h : t < n) (j : K) :
    ∃ u, keep k t (keep k (t+1) u) = keep k t w ∧ read k t (keep k (t+1) u) = j := by
  standardize with h
  refine ⟨fun i => if i.val = t then j else w i, ?_, by simp [h]⟩
  funext i
  by_cases a : i.val < t
  · simp [a,a.ne, show i.val < t+1 by omega]
  · simp [a]

theorem script_bound [h : HFinite K] {u v : ℝˢ}
    (c : (hcard K : ℝˢ) ≤ hexp u) (b : n * u ≤ v) :
    0 ≤ (hcard (Script K n) : ℝˢ) ∧ (hcard (Script K n) : ℝˢ) ≤ hexp v := by
  standardize with h c b
  simp
  refine le_trans ?_ (Real.exp_le_exp.mpr b)
  rw [Real.exp_nat_mul]
  rw [Nat.card_fun]
  simp
  gcongr

theorem fit [shelf.Small K] : Testable (Script K iterCap) := by
  have := shelf.small_hFinite K
  rw [testable_iff_card]
  have c : (hcard K : ℝˢ) ≤ Cloud 680000000 := by trop [shelf.small_mod K,shelf_cmp]
  have b : (iterCap : ℝˢ) * Slack 680000000 ≤ Slack 600000000 := by unfold iterCap; trop
  have r : 0 ≤ (hcard (Script K iterCap) : ℝˢ) ∧
      (hcard (Script K iterCap) : ℝˢ) ≤ Cloud 600000000 := script_bound c b
  trop

end Script
end OAI.NumberTheory.RankCircuits.XTR.Vertical
