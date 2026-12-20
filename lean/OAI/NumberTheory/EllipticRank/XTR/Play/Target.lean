module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Walk
public import OAI.NumberTheory.EllipticRank.XTR.Play.Round

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

open Gain Finset

/-- Scaling per unit of temperature. -/
def launch (f : Fuel) : Gain :=
  ⟨hsqrt (hlog 2 / (f.val * J)),by trop,by trop [hlog_two]⟩

@[scoped trop_trigger Gain.val] theorem launch_gain (f) :
    J * f.val * (launch f).val^2 = hlog 2 ∧
    accuracy.Mod (J * (launch f).val^2) ∧
    accuracy.Mod (launch f).val := by
  dsimp [launch]; xtrop [hlog_two]

/-- Per-unit gain for quantized coefficients. -/
def jump (f : Fuel) : Gain :=
  ⟨(launch f).val / δ, by trop, by trop⟩

@[scoped trop_trigger Gain.val] theorem jump_gain (f) : (jump f).val = (launch f).val / δ := rfl

variable {I : NSA.Obj.{0}}

private theorem repeat_sum {m n : ℕ} {A : Type} [Fintype A]
    (e : Fin m × A ↪ Fin n) (v : A → ℤ) (c : ℝ) :
    ∑ i, (c * ((Function.extend e (fun t => v t.2) (fun _ => 0)) i : ℤ)) ^ 2 =
      m * ∑ j, (c*(v j : ℝ))^2 := by
  rw [←sum_subset (subset_univ (univ.map e)),sum_map]
  · simp [e.injective.extend_apply,Fintype.sum_prod_type]
  · intro i _ h
    simp at h
    rw [Function.extend_apply']
    · simp
    · rintro ⟨⟨j,a⟩,k⟩; exact h j a k

/-- Walk variance == target sigma squared (on grid). -/
theorem stamp_total [fin : HFinite I] (f : Fuel) (e : Seats I) (v w : IV I) :
    lineVar f.val (jump f).val (stamp e (changeBy v w)) 0 =
      sigma (point v) (point w) ^ 2 := by
  rw [jump_gain]
  have k := (launch_gain f).1
  generalize (launch f).val = c at *
  generalize f.val = r at *
  standardize with k fin
  let := Fintype.ofFinite I
  rw [Real.sq_sqrt (by positivity),tsum_fintype]
  simp only [Nat.zero_le,ite_true]
  push_cast at k
  rw [repeat_sum e (fun i => v i - w i),← k]
  simp only [mul_sum]
  apply sum_congr rfl; intro i _
  push_cast; ring

/-- Walk for difference of temperatures. -/
theorem Seating.walk [HFinite I] {e : Seats I} (h : Seating e) (f : Fuel) {v w : Temp I}
    (mv : ∀ i, accuracy.Mod (v i)) (mw : ∀ i, accuracy.Mod (w i)) :
    Walk f (jump f) (stamp e (changeBy (quant v) (quant w)))
      (spanN I) (sigma (point (quant v)) (point (quant w))) := by
  have V (i) : accuracy.Mod (point (quant v) i) := by trop only [mv i,point_near mv i]
  have W (i) : accuracy.Mod (point (quant w) i) := by trop only [mw i,point_near mw i]
  refine ⟨stamp_change_valid e v w,h.le,h.span,h.short _,?_,stamp_total ..,
    Sigma.nn .., Sigma.mild h.size V W⟩
  intro b
  rw [stepGain_val _ (stamp_change_valid _ _ _ _)]
  rcases bank_cases e b with ⟨j,i,rfl⟩|k
  · rw [stamp_hit,show isnd (ipair j i) = i by simp,change_apply,hintCast_sub]
    specialize V i; specialize W i; rw [point_apply] at V W
    xtrop only [V,W]
  · rw [stamp_miss _ _ _ k]; push_cast; trop

end OAI.NumberTheory.RankCircuits.XTR.Player
