module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Predict

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Gain

@[internal] def lineVar (r t : ℝˢ) (v : Weights) (j : ℕˢ) : ℝˢ :=
  ★(r * ∑ i, if j ≤ i.val then (t * (v i : ℝ))^2 else 0)

/-- Short active linear program scaled by gain g, targeting sd.
Coefficients valid; O(J) steps with scaled coefficients O(1/sqrt J),
allowing accuracy-moderate factors. -/
structure Walk (f : Fuel) (g : Gain) (v : Weights) (n : ℕˢ) (sd : ℝˢ) : Prop where
  valid : Valid v
  le : n ≤ N
  size : (n : ℝˢ) ≼ₐ[accuracy.v] J
  short (i) : n ≤ hval i → v i = 0
  small (i) : accuracy.Mod (J * (stepGain g (v i)).val^2)
  total : lineVar f.val g.val v 0 = sd^2
  nn : 0 ≤ sd
  bound : accuracy.Mod sd

/-- Heat sd for prefix j: remaining steps plus floor noise. -/
def blur (f : Fuel) (g : Gain) (v : Weights) (j : ℕˢ) :=
  hsqrt (lineVar f.val g.val v j + (δ⁻¹)^2)

@[legal] theorem legal_blur (f) : Legal (blur f) := by unfold blur; legal

theorem blur_sq (f g v j) :
    δ⁻¹ ≤ blur f g v j ∧ blur f g v j ^2 =
      lineVar f.val g.val v j + (δ⁻¹)^2 := by
  have : 0 ≤ lineVar f.val g.val v j := by
    have hp := f.pos
    standardize with hp
    apply mul_nonneg hp.le; apply Finset.sum_nonneg; intros; split <;> positivity
  unfold blur; xtrop

variable {f : Fuel} {g : Gain} {v : Weights} {n : ℕˢ} {sd : ℝˢ}

namespace Walk
variable (w : Walk f g v n sd)
include w

theorem soft (j) : accuracy.Mod (blur f g v j) := by
  have k : lineVar f.val g.val v j ≤ lineVar f.val g.val v 0 := by
    have hp := f.pos; standardize with hp
    gcongr
    simp; split <;> first | exact le_rfl | positivity
  trop [k,w.total,w.bound,blur_sq f g v j]

theorem first : blur f g v 0 =ₐ[accuracy.v] sd := by
  have k := blur_sq f g v 0
  rw [w.total] at k
  have : sd ≤ blur f g v 0 ∧ blur f g v 0 ≤ sd + δ⁻¹ := by
    constructor
    · apply le_of_sq_le_sq _ (by trop); trop
    · apply le_of_sq_le_sq _ (by trop [w.nn])
      nlinarith only [k,w.nn,mul_nonneg w.nn (show 0 ≤ δ⁻¹ by trop)]
  trop

theorem last : blur f g v n = δ⁻¹ := by
  have : lineVar f.val g.val v n = 0 := by
    have z := w.short; standardize with z
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero; intro i _; split
    · rw [z i (by assumption)]; simp
    · rfl
  unfold blur; rw [this,zero_add]
  xtrop

theorem step (i) :
    blur f g v (hval i+1)^2 + f.val * (stepGain g (v i)).val^2 = blur f g v (hval i)^2 := by
  rw [(blur_sq ..).2,(blur_sq ..).2,stepGain_val _ (w.valid i)]
  rw [mul_pow,sq_abs,←mul_pow]
  have :
      lineVar f.val g.val v (hval i) - lineVar f.val g.val v (hval i+1)
        = f.val * (g.val * v i)^2 := by
    standardize
    rw [← mul_sub,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · simp
    · intro j _ ne
      split_ifs <;> first | rw [sub_self] | omega
    · simp
  linarith

theorem index_mod (i) (lt : (hval i : ℕˢ) < n) :
    (hval (i : Bank) : ℝˢ) ≼ₐ[Q 505000000] 1 := by
  xrtrop +cash only [lt,w.size]

/-- Prefix energy moderate at J by step bounds and walking distance. -/
theorem mild {d : Deck E} (l : d.Late f) (s) {j} (le : j ≤ n) :
    (d.line g v s j).Mild (jGoal G) := by
  let P (k) := (d.line g v s k).chord 0
  have fold := l.plays.line g v s
  have z : P 0 ≺ₐ[peak G] 1 := by unfold P; trop only [fold.zero]
  suffices P j ≼ₐ[jGoal G] 1 by
    unfold P at this; trop only [this,Ray.d2_zero (d.line g v s j)]
  rcases (show 0 ≤ j by standardize; omega).eq_or_lt with e|pos
  · rw [←e]; rtrop only [z]
  obtain ⟨i,_,k⟩ := gain_step pos (le.trans w.le) P (by unfold P; legal)
  let A := d.line g v s (hval i)
  let U := d.cell g v s i
  let B := d.line g v s (hval i+1)
  have cell : U.Mild (jGoal G) := by
    unfold U Deck.cell Ray.Mild
    rw [Gain.energy]
    xrtrop only [w.small i,l.X_j (ipair live i) (turn s (v i))]
  have zip : (A + U).chord A ≼ₐ[jGoal G] 1 := by
    rw [Ray.plus_comm]
    have t := U.chord_zip 0 A
    rw [Ray.zero_plus] at t
    trop only [cell,t,U.d2_zero]
  have e : B ≈ᵣ[peak G] A + U := fold.step i
  have m : P (hval i+1) - P (hval i) ≼ₐ[jGoal G] 1 := by
    have near := B.chord_triangle (A+U) A
    have ba : B.chord A = A.chord B := by unfold Ray.chord; rw [Ray.d2_comm]
    change B.chord 0 - A.chord 0 ≼ₐ[_] 1
    rtrop only [near,zip,e,B.chord_triangle A 0,A.chord_triangle B 0,ba]
  xrtrop +cash only [m,k,z,le,w.size, show 0 ≤ P j by unfold P; trop]

end Walk
end OAI.NumberTheory.RankCircuits.XTR.Player
