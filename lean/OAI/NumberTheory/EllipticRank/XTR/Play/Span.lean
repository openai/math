module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Numbers

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Gain Tally

theorem gain_step {n : ℕˢ} (pos : 0 < n) (le : n ≤ N)
    (f : ℕˢ → G.R) (l : Legal f := by legal) :
    ∃ i : Bank, hval i < n ∧
      f n - f 0 ≤ G.res n * (f (hval i+1) - f (hval i)) := by
  have : G.Small (HFin n) := Scale.small_hFin (by xtrop +cash)
  have : Nonempty (HFin n) := by standardize with pos; exact Fin.pos_iff_nonempty.mp pos
  obtain ⟨i,k⟩ := Legal.exists_max (f:=fun i : HFin n => f (hval i+1) - f (hval i)) (by legal)
  obtain ⟨b,e⟩ : ∃ b : Bank, hval b = hval i := by
    standardize with le
    exact ⟨⟨i,by omega⟩,rfl⟩
  refine ⟨b,by rw [e]; standardize; omega,?_⟩
  rw [e, ← Legal.sum_step l]
  refine le_trans (b:=Scale.sum (fun _ : HFin n => f (hval i+1) - f (hval i))) ?_ ?_
  · focus_sum; exact k
  · rw [Scale.sum_const,hcard_hFin]

/-- Telescope through accuracy for walks of length
moderate-factor-times J, if differences tiny even times J. -/
theorem tiny_span {n : ℕˢ} (le : n ≤ N) (m : (n : ℝˢ) ≼ₐ[accuracy.v] J)
    (f : ℕˢ → G.R) (l : Legal f)
    (step : ∀ i : Bank, hval i < n →
      G.res J * (f (hval i+1) - f (hval i)) ≺ₐ[aim G] 1) :
    f n =ₐ[aim G] f 0 := by
  rcases (show 0 ≤ n by standardize; omega).eq_or_lt with e|pos
  · rw [←e]; trop
  obtain ⟨i,a,u⟩ := gain_step pos le f
  obtain ⟨k,b,v⟩ := gain_step pos le (-f)
  simp only [Pi.neg_apply,neg_sub_neg] at v
  have nm : G.res n ≼ₐ[aim G] G.res J := by xrtrop only [m]
  xtrop only [u,v,step i a,step k b,nm]

theorem mask_avg {n : ℕˢ} (le : n ≤ N) :
    ravg (fun i : Bank => if hval i < n then (1:G.R) else 0) =
      pool.cash G * G.res n := by
  rw [Deck.bank_avg _ (by legal)]; congr 1
  let f (i : Bank) : ℝˢ := if hval i < n then 1 else 0
  rw [show (fun i => _ ) = (fun i => G.res (f i)) by
    funext i; unfold f; split <;> rtrop,
    Scale.sum_res (by unfold f; legal) (by intro i; unfold f; split <;> trop)]
  congr 1
  unfold f
  standardize with le
  rw [FMeasure.eval_count]
  rename_i k
  convert show (∑ i : Fin k, if i.val < n then (1:ℝ) else 0) = n from by
    simp [Fin.card_filter_val_lt,min_eq_right le]

/-- An atom at the head of an almost constant tail
can be replaced by whole-bank average when prefix portion negligible. -/
theorem prefix_avg {f : Bank → G.R} (lf : Legal f)
    (m : ∀ i, f i ≼ₐ[jGoal G] 1)
    (i : Bank) (p : (hval i : ℝˢ) ≼ₐ[Q 505000000] 1)
    (eq : ∀ k, hval i ≤ hval k → f i =ₐ[jGoal G] f k) :
    f i =ₐ[jGoal G] ravg f := by
  obtain ⟨u,max⟩ := Legal.exists_max (f:=fun j => |f j - f i|) (by legal)
  let w (j : Bank) : G.R := if hval j < hval i then 1 else 0
  have a : ravg f - f i ≤ₐ[jGoal G] |f u - f i| * ravg w := by
    unfold w; focus_sum
    intro k
    rcases lt_or_ge (hval k) (hval i) with h|h
    · rw [ite_eq_left h]; trop only [max k]
    · rw [ite_eq_right h.not_gt]; trop only [eq k h]
  have b : f i - ravg f ≤ₐ[jGoal G] |f u - f i| * ravg w := by
    unfold w; focus_sum
    intro k
    rcases lt_or_ge (hval k) (hval i) with h|h
    · rw [ite_eq_left h]; trop only [max k]
    · rw [ite_eq_right h.not_gt]; trop only [eq k h]
  have c : ravg w ≺ₐ[jGoal G] 1 := by
    unfold w; rw [mask_avg (by standardize; omega)]
    xrtrop only [p]
  trop only [a,b,c,m u,m i]

end OAI.NumberTheory.RankCircuits.XTR.Player
