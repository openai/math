module
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
open Growth

variable {G : Scale}

lemma Scale.exists_res_nat_gt (x : G.R) : ∃ n : ℕˢ, G.Mod n ∧ x < G.res n := by
  let y : ℝˢ := max x.val 0 + 1
  have yp : 0 ≤ y := add_nonneg (le_max_right ..) zero_le_one
  obtain ⟨n,h,g⟩ : ∃ n : ℕˢ, y ≤ n ∧ (n : ℝˢ) ≤ y + 1 := by
    standardize with yp; exact ⟨_,Nat.le_ceil _, (Nat.ceil_lt_add_one yp).le⟩
  have k : (x+1).val ≤ (n : ℝˢ) := (add_le_add_left (le_max_left ..) _).trans h
  unfold y at yp h g
  exact ⟨n,by trop,lt_of_lt_of_le (lt_add_one x) (by rtrop)⟩

/-- A bounded legal sequence, each step drifting by at least d,
forces d nonpositive. -/
lemma Legal.drift_nonpos {f : ℕˢ → G.R} {B d : G.R}
    (l : Legal f) (b : ∀ n, f n ≤ B) (s : ∀ n, d ≤ f (n+1) - f n) : d ≤ 0 := by
  by_contra! p
  obtain ⟨n,m,h⟩ := Scale.exists_res_nat_gt ((B - f 0) / d)
  have := Scale.small_hFin m

  apply not_lt_of_ge _ ((div_lt_iff₀ p).mp h)
  calc
    _ = Scale.sum (fun _ : HFin n => d) := by
      rw [Scale.sum_const, show hcard (HFin n) = n by standardize; simp]
    _ ≤ f n - f 0 := by
      rw [← l.sum_step]
      exact Scale.sum_mono (I := HFin n) (by legal) (by legal) (fun _ => s _)
    _ ≤ B - f 0 := by gcongr; exact b _

lemma Legal.drift_eq_zero {f : ℕˢ → G.R} {B d : G.R}
    (l : Legal f) (b : ∀ n, |f n| ≤ B) (s : ∀ n, f (n+1) - f n = d) : d = 0 := by
  apply le_antisymm
  · exact l.drift_nonpos (fun n => le_trans (le_abs_self _) (b n)) (fun n => (s n).ge)
  · exact neg_nonpos.mp <| Legal.drift_nonpos (f := fun n => -f n) (by legal)
      (fun n => le_trans (neg_le_abs _) (b n)) (fun n => by rw [← s n]; exact le_of_eq (by ring))

private lemma rotation {x t : ℝˢ} (x0 : 0 ≤ x) (xt : x ≤ t) :
    ∃ r : ℕˢ ⟶ᵢ ℝˢ, (∀ n, 0 ≤ r n ∧ r n ≤ t) ∧
      ∀ n, (r n + x = r (n+1) ∨ r n + x = t + r (n+1)) := by
  standardize with x0 xt
  let r : ℕ → ℝ := Nat.rec 0 (fun _ z => if z+x ≤ t then z+x else z+x-t)
  have e (n) : r (n+1) = if r n + x ≤ t then r n + x else r n + x - t := rfl
  refine ⟨r,fun n => ?_,fun n => ?_⟩
  · induction n with
    | zero => exact ⟨le_rfl, x0.trans xt⟩
    | succ n ih => rw [e]; split_ifs <;> constructor <;> linarith
  · change r n + x = r (n+1) ∨ r n + x = t + r (n+1)
    rw [e]; split_ifs
    · exact .inl rfl
    · exact .inr (by ring)

/-- Cross-multiplied linearity on a moderate interval. -/
lemma Legal.linearOn {f : ℝˢ → G.R} (l : Legal f) {t : ℝˢ} (mt : G.Mod t)
    {B : G.R} (b : ∀ y, 0 ≤ y → y ≤ t → |f y| ≤ B)
    (add : ∀ x y, 0 ≤ x → 0 ≤ y → x+y ≤ t → f (x+y) = f x + f y)
    {x} (x0 : 0 ≤ x) (xt : x ≤ t) :
    f x * G.res t = f t * G.res x := by
  let d : ℝˢ → G.R := fun y => f y * G.res t - f t * G.res y

  have a (y z) (p : 0 ≤ y) (q : 0 ≤ z) (h : y+z ≤ t) : d (y+z) = d y + d z := by
    unfold d
    rw [add _ _ p q h,Scale.res_add (by trop) (by trop)]
    ring
  obtain ⟨r,h,s⟩ := rotation x0 xt
  have l' : Legal (fun n => d (r n)) := by
    have : Legal (fun n => G.res (r n)) := Scale.legal_res_of_mod (by legal)
      (fun n => by trop [h n])
    unfold d; legal
  apply sub_eq_zero.mp
  change d x = 0
  refine l'.drift_eq_zero (B := B * G.res t + |f t| * G.res t) ?_ ?_
  · intro n
    apply le_trans (abs_sub ..)
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ G.res t by rtrop)]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (b _ (h n).1 (h n).2) (by rtrop))
      (mul_le_mul_of_nonneg_left (by rtrop [h n]) (abs_nonneg _))
  · intro n
    rcases s n with e|e
    · rw [← e,a _ _ (h n).1 x0 (e.le.trans (h _).2)]
      ring
    · have dz : d t = 0 := sub_self _
      have p := a (r n) (t-r n) (h n).1 (sub_nonneg.mpr (h n).2) (by linarith)
      rw [add_sub_cancel, dz] at p
      have e' : t-r n + r (n+1) = x := by linarith
      have q := a _ _ (sub_nonneg.mpr (h n).2) (h (n+1)).1 (e'.le.trans xt)
      rw [e'] at q
      linear_combination p - q

end OAI.NumberTheory.RankCircuits.NSA
