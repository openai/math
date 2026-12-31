module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Stick
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Light

/-!
# Many raises from sector jumps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open Real

variable {p : ℕ} [Fact p.Prime]

variable {A S D : Type} [Zero A] [One A] [CommRing S] [Ring D]
  {ρ : S →+* D} {T : Tile} (d : Stick A ρ T)

/-- Use the jump law on many thin phase windows to obtain simultaneous
power lifts for all probes, on an arbitrary mask satisfying the
specified sector condition. Values `x i` already include powering at
cost P (the jump has frequency amount in P times the speed range). -/
lemma raises_via_slabs {P : ℝ} {k : ℕ} (hk : 0 < k) (hw : 4 * T.w * p ≤ P)
    (ht : T.w + k * (2*P) ≤ aperture T.x)
    (f : Light p →+* S)
    (U : Sector p)
    {m : S} (hm : m*m = m) (hfm : f U.ind * m = m)
    {I : Type} (c : I → A) (x : I → S)
    (jump : ∀ {V : Sector p}, V ≤ U →
      ∀ {a b : ℝ}, 4*T.w ≤ a → a ≤ b → (∀ r ∈ V, P*r.h ∈ Set.Icc a b) →
      ∀ i l t l' t', FitsMark T.x l t → FitsMark T.x l' t' →
        l' < l+a → l+t+b < l'+t' → t' ≤ 3*T.w/2 →
        d.read (c i) * d.pen T.x (.put l' t') * d.clip l t * ρ (f V.ind) =
          ρ (x i) * d.read (c i) * d.clip l t * ρ (f V.ind)) :
    d.Raises m c x k := by
  have w := T.pos
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hP : 0 < P := lt_of_lt_of_le (by positivity) hw
  -- Leave strict margin r.
  let r := T.w / (6*k)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨s,-,mesh⟩ := Slab.exists_mesh p (div_pos hr hP)
  let K : GField := Classical.ofNonempty
  let V (j : Slab p K s) := j.tile ⊓ U
  apply Stick.Raises.sum (fun j => f (V j).ind * m)
  · simp only [V, Sector.ind_inf, ← Finset.sum_mul, ← map_sum, Slab.sum_ind, one_mul]
    exact hfm
  · intro j
    rw [mul_left_comm, hm]
  intro j
  let a := P * exp (-j.hi)
  let b := P * exp (-j.lo)
  have low : 4 * T.w ≤ a := calc
    _ ≤ P/p := (le_div_iff₀ hp).mpr hw
    _ ≤ a := by
      rw [div_eq_mul_inv, ← exp_log hp, ← exp_neg]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg j.hi_le)) hP.le
  have ab : a ≤ b := mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg j.lo_lt_hi.le)) hP.le
  have high : b ≤ P := mul_le_of_le_one_right hP.le
    (exp_le_one_iff.mpr (neg_nonpos.mpr j.lo_nonneg))
  have gap : b-a ≤ r := by
    rw [show b-a = P * (exp (-j.lo) - exp (-j.hi)) from (mul_sub ..).symm]
    exact (le_div_iff₀' hP).mp
      (j.speed_gap.trans (mesh s (Finset.Subset.refl _) K j))
  have rk : r * (6*k) = T.w := div_mul_cancel₀ _ (by positivity)
  have tiny : r ≤ T.w := by
    have : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    linarith only [rk, hr, mul_le_mul_of_nonneg_left this hr.le]
  have id : (f (V j).ind * m) * (f (V j).ind * m) = f (V j).ind * m := by
    rw [mul_mul_mul_comm, hm, ← map_mul, Sector.ind_mul_self]
  have nk : 0 ≤ (k : ℝ) := by positivity
  apply d.raises_of_jump id c x k (L := a-r) (H := b+r)
  · linarith only [low, w, tiny]
  · linarith only [ab, hr]
  · linarith only [mul_le_mul_of_nonneg_left gap nk, rk]
  · apply le_trans _ ht
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (by linarith only [low, ab, high, tiny, w]) nk)
  intro i l t l' t' e e' hl hu ht'
  have phase (z) (hz : z ∈ V j) : P*z.h ∈ Set.Icc a b := by
    obtain ⟨g,h⟩ := j.speed_mem hz.1
    exact ⟨mul_le_mul_of_nonneg_left g.le hP.le, mul_le_mul_of_nonneg_left h hP.le⟩
  rw [map_mul, ← mul_assoc, ← mul_assoc _ _ (ρ m)]
  rw [jump (V := V j) inf_le_right low ab phase i _ _ _ _ e e'
    (by linarith only [hl,hr]) (by linarith only [hu,hr]) ht']

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
