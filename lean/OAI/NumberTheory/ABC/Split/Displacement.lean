module

public import OAI.NumberTheory.ABC.Split.Rect
public import OAI.NumberTheory.ABC.Split.Taylor

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Split

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} {K σ : Type*} [CommRing K]

def P (p s : ℕ) : ℝ := (p : ℝ) ^ (s-1)

theorem P_nonneg : 0 ≤ P p s := pow_nonneg (Nat.cast_nonneg _) _

theorem P_pos [Fact p.Prime] : 0 < P p s :=
  pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _

def basePow (p s : ℕ) [NeZero s] (i : σ) : WP σ s K :=
  X (i, 0) ^ (p ^ (s-1))

def displacement (p s : ℕ) [NeZero s] (k : σ →₀ ℕ) : Mixed σ s K :=
  disp (basePow p s) k

theorem homog_basePow [NeZero s] (i : σ) :
    Homog (wt p) (P p s) (basePow p s i : WP σ s K) := by
  simpa only [Nat.cast_pow, mul_one, P, basePow] using
    (Homog.X (w := wt p) (R := K) (i := (i, (0 : Fin s))) (d := 1) (by simp [wt])).pow
      (p ^ (s-1))

theorem degree_displacement [NeZero s] (k : σ →₀ ℕ) :
    WittDeg p (P p s * k.degree) (displacement p s k : Mixed σ s K) :=
  disp_induction _ _ (WittDeg p) WittDeg.one
    (fun i => (WittDeg.C (homog_basePow i).deg).sub ((WittDeg.X i).mono P_nonneg))
    WittDeg.mul k

variable [Fact p.Prime]

/-- Lower bound for joint weight (in terms after Witt shift). -/
def JointLow (z : σ → W p s K) (r : ℝ) (f : Mixed σ s K) : Prop :=
  ∀ m : σ →₀ ℕ, Low (wt p) (r - P p s * m.degree) (shift z (f.coeff m))

variable {z : σ → W p s K} {r r' : ℝ} {f g : Mixed σ s K}

theorem JointLow.sub (hf : JointLow z r f) (hg : JointLow z r g) :
    JointLow z r (f - g) := by
  intro m; rw [coeff_sub_apply, map_sub]; exact (hf m).sub (hg m)

theorem JointLow.mul (hf : JointLow z r f) (hg : JointLow z r' g) :
    JointLow z (r + r') (f * g) := by
  classical
  intro m
  rw [coeff_mul_apply, map_sum]
  apply Low.sum
  rintro ⟨k, l⟩ hkl
  obtain rfl : k + l = m := Finset.mem_antidiagonal.mp hkl
  rw [map_mul, map_add, Nat.cast_add, mul_add, add_sub_add_comm]
  exact (hf k).mul (hg l)

theorem JointLow.C {a : WP σ s K} (ha : Low (wt p) r (shift z a)) :
    JointLow z r (C a) := by
  classical
  intro m
  rw [coeff_C_apply]
  split
  · subst m; simpa using ha
  · rw [map_zero]; exact Low.zero

theorem JointLow.one : JointLow z 0 1 := by
  refine JointLow.C (a := 1) ?_
  rw [map_one]; exact Low.one le_rfl

theorem JointLow.X (i : σ) : JointLow z (P p s) (X i) := by
  classical
  intro m
  rw [coeff_X_apply]
  split
  · subst m
    rw [map_one]
    exact Low.one (by simp)
  · rw [map_zero]; exact Low.zero

theorem JointLow.rect (hf : JointLow z r f) {d : ℝ} {J : ℕ}
    (h : d + P p s * J < r) : Rect z d J f 0 := by
  intro m hm
  rw [coeff_zero_apply, Jet, sub_zero]
  exact (hf m).high (lt_sub_iff_add_lt.mpr <| lt_of_le_of_lt
    (by gcongr; exact P_nonneg) h)

variable [NeZero s]

/-- Center for ordinary variables corresponding to a Witt point. -/
def center (z : σ → W p s K) (i : σ) : K :=
  W.base (z i) ^ (p ^ (s-1))

variable [CharP K p]

theorem shift_basePow (z : σ → W p s K) (i : σ) :
    shift z (basePow p s i) = C (center z i) + basePow p s i := by
  unfold center basePow
  rw [map_pow, shift_X, ← W.base_apply, map_add, W.base_map, base_wx,
    add_pow_char_pow, map_pow]

theorem jointLow_atom (z : σ → W p s K) (i : σ) :
    JointLow z (P p s) (ordShift (center z) (C (basePow p s i) - X i)) := by
  rw [map_sub, ordShift_C, ordShift_X, ← sub_sub, ← map_sub]
  refine (JointLow.C ?_).sub (.X i)
  rw [map_sub, shift_basePow, shift_C, add_sub_cancel_left]
  exact (homog_basePow i).low

theorem jointLow_displacement (z : σ → W p s K) (k : σ →₀ ℕ) :
    JointLow z (P p s * k.degree) (ordShift (center z) (displacement p s k)) := by
  refine disp_induction _ _ (fun r f => JointLow z r (ordShift (center z) f))
    ?_ (jointLow_atom z) ?_ k
  · rw [map_one]
    exact JointLow.one
  · intro _ _ _ _ hf hg
    rw [map_mul]; exact hf.mul hg

/-- Powers of the displacement with total degree above `2J` vanish
on product jets. -/
theorem rect_displacement (z : σ → W p s K)
    {d : ℝ} {J : ℕ} (hd : d < P p s * (J + 1))
    {k : σ →₀ ℕ} (hk : 2 * J < k.degree) :
    Rect z d J (ordShift (center z) (displacement p s k)) 0 := by
  apply (jointLow_displacement z k).rect
  have kn : J + 1 + J ≤ k.degree := by omega
  calc
    _ < P p s * (J + 1) + P p s * J := by gcongr
    _ ≤ P p s * k.degree := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast kn) P_nonneg

end OAI.NumberTheory.ABC.Split
