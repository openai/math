module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Rank.Format
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# High finite differences along additive lines

We don't take p-adic logarithms of the characters; use finite differences
directly. The first ingredient is a simple Lipschitz estimate by p-powering.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Rank

open Filter Topology
open Nat (Primes)

open IsUltrametricDist Metric

variable {R : Type} [NormedCommRing R] [IsUltrametricDist R]

lemma rigid {x y : R} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have h₁ := norm_add_le_max (x - y) y
  rw [sub_add_cancel, max_eq_right h.le] at h₁
  refine le_antisymm h₁ ?_
  have h₂ := norm_add_le_max (y - x) x
  rw [sub_add_cancel, le_max_iff, norm_sub_rev y] at h₂
  exact h₂.resolve_left h.not_ge

variable (p : Primes)

abbrev q (p : Primes) : ℝ := ((p:ℕ):ℝ)⁻¹

lemma qp : 0 < q p := inv_pos.mpr (by exact_mod_cast p.2.pos)

lemma qs : q p < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast p.2.one_lt)

section

variable [NormedAlgebra ℚ_[p] R]

lemma power_size : ∀ᶠ x in 𝓝 (1 : R), ‖x^(p:ℕ) - 1‖ = q p * ‖x - 1‖ := by
  let g (x : R) := (∑ i ∈ Finset.range (p:ℕ), x^i) - ((p:ℕ):R)
  have hg : Continuous g := by unfold g; fun_prop
  have hv : ‖g 1‖ < q p := by simpa [g] using qp p
  filter_upwards [hg.norm.continuousAt.eventually (gt_mem_nhds hv)] with x hx
  by_cases e : x = 1
  · simp [e]
  have n : ‖((p:ℕ):R) * (x - 1)‖ = q p * ‖x - 1‖ := by
    simpa only [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Padic.norm_p] using
      norm_smul ((p:ℕ):ℚ_[p]) (x - 1)
  rw [← n]
  apply rigid
  rw [n, ← geom_sum_mul, ← sub_mul]
  refine (norm_mul_le ..).trans_lt ?_
  exact mul_lt_mul_of_pos_right hx (norm_pos_iff.mpr (sub_ne_zero.mpr e))

variable [CompleteSpace R]

lemma has_root : ∀ᶠ x in 𝓝 (1 : R),
    ∃ y : Rˣ, (y:R)^(p:ℕ) = x ∧ ‖x - 1‖ = q p * ‖(y:R) - 1‖ := by
  have g := hasStrictFDerivAt_pow (𝕜:=ℚ_[p]) (x:=(1:R)) (p:ℕ)
  have h : map (fun y : R => y^(p:ℕ)) (𝓝 1) = 𝓝 1 := by
    rw [g.map_nhds_eq_of_surj, one_pow]
    rw [LinearMap.range_eq_top]
    intro x
    use (((p:ℕ):ℚ_[p])⁻¹ • x)
    simpa [nsmul_eq_mul, Nat.cast_smul_eq_nsmul] using
      smul_inv_smul₀ (show ((p:ℕ):ℚ_[p]) ≠ 0 by exact_mod_cast p.2.ne_zero) x
  rw [← h, eventually_map]
  have hh := Units.isOpenEmbedding_val.map_nhds_eq (1:Rˣ)
  rw [Units.val_one] at hh
  rw [← hh, eventually_map]
  filter_upwards [Units.continuous_val.continuousAt (x:= (1:Rˣ)) |>.eventually (power_size p)]
    with y hy using ⟨y, rfl, hy⟩

end

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]

def Control (ε : ℝ) (f : Rˣ →* Fˣ) : Prop :=
  ∀ (n : ℕ) (x : Rˣ), ‖(x:R) - 1‖ ≤ ε * q p ^ n → ‖(f x : F) - 1‖ ≤ q p ^ n

structure Safe (R : Type) [NormedCommRing R] (ε : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1
  unit : ∀ x : R, ‖x - 1‖ ≤ ε → IsUnit x
  inv : ∀ x : Rˣ, ‖(x:R) - 1‖ ≤ ε → ‖(↑(x⁻¹):R)‖ ≤ 1

lemma choose_radius [NormOneClass R] [CompleteSpace R]
    [NormedAlgebra ℚ_[p] R] [NormedAlgebra ℚ_[p] F]
    {ι : Type} [Finite ι] (f : ι → Rˣ →* Fˣ) (cf : ∀ i, Continuous (f i)) :
    ∃ ε : ℝ, Safe R ε ∧ ∀ i, Control p ε (f i) := by
  let S (x : Rˣ) :=
    ‖(↑(x⁻¹):R)‖ ≤ 1 ∧
    (∀ i, ‖(f i x : F) - 1‖ ≤ 1 ∧
      ‖(f i x : F)^(p:ℕ) - 1‖ = q p * ‖(f i x : F) - 1‖)
  have h : ∀ᶠ x in 𝓝 (1:R), ∃ u : Rˣ, ↑u = x ∧ S u := by
    have hh := Units.isOpenEmbedding_val.map_nhds_eq (1:Rˣ)
    rw [Units.val_one] at hh
    rw [← hh, eventually_map]
    suffices ∀ᶠ x in 𝓝 1, S x from this.mono fun u hu => ⟨u, rfl, hu⟩
    dsimp only [S]
    rw [eventually_and, eventually_all]
    constructor
    · have c : Tendsto (fun x : Rˣ => (↑(x⁻¹):R)) (𝓝 1) (𝓝 1) := by
        simpa using Units.continuous_coe_inv.tendsto (1:Rˣ)
      filter_upwards [c (ball_mem_nhds 1 one_pos)] with x hx
      have : ‖(↑(x⁻¹):R) - 1‖ < ‖(1:R)‖ := by rw [norm_one, ← dist_eq_norm]; exact hx
      rw [rigid this, norm_one]
    · intro i
      have c : Tendsto (fun x => (f i x:F)) (𝓝 1) (𝓝 1) := by
        simpa [Function.comp_def] using (Units.continuous_val.comp (cf i)).tendsto 1
      filter_upwards [c (ball_mem_nhds 1 one_pos), c.eventually (power_size p)] with x hx hh
      exact ⟨by rw [← dist_eq_norm]; exact (mem_ball.mp hx).le, hh⟩
  obtain ⟨r, rp, hr⟩ := nhds_basis_closedBall.eventually_iff.mp (h.and (has_root p))
  let ε := min 1 r
  have ep : 0 < ε := lt_min one_pos rp
  have ball {x : R} (hx : ‖x - 1‖ ≤ ε) : x ∈ closedBall 1 r := by
    rw [mem_closedBall, dist_eq_norm]
    exact hx.trans (min_le_right ..)
  have get (x : Rˣ) (hx : ‖(x:R) - 1‖ ≤ ε) : S x :=
    let ⟨u, e, s⟩ := (hr (ball hx)).1
    Units.ext e ▸ s
  refine ⟨ε, ⟨ep, min_le_left .., fun x hx => ?_, fun x hx => (get x hx).1⟩, ?_⟩
  · obtain ⟨u, e, -⟩ := (hr (ball hx)).1
    exact ⟨u,e⟩
  intro i n x hx
  have le (k : ℕ) : ε * q p ^ k ≤ ε :=
    mul_le_of_le_one_right ep.le (pow_le_one₀ (qp p).le (qs p).le)
  induction n generalizing x with
  | zero => rw [pow_zero]; exact ((get x (hx.trans (le 0))).2 i).1
  | succ n ih =>
    obtain ⟨y, ey, ny⟩ := (hr (ball (hx.trans (le _)))).2
    rw [ny, pow_succ', mul_left_comm] at hx
    have hy := le_of_mul_le_mul_left hx (qp p)
    rw [← show y^(p:ℕ) = x by ext; exact ey, map_pow, Units.val_pow_eq_pow_val,
      ((get y (hy.trans (le n))).2 i).2, pow_succ']
    exact mul_le_mul_of_nonneg_left (ih y hy) (qp p).le

def step {R : Type} [Sub R] (f : ℕ → R) (n : ℕ) : R := f (n+1) - f n

def Jet : ℕ → ℝ → (ℕ → R) → Prop
  | 0, r, f => ∀ m, ‖f m‖ ≤ r
  | n+1, r, f => (∀ m, ‖f m‖ ≤ r) ∧ Jet n (r * q p) (step f)

namespace Jet

variable {p} {n : ℕ} {r s : ℝ} {f g : ℕ → R}

omit [IsUltrametricDist R] in
lemma bound (h : Jet p n r f) : ∀ m, ‖f m‖ ≤ r := by
  cases n
  · exact h
  exact h.1

omit [IsUltrametricDist R] in
lemma pos (h : Jet p n r f) : 0 ≤ r := (norm_nonneg _).trans (h.bound 0)

omit [IsUltrametricDist R] in
lemma mono (h : Jet p n r f) (le : r ≤ s) : Jet p n s f := by
  induction n generalizing f r s with
  | zero => exact fun m => (h.bound m).trans le
  | succ n ih => exact ⟨fun m => (h.bound m).trans le, ih h.2 (by gcongr)⟩

omit [IsUltrametricDist R] in
lemma drop (h : Jet p (n+1) r f) : Jet p n r f := by
  induction n generalizing f r with
  | zero => exact h.bound
  | succ n ih => exact ⟨h.bound, ih h.2⟩

omit [IsUltrametricDist R] in
lemma shift (h : Jet p n r f) : Jet p n r (fun m => f (m+1)) := by
  induction n generalizing f r with
  | zero => exact fun m => h.bound _
  | succ n ih => exact ⟨fun m => h.bound _, ih h.2⟩

omit [IsUltrametricDist R] in
lemma const {x : R} (h : ‖x‖ ≤ r) : Jet p n r (fun _ => x) := by
  induction n generalizing x r with
  | zero => exact fun _ => h
  | succ n ih =>
    refine ⟨fun _ => h, ih ?_⟩
    change ‖x - x‖ ≤ _
    rw [sub_self, norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans h) (qp p).le

lemma add (h : Jet p n r f) (j : Jet p n r g) : Jet p n r (fun m => f m + g m) := by
  induction n generalizing f g r with
  | zero => exact fun m => (norm_add_le_max ..).trans (max_le (h.bound _) (j.bound _))
  | succ n ih =>
    refine ⟨fun m => (norm_add_le_max ..).trans (max_le (h.bound _) (j.bound _)), ?_⟩
    convert ih h.2 j.2 using 1
    ext
    simp only [step]
    abel

omit [IsUltrametricDist R] in
lemma neg (h : Jet p n r f) : Jet p n r (fun m => -f m) := by
  induction n generalizing f r with
  | zero => exact fun m => (norm_neg _).trans_le (h.bound _)
  | succ n ih =>
    refine ⟨fun m => (norm_neg _).trans_le (h.bound _), ?_⟩
    convert ih h.2 using 1
    ext
    simp only [step]
    abel

lemma mul (h : Jet p n r f) (j : Jet p n s g) : Jet p n (r*s) (fun m => f m * g m) := by
  induction n generalizing f g r s with
  | zero =>
    exact fun m => (norm_mul_le ..).trans
      (mul_le_mul (h.bound _) (j.bound _) (norm_nonneg _) h.pos)
  | succ n ih =>
    refine ⟨(ih h.drop j.drop).bound, ?_⟩
    have l := ih h.2 j.drop
    have r' := ih h.shift.drop j.2
    rw [mul_right_comm] at l
    rw [← mul_assoc] at r'
    convert l.add r' using 1
    ext
    simp [step]; ring

lemma inv {x : ℕ → Rˣ} (h : Jet p n 1 (fun m => (x m:R)))
    (v : ∀ m, ‖(↑((x m)⁻¹):R)‖ ≤ 1) :
    Jet p n 1 (fun m => (↑((x m)⁻¹):R)) := by
  induction n with
  | zero => exact v
  | succ n ih =>
    refine ⟨v, ?_⟩
    have j := ih h.drop
    have l := ((j.mul j.shift).mul h.2).neg
    simp only [one_mul] at l
    rw [one_mul]
    convert l using 1
    ext m
    simp only [step, mul_sub, mul_assoc, Units.inv_mul, mul_one]
    rw [mul_left_comm, Units.inv_mul, mul_one]
    abel

lemma uncenter [NormOneClass R] (h : Jet p n r (fun m => f m - 1)) (hr : r ≤ 1) :
    Jet p n 1 f := by
  simpa using (h.mono hr).add (Jet.const (norm_one (α:=R)).le)

end Jet

variable {p}

lemma Control.jet [NormOneClass R] {ε : ℝ} (se : Safe R ε)
    {f : Rˣ →* Fˣ} (cf : Control p ε f)
    {n k : ℕ} {x : ℕ → Rˣ}
    (h : Jet p n (ε * q p ^ k) (fun m => (x m:R) - 1)) :
    Jet p n (q p ^ k) (fun m => (f (x m):F) - 1) := by
  have le (k : ℕ) : q p ^ k ≤ 1 := pow_le_one₀ (qp p).le (qs p).le
  induction n generalizing k x with
  | zero => exact fun m => cf k _ (h.bound _)
  | succ n ih =>
    have j := ih h.drop
    refine ⟨j.bound, ?_⟩
    let y m := x (m+1) / x m
    have lt : ε * q p ^ k ≤ ε := mul_le_of_le_one_right se.pos.le (le k)
    have xi := Jet.inv (h.drop.uncenter (lt.trans se.small))
      (fun m => se.inv _ ((h.bound m).trans lt))
    have yh : Jet p n (ε * q p ^ (k+1)) (fun m => (y m:R) - 1) := by
      have g := h.2.mul xi
      rw [mul_one] at g
      rw [pow_succ, ← mul_assoc]
      convert g using 1
      ext m
      simp [y, step, div_eq_mul_inv, sub_mul]
    have l := (ih yh).mul (j.uncenter (le k))
    rw [mul_one, pow_succ] at l
    convert l using 1
    ext m
    simp [step, y, div_eq_mul_inv, sub_mul]

omit [IsUltrametricDist R] in
/-- High differences propagate a block of zeros to high precision
at the next point. No binomial coefficients needed. -/
lemma Jet.extrapolate {n : ℕ} {r : ℝ} {f : ℕ → R} (h : Jet p n r f)
    (z : ∀ m < n, f m = 0) : ‖f n‖ ≤ r * q p ^ n := by
  induction n generalizing r f with
  | zero => simpa using h.bound 0
  | succ n ih =>
    have g := ih h.2 (by
      intro m hm
      simp [step, z (m+1) (by omega), z m (by omega)])
    rw [step, z n (by omega), sub_zero, mul_assoc, ← pow_succ'] at g
    exact g

lemma Jet.pow [NormOneClass R] {n : ℕ} {f : ℕ → R} (h : Jet p n 1 f) (m : ℕ) :
    Jet p n 1 (fun t => f t ^ m) := by
  induction m with
  | zero => simpa using (Jet.const (p:=p) (n:=n) (norm_one (α:=R)).le)
  | succ _ ih => simpa [pow_succ] using ih.mul h

lemma Jet.prod [NormOneClass R] {n : ℕ} {ι : Type} {f : ι → ℕ → R} (s : Finset ι)
    (h : ∀ i, Jet p n 1 (f i)) : Jet p n 1 (fun t => ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Jet.const (p:=p) (n:=n) (norm_one (α:=R)).le)
  | insert i _ hi ih => simpa [hi] using (h i).mul ih

lemma Jet.sum {n : ℕ} {ι : Type} {f : ι → ℕ → R} (s : Finset ι)
    (h : ∀ i, Jet p n 1 (f i)) : Jet p n 1 (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Jet.const (by simp)
  | insert i _ hi ih => simpa [hi] using (h i).add ih

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Rank
