module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Seam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Coordinates

/-!
# Columns at a given height

A low-rank approximation local in height, and how rank forces many poles.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center
namespace Eye

open Choir Matrix Set Filter
open scoped Topology
open Recovery

/-! ### Taylor in the half-plane -/

def short (n : ℕ) (z : ℂ) := ∑ j ∈ Finset.range n, z^j / j.factorial

private lemma mon {𝕜 : Type} [RCLike 𝕜] {f : ℝ → 𝕜} {z : 𝕜} {x : ℝ} (hf : HasDerivAt f z x)
    (n : ℕ) :
    HasDerivAt (fun y => f y ^ (n+1) / (n+1).factorial)
      (f x ^ n / n.factorial * z) x := by
  convert (hf.fun_pow (n+1)).div_const ((n+1).factorial : 𝕜) using 1
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  have h1 : ((n+1 : ℕ) : 𝕜) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  field_simp

lemma short_deriv (z : ℂ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => short (n+1) (y*z)) (short n (x*z)*z) x := by
  simp only [short, Finset.sum_range_succ', pow_zero]
  rw [Finset.sum_mul]
  have h : HasDerivAt (fun y : ℝ => y*z) z x := by
    simpa using (hasDerivAt_id' x).ofReal_comp.mul_const z
  exact (HasDerivAt.fun_sum (fun i _ => mon h i)).add_const _

lemma taylor {z : ℂ} (hz : z.re ≤ 0) (n : ℕ) :
    ‖Complex.exp z - short n z‖ ≤ ‖z‖^n / n.factorial := by
  suffices ∀ t : ℝ, t ∈ Icc 0 1 →
      ‖Complex.exp (t*z) - short n (t*z)‖ ≤ (t*‖z‖)^n / n.factorial by
    simpa using this 1 ⟨zero_le_one, le_rfl⟩
  induction n with
  | zero =>
    intro t ht
    simpa [short, Complex.norm_exp, Real.exp_le_one_iff] using
      mul_nonpos_of_nonneg_of_nonpos ht.1 hz
  | succ n ih =>
    have d (x : ℝ) : HasDerivAt
        (fun y : ℝ => Complex.exp (y*z) - short (n+1) (y*z))
        ((Complex.exp (x*z) - short n (x*z))*z) x := by
      have h : HasDerivAt (fun y : ℝ => y*z) z x := by
        simpa using (hasDerivAt_id' x).ofReal_comp.mul_const z
      rw [sub_mul]
      exact h.cexp.sub (short_deriv z n x)
    have dz (x : ℝ) : HasDerivAt (fun y : ℝ => y*‖z‖) ‖z‖ x := by
      simpa using (hasDerivAt_id' x).mul_const ‖z‖
    refine fun _ hx => image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun x _ => (d x).continuousAt.continuousWithinAt)
      (fun x _ => (d x).hasDerivWithinAt) ?_ (fun x => mon (dz x) n) ?_ hx
    · simp [short, Finset.sum_range_succ']
    · intro y hy
      rw [norm_mul]
      gcongr
      exact ih _ ⟨hy.1, hy.2.le⟩

lemma remainder {n : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hn : Real.exp 2 * x ≤ n) :
    x^n / n.factorial ≤ Real.exp (-n : ℝ) := by
  have : x ≤ Real.exp (-2) * n := by
    rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀' (by positivity)]
    exact hn
  calc
    _ ≤ (Real.exp (-2) * n)^n / n.factorial := by gcongr
    _ ≤ Real.exp (-2)^n * Real.exp n := by
      rw [mul_pow, mul_div_assoc]
      gcongr
      exact Real.pow_div_factorial_le_exp _ (by positivity) _
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf

/-! ### Each interval charges a capped amount of rank -/

variable {R Y B : ℝ}

def col (R Y : ℝ) (n : ℕ) (y : ℝ) (z : ℂ) (i : Fin (N R)) :=
  column R Y (Complex.I*y) i * short n (u R i * (z - Complex.I*y))

lemma col_diff (hw : Wide R) (hB : 1 ≤ B) {n : ℕ}
    (hn : (Real.exp 2 * (B/50)) * beta R Y ≤ n)
    (y : ℝ) (z : ℂ) (hz : z ∈ window B R Y) (hy : |z.im-y| ≤ depth B R Y)
    (i : Fin (N R)) :
    ‖column R Y z i - col R Y n y z i‖ ≤ Real.exp (-n : ℝ) := by
  set t : ℂ := u R i * (z - Complex.I*y)
  have eq : column R Y z i = column R Y (Complex.I*y) i * Complex.exp t := by
    rw [column, column, ← Complex.exp_add]
    congr 1
    dsimp [t]
    ring
  have e : ‖column R Y (Complex.I*y) i‖ = 1 := by simp [column, Complex.norm_exp]
  have ui : u R i ∈ Icc 0 (L R) := hw.scale.u_mem i
  have tr : t.re ≤ 0 := by
    simpa [t] using mul_nonpos_of_nonneg_of_nonpos ui.1 hz.1.2
  rw [eq, col, ← mul_sub, norm_mul, e, one_mul]
  refine (taylor tr n).trans (remainder (norm_nonneg _) ?_)
  have b : ‖z - Complex.I*y‖ ≤ 2*depth B R Y := by
    have az : |z.re| ≤ depth B R Y :=
      abs_le.mpr ⟨hz.1.1, hz.1.2.trans (hw.depth_pos Y hB).le⟩
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simpa [two_mul] using add_le_add az hy
  apply le_trans _ hn
  rw [mul_assoc]
  gcongr
  calc
    ‖t‖ = u R i * ‖z - Complex.I*y‖ := by simp [t, abs_of_nonneg ui.1]
    _ ≤ L R * (2*depth B R Y) := by
      exact mul_le_mul ui.2 b (norm_nonneg _) hw.Lpos.le
    _ = _ := by rw [mul_left_comm, hw.L_depth]; ring

def stripe (row : Row R) (ρ : ℂ → ℂ) (Y : ℝ) (n : ℕ) (y : ℝ) (s : Finset ℂ) : Sq (N R) :=
  ∑ z ∈ s, ρ z • vecMulVec (col R Y n y z) (row z)

lemma rank_stripe (row : Row R) (ρ : ℂ → ℂ) (Y : ℝ) (n : ℕ) (y : ℝ) (s : Finset ℂ) :
    (stripe row ρ Y n y s).rank ≤ n := by
  let A : Matrix (Fin (N R)) (Fin n) ℂ := .of fun i j =>
    column R Y (Complex.I*y) i * (u R i : ℂ)^j.val
  let U : Matrix (Fin n) (Fin (N R)) ℂ := .of fun j i =>
    ∑ z ∈ s, ρ z * (z - Complex.I*y)^j.val / j.val.factorial * row z i
  have eq : stripe row ρ Y n y s = A * U := by
    ext i k
    simp only [stripe, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
      Matrix.mul_apply, A, U, Matrix.of_apply, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [col, short, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow]
    ring
  rw [eq]
  exact (rank_mul_le_left ..).trans (by simpa using rank_le_card_width A)

/-- Choice of Taylor length, proportional to β. D controls rank per interval;
C and M are row and mass constants; g is the admissible nuclear cost. -/
lemma length (B C M g : ℝ) (hC : 0 < C) (hM : 0 < M) (hg : 0 < g) :
    ∃ D : ℝ, 0 < D ∧ ∀ β : ℝ, 1 ≤ β →
      ∃ n : ℕ, (n : ℝ) ≤ D*β ∧ Real.exp 2 * (B/50) * β ≤ n ∧
        C*M * (Real.exp (-n : ℝ) * Real.exp (2*β)) ≤ g := by
  let A := Real.exp 2 * (B/50)
  let s := Real.log (C*M/g)
  let d := max A (2+|s|)
  have hd : 2 + |s| ≤ d := le_max_right ..
  have hd' : 0 < d := (by positivity : 0 < 2+|s|).trans_le hd
  refine ⟨d+1, by positivity, fun β hβ => ?_⟩
  have bp : 0 < β := zero_lt_one.trans_le hβ
  let n := ⌈d*β⌉₊
  have dnb : d*β ≤ n := Nat.le_ceil _
  refine ⟨n, ?_, (mul_le_mul_of_nonneg_right (le_max_left ..) bp.le).trans dnb, ?_⟩
  · apply (Nat.ceil_lt_add_one (by positivity)).le.trans
    linarith
  · rw [← Real.exp_add, neg_add_eq_sub, Real.exp_sub]
    have sn : s ≤ n - 2*β := by
      apply (le_abs_self s).trans
      linarith [mul_le_mul_of_nonneg_right hd bp.le,
        mul_le_mul_of_nonneg_left hβ (abs_nonneg s)]
    have := Real.exp_le_exp.mpr sn
    rw [show Real.exp s = _ from Real.exp_log (by positivity), Real.exp_sub] at this
    field_simp at this ⊢
    exact this

lemma many {α D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    (hd : δ * (D+1) * 4 ≤ α)
    (hw : Wide R) (hB : 1 ≤ B) (k : ℕ)
    (hk : (k : ℝ) ≤ 4*R / depth B R Y)
    (n : ℕ) (hn : (n : ℝ) ≤ D * beta R Y)
    (poles : Fin k → ℕ)
    (hsum : α*R*Real.log R ≤ (∑ i, min n (poles i) : ℕ)) :
    δ*k ≤ ({i | δ * beta R Y ≤ poles i} : Set (Fin k)).ncard := by
  classical
  set q := beta R Y
  have hq : 0 < q := hw.beta_pos Y
  have cq : (k : ℝ)*q ≤ 4*R*Real.log R := by
    have kd := (le_div_iff₀ (hw.depth_pos Y hB)).mp hk
    rw [depth, ← mul_div_assoc, div_le_iff₀ hw.logRpos] at kd
    apply le_trans _ kd
    exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left hq.le hB)) (by positivity)
  by_contra! few
  let s : Finset (Fin k) := {i | δ*q ≤ poles i}
  have sc : (s.card : ℝ) < δ*k := by
    have : (s : Set _) = {i | δ*q ≤ poles i} := by ext; simp [s]
    rwa [← this, ncard_coe_finset] at few
  apply not_lt_of_ge hsum
  calc
    _ ≤ ∑ i, ((if i ∈ s then D*q else 0) + δ*q) := by
      push_cast
      refine Finset.sum_le_sum fun i _ => ?_
      split
      · exact (min_le_left ..).trans <| hn.trans <| le_add_of_nonneg_right (by positivity)
      · rename_i hm
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hm
        rw [zero_add]
        exact (min_le_right ..).trans hm.le
    _ = s.card*(D*q) + k*(δ*q) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp
    _ < δ*k*(D*q) + k*(δ*q) := by gcongr
    _ = δ*(D+1)*(k*q) := by ring
    _ ≤ δ*(D+1)*(4*R*Real.log R) := by gcongr
    _ ≤ _ := by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hw.Rpos.le) hw.logRpos.le

/-! ### Finite sets of poles -/

variable {I : Type} [Fintype I] {X : I → Voice}
variable {C H t : ℝ} {row : Row R} {F : ℝ → ℂ}

/-- Exact matrix as a finite sum over spots. -/
lemma exact_sum (hf : Focus X C H t B R Y F row) (a : I → ℂ) :
    ∃ s : Finset ℂ, (s : Set ℂ) = window B R Y ∩ Function.support (mix X a) ∧
      spots (window B R Y) (mix X a) = s.card ∧
      exactMatrix Y row (mix X a) = ∑ z ∈ s, mix X a z • kernel Y row z := by
  have h := mix_compact X a _ (compact_window B R Y)
  refine ⟨h.toFinset, h.coe_toFinset, ?_, tsum_eq_sum ?_⟩
  · simp only [spots, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  intro z hz
  by_cases hw : z ∈ window B R Y
  · have : mix X a z = 0 := not_ne_iff.mp <| fun hne =>
      hz <| h.mem_toFinset.mpr ⟨hw, hne⟩
    rw [this, zero_smul]
  · have : kernel Y row z = 0 := Matrix.ext fun i j => (hf.test i j).zero z hw
    rw [this, smul_zero]

lemma assign (hw : Wide R) {ρ : ℂ → ℂ} {s : Finset ℂ}
    (hs : (s : Set ℂ) = window B R Y ∩ Function.support ρ)
    (k : ℕ) (S : Fin k → Set ℝ)
    (hS : ∀ y, |y-Y| ≤ R → ∃ i, y ∈ S i) :
    ∃ f : ℂ → Fin k, (∀ z ∈ s, z.im ∈ S (f z)) ∧
      ∀ i, (s.filter (fun z => f z = i)).card ≤
        spots (window B R Y ∩ {z | z.im ∈ S i}) ρ := by
  obtain ⟨i, _⟩ := hS Y (by simpa using hw.Rpos.le)
  have hsz {z} (hz : z ∈ s) : z ∈ window B R Y ∩ Function.support ρ := hs ▸ hz
  have hz (z : ℂ) : ∃ i, z ∈ s → z.im ∈ S i := by
    by_cases h : z ∈ s
    · obtain ⟨j, hj⟩ := hS _ (hsz h).1.2
      exact ⟨j, fun _ => hj⟩
    · exact ⟨i, fun h' => (h h').elim⟩
  choose f hf using hz
  refine ⟨f, hf, fun i => ?_⟩
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ <| s.finite_toSet.subset ?_
  · intro z hh
    obtain ⟨h, rfl⟩ := Finset.mem_filter.mp hh
    exact ⟨⟨(hsz h).1, hf _ h⟩, (hsz h).2⟩
  · rw [hs]
    exact fun _ h => ⟨h.1.1, h.2⟩

lemma unscale {δ : ℝ} (hc : ∀ a, h X a = 1 → Counts B R Y δ (mix X a))
    (a : I → ℂ) (ha : 0 < h X a) :
    Counts B R Y δ (mix X a) := by
  let g := (h X a : ℂ)⁻¹
  have n : ‖g‖ = (h X a)⁻¹ := by simp [g, abs_of_pos ha]
  have hn : g ≠ 0 := inv_ne_zero (by exact_mod_cast ha.ne')
  have c := hc (g • a) (by rw [h_smul, n, inv_mul_cancel₀ ha.ne'])
  have supp : Function.support (mix X (g • a)) = Function.support (mix X a) := by
    rw [mix_smul]
    ext z
    simp [Function.mem_support, hn]
  refine ⟨?_, fun k S y hd hk hS hy => ?_⟩
  · simpa only [spots, supp] using c.total
  · simpa only [spots, supp] using c.many k S y hd hk hS hy

end Eye
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center
