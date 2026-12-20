module
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Green
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Error
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Kappa
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Circle
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Height

/-!
# Sharp monomial estimates

Only pointwise evaluations assumed. Fourier extraction on x circles
of large radius near infinity.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Filter Topology Real

variable {ι : Type*} {r : RP}


private theorem count (v : Abs r) (m : ℕ) :
    ∃ n : ℕ, m < n ∧ v.abs n = archLoss r n := by
  cases r with
  | none => exact ⟨_, Nat.lt_succ_self _, by rw [v.nat_none, archLoss_none]⟩
  | some p =>
    obtain ⟨n, hn, hp⟩ := Nat.exists_infinite_primes (max m p.val + 1)
    exact ⟨n, by omega, by
      rw [archLoss_some, v.nat_unit, Nat.prime_dvd_prime_iff_eq p.prop hp]
      omega⟩

/-- Fourier extraction, adapted from `OAI.NumberTheory.RankCircuits.EC.World.cauchy`. -/
public theorem AV.cauchy (v : Abs r) (s : Finset ι) (p : ι → ℕ) (c : ι → KB)
    (inj : Set.InjOn p s) (x : KB) {A : ℝ}
    (h : ∀ z, v.abs z = v.abs x → v.abs (∑ i ∈ s, c i * z^p i) ≤ A)
    {i} (hi : i ∈ s) :
    v.abs (c i * x^p i) ≤ A := by
  obtain ⟨n,l,r⟩ := count v (s.sup p)
  have pos : 0 < n := by omega
  have sm {j} (hj : j ∈ s) : p j < n := lt_of_le_of_lt (Finset.le_sup (f := p) hj) l
  have : NeZero n := ⟨pos.ne'⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot KB n
  have vζ : v.abs ζ = 1 := by
    rw [← pow_left_inj₀ (v.abs.nonneg _) zero_le_one pos.ne', ← map_pow, hζ.pow_eq_one,
      map_one, one_pow]
  let F (k : ℕ) := ∑ j ∈ s, c j * x ^ p j * (ζ ^ p j / ζ ^ p i) ^ k
  have sum : ∑ k ∈ Finset.range n, F k = c i * x ^ p i * n := by
    have nz : ζ ^ p i ≠ 0 := pow_ne_zero _ (by rintro rfl; simp at vζ)
    unfold F
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum]
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [div_self nz]
    · intro j hj ne
      have u : ζ ^ p j / ζ ^ p i ≠ 1 := mt (div_eq_one_iff_eq nz).mp
        (mt (hζ.pow_inj (sm hj) (sm hi)) (mt (inj hj hi) ne))
      rw [geom_sum_eq u, div_pow, pow_right_comm ζ _ n,pow_right_comm ζ (p i) n,
        hζ.pow_eq_one]
      simp
  have b (k : ℕ) : v.abs (F k) ≤ A := by
    have a : F k = (∑ j ∈ s, c j * (x*ζ^k)^p j) / (ζ ^ p i)^k := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun j _ ↦ by rw [div_pow,mul_pow,pow_right_comm ζ k]; ring)
    rw [a,map_div₀,map_pow,map_pow,vζ,one_pow,one_pow,div_one]
    exact h _ (by simp [vζ])
  have ub := v.sum_le (Finset.range n) ((v.abs.nonneg _).trans (b 0)) (fun k _ ↦ b k)
  rw [sum,map_mul,r,Finset.card_range,mul_comm] at ub
  exact le_of_mul_le_mul_left ub (archLoss_pos _ (by positivity))

namespace Curve
open OAI.NumberTheory.RankCircuits.EC

variable (E : Curve) [Fintype ι]

section
variable (v : Abs r) (u b : ι → ℕ)
variable (hb : ∀ i, b i ≤ 1) (inj : Function.Injective fun i => (u i, b i)) (c : ι → KB)

private def ev (P : E.Point KB) :=
  ∑ i, c i * P.x^u i * P.y^b i

include hb in
private theorem parity (P : E.Point KB) (i : ι) :
    2 * (∑ k ∈ Finset.univ.filter (fun k => b k = b i), c k * P.x^u k) * P.y^b i =
      E.ev u b c P + (-1)^b i * E.ev u b c (-P) := by
  rw [ev, ev, Finset.sum_filter, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, Point.x_neg, Point.y_neg]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hi := hb i
  have hk := hb k
  rcases (show b i = 0 ∨ b i = 1 by omega) with h|h <;>
    rcases (show b k = 0 ∨ b k = 1 by omega) with h'|h' <;>
    rw [h,h'] <;> norm_num <;> ring

include hb inj in
private theorem sharp_circle {t : ℝ} (ht : 0 < t) (tv : ∃ a, v.abs a = t)
    (n : ℕ) (A Y : ℝ) (hY : 1 ≤ Y)
    (hy : ∀ P : E.Point KB, v.abs P.x * t^2 = 1 → 1 ≤ (v.abs P.y*t^3)*Y)
    (h : ∀ P : E.Point KB, P ≠ 0 → v.abs P.x * t^2 = 1 → v.abs (E.ev u b c P) * t^n ≤ A)
    (i : ι) (j : ℕ) (hj : 2*u i + 3*b i + j = n) :
    v.abs (c i) * t^j ≤ (archLoss r 2 * A / v.abs 2) * Y := by
  obtain ⟨a,ha⟩ := tv
  let x := (a^2)⁻¹
  have xabs : v.abs x * t^2 = 1 := by
    rw [map_inv₀, map_pow, ha, inv_mul_cancel₀ (by positivity)]
  let s := Finset.univ.filter (fun k => b k = b i)
  have sinj : Set.InjOn u s := by
    simp only [s, Set.InjOn, Finset.mem_coe, Finset.mem_filter]
    rintro k ⟨-,hk⟩ l ⟨-,hl⟩ hkl
    exact inj (Prod.ext hkl (hk.trans hl.symm))
  let T := t^(2*u i+j)
  have eq : v.abs (c i) * t^j = v.abs (c i * x^u i) * T := by
    rw [map_mul, map_pow, mul_assoc]
    congr 1
    unfold T
    rw [pow_add, pow_mul, ← mul_assoc, ← mul_pow, xabs, one_pow, one_mul]
  have tpos : 0 < T := by unfold T; positivity
  rw [eq, ← le_div_iff₀ tpos]
  apply v.cauchy s u c sinj x _ (by simp [s])
  intro z hz
  obtain ⟨P,pne,rfl⟩ := E.affine_exists z
  let S := ∑ k ∈ s, c k * P.x^u k
  have xP : v.abs P.x * t^2 = 1 := by rw [hz, xabs]
  have yP : 1 ≤ (v.abs P.y^b i * t^(3*b i)) * Y := by
    have hi := hb i
    rcases (show b i = 0 ∨ b i = 1 by omega) with hi|hi
    · simpa [hi]
    · simpa [hi] using hy P xP
  have pair : v.abs (2 * S * P.y ^ b i) * t ^ n ≤ archLoss r 2 * A := by
    have e : 2 * S * P.y ^ b i = _ := E.parity u b hb c P i
    rw [e]
    refine (mul_le_mul_of_nonneg_right (v.add_le ..) (by positivity)).trans ?_
    rw [mul_assoc, map_mul, map_pow, AbsoluteValue.map_neg, map_one, one_pow, one_mul,
      max_mul_of_nonneg _ _ (by positivity)]
    exact mul_le_mul_of_nonneg_left (max_le (h P pne xP)
      (h (-P) (by simpa) (by simpa))) (archLoss_nonneg _ (by norm_num))
  rw [le_div_iff₀ tpos, div_mul_eq_mul_div, le_div_iff₀ (v.abs.pos (by norm_num))]
  calc
    _ ≤ v.abs S * T * v.abs 2 * ((v.abs P.y^b i * t^(3*b i)) * Y) :=
      le_mul_of_one_le_right (mul_nonneg (mul_nonneg (v.abs.nonneg _) tpos.le)
        (v.abs.nonneg _)) yP
    _ = v.abs (2 * S * P.y ^ b i) * t ^ n * Y := by
      rw [map_mul, map_mul, map_pow, ← hj]
      unfold T
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right pair (by positivity)

end

/-- Sharp finite-place monomial coefficient estimate. -/
public theorem sharp_fin {p : Nat.Primes} (v : Abs (some p))
    (n : ℕ) (u b : ι → ℕ)
    (hb : ∀ i, b i ≤ 1) (inj : Function.Injective fun i => (u i, b i))
    (c : ι → KB) (B : ℝ)
    (h : ∀ P : E.Point KB, P ≠ 0 →
      v.abs (∑ i, c i * P.x ^ u i * P.y ^ b i) * E.greenV v P ^ n ≤ B)
    (i : ι) (hi : 2 * u i + 3 * b i ≤ n) :
    v.abs (c i) ≤ B / v.abs 2 := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi
  let P₀ := v.abs p.val
  have hp : 0 < P₀ := v.abs.pos (by exact_mod_cast p.prop.ne_zero)
  have hp' : P₀ < 1 := by
    unfold P₀
    rw [v.abs_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)
  let t (m : ℕ) := P₀ ^ ((m:ℝ)⁻¹)
  have lim : Tendsto t atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := P₀)).rpow
      (tendsto_natCast_atTop_atTop.inv_tendsto_atTop (𝕜 := ℝ)) (.inl hp.ne')
  suffices h' : v.abs (c i) * (1:ℝ)^j ≤ B / v.abs 2 by simpa using h'
  apply le_of_tendsto ((lim.pow j).const_mul _)
  filter_upwards [eventually_gt_atTop 0] with m hm
  have tm : 0 < t m := rpow_pos_of_pos hp _
  have tm' : t m < 1 := rpow_lt_one hp.le hp' (by positivity)
  have tv : ∃ a, v.abs a = t m := by
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (p.val : KB) hm
    refine ⟨a, ?_⟩
    unfold t P₀
    rw [← ha, map_pow, pow_rpow_inv_natCast (v.abs.nonneg _) hm.ne']
  simpa only [archLoss_some, one_mul, mul_one] using E.sharp_circle v u b hb inj c tm tv n B 1
    le_rfl (fun P hx => by rw [(E.fin_circle v tm tm' hx).2, mul_one])
    (fun P pne hx => by rw [← (E.fin_circle v tm tm' hx).1]; exact h P pne)
    i j hj.symm

private theorem optimize {q : ℚ} (hq : 0 < q) (hq' : (q:ℝ) ≤ 1) {D : ℝ} (hD : 0 ≤ D)
    {n j : ℕ} (hn : 0 < n) (hj : j ≤ n)
    {A B H : ℝ} (hB : 0 ≤ B)
    (h : ∀ t : ℚ, (0:ℝ) < t → (t:ℝ) ≤ q → A * (t:ℝ)^j ≤ B * exp (H + D*n*t)) :
    A ≤ B * exp (H + (1 + D - log q) * jetErr n j) := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  rcases Nat.eq_zero_or_pos j with rfl|jp
  · have lim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have bd : A ≤ B * exp (H + D*n*0) := by
      apply ge_of_tendsto (((lim.const_mul _).const_add _).rexp.const_mul _)
      filter_upwards [lim.eventually (ge_mem_nhds q0)] with m hm
      simpa using h (1/(m+1)) (by push_cast; positivity) (by simpa using hm)
    simpa using bd
  let t := q * j / n
  have t0 : (0:ℝ) < t := by unfold t; positivity
  have tq : (t:ℝ) ≤ q := by
    unfold t
    push_cast
    rw [div_le_iff₀ (by positivity)]
    gcongr
  have lt : log t = log q - log ((n:ℝ)/j) := by
    unfold t
    push_cast
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_div (by positivity) (by positivity)]
    ring
  apply le_of_mul_le_mul_right ?_ (pow_pos t0 j)
  refine (h t t0 tq).trans ?_
  conv_rhs => rhs; rw [← exp_log t0, ← exp_nat_mul]
  rw [lt, mul_assoc B, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ hB
  rw [exp_le_exp]
  have bound : D*n*t ≤ D*j := by
    calc
      _ = D*j*q := by unfold t; push_cast; field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hq'
  have lq := log_nonpos q0.le hq'
  have e := mul_le_mul_of_nonneg_left (jetErr_lower (by positivity)
    (show (j:ℝ) ≤ n by exact_mod_cast hj)) (show 0 ≤ D - log q by linarith)
  unfold jetErr at *
  linarith

private theorem recenter (x a : Pt) {R c n : ℝ} (hx : ‖x‖ ≤ R)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hn : 0 ≤ n) :
    -c*n*dist x a ^ 2 ≤ -c*n*dist 0 a ^ 2 + R*n := by
  have h0 : dist 0 a ≤ 1/2 := by rw [dist_zero_left]; exact a.norm_le
  have h1 : dist x a ≤ 1/2 := by rw [dist_eq_norm]; exact Pt.norm_le _
  have h2 := dist_triangle 0 x a
  rw [dist_zero_left x] at h2
  have hr := (norm_nonneg _).trans hx
  have hd : dist 0 a ^ 2 - dist x a ^ 2 ≤ R := by
    rw [sq_sub_sq]
    calc
      _ ≤ (dist 0 a + dist x a)*R := by gcongr; linarith
      _ ≤ _ := mul_le_of_le_one_left hr (by linarith)
  have he : (dist 0 a ^ 2 - dist x a ^ 2) * (c*n) ≤ R*n :=
    mul_le_mul hd (mul_le_of_le_one_left hn hc.2) (mul_nonneg hc.1 hn) hr
  linarith only [he]

universe u

/-- Sharp infinite-place monomial coefficient estimate. -/
public theorem sharp_arch :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (σ : Emb KB none) (a : Pt) (s : ℝ), s ∈ Set.Icc (0:ℝ) 1 →
    ∀ (n : ℕ), 0 < n →
    ∀ {I : Type u} [Fintype I] (u b : I → ℕ),
    (∀ i, b i ≤ 1) → (Function.Injective fun i => (u i, b i)) →
    ∀ (c : I → KB) (B : ℝ), 0 ≤ B →
    (∀ P : E.Point KB, P ≠ 0 →
      σ.av.abs (∑ i, c i * P.x^u i * P.y^b i) * E.greenV σ.av P ^ n ≤
        B * exp (-s*n*dist (E.arch σ P) a ^ 2)) →
    ∀ (i : I) (j : ℕ), 2 * u i + 3 * b i + j = n →
    σ.av.abs (c i) ≤ B * exp (-s*n*dist 0 a ^ 2 + C*jetErr n j) := by
  obtain ⟨G,g,hg⟩ := E.arch_green_circle
  obtain ⟨Y,y,hy⟩ := E.arch_y_circle
  obtain ⟨r,hr,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hg.and hy)
  obtain ⟨q,q0,hq⟩ := exists_rat_btwn (lt_min hr (show (0:ℝ) < 1 by norm_num))
  let D := (E.geo.Cgeo:ℝ)^2 + G
  have d : 0 ≤ D := add_nonneg (sq_nonneg _) g
  have q1 := (lt_min_iff.mp hq).2.le
  refine ⟨1 + (D+Y) - log q, by linarith [log_nonpos q0.le q1], ?_⟩
  intro σ a s hs n hn I _ u b hb hinj c B hB hv i j hj
  let H := -s*n*dist 0 a ^ 2
  apply optimize (by exact_mod_cast q0) q1 (add_nonneg d y) hn (by omega) hB
  intro t ht htq
  obtain ⟨hgreen,hy⟩ := h (show (t:ℝ) ∈ Set.Ioo (0:ℝ) r from
    ⟨ht, htq.trans_lt (lt_min_iff.mp hq).1⟩)
  have tv : ∃ x, σ.av.abs x = (t:ℝ) := ⟨t, by rw [σ.av.rat_none, abs_of_pos ht]⟩
  let A := B * exp (H + D*n*t)
  have bd (P : E.Point KB) (pne : P ≠ 0) (hx : σ.av.abs P.x * (t:ℝ)^2 = 1) :
      σ.av.abs (E.ev u b c P) * (t:ℝ)^n ≤ A := by
    calc
      _ ≤ σ.av.abs (E.ev u b c P) * (E.greenV σ.av P * exp (G*t))^n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le (hgreen σ P hx) n)
          (σ.av.abs.nonneg _)
      _ ≤ B * exp (-s*n*dist (E.arch σ P) a ^ 2) * exp (n*(G*t)) := by
        rw [mul_pow, ← mul_assoc, ← exp_nat_mul]
        exact mul_le_mul_of_nonneg_right (hv P pne) (exp_pos _).le
      _ ≤ _ := by
        unfold A
        rw [mul_assoc, ← exp_add]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hB
        have shift := recenter _ a (E.arch_circle σ ht.le hx) hs (Nat.cast_nonneg n)
        unfold H D
        linarith only [shift]
  refine (E.sharp_circle σ.av u b hb hinj c ht tv n A (exp (Y*t))
    (one_le_exp_iff.mpr (by positivity)) (hy σ) bd i j hj).trans ?_
  have two : σ.av.abs 2 = 2 := by simpa using σ.av.nat_none 2
  rw [archLoss_none, two, mul_div_cancel_left₀ _ (by norm_num)]
  unfold A H
  rw [mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hB
  have hy' : Y*t ≤ (Y*t)*n :=
    le_mul_of_one_le_right (by positivity) (by exact_mod_cast hn)
  linarith only [hy']

end Curve
end OAI.NumberTheory.BSD.RADCOM
