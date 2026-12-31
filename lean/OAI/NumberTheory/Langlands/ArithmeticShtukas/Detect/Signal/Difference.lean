module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Visibility
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Grid
import OAI.NumberTheory.Langlands.MassBasic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

/-!
# High differences vanish identically

Assume polynomiality of readings after a transfer (varying aperture).
Sample at much larger apertures too. This yields Lipschitz control on
applying one difference. Iterating to high enough order gives vanishing;
this is used to relate the original reading to positive iterates.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal
open Filter

section interpolation
open Polynomial

/-- Lipschitz bound on [0,1] from samples. -/
lemma interpolation (d : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (p : Polynomial ℝ), p.natDegree ≤ d →
      ∀ M : ℝ, 0 ≤ M → (∀ i : ℕ, i ≤ d → |p.eval (i:ℝ)| ≤ M) →
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |p.eval 0 - p.eval x| ≤ L*M*x := by
  let s := Finset.range (d+1)
  let b := Lagrange.basis s (fun i => (i:ℝ))
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image
    ((continuous_finsetSum s fun i _ => (b i).divX.continuous.abs).continuousOn)
  refine ⟨max L 1, by positivity, ?_⟩
  intro p hd M hm h x hx hx'
  have deg : p.degree < s.card := by
    apply (degree_le_natDegree).trans_lt
    rw [show s.card = d+1 from Finset.card_range _, Nat.cast_withBot, Nat.cast_withBot]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hd)
  rw [Lagrange.eq_interpolate (Nat.cast_injective (R := ℝ)).injOn deg,
    Lagrange.interpolate_apply, eval_finsetSum, eval_finsetSum, ← Finset.sum_sub_distrib]
  simp only [eval_mul, eval_C, ← mul_sub]
  have bd : (∑ i ∈ s, |(b i).divX.eval x|) ≤ max L 1 :=
    (hL ⟨x,⟨hx,hx'⟩,rfl⟩).trans (le_max_left ..)
  apply le_trans (Finset.abs_sum_le_sum_abs ..)
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bd hm) hx)
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have diff : (b i).eval x - (b i).eval 0 = (b i).divX.eval x * x := by
    conv_lhs => rw [← (b i).divX_mul_X_add]
    simp
  rw [abs_mul, abs_sub_comm, diff, abs_mul, abs_of_nonneg hx, mul_comm _ M, mul_assoc]
  gcongr
  exact h _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

lemma rescale (d : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (p : Polynomial ℝ), p.natDegree ≤ d →
      ∀ (n : ℕ) (M : ℝ), 0 ≤ M → (∀ i : ℕ, i ≤ d → |p.eval (↑(2^n*i):ℝ)| ≤ M) →
      2^n * |p.eval 0 - p.eval 1| ≤ L*M := by
  obtain ⟨L,hL,h⟩ := interpolation d
  refine ⟨L,hL,?_⟩
  intro p hd n M hm hs
  let z : ℝ := 2^n
  have zo : 1 ≤ z := one_le_pow₀ (by norm_num)
  have zp : 0 < z := by linarith
  have hd' : (p.comp (C z * X)).natDegree ≤ d :=
    natDegree_comp_le.trans (by
      simpa using Nat.mul_le_mul hd (natDegree_mul_le (p := C z) (q := X)))
  have w := h _ hd' _ hm
    (fun i hi => by rw [eval_comp, eval_mul, eval_C, eval_X]; simpa using hs i hi)
    z⁻¹ (by positivity) (inv_le_one_of_one_le₀ zo)
  simp [zp.ne'] at w
  exact (le_mul_inv_iff₀' zp).mp w

end interpolation


variable {C : TriCat.{0}} {a : Bow C} {P : ℝ → Price C} {G : Grid} {f : C → ℝ} {r : ℝ}

/-- For some family of bigger apertures, normalized costs are controlled at
sufficient height (linear in aperture). The reading after
applying one such transfer (with normalization) then any number of ordinary
transfers is polynomial in the aperture of that first transfer. Aperture zero skips that transfer; one uses ordinary size. -/
@[expose] public def Axis (P : ℝ → Price C) (a : Bow C) (w : ℝ) (f : C → ℝ) : Prop :=
  ∃ (d : ℕ) (c : ℝ) (T : ℕ → C → C) (s : ℕ → ℝ), 0 ≤ c ∧ (∀ i, 0 ≤ s i) ∧
    T 0 = id ∧ T 1 = a.T.obj ∧ s 0 = 1 ∧ s 1 = w ∧
    (∀ u, 1 ≤ u → ∀ (i : ℕ), c*i ≤ u →
      ∀ X, s i * (P u).mass (T i X) ≤ 2 * (P u).mass X) ∧
    ∀ m : ℕ, ∀ X, ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ i : ℕ,
        q.eval (i:ℝ) = s i * f ((a^m).T.obj (T i X))

/-- Growth bound, measured against masses far up the grid.
Calibrated so order zero already forces vanishing. -/
def Growth (G : Grid) (P : ℝ → Price C) (f : C → ℝ) (k : ℕ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop, ∀ X,
    (2^n : ℝ)^(G.s+1) * |f X| ≤
      M * (2^n : ℝ)^k * (P (G.b^(G.s*n))).mass X

lemma growth (hp : G.ready P) {M : ℝ} (hm : 0 < M)
    (h : ∀ X, |f X| ≤ M * (P 1).mass X) :
    Growth G P f (G.s+1+G.s) := by
  refine ⟨M,hm,Eventually.of_forall fun n X => ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left ((h X).trans
    (mul_le_mul_of_nonneg_left (G.mass_growth hp (G.s*n) X).2 hm.le)) (by positivity))
  rw [pow_add (2^n : ℝ), mul_comm G.s n, pow_mul (2:ℝ) n]
  exact le_of_eq (by ring)

lemma growth_zero (hp : G.ready P) (h : Growth G P f 0) (X) : f X = 0 := by
  obtain ⟨M,hm,h⟩ := h
  by_contra hx
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (M * (P 1).mass X / |f X|)
    (by norm_num : (1:ℝ) < 2)
  obtain ⟨n,hn,w⟩ := ((eventually_ge_atTop i).and h).exists
  have g := (div_lt_iff₀ (abs_pos.mpr hx)).mp
    (hi.trans_le (pow_le_pow_right₀ (by norm_num) hn))
  specialize w X
  rw [pow_succ, ← pow_mul, mul_comm n] at w
  linarith only [w, mul_lt_mul_of_pos_left g (by positivity : (0:ℝ) < 2^(G.s*n)),
    mul_le_mul_of_nonneg_left (G.mass_growth hp (G.s*n) X).1 hm.le]

def diff (a : Bow C) (r : ℝ) (f : C → ℝ) (j : ℕ) (X : C) : ℝ :=
  f X - r^j * f ((a^j).T.obj X)

lemma diff_aperture (ha : Axis P a r f) (j : ℕ) :
    Axis P a r (diff a r f j) := by
  obtain ⟨d,c,T,s,hc,hs,z,w,u,v,m,h⟩ := ha
  refine ⟨d,c,T,s,hc,hs,z,w,u,v,m, fun i X => ?_⟩
  obtain ⟨p,hp,p'⟩ := h i X
  obtain ⟨q,hq,q'⟩ := h (i+j) X
  refine ⟨p - Polynomial.C (r^j)*q,(Polynomial.natDegree_sub_le ..).trans
    (max_le hp ((Polynomial.natDegree_C_mul_le ..).trans hq)), fun k => ?_⟩
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, p', q', pow_add, diff,
    mul_sub, mul_left_comm (r^j)]
  rfl

/-- One difference gains an order: sample with spacing 2^n. -/
lemma diff_growth_one {k : ℕ} (ha : Axis P a r f)
    (hg : Growth G P f (k+1)) : Growth G P (diff a r f 1) k := by
  obtain ⟨d,c,T,s,hc,hs,t₀,t₁,s₀,s₁,v,h⟩ := ha
  obtain ⟨M,hm,g⟩ := hg
  obtain ⟨L,hl,lip⟩ := rescale d
  refine ⟨L*M*2,by positivity, ?_⟩
  filter_upwards [g, G.higher (c*d)] with n gn hn
  intro X
  obtain ⟨p,hp,e⟩ := h 0 X
  simp at e
  have eq : diff a r f 1 X = p.eval 0 - p.eval 1 := by
    simpa [diff,t₀,t₁,s₀,s₁] using (congrArg₂ (· - ·) (e 0).symm (e 1).symm)
  rw [eq]
  have pos := (P (G.b^(G.s*n))).mass_nonneg X
  have z := lip p hp n (M * (2^n)^(k+1) * (2*(P (G.b^(G.s*n))).mass X) / (2^n)^(G.s+1))
    (by positivity) (fun i hi => by
      rw [e, le_div_iff₀' (by positivity)]
      rw [abs_mul, abs_of_nonneg (hs _), mul_left_comm]
      refine (mul_le_mul_of_nonneg_left (gn _) (hs _)).trans ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left (v _ (G.one_pow _) _ ?_ X) (by positivity)
      refine le_trans ?_ hn
      push_cast
      rw [mul_comm (2^n : ℝ), mul_assoc]
      gcongr)
  rw [← mul_div_assoc, le_div_iff₀' (by positivity), pow_succ _ k] at z
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^n)
  linarith only [z]

/-- Same with a block of any fixed length, by telescoping.
The constants don't matter here. -/
lemma diff_growth {k : ℕ} (ha : Axis P a r f)
    (hg : Growth G P f (k+1)) (j : ℕ) : Growth G P (diff a r f j) k := by
  induction j with
  | zero =>
    refine ⟨1, by norm_num, Eventually.of_forall (fun n X => ?_)⟩
    simp [diff]
    have := (P (G.b^(G.s*n))).mass_nonneg X
    positivity
  | succ j ih =>
    obtain ⟨M,hm,v⟩ := diff_growth_one ha hg
    obtain ⟨L,hl,w⟩ := ih
    obtain ⟨d,c,T,s,hc,hs,_,t₁,_,s₁,h,_⟩ := ha
    refine ⟨M+2*L, by positivity, ?_⟩
    filter_upwards [v,w,G.higher c] with n hn kn hi
    intro X
    have e : diff a r f (j+1) X = diff a r f 1 X + s 1 * diff a r f j (T 1 X) := by
      simp only [diff,pow_succ' _ j,t₁,s₁,pow_one]
      rw [mul_sub, mul_assoc, ← add_sub_assoc, sub_add_cancel]
      rfl
    rw [e]
    have m := h _ (G.one_pow (G.s*n)) 1
      (le_trans (mul_le_mul_of_nonneg_left (by simp; exact one_le_pow₀ (by norm_num)) hc) hi) X
    apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le ..) (by positivity))
    rw [abs_mul, abs_of_nonneg (hs 1)]
    linarith only [hn X, mul_le_mul_of_nonneg_left (kn (T 1 X)) (hs 1),
      mul_le_mul_of_nonneg_left m
      (by positivity : 0 ≤ L * (2^n)^k)]

lemma difference_aux (hp : G.ready P) {k : ℕ} (ha : Axis P a r f)
    (hg : Growth G P f k) (j : ℕ) (X : C) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ i : ℕ, 0 < i → i ≤ k → |r^(i*j) * f ((a^(i*j)).T.obj X)| ≤ b) :
    |f X| ≤ 3^k * b := by
  induction k generalizing f b with
  | zero =>
    rw [growth_zero hp hg,abs_zero]
    positivity
  | succ k ih =>
    have d := ih (diff_aperture ha j) (diff_growth ha hg j) (2*b) (by positivity)
      (fun i pi hi => by
        have w := h (i+1) (by omega) (by omega)
        rw [Nat.succ_mul,pow_add,pow_add,mul_assoc] at w
        rw [two_mul,diff,mul_sub]
        exact (abs_sub ..).trans (add_le_add (h _ pi (by omega)) w))
    unfold diff at d
    have one := h 1 (by omega) (by omega)
    rw [one_mul] at one
    rw [pow_succ]
    linarith only [abs_sub_abs_le_abs_sub (f X) (r^j * f ((a^j).T.obj X)),
      one,d, le_mul_of_one_le_left hb (one_le_pow₀ (by norm_num) : (1:ℝ) ≤ 3^k)]

/-- Recover the value at zero-aperture from iterates with
positive aperture, even taking an arbitrarily long stride.
Cost is uniform (depends just on grid geometry). -/
public lemma difference (hp : G.ready P) (ha : Axis P a r f) {M : ℝ} (hm : 0 < M)
    (h : ∀ X, |f X| ≤ M * (P 1).mass X)
    (j : ℕ) (X : C) (b : ℝ) (hb : 0 ≤ b)
    (pos : ∀ i : ℕ, 0 < i → i ≤ G.s+1+G.s → |r^(i*j) * f ((a^(i*j)).T.obj X)| ≤ b) :
    |f X| ≤ 3^(G.s+1+G.s) * b :=
  difference_aux hp ha (growth hp hm h) j X b hb pos

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal
