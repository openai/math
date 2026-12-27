module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Coefficients
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Upgrade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Slice

/-!
# Operations on modular coefficient sequences

Multiplying coefficients by periodic weights or extracting those
on a subsequence of multiples preserves being a congruence cusp
form (at some principal level). Restore Γ₀ invariance from the
Euler recurrences at almost all primes.

In particular:
* twisting and depletion (used with Euler systems, also at level
  with degree-one factors);
* weak modularity from an unnormalized nonzero form with the
  recurrence almost everywhere.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open Common Filter CongruenceSubgroup
open scoped UpperHalfPlane

open Nat (Primes)

/-- The sequence is the q-expansion of a weight-two congruence cusp form. -/
def HasForm (a : ℕ → ℂ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∃ f, IsCuspForm (Gamma N) 2 f ∧ QSeries 1 f a

namespace HasForm

variable {a : ℕ → ℂ}

theorem smul (h : HasForm a) (c : ℂ) : HasForm (fun n => c * a n) := by
  obtain ⟨N,hN,f,hf,h⟩ := h
  exact ⟨_,hN,_,hf.smul c,h.smul c⟩

theorem twist (h : HasForm a) {D : ℕ} (hD : 0 < D) {χ : ℕ → ℂ}
    (hχ : Function.Periodic χ D) : HasForm (fun n => χ n * a n) := by
  obtain ⟨N,hN,f,hf,h⟩ := h
  have : NeZero D := ⟨hD.ne'⟩
  have : NeZero N := ⟨hN.ne'⟩
  exact ⟨_,by positivity,h.change hf hχ⟩

theorem subseq (h : HasForm a) {d : ℕ} (hd : 0 < d) :
    HasForm (fun n => a (d*n)) := by
  obtain ⟨N,hN,f,hf,h⟩ := h
  have : NeZero d := ⟨hd.ne'⟩
  have hc : CongForm 2 f := ⟨N,hN.ne',hf.form⟩
  have hu : CongForm 2 (Hecke.U d f) := by
    rw [Hecke.U_apply]
    exact (CongForm.submodule 2).sum_mem (fun _ _ => hc.slash _)
  obtain ⟨L,hL,hu⟩ := hu
  exact ⟨L,Nat.pos_of_ne_zero hL,_,⟨hu,hf.vanishing.heckeU d⟩,h.heckeU d⟩

theorem zero (h : HasForm a) : a 0 = 0 := by
  obtain ⟨_,_,_,hf,h⟩ := h
  exact (h.vanishes_iff zero_lt_one).mp hf.vanishing.vanishes

theorem modular {a : ℕ → ℤ} {t d : Primes → ℤ} (h : HasForm (fun n => a n))
    (ha : Blend.Law t d a) (hd : ∀ᶠ q in cofinite, d q = q.val) :
    ModularSeries a := by
  obtain ⟨N,hN,f,hf,h⟩ := h
  have : NeZero N := ⟨hN.ne'⟩
  refine ⟨_,hN,_,⟨Hecke.upgrade hf.form (h.period one_ne_zero) ?_,hf.vanishing⟩,h⟩
  filter_upwards [hd] with q hq
  have e : Hecke.T q f = (t q:ℂ) • f := by
    apply (h.heckeT q).ext
    convert h.smul (t q:ℂ) using 1
    funext n
    rw [ha.recu]
    split_ifs <;> simp [hq]
  rw [e]
  exact hf.invariant.smul _

end HasForm

theorem ModularSeries.hasForm {a} (h : ModularSeries a) :
    HasForm (fun n => a n) := by
  obtain ⟨N,hN,f,hf,h⟩ := h
  exact ⟨_,hN,_,hf.mono (gamma_le_gamma0 _),h⟩

/-- Quadratic twists; also masks. -/
theorem ModularSeries.twist {a} (h : ModularSeries a)
    {t d} (ha : Blend.Law t d a) (hd : ∀ᶠ q in cofinite, d q = q.val)
    (χ : ℕ →* ℤ) {D : ℕ} (hD : 0 < D)
    (hp : Function.Periodic χ D)
    (hχ : ∀ᶠ q : Primes in cofinite, χ q ^ 2 = 1) :
    ModularSeries (fun n => χ n * a n) := by
  apply HasForm.modular _ (ha.twist χ)
  · filter_upwards [hd,hχ] with q hdq hχq
    rw [hχq,hdq,one_mul]
  · push_cast
    exact h.hasForm.twist hD fun n => by simp [hp n]

private theorem outside (S : Finset Primes) :
    ∀ᶠ q in cofinite, q ∉ S := by
  simp

theorem Series.eventually_det (S : Finset Primes) :
    ∀ᶠ q in cofinite, det S q = q.val := by
  filter_upwards [outside S] with q hq
  exact _root_.ite_eq_right hq

variable {E : EC ℚ}

open Series in
theorem Weak.eventually' (h : Weak E) :
    ∀ᶠ T : Finset Primes in atTop, ∃ a, Series E T a ∧ ModularSeries a := by
  obtain ⟨S,a,ha,h⟩ := h
  filter_upwards [eventually_ge_atTop S] with T ht
  refine ⟨_,ha.enlarge ht, h.twist ha.law (eventually_det _) _
    (den_pos T) (mask_periodic _) ?_⟩
  filter_upwards [outside T] with q hq
  simp [mask_prime,dvd_den,hq]

private theorem outside_dvd (d : ℕ) (hd : d ≠ 0) :
    ∀ᶠ q : Primes in cofinite, ¬ q.val ∣ d := by
  filter_upwards [outside (d.primeFactors.subtype Nat.Prime)] with q hq
  have h : q.val ∉ d.primeFactors := mt Finset.mem_subtype.mpr hq
  simpa [Nat.mem_primeFactors,q.prop,hd] using h

private theorem outside_exists {P : Primes → Prop} (h : ∀ᶠ q in cofinite, P q) :
    ∃ S : Finset Primes, ∀ q ∉ S, P q := by
  exact ⟨(eventually_cofinite.mp h).toFinset,fun _ hq => by simpa using hq⟩

open Series

variable {u : ℕ → ℂ}

private theorem sample {S a} (ha : Series E S a) (d : ℕ)
    (hu : u 0 = 0)
    (hrec : ∀ q ∉ S, ¬ q.val ∣ d ∧ ∀ n,
      u (q.val*n) = a q * u n - (if q.val ∣ n then q.val * u (n/q.val) else 0))
    (n : ℕ) :
    mask (den S) n * u (d*n) = a n * u d := by
  induction n using Blend.induction with
  | hz => simp [hu,ha.zero]
  | ho => simp [ha.one]
  | hs q n hn hm =>
    by_cases hq : q ∈ S
    · simp [ha.delete q hq,mask_prime,dvd_den,hq]
    have hone : mask (den S) q = 1 := by simp [mask_prime,dvd_den,hq]
    obtain ⟨hd,r⟩ := hrec q hq
    rw [ha.hecke q hq, map_mul, hone, one_mul, mul_left_comm d, r]
    simp only [q.prop.dvd_mul,hd,false_or]
    split_ifs with h
    · rw [Nat.mul_div_assoc _ h]
      have eq : mask (den S) (n/q.val) = mask (den S) n := by
        conv_rhs => rw [← Nat.mul_div_cancel' h,map_mul,hone,one_mul]
      rw [eq] at hm
      push_cast
      linear_combination (a q : ℂ)*hn - (q.val:ℂ)*hm
    · push_cast
      linear_combination (a q : ℂ)*hn

theorem HasForm.weak (hu : HasForm u)
    (hne : ∃ n, u n ≠ 0)
    (hrec : ∀ᶠ q : Nat.Primes in cofinite, ∀ t, MatchFactor E q t →
      ∀ n, u (q.val * n) = t * u n -
        (if q.val ∣ n then q.val * u (n / q.val) else 0))
    (he : ∀ᶠ q in cofinite, ∃ t, MatchFactor E q t) :
    Weak E := by
  obtain ⟨d,hd⟩ := hne
  have hd0 : d ≠ 0 := fun eq => hd (eq.symm ▸ hu.zero)
  obtain ⟨S,hS⟩ := outside_exists (hrec.and (he.and (outside_dvd d hd0)))
  obtain ⟨a,ha⟩ := exists_of_match (fun q hq => (hS q hq).2.1)
  refine ⟨S,a,ha,HasForm.modular ?_ ha.law (eventually_det _)⟩
  have hx := hu.subseq (Nat.pos_of_ne_zero hd0)
  have hy := hx.twist (den_pos S) (χ := fun n => mask (den S) n) (fun n => by
    exact congrArg _ (mask_periodic _ n))
  convert hy.smul (u d)⁻¹ using 1
  funext n
  rw [sample ha d hu.zero, mul_comm _ (u d), inv_mul_cancel_left₀ hd]
  exact fun q hq => ⟨(hS _ hq).2.2,(hS _ hq).1 _ (ha.factor q hq)⟩


/-- Exhibiting a modular eigensystem, with Hecke polynomials matching a
given sequence almost everywhere and nonvanishing U-data requested at `D`.
The unspecified primes might for instance be depleted. -/
def Exhibits (t : Primes → ℤ) (D : Finset Primes) : Prop :=
  ∃ w d a, Blend.Law w d a ∧ ModularSeries a ∧
    (∀ᶠ q in cofinite, w q = t q ∧ d q = q.val) ∧
    ∀ q ∈ D, w q ≠ 0 ∧ d q = 0

namespace Exhibits

variable {t : Primes → ℤ} {D : Finset Primes}

lemma twist (h : Exhibits t D) {s : Primes → ℤ} (χ : ℕ →* ℤ)
    {m : ℕ} (hm : 0 < m) (hp : Function.Periodic χ m)
    (hs : ∀ᶠ q : Primes in cofinite, χ q ^ 2 = 1 ∧ χ q * t q = s q)
    (hd : ∀ q ∈ D, χ q ≠ 0) :
    Exhibits s D := by
  obtain ⟨w,d,a,ha,h,hco,hD⟩ := h
  refine ⟨_,_,_,ha.twist χ, h.twist ha (hco.mono fun _ => And.right)
    χ hm hp (hs.mono fun _ => And.left), ?_, ?_⟩
  · filter_upwards [hs,hco] with q hq he
    rw [hq.1,he.1,he.2,hq.2,one_mul]; exact ⟨rfl,rfl⟩
  · exact fun q hq => ⟨mul_ne_zero (hd q hq) (hD q hq).1,by rw [(hD q hq).2,mul_zero]⟩


lemma weak (h : Exhibits t D) (he : ∀ᶠ q in cofinite, MatchFactor E q (t q)) :
    Weak E := by
  obtain ⟨w,d,a,ha,h,hco,-⟩ := h
  apply h.hasForm.weak ⟨1,by simp [ha.one]⟩ _ (he.mono fun _ hm => ⟨_,hm⟩)
  filter_upwards [he,hco] with q hm hd z hz n
  rw [hz.inj hm,ha.recu,hd.1,hd.2]
  split_ifs <;> simp

end Exhibits

namespace Blend

variable {q : Primes} {t d : ℤ}

/-- Twist local parameters by a sign. -/
theorem Pair.sign (h : Pair q t d) (u : ℤˣ) :
    Pair q (u.val * t) d := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  obtain ⟨x,y,ha,hm,hx,hy⟩ := h
  exact ⟨-x,-y,by simp [← ha,add_comm],by simp [hm],by rwa [norm_neg],by rwa [norm_neg]⟩

theorem Pair.sq_one (q : Primes) (ht : t^2 = 1) : Pair q t 0 := by
  have hq : (1 : ℝ) ≤ q.val := by exact_mod_cast q.prop.one_lt.le
  refine ⟨t,0,by simp,by simp,le_trans ?_ (Real.one_le_rpow hq (by norm_num)),
    by rw [norm_zero]; positivity⟩
  rcases sq_eq_one_iff.mp ht with rfl | rfl <;> simp

open Asymptotics in
theorem Law.growth {w d : Primes → ℤ} {a} (ha : Law w d a) (h : ∀ q, Pair q (w q) (d q)) :
    (fun n => (a n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  obtain ⟨C,_,hb⟩ := ha.bound h (s:=3/4) (by norm_num)
  rw [isLittleO_iff]
  intro ε hε
  have hm : Tendsto (fun n : ℕ => (n : ℝ)^(1/4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hm.eventually (eventually_ge_atTop (C/ε)), eventually_gt_atTop 0]
    with n h hn
  rw [Real.norm_eq_abs, Real.norm_natCast]
  calc
    _ ≤ C * (n:ℝ)^(3/4 : ℝ) := hb n
    _ ≤ ε * (n:ℝ)^(1/4 : ℝ) * (n:ℝ)^(3/4 : ℝ) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀' hε).mp h) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add (by positivity)]; norm_num

end Blend
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
