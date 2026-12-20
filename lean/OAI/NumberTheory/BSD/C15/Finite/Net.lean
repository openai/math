module

public import OAI.NumberTheory.BSD.C15.Finite.Binary
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.NumberTheory.SumPrimeReciprocals

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C15.PK
open Polynomial Real Filter

def FermatCong (f : ℤ[X]) (h q r : ℕ) : Prop :=
  ∃ a b : ℤ[X], r * (q+1) + a.natDegree ≤ h ∧
    f = (X^q - X)^r * a + C ((q:ℤ)^r) * b

/-- One integral polynomial for many primes. -/
structure Net where
  h : ℕ
  pos : 0 < h
  f : ℤ[X]
  nz : f ≠ 0
  degree : f.natDegree ≤ h
  coeff (i : ℕ) : |(f.coeff i:ℝ)| ≤ exp (8*h)
  ps : Finset Nat.Primes
  r : Nat.Primes → ℕ
  dvd {q} : q ∈ ps → r q ∣ h
  cong {q} : q ∈ ps → FermatCong f h q (r q)

namespace Net

private theorem primes {good : Nat.Primes → Prop} (hg : ∀ᶠ q in cofinite, good q)
    (x : ℝ) (hx : 0 ≤ x) :
    ∃ s : Finset Nat.Primes, (∀ q ∈ s, good q) ∧
      ∑ q ∈ s, log q / q ∈ Set.Icc x (x + 1) := by
  classical
  by_contra hn
  have two (q : Nat.Primes) : (2:ℝ) ≤ q := by exact_mod_cast q.2.two_le
  have pos (q : Nat.Primes) : (0:ℝ) < q := lt_of_lt_of_le (by norm_num) (two q)
  have bound (s : Finset Nat.Primes) (hs : ∀ q ∈ s, good q) :
      ∑ q ∈ s, log q / q ≤ x := by
    induction s using Finset.induction_on with
    | empty => simpa
    | @insert q s hq ih =>
      by_contra! hlo
      apply hn
      refine ⟨_, hs, hlo.le, ?_⟩
      rw [Finset.sum_insert hq, add_comm x]
      apply add_le_add _ (ih fun _ h => hs _ (Finset.mem_insert_of_mem h))
      exact (div_le_one (pos q)).mpr
        ((log_le_sub_one_of_pos (pos q)).trans (sub_le_self _ zero_le_one))
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hsum : Summable (fun q : Nat.Primes => if good q then log q / q else 0) := by
    apply summable_of_sum_le (c := x)
    · intro q
      exact ite_nonneg (div_nonneg
        (hlog.le.trans (log_le_log (by norm_num) (two q))) (pos q).le) le_rfl
    intro s
    rw [← Finset.sum_filter]
    exact bound _ fun _ h => (Finset.mem_filter.mp h).2
  apply Nat.Primes.not_summable_one_div
  apply (hsum.div_const (log 2)).of_norm_bounded_eventually
  filter_upwards [hg] with q hq
  rw [Real.norm_of_nonneg (one_div_nonneg.mpr (pos q).le), ite_eq_left hq,
    le_div_iff₀ hlog, div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_right (log_le_log (by norm_num) (two q)) (pos q).le

private theorem schedule {good : Nat.Primes → Prop} (hg : ∀ᶠ q in cofinite, good q)
    (B : ℝ) :
    ∃ (s : Finset Nat.Primes) (d : ℕ) (r : Nat.Primes → ℕ),
      0 < d ∧ (∀ q ∈ s, good q) ∧
      (∀ q ∈ s, r q ∣ 2 * d ∧ r q * (q.val + 1) ≤ d) ∧
      B * ↑(2*d) < ∑ q ∈ s, r q * log q ∧
      ∑ q ∈ s, ↑(r q * q.val) * (r q * log q) ≤ (↑d:ℝ)^2 * 2 := by
  -- d = T * prod; r q * q * T = d.
  obtain ⟨T, hT⟩ := exists_nat_gt (max 2 (2*B))
  obtain ⟨h2, hB⟩ := max_lt_iff.mp hT
  have hT2 : 2 ≤ T := by exact_mod_cast h2.le
  have hT0 : 0 < T := Nat.zero_lt_of_lt hT2
  obtain ⟨s, hgood, hlo, hhi⟩ := primes hg ((T:ℝ)^2) (sq_nonneg _)
  let p := ∏ q ∈ s, q.val
  have hp : 0 < p := Finset.prod_pos (fun q _ => q.2.pos)
  let r (q : Nat.Primes) := p / q.val
  have hr (q) (hq : q ∈ s) : r q * q.val = p :=
    Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ hq)
  have hs : ∑ q ∈ s, r q * log q = (p:ℝ) * ∑ q ∈ s, log q / q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← hr q hq, Nat.cast_mul, mul_assoc,
      mul_div_cancel₀ _ (by exact_mod_cast q.2.ne_zero)]
  refine ⟨s, p*T, r, Nat.mul_pos hp hT0, hgood, fun q hq => ?_, ?_, ?_⟩
  · rw [← hr q hq]
    refine ⟨dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _, ?_⟩
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _
      ((show q.val + 1 ≤ q.val * 2 by simpa [mul_two] using q.2.one_le).trans
        (Nat.mul_le_mul_left _ hT2))
  · rw [hs]
    push_cast
    calc
      _ = (p:ℝ) * (2 * B * T) := by ring
      _ < _ := by
        apply mul_lt_mul_of_pos_left _ (by exact_mod_cast hp)
        refine lt_of_lt_of_le ?_ hlo
        rw [sq]
        exact mul_lt_mul_of_pos_right hB (by exact_mod_cast hT0)
  · calc
      _ = (p:ℝ) * ∑ q ∈ s, r q * log q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [hr q hq]
      _ ≤ (p:ℝ) * (p * ((T:ℝ)^2 * 2)) := by
        rw [hs]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine hhi.trans ?_
        rw [mul_two]
        exact add_le_add le_rfl (one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 2).trans h2.le))
      _ = _ := by rw [Nat.cast_mul, mul_pow, sq (p:ℝ)]; simp only [mul_assoc]

private theorem pigeon {M : Type*} [Fintype M] [AddCommGroup M]
    {d : ℕ} (hd : 0 < d) {x : ℝ} (hM : log (Fintype.card M) < d * x)
    (g : ℤ[X] → M) (hg : ∀ p q, g (p - q) = g p - g q) :
    ∃ f : ℤ[X], f ≠ 0 ∧ f.natDegree ≤ d ∧ (∀ i, |(f.coeff i:ℝ)| ≤ exp x) ∧ g f = 0 := by
  let vals (u : Fin d → Fin ⌈exp x⌉₊) (i : Fin d) : ℤ := (u i).val
  obtain ⟨u, v, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun u => g (ofFn d (vals u))) (by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      rw [log_lt_iff_lt_exp (by positivity), exp_nat_mul] at hM
      have h := hM.trans_le (pow_le_pow_left₀ (exp_pos _).le (Nat.le_ceil _) d)
      exact_mod_cast h)
  refine ⟨ofFn d (vals u - vals v), ?_, (ofFn_natDegree_lt hd _).le, fun i => ?_, ?_⟩
  · rw [_root_.map_sub, sub_ne_zero, Ne, (injective_ofFn _).eq_iff]
    intro h
    exact hne (funext fun j => Fin.ext (Int.ofNat_inj.mp (congrFun h j)))
  · rcases lt_or_ge i d with hi|hi
    · rw [ofFn_coeff_eq_val_of_lt _ hi, Pi.sub_apply, Int.cast_sub, abs_sub_le_iff]
      simp only [vals, Int.cast_natCast]
      exact ⟨(sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.lt_ceil.mp (u _).isLt).le,
        (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.lt_ceil.mp (v _).isLt).le⟩
    · rw [ofFn_coeff_eq_zero_of_ge _ hi, Int.cast_zero, abs_zero]
      exact (exp_pos _).le
  · rw [_root_.map_sub, hg, he, sub_self]

private theorem dfermat (q : Nat.Primes) :
    (X^q.val - X : ℤ[X]).natDegree ≤ q.val :=
  (natDegree_sub_le ..).trans (by simpa using q.2.one_le)

private def rem (q : Nat.Primes) (r : ℕ) (f : ℤ[X]) (i : Fin (r * q.val)) : ZMod (q.val^r) :=
  ((f %ₘ ((X^q.val - X)^r)).coeff i : ℤ)

private theorem congr_rem {q : Nat.Primes} {d r : ℕ} (hr : r * (q.val + 1) ≤ d)
    {f : ℤ[X]} (hf : f.natDegree ≤ d) (hz : rem q r f = 0) :
    FermatCong f (2*d) q r := by
  let m : ℤ[X] := (X^q.val - X)^r
  have hm : m.Monic := ((monic_X_pow _).sub_of_left (by simpa using q.2.one_lt)).pow _
  have hd : m.natDegree ≤ r * q.val :=
    (natDegree_pow_le ..).trans (Nat.mul_le_mul_left _ (dfermat q))
  have : C ((q:ℤ)^r) ∣ f %ₘ m := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rcases lt_or_ge i (r * q.val) with hi|hi
    · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact congrFun hz ⟨i, hi⟩
    · have h : (f %ₘ m).degree < i :=
        (degree_modByMonic_lt f hm).trans_le (degree_le_natDegree.trans
          (by exact_mod_cast hd.trans hi))
      rw [coeff_eq_zero_of_degree_lt h]
      exact dvd_zero _
  obtain ⟨b, hb⟩ := this
  refine ⟨f /ₘ m, b, ?_, ?_⟩
  · rw [natDegree_divByMonic f hm, two_mul]
    exact Nat.add_le_add hr ((Nat.sub_le ..).trans hf)
  · rw [← hb, add_comm]
    exact (modByMonic_add_div f m).symm

theorem exists_large {good : Nat.Primes → Prop} (hg : ∀ᶠ q in cofinite, good q)
    (B : ℝ) :
    ∃ N : Net, (∀ q ∈ N.ps, good q) ∧ B * N.h < ∑ q ∈ N.ps, N.r q * log q := by
  obtain ⟨s, d, r, hd, hgood, hr, hlarge, hcost⟩ := schedule hg B
  classical
  have hnz (q : Nat.Primes) : NeZero (q.val ^ r q) := ⟨pow_ne_zero _ q.2.ne_zero⟩
  have hcard :
      log (Fintype.card (∀ q : s, Fin (r q * q.val.val) → ZMod (q.val.val ^ r q))) <
      d * (8 * ↑(2*d)) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_prod,
      Nat.cast_pow]
    rw [Real.log_prod (by
      intro q _
      exact pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr q.val.2.ne_zero)))]
    simp only [Real.log_pow]
    rw [← Finset.sum_attach] at hcost
    apply hcost.trans_lt
    rw [sq]
    push_cast
    calc
      _ < (d:ℝ) * d * 16 := mul_lt_mul_of_pos_left (by norm_num) (by positivity)
      _ = _ := by ring
  obtain ⟨f, hf, hfd, hcoeff, hz⟩ :=
    pigeon hd hcard (fun f q => rem q (r q) f) (by
      intro f g
      funext q i
      simp [rem, sub_modByMonic])
  refine ⟨⟨2*d, Nat.mul_pos (by decide) hd, f, hf, hfd.trans (by omega), hcoeff, s, r,
    fun hq => (hr _ hq).1, ?_⟩, hgood, hlarge⟩
  intro q hq
  exact congr_rem (hr _ hq).2 hfd (congrFun hz ⟨q,hq⟩)

variable {W A : Type*} [AddCommMonoid W] [CommRing A]
  {S : Sections W A} {T : Test S} {p : Fin 2 → A} {a : W}
  (N : Net) {q : Nat.Primes}

theorem rpos (hq : q ∈ N.ps) : 0 < N.r q := Nat.pos_of_dvd_of_pos (N.dvd hq) N.pos

/-- If a power test is killed at the q-test and by q itself, the form
is killed with exponent divided by r_q. -/
theorem kill (hq : q ∈ N.ps) {u v t : ℚ}
    (hp : S.Pair a p) (he : T.Kill (a + q.val • a) (fermat q p) u)
    (hv : T.Kill 0 (q:A) v) (ht : u + v ≤ ↑(N.r q) * t) :
    T.Kill (N.h • a) (bval N.f N.h p) t := by
  have hr : (0:ℚ) < N.r q := by exact_mod_cast N.rpos hq
  obtain ⟨b, c, hd, hf⟩ := N.cong hq
  obtain ⟨k, hk, heq⟩ : ∃ k, b.natDegree ≤ k ∧ N.h = N.r q * (q.val+1) + k :=
    ⟨N.h - N.r q * (q.val+1), by omega, by omega⟩
  have hd : (X^q.val - X : ℤ[X]).natDegree ≤ q.val+1 :=
    (dfermat q).trans (Nat.le_succ _)
  have hd' : ((X^q.val - X : ℤ[X])^(N.r q)).natDegree ≤ N.r q * (q.val+1) :=
    (natDegree_pow_le ..).trans (Nat.mul_le_mul_left _ hd)
  rw [hf, bval_add, bval_C_mul, map_pow, map_natCast]
  refine Test.Kill.mono (u := u / N.r q + v / N.r q) ?_
    (by rwa [← add_div, div_le_iff₀' hr])
  apply Test.Kill.add
  · rw [heq, bval_mul hd' hk, bval_pow hd, bval_fermat,
      add_smul, mul_smul, add_smul, one_smul, add_comm (_ • a) a]
    apply Test.Kill.mul _ (hp.bval ..)
    apply Test.Kill.pow
    rwa [mul_div_cancel₀ u hr.ne']
  · have h : T.Kill (N.r q • (0:W)) ((q:A)^N.r q) (v / N.r q) := by
      apply Test.Kill.pow
      rwa [mul_div_cancel₀ v hr.ne']
    exact (h.mul (hp.bval c N.h)).congr (by rw [smul_zero, zero_add]) rfl

end Net

section rational
variable {W A : Type*} [AddCommMonoid W] [CommRing A]
  {S : Sections W A} {T : Test S} {p : Fin 2 → A} {a : W} {u v : ℚ}

private theorem kill_pow_sub {x y : A}
    (h : T.Kill a (x - y) v) (hx : S.Sec a x) (hy : S.Sec a y) (q : ℕ) :
    T.Kill (q • a) (x^q - y^q) v := by
  cases q with
  | zero =>
    rw [zero_smul, pow_zero, pow_zero, sub_self]
    exact T.kill_zero S.zero h.pos
  | succ q =>
    rw [← geom_sum₂_mul, succ_nsmul]
    apply h.mul_left
    refine (hx.pow q).zero.sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    exact ((hx.pow i).mul (hy.pow _)).congr
      (by rw [← add_smul]; exact congrArg (· • a) (by omega)) rfl

theorem kill_nonfixed {α β : A} {q : ℕ}
    (ha : S.Sec 0 α) (hb : S.Sec 0 β) (hinv : β * (α^q - α) = 1)
    (hp : S.Pair a p)
    (he : T.Kill (a + q • a) (fermat q p) u)
    (h : T.Kill a (p 1 - α * p 0) v)
    (i : Fin 2) :
    T.Kill a (p i) (v + ↑(q+1) * (u+v+v)) := by
  have hz : T.Kill ((q+1) • a) ((α^q - α) * p 0 ^ (q+1)) (u+v+v) :=
    ((he.sub ((kill_pow_sub h (hp 1) ((hp 0).const_mul ha) q).mul_left (hp 0))).add
      (h.mul ((hp 0).pow q))).congr
      (by rw [add_smul, one_smul, add_comm])
      (by simp only [fermat, bracket, Pi.pow_apply, mul_pow, pow_succ]; ring)
  have hz' := hz.const_mul hb
  rw [← mul_assoc, hinv, one_mul] at hz'
  have hz'' := hz'.root (hp 0) (Nat.succ_pos _)
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · exact hz''.mono (le_add_of_nonneg_left h.pos.le)
  · exact (h.add (hz''.const_mul ha)).congr rfl (sub_add_cancel ..)

end rational
end OAI.NumberTheory.BSD.C15.PK
