module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Radius.Gauss
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Arithmetic radius bound for extracting a square root

Assume that for a germ f, the products

    rotate_i f × H_{e,j}(rotate_k f)

are known to have a certain radius (Gauss boundedness) —
at the cost of **independent** intercepts for every triple, all that matters
is the slope.

Then f has this radius, up to slope loss −(log|4|)/q where q is
the rotation modulus.

First we give the heart of the proof, for f concentrated in nonnegative
multiples of q, with nonzero constant term, and H-scale q. `dyadic` isolates
each residue class modulo `q` by taking weighted sums of rotations, then
recombines these bounds for the full series.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Radius
open Laurent Filter Topology Real Finset

variable {v : AbsoluteValue ℂ ℝ} {a b C : ℝ} {f g : ℂ → ℂ} {q : ℕ}

@[expose] def loss (v : AbsoluteValue ℂ ℝ) := -(2 * log (v 2))

private lemma two_pos (v : AbsoluteValue ℂ ℝ) : 0 < v 2 := v.pos (by norm_num)

private lemma two_le (hv : IsNonarchimedean v) : v 2 ≤ 1 := by
  simpa using hv.apply_natCast_le_one (n := 2)

lemma loss_nonneg (hv : IsNonarchimedean v) : 0 ≤ loss v := by
  have h := log_nonpos (two_pos v).le (two_le hv)
  unfold loss; linarith

private structure Sparse (q : ℕ) (f : ℂ → ℂ) : Prop where
  starts : Starts 0 f
  dvd : ∀ n : ℤ, coeff n f ≠ 0 → (q:ℤ) ∣ n

private lemma Sparse.mul (hf : Sparse q f) (hg : Sparse q g) :
    Sparse q (f*g) := by
  refine ⟨hf.starts.mul hg.starts, fun n h => ?_⟩
  rw [conv hf.starts hg.starts] at h
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hi
  simpa using dvd_add (hf.dvd _ h₁) (hg.dvd _ h₂)

private lemma Sparse.mode (hf : Sparse q f) (hq : 0 < q) {n : ℤ} (h : coeff n f ≠ 0) :
    ∃ j : ℕ, n = (q:ℤ)*j := by
  obtain ⟨i,rfl⟩ := hf.dvd _ h
  have hi : 0 ≤ i := by
    by_contra! hn; exact h (hf.starts.coeff_eq_zero
      (mul_neg_of_pos_of_neg (by positivity) hn))
  exact ⟨i.toNat, by rw [Int.toNat_of_nonneg hi]⟩

private lemma choose_at (hq : 0 < q) (i j : ℕ) :
    Ring.choose (((q*i:ℤ):ℂ)/q) j = (i.choose j : ℂ) := by
  push_cast
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hq.ne'), Ring.choose_natCast]

private lemma Sparse.fit_H (hv : IsNonarchimedean v)
    (hf : Sparse q f) (hq : 0 < q) (hc : Fits v b C f) (j : ℕ) :
    Fits v b C (H q j f) := by
  refine ⟨mero_H hc.mero .., fun n => le_trans ?_ (hc.le n)⟩
  rw [coeff_H hc.mero]
  by_cases he : coeff n f = 0
  · rw [he,mul_zero]
  obtain ⟨i,rfl⟩ := hf.mode hq he
  rw [choose_at hq, map_mul]
  exact mul_le_of_le_one_left (v.nonneg _)
    (hv.apply_natCast_le_one (by simp) (map_one v))

private lemma Sparse.coeff_hit (hf : Sparse q f) (hq : 0 < q) (j : ℕ) :
    coeff (q*j) (f * H q j f) = coeff 0 f * coeff (q*j) f := by
  have hm := hf.starts.meromorphicAt
  have hs : Starts (q*j) (H q j f) := by
    refine starts_iff.mpr ⟨mero_H hm .., fun n hn => ?_⟩
    rw [coeff_H hm]
    by_cases he : coeff n f = 0
    · rw [he, mul_zero]
    obtain ⟨i,rfl⟩ := hf.mode hq he
    have : i < j := by
      exact_mod_cast lt_of_mul_lt_mul_left hn (by positivity)
    rw [choose_at hq, Nat.choose_eq_zero_of_lt this, Nat.cast_zero, zero_mul]
  have h := conv_edge hf.starts hs
  rw [zero_add, coeff_H hm, choose_at hq, Nat.choose_self, Nat.cast_one, one_mul] at h
  exact h

private def V (q : ℕ) (f : ℂ → ℂ) (j : ℕ) := f * H q j f

private lemma V_rec (hm : MeromorphicAt f 0) (q : ℕ) {j : ℕ} (hj : 0 < j) :
    (2:ℂ) • ((f*f) * V q f j) =ᶠ[𝓝[≠] 0]
      ((f*f) * H q j (f*f)) -
        ∑ i ∈ (Finset.range j).erase 0, V q f i * V q f (j-i) := by
  have h : (f*f) * H q j (f*f) =ᶠ[𝓝[≠] 0]
      ∑ i ∈ Finset.range (j+1), V q f i * V q f (j-i) := by
    refine ((EventuallyEq.refl _ (f*f)).mul (H_mul hm hm q j)).trans
      (EventuallyEq.of_eq ?_)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_mul_mul_comm]
    rfl
  apply EventuallyEq.symm
  refine (h.sub (EventuallyEq.refl _ _)).trans (EventuallyEq.of_eq ?_)
  rw [sum_range_succ, ← add_sum_erase _ _ (mem_range.mpr hj)]
  rw [Nat.sub_zero, Nat.sub_self, show V q f 0 = f*f by rfl, two_smul ℂ]
  ring

private lemma bump (hv : IsNonarchimedean v) {j : ℕ} (hj : 0 < j) :
    1 ≤ v 2 * (v 2 * exp (loss v*j)) := by
  have h1 : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have e : 1 = v 2 * (v 2 * exp (loss v)) := by
    rw [loss, exp_neg, two_mul, exp_add, exp_log (two_pos _), ← mul_assoc,
      mul_inv_cancel₀ (mul_pos (two_pos _) (two_pos _)).ne']
  rw [e]
  have hp := two_pos v
  gcongr
  exact le_mul_of_one_le_right (loss_nonneg hv) h1

private lemma V_cost (hv : IsNonarchimedean v)
    (hf : Sparse q f) (hq : 0 < q)
    (hV : ∀ j, Bounded v a (V q f j))
    (hab : a < b) (hp : Peak v b C (f*f))
    (j : ℕ) (hj : 0 < j) :
    Fits v b (C * (v 2 * exp (loss v*j))) (V q f j) := by
  have hc := hp.pos
  have ht := two_pos v
  induction j using Nat.strong_induction_on with
  | h j ih =>
    apply hp.cancel hv hab (hV j)
    apply Fits.unsmul (c := 2) (by norm_num)
    refine Fits.congr ?_ (V_rec hf.starts.meromorphicAt q hj).symm
    apply Fits.sub hv
    · refine (hp.fits.mul hv ((hf.mul hf).fit_H hv hq hp.fits j)).weaken ?_
      have h := le_mul_of_one_le_right (mul_pos hc hc).le (bump hv hj)
      exact h.trans (le_of_eq (by ring))
    · refine fits_sum hv (by positivity) fun i hi => ?_
      simp only [mem_erase, mem_range] at hi
      refine ((ih i hi.2 (by omega)).mul hv (ih (j-i) (by omega) (by omega))).weaken ?_
      apply le_of_eq
      have e : (j:ℝ) = (i:ℝ) + ((j-i:ℕ):ℝ) := by rw [Nat.cast_sub hi.2.le]; ring
      rw [e, mul_add, exp_add]
      ring

private lemma sparse_root (hv : IsNonarchimedean v)
    (hf : Sparse q f) (hq : 0 < q) (h0 : coeff 0 f ≠ 0)
    (hV : ∀ j, Bounded v a (V q f j)) :
    Bounded v (a + loss v/q) f := by
  have hs : Bounded v a (f*f) := hV 0
  have hn : ¬ f*f =ᶠ[𝓝[≠] 0] 0 := by
    intro he
    have h := conv_edge hf.starts hf.starts
    rw [coeff_congr _ he, map_zero] at h
    exact mul_ne_zero h0 h0 h.symm
  obtain ⟨D,hD⟩ := hs
  have ht := v.pos h0
  have hd := hD.nonneg
  refine ⟨D/v (coeff 0 f), fits_limit_right fun b hab => ?_⟩
  obtain ⟨C,hp⟩ := hD.bounded.peak hab hn
  have hcD := hp.le_of_fits (hD.mono_zero (hf.mul hf).starts hab.le)
  have hfit (j : ℕ) : Fits v b (D * exp (loss v*j)) (V q f j) := by
    rcases j.eq_zero_or_pos with rfl | hj
    · simp only [Nat.cast_zero, mul_zero, exp_zero, mul_one]; exact hp.fits.weaken hcD
    · refine (V_cost hv hf hq hV hab hp j hj).weaken ?_
      exact mul_le_mul hcD (mul_le_of_le_one_left (exp_pos _).le (two_le hv))
        (mul_nonneg (two_pos _).le (exp_pos _).le) hd
  refine ⟨hf.starts.meromorphicAt, fun n => ?_⟩
  by_cases he : coeff n f = 0
  · rw [he, map_zero]; positivity
  obtain ⟨j,rfl⟩ := hf.mode hq he
  have h := (hfit j).le (q*j)
  rw [V, hf.coeff_hit hq, map_mul] at h
  rw [← mul_div_assoc, le_div_iff₀' ht]
  refine h.trans (le_of_eq ?_)
  rw [add_mul, exp_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
    ← mul_assoc (_ / _), div_mul_cancel₀ _ (by positivity)]
  ring

variable {e : ℕ}

private lemma residue_root (hv : IsNonarchimedean v)
    (hf : MeromorphicAt f 0) (hq : 0 < q) (he : 0 < e) (r : ℤ)
    (hr : ∀ n : ℤ, coeff n f ≠ 0 → (q:ℤ) ∣ n-r)
    (hV : ∀ i, Bounded v a (f * H e i f)) :
    Bounded v (a + loss v/q) f := by
  by_cases hz : f =ᶠ[𝓝[≠] 0] 0
  · exact Bounded.zero.congr hz.symm
  obtain ⟨m,g,hg,h0,hfg,hm⟩ := leading hf hz
  have hs : Starts m f := ⟨_,hg,hfg⟩
  suffices Bounded v (a + loss v/q) (shift (-m) f) from
    (this.shift m).congr (shift_cancel ..)
  have hp : Sparse q (shift (-m) f) := by
    refine ⟨by simpa using starts_shift hs (-m), fun n hn => ?_⟩
    rw [coeff_shift'] at hn
    have h := dvd_sub (hr _ hn) (hr m (hm ▸ h0))
    rwa [show n - -m - r - (m-r) = n by ring] at h
  apply sparse_root hv hp hq (by simpa [coeff_shift', hm])
  suffices ∀ j i, Bounded v a (f * H q j (shift (-m) (H e i f))) by
    intro j
    rw [V, ← shift_mul]
    exact (this j 0).shift _
  intro j
  induction j with
  | zero => intro i; rw [H_zero, mul_shift]; exact (hV i).shift _
  | succ j ih =>
    intro i
    obtain ⟨c,d,h⟩ := H_cross hf he q (-m) j i
    refine Bounded.congr ?_ ((EventuallyEq.refl _ f).mul h.symm)
    rw [mul_add, mul_smul_comm, mul_smul_comm]
    exact ((ih i).smul _).add hv ((ih (i+1)).smul _)

/-- Dyadic extraction with rotation modulus q. -/
lemma dyadic (hv : IsNonarchimedean v)
    (hf : MeromorphicAt f 0)
    (hq : 0 < q) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q) (he : 0 < e)
    (rot : ℕ → ℂ → ℂ)
    (hr : ∀ i, rot i =ᶠ[𝓝[≠] 0] fun z => f (z * ζ^i))
    (h : ∀ i j k, Bounded v a (rot i * H e j (rot k))) :
    Bounded v (a + loss v/q) f := by
  let w (r i : ℕ) := (ζ^i)^r
  let p (r : ℕ) := ∑ i ∈ range q, w r i • rot i
  have hz := hζ.ne_zero hq.ne'
  have hm (i : ℕ) : MeromorphicAt (rot i) 0 :=
    (MeromorphicAt.comp_analyticAt (f := f) (by simpa)
      (analyticAt_id.mul (analyticAt_const (v := ζ^i)))).congr (hr i).symm
  have hg (n : ℤ) (hn : ¬ (q:ℤ) ∣ n) : ∑ i ∈ range q, (ζ^n)^i = 0 := by
    rw [geom_sum_eq ((hζ.zpow_eq_one_iff_dvd n).not.mpr hn), ← zpow_natCast,
      ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one]
    simp
  have hp (r : ℕ) : Bounded v (a + loss v/q) (p r) := by
    refine residue_root hv ?_ hq he (-(r:ℤ)) ?_ ?_
    · exact MeromorphicAt.sum fun i _ => (hm i).const_smul _
    · intro n
      contrapose!
      intro hn
      have h' := hg (r+n) (by simpa [add_comm] using hn)
      unfold p w; rw [map_sum]
      refine Eq.trans (b := (∑ i ∈ range q, (ζ^(r+n))^i) * coeff n f) ?_ (by rw [h', zero_mul])
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [map_smul, coeff_congr _ (hr i), coeff_scale hf (pow_ne_zero i hz),
        smul_eq_mul, ← mul_assoc, ← zpow_natCast (ζ^i), ← zpow_add₀ (pow_ne_zero i hz),
        ← zpow_natCast, ← zpow_mul, mul_comm (i:ℤ), zpow_mul, zpow_natCast]
    · intro j
      refine Bounded.congr ?_ ((EventuallyEq.refl _ (p r)).mul
        (H_lincomb _ (w r) rot (fun i _ => hm i) e j).symm)
      unfold p
      rw [sum_mul]
      refine Bounded.sum hv fun i _ => ?_
      rw [mul_sum]
      refine Bounded.sum hv fun k _ => ?_
      rw [smul_mul_assoc, mul_smul_comm]
      exact ((h i j k).smul _).smul _
  have ht : ∑ r ∈ range q, p r = (q:ℂ) • rot 0 := by
    unfold p w
    rw [sum_comm, sum_eq_single_of_mem 0 (mem_range.mpr hq)]
    · rw [← sum_smul]; simp
    · intro i hi hi0
      have h' := hg i (by
        rw [Int.natCast_dvd_natCast]
        exact fun hd => (mem_range.mp hi).not_ge (Nat.le_of_dvd (by omega) hd))
      rw [zpow_natCast] at h'
      rw [← sum_smul, h', zero_smul]
  have hb := (Bounded.sum hv (s := range q) fun i _ => hp i).smul (q:ℂ)⁻¹
  rw [ht, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hq.ne')] at hb
  exact hb.congr (by simpa using hr 0)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Radius
