module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.C09.Smoothing

structure Path (H k L : ℝ) (v S : ℝ → ℝ) : Prop where
  k_bound : |k| ≤ H
  bounds : ∀ s : ℝ, 0 ≤ s → s ≤ L →
    0 < 1 + k*s ∧ 1 ≤ (1 + k*s)*H ∧ 1 + k*s ≤ H ∧
    |v s| ≤ H ∧ 0 ≤ S s ∧ S s ≤ H
  slope : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ L →
    let d := (v s - v t)*(1+k*s)*(1+k*t)
    S t*(t-s) ≤ d ∧ d ≤ S s*(t-s) ∧ S t ≤ S s

private def F (a : ℕ) (k : ℝ) (v : ℝ → ℝ) (s : ℝ) := (1 + k*s)^a * v s

private lemma prod {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private lemma lip (H : ℝ) (hH : 1 ≤ H) (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k L : ℝ} {v S} (_ : Path H k L v S)
      (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ L →
        |F a k v t - F a k v s| ≤ C*(t-s) := by
  induction a with
  | zero =>
    refine ⟨H^3, by cash, ?_⟩
    intro k L v S p s t hs h ht
    simp only [F, pow_zero, one_mul]
    have bt := p.bounds t (hs.trans h) ht
    have bs := p.bounds s hs (h.trans ht)
    have b := p.slope s t hs h ht
    generalize 1+k*s = g, 1+k*t = g' at bs bt b
    have hd : |(v t - v s)*(g*g')| ≤ H*(t-s) := by
      cash only [b, h, bs.2.2.2.2.2, bt.2.2.2.2.1]
    have hb : 1 ≤ (g*g')*H^2 := by
      cash only [bs.2.1, bt.2.1]
    rw [abs_mul, abs_of_pos (mul_pos bs.1 bt.1)] at hd
    cash only [hb, hd, sq_nonneg H]
  | succ a ih =>
    obtain ⟨C,hC,h⟩ := ih
    have ha : 0 < H^a := by exact pow_pos (by cash) _
    refine ⟨H*C + H^a * H^2, by cash, ?_⟩
    intro k L v S p s t hs st ht
    obtain ⟨pos,-,ub,vub,-⟩ := p.bounds s hs (st.trans ht)
    have hp := pow_le_pow_left₀ pos.le ub a
    have hn := pow_nonneg pos.le a
    specialize h p s t hs st ht
    have bk := p.k_bound
    have bt := p.bounds t (hs.trans st) ht
    simp only [F,pow_succ] at h ⊢
    have scale : |(1+k*t)*(F a k v t - F a k v s)| ≤ H*(C*(t-s)) := by
      rw [abs_mul]
      exact mul_le_mul (by cash only [bt]) h (abs_nonneg _) (by cash)
    have err : |k*((1+k*s)^a * v s)| ≤ H^a * H^2 := by
      cash only [prod bk (prod (show |(1+k*s)^a| ≤ H^a by rwa [abs_of_nonneg hn]) vub)]
    unfold F at scale
    cash only [st, scale, err]

private def err (a : ℕ) (k s t ℓ : ℝ) (v : ℝ → ℝ) : ℝ :=
  let g := 1+k*s
  (F a k v t - F a k v s)*g^2 - g^a*((t-s)*((a:ℝ)*k*g*v s - ℓ))

private lemma err_zero (H : ℝ) (hH : 1 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k L : ℝ} {v S} (_ : Path H k L v S)
      (s t d ℓ h : ℝ), 0 ≤ s → s ≤ t → t ≤ d → d ≤ L → t-s ≤ h →
        S d - h ≤ ℓ → ℓ ≤ S s →
          |err 0 k s t ℓ v| ≤ C*((t-s)*(S s - S d + h)) := by
  obtain ⟨K,pK,cont⟩ := lip H hH 0
  refine ⟨1 + K*H^2, by cash, ?_⟩
  intro k L v S p s t d ℓ h hs st td hd mh hℓ hℓ'
  specialize cont p s t hs st (td.trans hd)
  obtain ⟨blo,bhi,_⟩ := p.slope s t hs st (td.trans hd)
  have hgap := (p.slope s d hs (st.trans td) hd).2.2
  have hmain :
      |ℓ*(t-s)-(v s-v t)*(1+k*s)*(1+k*t)| ≤ (t-s)*(S s-S d + h) := by
    cash only [st, mh, blo, bhi, hℓ, hℓ', (p.slope t d (hs.trans st) td hd).2.2]
  obtain ⟨hg,-,hg',-⟩ := p.bounds s hs ((st.trans td).trans hd)
  have hb := prod (prod cont p.k_bound) (prod (show |1+k*s| ≤ H by rwa [abs_of_pos hg])
    (show |t-s| ≤ S s-S d+h by cash only [st, hgap, mh]))
  simp only [F,pow_zero,one_mul] at hb
  simp only [err,F,pow_zero,one_mul,Nat.cast_zero]
  cash only [hmain,hb]

private lemma err_succ (a : ℕ) (k s t ℓ : ℝ) (v : ℝ → ℝ) :
    err (a+1) k s t ℓ v =
      (1+k*s)*err a k s t ℓ v +
        ((1+k*s)^2*k)*((t-s)*(F a k v t-F a k v s)) := by
  simp only [err,F,pow_succ,Nat.cast_add,Nat.cast_one]
  cash only

private lemma error (H : ℝ) (hH : 1 ≤ H) (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k L : ℝ} {v S} (_ : Path H k L v S)
      (s t d ℓ h : ℝ), 0 ≤ s → s ≤ t → t ≤ d → d ≤ L → t-s ≤ h →
        S d - h ≤ ℓ → ℓ ≤ S s →
          |err a k s t ℓ v| ≤ C*((t-s)*(S s - S d + h)) := by
  induction a with
  | zero => exact err_zero H hH
  | succ a ih =>
    obtain ⟨C,pC,est⟩ := ih
    obtain ⟨K,pK,cont⟩ := lip H hH a
    refine ⟨H*C + H^3*K, by cash, ?_⟩
    intro k L v S p s t d ℓ h hs st td hd mh hℓ hℓ'
    obtain ⟨hg,-,hg',-⟩ := p.bounds s hs ((st.trans td).trans hd)
    have hgabs : |1+k*s| ≤ H := by rwa [abs_of_pos hg]
    have hd' : |t-s| ≤ S s-S d+h := by
      cash only [st, mh, (p.slope s d hs (st.trans td) hd).2.2]
    rw [err_succ]
    cash only [prod hgabs (est p s t d ℓ h hs st td hd mh hℓ hℓ'),
      prod (prod (prod hgabs hgabs) p.k_bound) (prod hd' (cont p s t hs st (td.trans hd)))]

private def grid (a : ℕ) (k h : ℝ) (n : ℕ) (v : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, F a k v (s+i*h)

private lemma grid_lip (H : ℝ) (hH : 1 ≤ H) (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k L : ℝ} {v S} (_ : Path H k L v S)
      (s h : ℝ) (n : ℕ), 0 ≤ s → 0 ≤ h → s + n*h ≤ L →
      |grid a k h n v s - n*F a k v s| ≤ C*((n:ℝ)^2*h) := by
  obtain ⟨C,pC,cont⟩ := lip H hH a
  refine ⟨C,pC, ?_⟩
  intro k L v S p s h n hs hh hlen
  unfold grid
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    rw [Nat.cast_succ] at hlen
    have hlt : s + n*h ≤ L := by cash only [hh, hlen]
    cash only [ih hlt, cont p s _ hs (by cash) hlt, mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (mul_nonneg pC.le hh), mul_nonneg pC.le hh]

/-- The insertion of a row of weight-square `m`. After adding this row,
we expect `F'(s)≈F(s+m)` where `F=(1+k*s)^a * v`. The loss `ℓ` has crude
bounds at the slightly larger scale `h`. Summing the one-step discrepancy
over a grid of translates with spacing `h` makes the slope jumps telescope.
Thus after averaging we have a good bound even where the value function
fails to be differentiable. -/
structure Step (a : ℕ) (k L h : ℝ) (v S v' : ℝ → ℝ) (m : ℝ) : Prop where
  size : 0 ≤ m ∧ m ≤ h
  recurrence : ∀ s : ℝ, 0 ≤ s → s+h ≤ L →
    ∃ ℓ : ℝ, S (s+h)-h ≤ ℓ ∧ ℓ ≤ S s ∧
      (v' s-v s)*(1+k*s)^2 = m*((a:ℝ)*k*(1+k*s)*v s - ℓ)

private lemma grid_step (H : ℝ) (hH : 1 ≤ H) (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k L h m : ℝ} {v S v'} (_ : Path H k L v S)
      (_ : Step a k L h v S v' m)
      (s : ℝ) (n : ℕ), 0 ≤ s → s + n*h ≤ L →
      |grid a k h n v (s+m) - grid a k h n v' s|
        ≤ C*(m*((S s - S (s+n*h))+n*h)) := by
  obtain ⟨C,pC,est⟩ := error H hH a
  refine ⟨H^2*C, by cash, ?_⟩
  intro k L h m v S v' p st s n hs hlen
  obtain ⟨pm,mh⟩ := st.size
  have ph := pm.trans mh
  have main (t : ℝ) (ht : 0 ≤ t) (ht' : t+h ≤ L) :
      |F a k v (t+m) - F a k v' t| ≤ H^2*C*(m*(S t - S (t+h)+h)) := by
    obtain ⟨ℓ, lo, hi, he⟩ := st.recurrence t ht ht'
    have hid : err a k t (t+m) ℓ v =
        (F a k v (t+m) - F a k v' t)*(1+k*t)^2 := by
      unfold err F
      cash only [congrArg ((1+k*t)^a * ·) he]
    specialize est p t (t+m) (t+h) ℓ h ht (by cash) (by cash) ht' (by cash) lo hi
    rw [hid, abs_mul, abs_of_nonneg (sq_nonneg (1+k*t))] at est
    obtain ⟨-, hg, -⟩ := p.bounds t ht (by cash)
    have hgg : 1 ≤ (1+k*t)^2 * H^2 := by
      cash only [pow_le_pow_left₀ zero_le_one hg 2]
    cash only [mul_le_mul_of_nonneg_left hgg (abs_nonneg (F a k v (t+m)-F a k v' t)),
      mul_le_mul_of_nonneg_right est (sq_nonneg H)]
  unfold grid
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ,
        show s + m + n*h = s+n*h+m by cash only, show s+((n:ℝ)+1)*h = s+n*h+h by cash only]
    rw [Nat.cast_succ] at hlen
    cash only [ih (by cash only [hlen, ph]), main (s+n*h) (by cash) (by cash)]

/-- Finite spreading estimate. The data `v J` follow a convex value function
along successive additions of small rows. Although `S J` need not be
continuous, the total error is small. -/
theorem smooth (H : ℝ) (hH : 1 ≤ H) (a : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        {k L : ℝ} {v S : Finset ι → ℝ → ℝ} {m : ι → ℝ},
        (∀ J, Path H k L (v J) (S J)) →
        (∀ J i, i ∉ J → Step a k L h (v J) (S J) (v (insert i J)) (m i)) →
        (∑ i, m i) ≤ H → (∑ i, m i) + H⁻¹ ≤ L →
          |v Finset.univ 0 - (1+k*(∑ i, m i))^a * v ∅ (∑ i, m i)| ≤ ε := by
  obtain ⟨K,pK,approx⟩ := grid_lip H hH a
  obtain ⟨C,pC,step⟩ := grid_step H hH a
  obtain ⟨n,hn⟩ := exists_nat_gt ((C*(H*(H+1))+2*K)/ε)
  have pn : 0 < (n:ℝ) := by cash
  let h : ℝ := min (H⁻¹/n) ((n:ℝ)^2)⁻¹
  have ph : 0 < h := by unfold h; cash
  have hnL : (n:ℝ)*h ≤ H⁻¹ := by unfold h; cash
  have hnK : (n:ℝ)^2*h ≤ 1 := by unfold h; cash
  refine ⟨h,ph, ?_⟩
  intro ι _ _ k L v S m paths steps hsum hsum'
  let mass (J : Finset ι) := ∑ i ∈ J, m i
  have pmass (J : Finset ι) : 0 ≤ mass J :=
    Finset.sum_nonneg <| fun i _ => (steps ∅ i (by simp)).size.1
  have chain (J : Finset ι) (s : ℝ) (hs : 0 ≤ s) (hl : s + mass J + n*h ≤ L) :
      |grid a k h n (v J) s - grid a k h n (v ∅) (s + mass J)| ≤
      C*(mass J*(H+1)) := by
    induction J using Finset.induction_on generalizing s with
    | empty => simp [mass]
    | @insert i J hi ih =>
        have hm : mass (insert i J) = m i + mass J := Finset.sum_insert hi
        rw [hm] at hl ⊢
        rw [← add_assoc s]
        have mi := (steps J i hi).size.1
        specialize ih (s+m i) (by cash only [hs,mi]) (by cash only [hl])
        have sl : s + n*h ≤ L := by cash only [hl, mi, pmass J]
        have psum := mul_nonneg pn.le ph.le
        have sint := (paths J).bounds (s+n*h) (by cash only [hs,psum]) sl
        have slo := (paths J).bounds s hs (by cash only [sl,psum])
        have kbound : S J s - S J (s+n*h) + n*h ≤ H+1 := by
          cash only [sint.2.2.2.2.1, slo.2.2.2.2.2, hnL, hH]
        cash only [step (paths J) (steps J i hi) s n hs sl, ih,
          mul_le_mul_of_nonneg_left kbound (mul_nonneg pC.le mi)]
  change mass Finset.univ + H⁻¹ ≤ L at hsum'
  change mass Finset.univ ≤ H at hsum
  have h_end := chain Finset.univ 0 le_rfl (by cash only [hnL,hsum'])
  rw [zero_add] at h_end
  have h₁ := approx (paths Finset.univ) 0 h n le_rfl ph.le
    (by cash only [hnL,hsum', pmass Finset.univ])
  have h₂ := approx (paths ∅) _ h n (pmass Finset.univ) ph.le
    (by cash only [hnL,hsum'])
  simp only [F,mul_zero,add_zero,one_pow,one_mul] at h₁
  change |v Finset.univ 0 - F a k (v ∅) (mass Finset.univ)| ≤ ε
  cash only [pn,h₁,h₂,h_end,(div_lt_iff₀ hε).mp hn,
    mul_le_mul_of_nonneg_left hnK pK.le,
    mul_le_mul_of_nonneg_left hsum (mul_nonneg pC.le (show 0 ≤ H+1 by cash))]

end OAI.NumberTheory.BSD.C09.Smoothing
