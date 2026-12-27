module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell.Sweep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Read

/-!
Lower bound on input length on successes promised by the theorem.
Select many separated true ordinates and test by truncated distance from
all possible error sites and from the exterior.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Complex
open scoped Real Topology

namespace BSDSpec.Recovery.Ell
open Kernel

theorem logHeight_lower (Y : ℝ) : 2 ≤ Real.log (20 + |Y|) := by
  refine (Real.le_log_iff_exp_le (by positivity)).mpr ?_
  have e : Real.exp 2 < 3*3 := by
    rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
    gcongr <;> exact Real.exp_one_lt_three
  linarith [abs_nonneg Y]

theorem loglog_lower (Y : ℝ) : 1/2 ≤ Real.log (Real.log (20 + |Y|)) := by
  refine le_trans (b := Real.log 2) ?_ (Real.log_le_log (by norm_num) (logHeight_lower Y))
  linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem radius_lower (Y B : ℝ) : B - 1 ≤ radius Y B := by
  have L := Real.log_le_log (by norm_num) (loglog_lower Y)
  have L' := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 1/2 by norm_num)
  rw [radius, ← sub_le_iff_le_add, le_div_iff₀ Real.pi_pos]
  linarith [Real.pi_gt_three]

open Contour Metric Set

namespace Length
variable {N : ℕ} {m : ℝ → ℝ} {a : ℕ → ℝ} (r : Report N m a)
variable {Y B : ℝ}

include r in
/-- Mass at least one somewhere near each high ordinate. Use
the Poisson estimate also at second distance to see the
long-range tail cannot supply all the mass. -/
theorem gap (hy : 128 ≤ Real.log (20 + |Y|)) :
    ∃ τ, 1 ≤ m τ ∧ |τ-Y| ≤ 10 := by
  by_contra! bad
  obtain ⟨s₁,h₁⟩ := r.poisson Y 1 ⟨le_rfl,by norm_num⟩
  obtain ⟨s₂,h₂⟩ := r.poisson Y 2 ⟨by norm_num,le_rfl⟩
  have cmp := hasSum_le (by
    intro τ
    rcases (r.nonneg τ).eq_or_lt with hz|hp
    · simp [← hz]
    have h := bad τ (by
      obtain ⟨k,hk⟩ := r.mult τ
      rw [hk] at hp ⊢
      norm_cast at hp ⊢)
    rw [mul_left_comm (11/20)]
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    have : (10:ℝ)^2 ≤ (τ-Y)^2 := by
      rw [← sq_abs (τ-Y)]; gcongr
    field_simp
    linarith)
    s₁.hasSum (s₂.hasSum.mul_left (11/20))
  linarith [Sweep.logNat_nonneg N, (abs_le.mp h₁).1, (abs_le.mp h₂).2]

private theorem high {x : ℝ} (hx : 10^100 / 4 ≤ |x|) :
    128 ≤ Real.log (20 + |x|) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have e : Real.exp 128 ≤ 3^128 := by
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] using
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 128
  linarith

include r in
private theorem select (hB : 10^100 ≤ B) (Y : ℝ) :
    ∃ τ : Fin ⌊B/100⌋₊ → ℝ, (∀ i, 1 ≤ m (τ i)) ∧
      (∀ i, |τ i-Y| ≤ radius Y B - 1) ∧
      ∀ i j, i ≠ j → 2 ≤ dist (τ i) (τ j) := by
  let c := fun i : Fin ⌊B/100⌋₊ =>
    let d := B/3 + 40 * i.val
    if 0 ≤ Y then Y + d else Y - d
  have hc (i) : 10^100 / 4 ≤ |c i| := by
    have hi : (0:ℝ) ≤ i.val := by positivity
    dsimp [c]; split
    · refine le_trans ?_ (le_abs_self _)
      linarith
    · refine le_trans ?_ (neg_le_abs _)
      linarith
  choose τ hm ht using fun i => gap r (high (hc i))
  refine ⟨τ, hm, fun i => ?_, ?_⟩
  · refine (abs_sub_le _ (c i) _).trans ?_
    have hi : (i.val:ℝ) ≤ B/100 :=
      (Nat.cast_le.mpr i.isLt.le).trans (Nat.floor_le (by linarith))
    have hi' : (0:ℝ) ≤ i.val := by positivity
    have hb : |c i - Y| ≤ B - 12 := by
      rw [abs_le]
      dsimp [c]
      split <;> constructor <;> linarith
    linarith [radius_lower Y B, ht i]
  · suffices key : ∀ i j, i < j → 2 ≤ dist (τ i) (τ j) by
      intro i j h
      rcases lt_or_gt_of_ne h with h|h
      · exact key i j h
      · rw [dist_comm]; exact key j i h
    intro i j hij
    have h : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast hij
    have sep : 40 ≤ |c i-c j| := by
      dsimp [c]
      split
      · refine le_trans ?_ (neg_le_abs _)
        linarith
      · refine le_trans ?_ (le_abs_self _)
        linarith
    have q := dist_triangle4 (c i) (τ i) (τ j) (c j)
    rw [dist_comm (c i) (τ i)] at q
    simp only [Real.dist_eq] at q ⊢
    linarith [ht i, ht j]

include r in
private theorem sum_test {R : ℝ} {f : ℝ → ℝ}
    (t : Test (window Y R) 1 f) :
    Summable (fun x => m x * f x) := by
  refine ((r.poisson_one Y).1.mul_right (1 + R^2)).of_norm_bounded fun x => ?_
  have hm := r.nonneg x
  by_cases h : x ∈ window Y R
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hm]
    refine (mul_le_of_le_one_right hm (t.bound x)).trans ?_
    have hs : (x - Y)^2 ≤ R^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h _
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    gcongr 2
  · rw [t.zero x h, mul_zero, norm_zero]
    positivity

/-- Capped distance to the sparse set together with the exterior. -/
private theorem distance (Y R : ℝ) (K : Finset ℝ) :
    ∃ f, Test (window Y R) 1 f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x ∈ K, f x = 0) ∧
      ∀ x, |x-Y| ≤ R - 1 → f x < 1 → ∃ y : K, dist x y.val < 1 := by
  let S := (K : Set ℝ) ∪ (window Y R)ᶜ
  let f := fun x => min 1 (infDist x S)
  have hS : S.Nonempty := by
    refine ⟨Y + (R + 1), Or.inr ?_⟩
    change ¬ |Y + (R + 1) - Y| ≤ R
    linarith [le_abs_self (Y + (R + 1) - Y)]
  have hf (x) : 0 ≤ f x := le_min zero_le_one infDist_nonneg
  have zero {x} (hx : x ∈ S) : f x = 0 := by simp [f, infDist_zero_of_mem hx]
  refine ⟨f, ⟨fun _ h => zero (Or.inr h), fun x => ?_, fun x y => ?_⟩,
    hf, fun _ h => zero (Or.inl h), fun x hx h => ?_⟩
  · rw [abs_of_nonneg (hf x)]
    exact min_le_left ..
  · rw [one_mul]
    refine (abs_min_sub_min_le_max ..).trans (max_le (by simp) ?_)
    rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add' (a := infDist y S)]
    constructor
    · exact infDist_le_infDist_add_dist
    · rw [dist_comm]
      exact infDist_le_infDist_add_dist
  · obtain ⟨y,hy,d⟩ := (infDist_lt_iff hS).mp ((min_lt_iff.mp h).resolve_left (lt_irrefl _))
    rcases hy with good|out
    · exact ⟨⟨_,good⟩, d⟩
    · rw [dist_comm, Real.dist_eq] at d
      exact (out <| (abs_sub_le _ x _).trans (by linarith : |y-x| + |x-Y| ≤ R)).elim

include r in
private theorem charge {I : Type} [Fintype I] {R k β : ℝ}
    (fits : Fits m (window Y R) k β [])
    (τ : I → ℝ) (hm : ∀ i, 1 ≤ m (τ i)) (ht : ∀ i, |τ i-Y| ≤ R-1)
    (sep : ∀ i j, i ≠ j → 2 ≤ dist (τ i) (τ j)) :
    (Fintype.card I : ℝ) ≤ k + β := by
  classical
  obtain ⟨K,hK,fit⟩ := fits
  obtain ⟨f,t,n,z,s⟩ := distance Y R K
  have hfit := fit 1 zero_le_one f t z
  rw [List.map_nil, List.sum_nil, zero_sub, abs_neg, mul_one] at hfit
  let p := fun i => f (τ i) < 1
  have bad : Fintype.card {i // p i} ≤ K.card := by
    choose y hy using fun i : {i // p i} => s _ (ht i.val) i.property
    rw [← Fintype.card_coe]
    refine Fintype.card_le_of_injective y fun i j e => Subtype.ext ?_
    by_contra h
    have d := (sep _ _ h).trans (dist_triangle _ (y i).val _)
    have dij : dist (y i).val (τ j.val) < 1 := by rw [e, dist_comm]; exact hy j
    linarith [hy i]
  have good : (Fintype.card {i // ¬ p i} : ℝ) ≤ β := by
    calc
      _ = ∑' _i : {i // ¬ p i}, (1 : ℝ) := by simp [tsum_fintype]
      _ ≤ ∑' x, m x * f x := by
        refine Summable.tsum_le_tsum_of_inj (fun i => τ i.val) (fun i j e => ?_)
          (fun x _ => mul_nonneg (r.nonneg x) (n x)) (fun i => ?_)
          (hasSum_fintype _).summable (sum_test r t)
        · refine Subtype.ext ?_
          by_contra h
          have d := sep _ _ h
          rw [show τ _ = _ from e, dist_self] at d
          norm_num at d
        · exact one_le_mul_of_one_le_of_one_le (hm _) (not_lt.mp i.property)
      _ ≤ _ := (le_abs_self _).trans hfit
  rw [Fintype.card_subtype_compl, Nat.cast_sub (Fintype.card_subtype_le _)] at good
  linarith [(Nat.cast_le.mpr bad).trans hK]

include r in
theorem lower {k β : ℝ} {obs : List (ℝ × ℝ)} (hB : 10^100 ≤ B)
    (fits : Fits m (window Y (radius Y B)) k β obs) :
    B / 100 ≤ k + obs.length + β + 1 := by
  obtain ⟨τ,hm,ht,sep⟩ := select r hB Y
  have c := charge r fits.forget τ hm ht sep
  rw [Fintype.card_fin] at c
  linarith [Nat.lt_floor_add_one (B / 100)]

end Length

theorem floor_rat (x : ℚ) : ⌊x⌋₊ = ⌊(x:ℝ)⌋₊ := by
  rw [← Int.floor_toNat, ← Int.floor_toNat, Rat.floor_cast]

variable {T : Target} {N : ℕ}

theorem Curve.level_pos (c : Curve T N) : 0 < N := by
  obtain ⟨_,_,h⟩ := c
  exact_mod_cast h.pos

theorem Curve.log_split (c : Curve T N) : 1/2 + Real.log N ≤ Real.log (2*N) := by
  have := c.level_pos
  rw [Real.log_mul (by norm_num) (by positivity)]
  linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)]

theorem Curve.log_level (c : Curve T N) : 1/2 ≤ Real.log (2*N) :=
  (le_add_of_nonneg_right (Sweep.logNat_nonneg N)).trans c.log_split

/-! ## Input preprocessing -/

namespace Decode

def center (y : ℚ) := y - max (-1) (min 1 y)
def period (w : ℚ) (n : ℕ) := min (1000*n) ⌊w-3⌋₊
def allowance (s : ℚ) := 2 + s

def Room (b : ℕ) (v : ℚ) (N : ℕ) : Prop :=
  10^60 * (v:ℝ) * (Real.log (2*N))^2 ≤ b

variable {Y B k β : ℝ} {y w s : ℚ} {obs : List (ℝ × ℝ)}

private theorem center_shift (hy : |Y-y| ≤ 1) :
    |(center y : ℝ) - Y| ≤ 2 ∧ |(center y : ℝ)| ≤ |Y| := by
  unfold center
  push_cast
  rw [abs_le] at hy
  rw [abs_le, abs_le]
  have h := le_abs_self Y
  have h' := neg_le_abs Y
  grind

private theorem narrower (hy : |Y-y| ≤ 1) (hw : |B-w| ≤ 1)
    {n : ℕ} (hb : 0 < period w n) :
    window (center y) (radius (center y) (period w n)) ⊆ window Y (radius Y B) := by
  have h : (period w n : ℝ) ≤ B - 2 := by
    rw [period, floor_rat] at hb ⊢
    push_cast at hb ⊢
    have ht := Nat.floor_pos.mp (hb.trans_le (min_le_right ..))
    refine (min_le_right ..).trans ((Nat.floor_le (by linarith)).trans ?_)
    linarith [(abs_le.mp hw).1]
  obtain ⟨h1,h2⟩ := center_shift hy
  intro x hx
  refine (abs_sub_le x (center y) _).trans ((add_le_add hx h1).trans ?_)
  rw [radius, radius, add_assoc]
  refine add_le_add ?_ (by linarith)
  have hl := logHeight_lower (center y)
  have hl' := loglog_lower (center y)
  gcongr 5

private theorem usable [Reporter] (hk : 0 ≤ k) (hb : 0 ≤ β)
    (hw : |B-w| ≤ 1) (hs : |k+β-s| ≤ 1)
    (c : Curve T N) (f : Compatible T Y B k β obs) (p : Promise B k β N) :
    Room (period w obs.length) (allowance s) N := by
  unfold Promise at p
  have lo : 10^110 * (1 + k + β) * (1/2)^2 ≤ B :=
    le_trans (by gcongr; exact c.log_level) p
  have len := Length.lower (Reporter.report c.1 c.2) (by linarith) f
  have large : B / 2 ≤ period w obs.length := by
    rw [period, Nat.cast_min, floor_rat]
    push_cast
    apply le_min
    · linarith
    · linarith [(abs_le.mp hw).2, Nat.lt_floor_add_one ((w:ℝ)-3)]
  refine le_trans ?_ large
  rw [le_div_iff₀ (by norm_num), mul_right_comm]
  unfold allowance
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) p
  linarith [(abs_le.mp hs).1]

/-- Cap even for inputs not satisfying the promise. On any nonzero
period we retain compatibility. Under the promise we have ample room. -/
theorem prepare [Reporter] (hk : 0 ≤ k) (hb : 0 ≤ β)
    (hy : |Y-y| ≤ 1) (hw : |B-w| ≤ 1) (hs : |k+β-s| ≤ 1)
    (c : Curve T N) (f : Compatible T Y B k β obs) :
    let b := period w obs.length
    let v := allowance s
    1 ≤ (v:ℝ) ∧ (0 < b → Compatible T (center y) b v v obs) ∧
      (Promise B k β N → Room b v N) := by
  have up : 1 + k + β ≤ (allowance s : ℝ) := by
    unfold allowance
    push_cast
    linarith [(abs_le.mp hs).2]
  exact ⟨by linarith,
    fun h => (Fits.narrow f (narrower hy hw h)).mono (by linarith) (by linarith),
    usable hk hb hw hs c f⟩

end Decode
end BSDSpec.Recovery.Ell

end OAI.NumberTheory.BirchSwinnertonDyer
