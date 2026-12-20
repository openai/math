module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.BoxCopy
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Pay
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.JetRowAPI
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Down.Batch

/-!
# Box-copy price

Exhaust the small-depth discount by subdivision (bisection). Spillover
is charged by the integral of excess above a threshold, with the
threshold doubled at each bisection. The rate for the aggregate digits
is controlled by the batch size. At the end send both indices to
infinity.
-/

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk.Down

open Filter MeasureTheory OAI.NumberTheory.RankCircuits Spectrum Momentum Topology
open scoped RealInnerProductSpace

open NumberField Height

variable (p : Nat.Primes) (K : Type) [Field K] [NumberField K]
  (q B : ℕ)

def lanes (N : ℕ) := q + ⌈N * (Real.log B / Real.log p.val)⌉₊

lemma lanes_large (hb : 0 < B) (N : ℕ) :
    p.val^q * B^N ≤ p.val^(lanes p q B N) := by
  rw [lanes,pow_add]
  refine Nat.mul_le_mul_left _ ?_
  rw [← Nat.cast_le (α := ℝ),Nat.cast_pow,Nat.cast_pow]
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_pow,Real.log_pow, ← div_le_iff₀ (W.log_pos _), mul_div_assoc]
  exact Nat.le_ceil _

lemma lanes_limit (hb : 0 < B) :
    Tendsto (fun N => (lanes p q B N : ℝ) / N) atTop
      (𝓝 (Real.log B / Real.log p.val)) := by
  let t := Real.log B / Real.log p.val
  have ht : 0 ≤ t :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hb)) (W.log_pos _).le
  have h := (tendsto_const_div_atTop_nhds_zero_nat (q+1:ℝ)).const_add t
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=t)) h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hn
    rw [lanes,Nat.cast_add,le_div_iff₀ (by positivity),mul_comm t]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · filter_upwards [eventually_gt_atTop 0] with N hn
    rw [lanes,Nat.cast_add,div_le_iff₀ (by positivity), add_mul,
      div_mul_cancel₀ _ (by positivity)]
    linarith [Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg N) ht)]

lemma blend_limit (hb : 0 < B) :
    Tendsto (fun N => blend K q (lanes p q B N) N) atTop
      (𝓝 (gamma p K (p.val^q * B) q)) := by
  unfold blend
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  have e : gamma p K (p.val^q * B) q =
      (Module.finrank ℚ K * q - q : ℝ) + Module.finrank ℚ K * (Real.log B / Real.log p.val) := by
    rw [gamma,Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow]
    field_simp [(W.log_pos p).ne']
    ring
  rw [e]
  exact ((lanes_limit p q B hb).const_mul _).const_add _

variable {S : Scene} (F : Frame S)

lemma rate_limit (hb : 0 < B) {Ω : Set F.M} (sh : Shell p Ω) (v : F.M)
    {g b : F.M → ℝ} (i : Licit g) (j : Licit b) :
    Tendsto (fun N => rate (blend K q (lanes p q B N) N) q
      (2 ^ N * Real.log p.val) (aim sh v) (ofPos i) (ofPos j)) atTop
      (𝓝 (bill p K (p.val ^ q * B) q Ω v g b)) := by
  have e : bill p K (p.val ^ q * B) q Ω v g b =
      rent (gamma p K (p.val ^ q * B) q) q (aim sh v) (ofPos i) (ofPos j) + q * 0 := by
    rw [mul_zero,add_zero,rent_integral,bill]
    refine integral_congr_ae ?_
    filter_upwards with u
    rw [show (max (g u) (b u))⁺ = max (g u)⁺ (b u)⁺ from posPart_max ..]
    rfl
  rw [e]
  unfold rate rent
  exact (((blend_limit p K q B hb).mul_const _).add_const _).add
    (((aim sh v).spill_limit ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const
      (W.log_pos p))).const_mul _)

variable [DigitAPI] [BranchAPI]

section
variable {p K q B} [IsGalois ℚ K] {α : Type} [Finite α] [Nonempty α]
  (σ : K →+* Cp p) (f : α → 𝓞 K)
  {Ω : Set F.M} (sh : Shell p Ω) (x y : F.M)
  (g b : Height F.M)

lemma transport (q k : ℕ) :
    axes F p y f k (g.remains sh (y-x)) + branch F σ y f q (b.remains sh (y-x)) ≤
      axes F p x f k g + branch F σ x f q b + stamp S p (F.site y) f := by
  refine (add_le_add
    (axes_move F p x y f k g.lic (g.remains sh _).lic
      (.of_forall fun u => remains_le ..))
    ((branchLaw F σ).move x y f q b.lic (b.remains sh _).lic
      (.of_forall fun u => remains_le ..))).trans ?_
  rw [add_add_add_comm, token_sq]

variable [ResidueAPI] [PayAPI] [Witt.RowAPI] [Witt.JetRowAPI]

lemma bisect (hb : 0 < B) {N : ℕ} (hn : 0 < N)
    (fit : Fits (p.val ^ q * B) f) (n : ℕ) :
    Deal (axes F p x f (lanes p q B N) g + branch F σ x f q b)
      (stamp S p (F.site y) f)
      (rate (blend K q (lanes p q B N) N) q (2 ^ n * Real.log p.val) (aim sh (y-x)) g b) := by
  induction n generalizing x y g b with
  | zero =>
    rw [pow_zero,one_mul]
    exact batch F σ x y f sh hb hn (Nat.le_add_right ..) (lanes_large p q B hb N) fit g b
  | succ n ih =>
    let z := (1/2:ℝ) • (x+y)
    have e : y-z = z-x := by unfold z; module
    have w : y-x = (z-x) + (z-x) := calc
      _ = (z-x) + (y-z) := by abel
      _ = _ := by rw [e]
    rw [w,pow_succ',two_mul,add_mul,march]
    refine ((ih x z g b).keep.after (transport F σ f sh x z g b q _)).trans ?_
    simpa only [e] using ih z y (g.remains sh (z-x)) (b.remains sh (z-x))

end


public theorem boxCopyService [ResidueAPI] [PayAPI] [Witt.RowAPI] [Witt.JetRowAPI] :
    BoxCopyAPI where
  boxCopy F p K _ _ _ σ M q dvd Ω sh x y _ _ i j _ hε := by
    rcases Nat.eq_zero_or_pos M with rfl|pos
    · exact ⟨0,fun _ fit => False.elim (lt_irrefl 0 fit.pos)⟩
    obtain ⟨B,rfl⟩ := dvd
    have hb : 0 < B := Nat.pos_of_mul_pos_left pos
    obtain ⟨N,hn,s⟩ := ((eventually_gt_atTop 0).and
      ((rate_limit p K q B F hb sh (y-x) i j).eventually
        (ge_mem_nhds (lt_add_of_pos_right _ hε)))).exists
    refine ⟨lanes p q B N, fun f fit => ?_⟩
    exact ((bisect F σ f sh x y (ofPos i) (ofPos j) hb hn fit N).before (add_le_add
      (axes_mono F p x f _ (ofPos i).lic i (.of_forall fun _ => le_rfl))
      ((branchLaw F σ).mono x f q (ofPos j).lic j (.of_forall fun _ => le_rfl)))).more s

end OAI.NumberTheory.BSD.RADCOM.Dusk.Down
