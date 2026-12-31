module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Bucket
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An exponential mass bound for admitted buckets

The surviving pieces of a row have at most one free leaf; all but
that and the (few) flexible leaves must be charged positive layers.
Weight an entry of layer s by exp(-1000 σs) and additionally by
exp(-10) for an uncharged entry. With the budget bound, summing
over a whole product box costs us only a tolerable exponential factor.
This also takes care of counting all the choices of packed state — no
need for fine multiplicity estimates or sharp simplex asymptotics.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


open Real MeasureTheory Finset

variable {D : Deck} {A : Pack D}

namespace Node

def mass (p : Node D) := ∫ x, p.inc x

lemma mass_nonneg (p : Node D) : 0 ≤ p.mass :=
  integral_nonneg p.nonneg

lemma integrable (p : Node D) : Integrable p.inc :=
  p.smooth.continuous.integrable_of_hasCompactSupport p.compact

variable {S : Finset (Node D)} {k : ℕ}

lemma sum_mass_free (h : ∀ p ∈ S, p.s = 0) :
    ∑ p ∈ S, p.mass ≤ 1 := by
  rw [← Free.mass]
  simp only [mass]
  rw [← integral_finsetSum S (fun p _ => p.integrable)]
  exact integral_mono (integrable_finsetSum _ (fun p _ => p.integrable))
    (Free.smooth.continuous.integrable_of_hasCompactSupport Free.compact) (sum_layer_le h)

def Positive (p : Node D) := ∀ x ∈ p.hull, 0 < x

lemma sum_mass_pos (hk : k ≠ 0) (h : ∀ p ∈ S, p.s = k) (hp : ∀ p ∈ S, p.Positive) :
    ∑ p ∈ S, p.mass ≤ D.σ := by
  calc
    _ = ∑ p ∈ S, ∫ x in Set.Ioi 0, p.inc x :=
      sum_congr rfl fun p hi => (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => not_ne_iff.mp (fun hz => hx (hp p hi x (focus_hull hz))))).symm
    _ ≤ ∫ x in Set.Ioi 0, D.σ * exp (-x) := by
      rw [← integral_finsetSum S (fun p _ => p.integrable.integrableOn)]
      refine integral_mono (integrable_finsetSum _ (fun p _ => p.integrable.integrableOn))
        ((integrableOn_exp_neg_Ioi 0).const_mul _) ?_
      intro x
      simpa [Deck.layer,hk] using sum_layer_le h x
    _ = D.σ := by rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]

def tax (D : Deck) (s : ℕ) := if s = 0 then (10 : ℝ) else 1000 * D.σ * s

def tilt (p : Node D) := p.mass * exp (-tax D p.s)

private lemma tel (D : Deck) (k : ℕ) :
    D.σ * exp (-tax D (k+1)) ≤
      (exp (-(1000*D.σ*k)) - exp (-(1000*D.σ*↑(k+1)))) / 1000 := by
  rw [tax, ite_eq_right k.succ_ne_zero]
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (1000*D.σ))
    (exp_pos (-(1000*D.σ*↑(k+1)))).le
  rw [← exp_add] at h
  push_cast at *
  ring_nf at *
  linarith

lemma sum_tilt (hp : ∀ p ∈ S, p.Positive) :
    ∑ p ∈ S, p.tilt ≤ exp (-10) + 1/1000 := by
  let n := S.sup s
  have hs : ∀ p ∈ S, p.s ∈ range (n+1) :=
    fun p h => mem_range.mpr (Nat.lt_succ_iff.mpr (le_sup h))
  let m (k : ℕ) := ∑ p ∈ S with p.s = k, p.mass
  have h (k : ℕ) : ∑ p ∈ S with p.s = k, p.tilt = m k * exp (-tax D k) := by
    unfold m
    rw [sum_mul]
    exact sum_congr rfl fun p hi => by rw [tilt,(mem_filter.mp hi).2]
  let e (k : ℕ) := exp (-(1000*D.σ*k))
  rw [← sum_fiberwise_of_maps_to hs]
  simp_rw [h]
  rw [sum_range_succ', add_comm]
  gcongr
  · exact mul_le_of_le_one_left (exp_pos _).le
      (sum_mass_free (fun _ hi => (mem_filter.mp hi).2))
  · calc
      _ ≤ ∑ k ∈ range n, (e k - e (k+1)) / 1000 := by
        refine sum_le_sum fun k _ =>
          (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le).trans (tel D k)
        exact sum_mass_pos k.succ_ne_zero (fun _ hi => (mem_filter.mp hi).2)
          (fun _ hi => hp _ (mem_filter.mp hi).1)
      _ ≤ _ := by
        rw [← sum_div, sum_range_sub']
        gcongr
        exact (sub_le_self _ (exp_pos _).le).trans (by simp [e])

end Node

namespace Bucket

def mass (b : Bucket A) := ∏ i ∈ b.fixed, (b.valAt i).mass

lemma mass_nonneg (b : Bucket A) : 0 ≤ b.mass :=
  prod_nonneg (fun _ _ => Node.mass_nonneg _)

private def raw (x : WithBot (Node D)) : ℝ :=
  WithBot.recBotCoe 1 Node.mass x

private def tax (x : WithBot (Node D)) : ℝ :=
  Node.tax D (x.unbotD (Node.freeEnd D)).s

private def tilt (x : WithBot (Node D)) := raw x * exp (-tax x)

private lemma tilt_nonneg (x : WithBot (Node D)) : 0 ≤ tilt x := by
  apply mul_nonneg _ (exp_pos _).le
  cases x
  · exact zero_le_one
  · exact Node.mass_nonneg _

private lemma exp_ten : exp (-10) ≤ 1/10000 := by
  rw [exp_neg, inv_eq_one_div, one_div_le_one_div (exp_pos _) (by norm_num)]
  rw [show (10:ℝ) = (10:ℕ)*1 by norm_num, exp_nat_mul]
  exact (show (10000:ℝ) ≤ 2.7^10 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)

private lemma tilt_bound (S : Finset (WithBot (Node D)))
    (h : ∀ p : Node D, (p : WithBot (Node D)) ∈ S → p.Positive) :
    ∑ x ∈ S, tilt x ≤ 1/800 := by
  let E := eraseNone S
  have hs : S ⊆ insertNone E := by
    intro x hx
    apply mem_insertNone.mpr
    rintro p rfl
    exact mem_eraseNone.mpr hx
  have he := Node.sum_tilt (S:=E) (fun _ hp => h _ (mem_eraseNone.mp hp))
  refine (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => tilt_nonneg x)).trans ?_
  refine (sum_insertNone tilt E).le.trans ?_
  change 1 * exp (-Node.tax D (Node.freeEnd D).s) + ∑ p ∈ E, p.tilt ≤ _
  rw [Node.freeEnd_s, Node.tax, ite_eq_left rfl]
  linarith [exp_ten]

private lemma raw_prod (b : Bucket A) :
    ∏ i ∈ A.baseLeaves, raw (b i) = b.mass := by
  have hs : b.fixed ⊆ A.baseLeaves := fun _ h => (mem_fixed.mp h).1
  rw [← prod_subset hs]
  · exact prod_congr rfl fun i hi => by rw [← val_coe (mem_fixed.mp hi).2]; rfl
  · intro i hi hn
    have he : b i = ⊥ := not_ne_iff.mp fun h => hn (mem_fixed.mpr ⟨hi,h⟩)
    rw [he]; rfl

variable {b : Bucket A} {o : Bool} {d : Dial D}

private lemma tax_sum (ad : d.Admits o b) :
    ∑ i ∈ A.baseLeaves, tax (b i) ≤
      1000 * d.budget + 10 * (d.flex.card + (b.free d).card) := by
  let H := A.baseLeaves.filter (fun i => (b.valAt i).s = 0)
  have hH : H ⊆ d.flex ∪ b.free d := by
    intro i hi
    obtain ⟨hi,hs⟩ := mem_filter.mp hi
    by_cases hf : i ∈ d.flex
    · exact mem_union_left _ hf
    exact mem_union_right _ ((ad.fixed_or_free hi hf).resolve_left
      (fun h => ad.not_flex_pos h hf hs))
  have hf : ∑ i ∈ A.baseLeaves, (b.valAt i).fee = b.fee := by
    refine (sum_subset (s₁:=b.fixed) (fun _ h => (mem_fixed.mp h).1) ?_).symm
    intro i hi hn
    have he : b i = ⊥ := not_ne_iff.mp fun h => hn (mem_fixed.mpr ⟨hi,h⟩)
    rw [val_bot he]
    exact Node.fee_free Node.freeEnd_s
  have ht (i : ℕ) : tax (b i) =
      1000 * (b.valAt i).fee + if (b.valAt i).s = 0 then 10 else 0 := by
    change Node.tax D (b.valAt i).s = _
    by_cases hz : (b.valAt i).s = 0 <;>
      simp [Node.tax, Node.fee, hz, mul_assoc]
  simp_rw [ht]
  rw [sum_add_distrib, ← mul_sum, hf, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm _ 10]
  gcongr
  · exact ad.fee
  · exact_mod_cast (card_le_card hH).trans (card_union_le _ _)

private lemma tilt_prod (ad : d.Admits o b) (hb : d.budget ≤ D.quota)
    (hf : d.flex.card ≤ 3) (hc : (b.free d).card ≤ 1) :
    b.mass ≤ exp (2 * D.n) * ∏ i ∈ A.baseLeaves, tilt (b i) := by
  unfold tilt
  rw [prod_mul_distrib, raw_prod, ← exp_sum, sum_neg_distrib, mul_left_comm,
    ← exp_add]
  apply le_mul_of_one_le_right b.mass_nonneg
  apply one_le_exp
  unfold Deck.quota at hb
  have : (d.flex.card : ℝ) + (b.free d).card ≤ 4 := by exact_mod_cast Nat.add_le_add hf hc
  linarith [tax_sum ad,D.many']

private lemma numeric (A : Pack D) :
    exp (2*D.n) * (1/800)^A.baseLeaves.card ≤ (1/50)^D.n := by
  have e : D.n = A.baseLeaves.card + 1 :=
    (card_erase_add_one A.mem).symm
  have he : exp 2 ≤ 8 := by
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
    nlinarith [exp_one_lt_d9, exp_pos 1]
  calc
    _ = 800 * (exp 2 * (1/800))^D.n := by
      rw [mul_pow, mul_comm 2, exp_nat_mul, e, pow_succ (1/800 : ℝ)]
      ring
    _ ≤ 2^D.n * (8*(1/800))^D.n := by
      gcongr
      exact (show (800 : ℝ) ≤ 2^100 by norm_num).trans
        (pow_le_pow_right₀ (by norm_num) D.many)
    _ = _ := by rw [← mul_pow]; norm_num

/-- Total mass of surviving buckets for a row. -/
lemma sum_mass {B : Finset (Bucket A)} (hb : d.budget ≤ D.quota) (hf : d.flex.card ≤ 3)
    (ha : ∀ b ∈ B, d.Admits o b) (hc : ∀ b ∈ B, (b.free d).card ≤ 1) :
    ∑ b ∈ B, b.mass ≤ (1/50)^D.n := by
  classical
  let S (i : ℕ) := B.image (fun b => b i)
  have hs : B ⊆ Vec.box A.baseLeaves S :=
    fun b h => Vec.mem_box.mpr (fun _ _ => mem_image_of_mem _ h)
  have hp (i : ℕ) (hi : i ∈ A.baseLeaves) (p : Node D)
      (h : (p : WithBot (Node D)) ∈ S i) : p.Positive := by
    obtain ⟨b,hm,e⟩ := mem_image.mp h
    have bi : i ∈ b.fixed := mem_fixed.mpr ⟨hi,by simp [e]⟩
    rw [← (show b.valAt i = p by rw [valAt,e,WithBot.unbotD_coe])]
    exact fun x hx => ((ha b hm).allows bi x hx).pos
  refine (sum_le_sum (fun b hm => tilt_prod (ha b hm) hb hf (hc b hm))).trans ?_
  rw [← mul_sum]
  refine le_trans ?_ (numeric A)
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  refine (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => prod_nonneg (fun _ _ => tilt_nonneg _))).trans ?_
  rw [← Vec.prod_sum A.baseLeaves S (fun _ => tilt), ← prod_const]
  exact prod_le_prod₀ (fun _ _ => sum_nonneg (fun _ _ => tilt_nonneg _))
    (fun i hi => tilt_bound (S i) (hp i hi))

end Bucket

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
