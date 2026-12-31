module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Jets

/-!
# Certificates for compound tolls

Write a polynomial as a finite sum of integral terms carrying jet tags.
Each term costs the tags and in a hard test must individually reach the
weight cutoff. In a soft test we allow terms of lower weight, bounding
the total discounted mass at the embeddings in the test. In both cases
we limit undiscounted mass at all embeddings. Certificates multiply;
so they lift to the rope of twists.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

open MvPolynomial

variable {μ : Type} [Fintype μ]

lemma dot_add_right (w l r : μ → ℝ) : dot w (l+r) = dot w l + dot w r := by
  simp [dot,mul_add,Finset.sum_add_distrib]

lemma dot_mono {w l r : μ → ℝ} (hw : 0 ≤ w) (h : l ≤ r) : dot w l ≤ dot w r :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

lemma dot_smul (w : μ → ℝ) (c : ℝ) (l : μ → ℝ) : dot w (c • l) = c * dot w l := by
  rw [dot,dot,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm (w i) c (l i)

structure Spot (μ : Type) where
  x : μ → K
  w : μ → ℝ
  nonneg : 0 ≤ w
  hard : Prop
  watch : Set Emb

/-- A single jet tag term condition. The cutoff in a hard test is `-c`. -/
structure Fleck (S : Spot μ) (F : GField) (d : μ → ℝ) (c : ℝ)
    (l : μ → ℕ) (f : Poly μ) : Prop where
  over : overAt F f
  int : Integral f
  box : width f ≤ d
  tag (i : μ) : bar i (S.x i) ^ l i ∣ f
  high : f ≠ 0 → S.hard → -c ≤ dot S.w (fun i => l i)

def discountTag (S : Spot μ) (l : μ → ℕ) := Real.exp (-dot S.w fun i => l i)

/-- A spray decomposition with costs d, b and c. -/
def Spray (S : Spot μ) (F : GField) (d : μ → ℝ) (b c : ℝ) (f : Poly μ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (g : ι → Poly μ) (l : ι → μ → ℕ),
    (∑ j, g j) = f ∧
    (∀ j, Fleck S F d c (l j) (g j)) ∧
    (∀ σ, ∑ j, mass (g j) σ ≤ Real.exp b) ∧
    (∀ σ ∈ S.watch, ∑ j, mass (g j) σ * discountTag S (l j) ≤ Real.exp c)

/-- The charge in the compound toll can buy certificates. -/
def Pays (S : Spot μ) (v : Poly μ → ℝ) : Prop :=
  ∀ f, Good f → ∀ᶠ F in atTop, Spray S F (width f) (premium f) (v f) f

variable {S : Spot μ} {F : GField} {d d' : μ → ℝ} {b c b' c' : ℝ}
  {f f' : Poly μ} {l l' : μ → ℕ}

lemma Fleck.lim (h : Fleck S F d c l f) (hf : f ≠ 0) (i : μ) : (l i : ℝ) ≤ d i := by
  have e := (width_dvd hf (h.tag i) i).trans (h.box i)
  rwa [width_pow,width_bar_one,mul_one] at e

lemma dot_cast_add (w : μ → ℝ) (l r : μ → ℕ) :
    dot w (fun i => (l+r) i) = dot w (fun i => l i) + dot w (fun i => r i) := by
  simp [dot,mul_add,Finset.sum_add_distrib]

lemma Fleck.mul (h : Fleck S F d c l f) (h' : Fleck S F d' c' l' f') :
    Fleck S F (d+d') (c+c') (l+l') (f*f') where
  over := h.over.mul h'.over
  int := h.int.mul h'.int
  box := (width_mul_le _ _).trans (add_le_add h.box h'.box)
  tag i := by rw [Pi.add_apply,pow_add]; exact mul_dvd_mul (h.tag i) (h'.tag i)
  high hn hh := by
    rw [neg_add,dot_cast_add]
    exact add_le_add (h.high (left_ne_zero_of_mul hn) hh)
      (h'.high (right_ne_zero_of_mul hn) hh)

lemma Spray.single (h : Fleck S F d c l f) (hb : ∀ σ, mass f σ ≤ Real.exp b)
    (hc : ∀ σ ∈ S.watch, mass f σ * discountTag S l ≤ Real.exp c) :
    Spray S F d b c f := by
  refine ⟨Unit,inferInstance,fun _ => f,fun _ => l,by simp,fun _ => h,?_,?_⟩
  · simpa
  · simpa

lemma Spray.one : Spray S F 0 0 0 1 := by
  refine Spray.single (l := 0) ⟨overAt_one,integral_one,width_one.le,by simp,by simp [dot]⟩
    (by simp [mass_one]) (by simp [mass_one,discountTag,dot])

lemma discountTag_add (S : Spot μ) (l r : μ → ℕ) :
    discountTag S (l+r) = discountTag S l * discountTag S r := by
  rw [discountTag,dot_cast_add,neg_add,Real.exp_add]
  rfl

lemma Spray.mul (h : Spray S F d b c f) (h' : Spray S F d' b' c' f') :
    Spray S F (d+d') (b+b') (c+c') (f*f') := by
  obtain ⟨ι,_,g,l,rfl,h,hb,hc⟩ := h
  obtain ⟨κ,_,g',l',rfl,h',hb',hc'⟩ := h'
  refine ⟨ι × κ,inferInstance,fun p => g p.1 * g' p.2,fun p => l p.1 + l' p.2,
    ?_,fun p => (h _).mul (h' _),fun σ => ?_,fun σ hs => ?_⟩
  · rw [Finset.sum_mul]
    simp only [Fintype.sum_prod_type,Finset.mul_sum]
  · rw [Real.exp_add]
    refine le_trans ?_ (mul_le_mul (hb σ) (hb' σ)
      (Finset.sum_nonneg fun _ _ => mass_nonneg ..) (Real.exp_pos _).le)
    rw [Finset.sum_mul]
    simp only [Fintype.sum_prod_type,Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => mass_mul_le ..
  · rw [Real.exp_add]
    refine le_trans ?_ (mul_le_mul (hc σ hs) (hc' σ hs)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (mass_nonneg ..) (Real.exp_pos _).le) (Real.exp_pos _).le)
    rw [Finset.sum_mul]
    simp only [Fintype.sum_prod_type,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [mul_mul_mul_comm (mass (g i) σ),← discountTag_add]
    exact mul_le_mul_of_nonneg_right (mass_mul_le ..) (Real.exp_pos _).le

lemma Spray.pow (h : Spray S F d b c f) (k : ℕ) :
    Spray S F ((k:ℝ) • d) (k*b) (k*c) (f^k) := by
  induction k with
  | zero => simpa only [Nat.cast_zero,zero_smul,zero_mul,pow_zero] using
      (Spray.one : Spray S F ..)
  | succ k ih =>
    rw [Nat.cast_succ,add_smul,one_smul,add_mul,one_mul,add_mul,one_mul,pow_succ]
    exact ih.mul h

lemma Pays.rope_spray {v : Poly μ → ℝ} (h : Pays S v) (t : Tw μ) :
    ∀ᶠ F in atTop, ∀ᶠ n : ℕ in atTop,
      Spray S F ((n.factorial:ℝ) • rise t) (n.factorial * bill premium t)
        (n.factorial * bill v t) (rope n t) := by
  induction t using Multiset.induction_on with
  | empty =>
    refine Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
    rw [rise_zero,smul_zero,bill_zero,bill_zero,mul_zero,rope_zero]
    exact Spray.one
  | cons g t ih =>
    filter_upwards [h _ g.good,ih] with F hg ht
    filter_upwards [ht,copies_cast g.nonneg] with n ht hc
    have e : rise (g ::ₘ t) = (g.r:ℝ) • width g.f + rise t :=
      funext fun _ => bill_cons _ g t
    rw [rope_cons,e,smul_add,smul_smul,bill_cons,bill_cons,
      mul_add,mul_add, ← mul_assoc,← mul_assoc _ _ (v g.f), ← hc]
    exact (hg.pow _).mul ht

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
