module
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

/-- Discrete probability weights. -/
@[ext] structure Die (X : Type) where
  w : X → ℝ
  nn : ∀ x, 0 ≤ w x
  total : HasSum w 1

namespace Die

variable {X Y I : Type}

/-- Expectation with summability. -/
def Mean (p : Die X) (f : X → ℝ) (a : ℝ) : Prop :=
  HasSum (fun x => p.w x * f x) a

def avg (p : Die X) (f : X → ℝ) : ℝ := ∑' x, p.w x * f x

variable {p : Die X} {f g : X → ℝ} {a b : ℝ}

theorem mean_const (p : Die X) (a : ℝ) : p.Mean (fun _ => a) a := by
  simpa [Mean] using p.total.mul_right a

namespace Mean

theorem eq (hf : p.Mean f a) : p.avg f = a := HasSum.tsum_eq hf

theorem add (hf : p.Mean f a) (hg : p.Mean g b) :
    p.Mean (fun x => f x + g x) (a+b) := by
  simpa [Mean,mul_add] using HasSum.add hf hg

theorem sub (hf : p.Mean f a) (hg : p.Mean g b) :
    p.Mean (fun x => f x - g x) (a-b) := by
  simpa [Mean,mul_sub] using HasSum.sub hf hg

theorem scale (hf : p.Mean f a) (c : ℝ) :
    p.Mean (fun x => c * f x) (c*a) := by
  simpa only [Mean,mul_left_comm c] using HasSum.mul_left c hf

theorem le (hf : p.Mean f a) (hg : p.Mean g b) (h : ∀ x, f x ≤ g x) :
    a ≤ b := by
  exact hasSum_le (fun x => mul_le_mul_of_nonneg_left (h x) (p.nn x)) hf hg

theorem of_le (hf : p.Mean f a) (nn : ∀ x, 0 ≤ g x) (h : ∀ x, g x ≤ f x) :
    p.Mean g (p.avg g) :=
  ((HasSum.summable hf).of_nonneg_of_le
    (fun x => mul_nonneg (p.nn x) (nn x))
    (fun x => mul_le_mul_of_nonneg_left (h x) (p.nn x))).hasSum

theorem sum [Fintype I] {f : I → X → ℝ} {a : I → ℝ}
    (h : ∀ i, p.Mean (f i) (a i)) :
    p.Mean (fun x => ∑ i, f i x) (∑ i, a i) := by
  simp only [Mean,Finset.mul_sum]
  exact hasSum_sum fun i _ => h i

end Mean

theorem pull {q : Die Y} (e : X ≃ Y) (he : ∀ x, p.w x = q.w (e x))
    {g : Y → ℝ} (h : q.Mean g a) : p.Mean (fun x => g (e x)) a := by
  simp only [Mean,he]
  exact e.hasSum_iff.mpr h

theorem hasSum_prod {f : X → ℝ} {g : Y → ℝ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun z : X × Y => f z.1 * g z.2) (a*b) :=
  hf.mul hg (by
    apply Summable.of_norm
    apply Summable.mul_norm
    · simpa only [Real.norm_eq_abs] using hf.summable.abs
    · simpa only [Real.norm_eq_abs] using hg.summable.abs)

def pair (p : Die X) (q : Die Y) : Die (X × Y) where
  w z := p.w z.1 * q.w z.2
  nn z := mul_nonneg (p.nn _) (q.nn _)
  total := by simpa using hasSum_prod p.total q.total

theorem Mean.pair {g : Y → ℝ} {q : Die Y}
    (hf : p.Mean f a) (hg : q.Mean g b) :
    (p.pair q).Mean (fun z => f z.1 * g z.2) (a*b) := by
  simpa only [Mean,Die.pair,mul_mul_mul_comm (p.w _) (q.w _)]
    using hasSum_prod hf hg

theorem Mean.fst (q : Die Y) (hf : p.Mean f a) :
    (p.pair q).Mean (fun z => f z.1) a := by
  simpa using hf.pair (mean_const q 1)

variable [inst : Fintype I]

def BoxSum (X I : Type) [Fintype I] : Prop :=
  ∀ (f : I → X → ℝ) (a : I → ℝ), (∀ i, HasSum (f i) (a i)) →
    HasSum (fun z : I → X => ∏ i, f i (z i)) (∏ i, a i)

theorem box_sum : BoxSum X I := by
  refine (@Fintype.induction_empty_option (@BoxSum X)) ?_ ?_ ?_ I
  · intro i j _ e ih f a h
    let := Fintype.ofEquiv j e.symm
    have hh := (e.symm.arrowCongr (Equiv.refl X)).hasSum_iff.mpr
      (ih (f ∘ e) (a ∘ e) (fun k => h (e k)))
    simp_rw [←e.prod_comp a,
      ←show ∀ z : j → X, (∏ i, f (e i) (z (e i))) = ∏ k, f k (z k) from
        fun z => e.prod_comp (fun k => f k (z k))]
    exact hh
  · intro f a h; simp
  · intro i _ ih f a h
    simp only [Fintype.prod_option]
    have hh := (Equiv.piOptionEquivProd (β := fun _ : Option i => X)).hasSum_iff.mpr
      (hasSum_prod (h none) (ih (f ∘ some) (a ∘ some) fun k => h (some k)))
    exact hh

theorem hasSum_pi {f : I → X → ℝ} {a : I → ℝ} (h : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun z : I → X => ∏ i, f i (z i)) (∏ i, a i) := box_sum f a h

/-- Independent dice. -/
def pi (p : I → Die X) : Die (I → X) where
  w z := ∏ i, (p i).w (z i)
  nn _ := Finset.prod_nonneg fun _ _ => nn ..
  total := by simpa using hasSum_pi fun i => (p i).total

theorem pi_mean {p : I → Die X} {f : I → X → ℝ} {a : I → ℝ}
    (h : ∀ i, (p i).Mean (f i) (a i)) :
    (pi p).Mean (fun z => ∏ i, f i (z i)) (∏ i, a i) := by
  simp only [Mean,pi, ←Finset.prod_mul_distrib]
  exact hasSum_pi (f := fun i x => (p i).w x * f i x) h

theorem at_mean {p : I → Die X} (i : I) (h : (p i).Mean f a) :
    (pi p).Mean (fun z => f (z i)) a := by
  have hf (k : I) : (p k).Mean (fun x => if k=i then f x else 1) (if k=i then a else 1) := by
    split
    · subst k; simpa
    · simpa [*] using mean_const (p k) 1
  simpa using pi_mean hf

theorem at2_mean {p : I → Die X} {i j : I} (ne : i ≠ j)
    (hf : (p i).Mean f a) (hg : (p j).Mean g b) :
    (pi p).Mean (fun z => f (z i) * g (z j)) (a*b) := by
  have h (k : I) : (p k).Mean
      (fun x => (if k=i then f x else 1) * if k=j then g x else 1)
      ((if k=i then a else 1) * if k=j then b else 1) := by
    rcases eq_or_ne k i with rfl | e
    · simpa [ne]
    rcases eq_or_ne k j with rfl | e'
    · simpa [e]
    simpa [e,e'] using mean_const (p k) 1
  have q := pi_mean h
  simp only [Finset.prod_mul_distrib] at q
  simpa using q

end Die
end OAI.NumberTheory.EllipticRank.Apex
