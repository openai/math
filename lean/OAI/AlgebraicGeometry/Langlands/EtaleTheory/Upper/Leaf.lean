module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Fourier
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.PowerTrace

/-!
# Pointwise Fourier transform: numerical lemmas

A leaf holds Frobenius spectra over the finite points of a projective
line, at all finite extensions (including the coordinate zero; no entry
at infinity).
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper

set_option autoImplicit false

structure Disk where
  Ω : Type
  [field : Field Ω]
  [closed : IsAlgClosed Ω]
  p : ℕ
  [prime : Fact p.Prime]
  [char : CharP Ω p]
  d : ℕ
  pos : 0 < d

attribute [instance] Disk.field Disk.closed Disk.prime Disk.char

open Filter

variable (s : Disk)
namespace Disk

def q : ℝ := s.p ^ s.d

abbrev k := GFSubfield s.Ω s.p s.d

abbrev E (n : ℕ+) := GFSubfield s.Ω s.p (s.d*n)

lemma primeVal : s.p.Prime := s.prime.out

lemma qpos : 0 < s.q := by
  unfold q
  have := s.primeVal.pos
  positivity

instance : Finite s.k := finiteGF _ _ _ s.pos.ne'

lemma dpos (n : ℕ+) : 0 < s.d*n := Nat.mul_pos s.pos n.pos

instance (n : ℕ+) : Fintype (s.E n) :=
  have := finiteGF s.Ω s.p _ (s.dpos n).ne'
  Fintype.ofFinite _

lemma cardE (n : ℕ+) : Fintype.card (s.E n) = s.p ^ (s.d*n) :=
  Nat.card_eq_fintype_card.symm.trans (cardGF _ _ _ (s.dpos n).ne')

lemma cardEq (n : ℕ+) : (Fintype.card (s.E n) : ℝ) = s.q ^ n.val := by
  rw [cardE, Nat.cast_pow, pow_mul, q]


lemma card_high (n : ℕ+) : n.val < Fintype.card (s.E n) := by
  rw [cardE]
  calc
    _ ≤ s.d*n := Nat.le_mul_of_pos_left _ s.pos
    _ < 2 ^ (s.d*n) := Nat.lt_two_pow_self
    _ ≤ _ := Nat.pow_le_pow_left s.primeVal.two_le _

lemma many (T : Set s.Ω) (hT : T ∈ cofinite) :
    ∃ n, ∃ x : s.E n, x.val ∈ T := by
  let n : ℕ+ := ⟨Tᶜ.ncard+1, Nat.succ_pos _⟩
  refine ⟨n, ?_⟩
  by_contra! h
  have : Fintype.card (s.E n) ≤ Tᶜ.ncard := by
    have hfin : Finite ↥(Tᶜ) := (show Tᶜ.Finite from hT).to_subtype
    rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective (fun x => ⟨x.val, h x⟩)
      (by intro x y e; exact Subtype.ext (congrArg (fun z : ↥(Tᶜ) => z.val) e))
  exact Nat.not_le_of_lt (s.card_high n) (this.trans (Nat.le_succ _))

def raise (n m : ℕ+) : s.E n →+* s.E (n*m) :=
  Subfield.inclusion (by
    intro x hx
    have h := (gfFixed_subfield (Ω := s.Ω) s.p (s.d*n)).mul m
    rw [gfFixed_sp, mul_assoc] at h
    exact h ⟨x,hx⟩)

end Disk

structure Leaf where
  pt (n : ℕ+) (x : s.E n) : Multiset ℂ
  pow (n m) (x : s.E n) :
    pt (n*m) (s.raise n m x) = (pt n x).map (· ^ m.val)

  nz n x : ∀ z ∈ pt n x, z ≠ 0

namespace Leaf

open NumberTheory.Langlands.Extensions

variable {s} (A G H : Leaf s)

/-- Vanishing at an argument in the first variable. -/
def Blank (T : Set s.Ω) : Prop :=
  ∀ n (x : s.E n), x.val ∈ T → A.pt n x = 0

def Rare : Prop := ∃ T ∈ cofinite, A.Blank T

def Regular : Prop :=
  ∃ r : ℕ, ∃ T ∈ cofinite, ∀ n (x : s.E n), x.val ∈ T → (A.pt n x).card = r

/-- Required relation from a Gysin surjection: using point u testing
the cohomology of a fiber at t. -/
def Test {n} (u t : s.E n) (aux : Multiset ℂ) : Prop :=
  ∀ z ∈ aux, ∃ w ∈ A.pt n u,
    z^s.p = ((s.q:ℂ)^n.val * w)^s.p ∧
    (z = (s.q:ℂ)^n.val * w ↔ kernel s.p (u*t) ≠ -1)

/-- Transformed sheaves, degrees one and two, with respect to t. -/
structure Row : Prop where
  trace n (t : s.E n) :
    (H.pt n t).sum - (G.pt n t).sum =
      ∑ u : s.E n, (A.pt n u).sum * (kernel s.p (u*t) : ℂ)
  test : ∃ T ∈ cofinite, ∀ n (u : s.E n), u.val ∈ T →
    ∀ t, A.Test u t (H.pt n t)


structure Opp : Prop where
  trace n (u : s.E n) :
    (H.pt n u).sum - (G.pt n u).sum =
      ∑ t : s.E n, (A.pt n u).sum * (kernel s.p (u*t) : ℂ)
  test n (u t : s.E n) : A.Test u t (H.pt n u)

variable {A G H}

/- Raising to a sufficiently high power kills ratios of finite order.
Then spectra testing a split twist and a nonsplit twist can't intersect. -/



private lemma conflict (A : Leaf s) (n : ℕ+) (x y : s.E n) (N : ℕ) :
    ∃ m : ℕ+, N ≤ m.val ∧
      ∀ (t₁ t₂ : s.E (n*m)) (aux : Multiset ℂ),
        kernel s.p (s.raise n m x * t₁) ≠ -1 →
        kernel s.p (s.raise n m y * t₂) = -1 →
        A.Test (s.raise n m x) t₁ aux →
        A.Test (s.raise n m y) t₂ aux →
        aux = 0 := by
  have h : ∀ᶠ k in atTop, ∀ a ∈ A.pt n x, ∀ b ∈ A.pt n y, orderOf (a/b) ≤ k := by
    apply (eventually_all_finite (A.pt n x).finite_toSet).mpr
    exact fun a _ => (eventually_all_finite (A.pt n y).finite_toSet).mpr
      (fun b _ => eventually_ge_atTop _)
  obtain ⟨k, hk, hN⟩ := (h.and (eventually_ge_atTop N)).exists
  let m : ℕ+ := ⟨_, Nat.factorial_pos k⟩
  refine ⟨m, hN.trans (Nat.self_le_factorial _), ?_⟩
  intro t₁ t₂ aux k₁ k₂ T₁ T₂
  by_contra hz
  obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero hz
  obtain ⟨a,ha,-,ea⟩ := T₁ z hz
  obtain ⟨b,hb,hb',eb⟩ := T₂ z hz
  rw [A.pow, Multiset.mem_map] at ha hb
  obtain ⟨a,ha,rfl⟩ := ha
  obtain ⟨b,hb,rfl⟩ := hb

  rw [ea.mpr k₁, mul_pow, mul_pow] at hb'
  have qne : (s.q : ℂ) ≠ 0 := by exact_mod_cast s.qpos.ne'
  have bne := A.nz n y b hb
  have fin : IsOfFinOrder (a/b) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨m.val*s.p, Nat.mul_pos m.pos s.primeVal.pos, ?_⟩
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ bne), pow_mul, pow_mul]
    exact mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ qne)) hb'
  have hm : (a/b)^m.val = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_factorial fin.orderOf_pos (hk a ha b hb))
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ bne)] at hm
  exact (eb.mp (by rw [ea.mpr k₁, hm])) k₂


private lemma independent {T : Set s.Ω} (hT : T ∈ cofinite) :
    ∃ n, ∃ x y : s.E n, x.val ∈ T ∧ y.val ∈ T ∧ y.val ≠ 0 ∧
      ∀ a : ℕ, a < s.p → x.val ≠ -(a * y.val) := by
  obtain ⟨n,y,hy,hy0⟩ := s.many _ (inter_mem hT ((Set.finite_singleton (0:s.Ω)).compl_mem_cofinite))
  obtain ⟨m,x,hx,hxy⟩ := s.many _ (inter_mem hT
    ((Set.finite_Iio s.p).image (fun a : ℕ => -(a * y.val))).compl_mem_cofinite)
  let y' : s.Ω := y.val
  have h : y' ∈ s.E (m*n) := by rw [mul_comm]; exact (s.raise n m y).prop
  exact ⟨m*n,s.raise m n x,⟨_,h⟩,hx,hy,hy0,fun a ha e => hxy ⟨a,ha,e.symm⟩⟩

lemma Row.rare (h : Row A G H) (hr : H.Regular) : H.Rare := by
  classical
  obtain ⟨U,hU,T⟩ := h.test
  obtain ⟨r,V,hV,R⟩ := hr
  refine ⟨V,hV,fun n x hx => Multiset.card_eq_zero.mp ((R n x hx).trans ?_)⟩
  clear hx x n
  obtain ⟨n,x,y,hx,hy,hy0,hxy⟩ := independent hU
  obtain ⟨m, hm, C⟩ := conflict A n x y (Vᶜ.ncard * s.p^2)

  let k := n*m
  let W : Set (s.E k) := Subtype.val ⁻¹' Vᶜ
  have hw : W.ncard ≤ Vᶜ.ncard := Set.ncard_le_ncard_of_injOn Subtype.val
    (fun _ h => h) Subtype.val_injective.injOn hV
  have card : W.toFinset.card * s.p^2 < Fintype.card (s.E k) :=
    lt_of_le_of_lt (by
      rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact (Nat.mul_le_mul_right _ hw).trans (hm.trans (Nat.le_mul_of_pos_left _ n.pos)))
      (s.card_high k)
  have hy' : s.raise n m y ≠ 0 :=
    fun e => hy0 (congrArg (fun a : s.E (n*m) => a.val) e)
  have hxy' (a : ℕ) (ha : a < s.p) : s.raise n m x ≠ -(a * s.raise n m y) := by
    intro e
    replace e := congrArg (s.E (n*m)).subtype e
    rw [map_neg, map_mul, map_natCast] at e
    exact hxy a ha e
  obtain ⟨t,ht,e₁,e₂⟩ := separate' _ hy' hxy' _ card
  rw [← R _ t (by simpa [W] using ht), C t t _ e₁ e₂ (T _ (s.raise n m x) hx _) (T _ (s.raise n m y) hy _)]
  rfl


lemma Opp.blank (h : Opp A G H) (ha : ∀ n, A.pt n 0 = 0) :
    G.Blank Set.univ := by
  have hz (n) (u : s.E n) : H.pt n u = 0 := by
    by_cases hu : u = 0
    · subst u
      by_contra hh
      obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero hh
      obtain ⟨_,hw,_⟩ := h.test n 0 0 z hz
      simp [ha] at hw
    obtain ⟨m, -, C⟩ := conflict A n u u 0
    obtain ⟨t,e₂⟩ := exists_nonsplit s.p ((map_ne_zero (s.raise n m)).mpr hu)
    have := C 0 t _ (by rw [mul_zero]; exact kernel_split _) e₂ (h.test _ _ _) (h.test _ _ _)
    simpa [H.pow] using this
  have tr (n) (u : s.E n) : (G.pt n u).sum = 0 := by
    have e := h.trace n u
    rw [hz, ← Finset.mul_sum, ← Complex.ofReal_sum] at e
    by_cases hu : u = 0
    · subst u; simpa [ha] using e
    · simpa [sum_kernel_mul _ hu] using e
  intro n u _
  by_contra hh
  obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero hh
  obtain ⟨k, hk, hle⟩ := (((eventually_gt_atTop 0).filter_mono align_atTop).and (le_powerSum hz)).exists
  have e := tr (n*⟨k,hk⟩) (s.raise n _ u)
  erw [G.pow] at e
  change (Multiset.map (· ^ k) (G.pt n u)).sum = 0 at e
  rw [Multiset.powerSum, e, Complex.zero_re, mul_zero] at hle
  exact (pow_pos (norm_pos_iff.mpr (G.nz n u z hz)) k).not_ge hle


def Bound (A : Leaf s) (S : Set s.Ω) (B : ℝ) : Prop :=
  ∀ n (u : s.E n), u.val ∈ S → ∀ z ∈ A.pt n u, ‖z‖ ≤ B ^ n.val

def RealPair (A A' : Leaf s) (S : Set s.Ω) : Prop :=
  ∀ n (u : s.E n), u.val ∈ S → ((A.pt n u).sum + (A'.pt n u).sum).im = 0

def Mean (A : Leaf s) (S : Set s.Ω) (B : ℝ) : Prop :=
  ∃ C : ℝ, ∀ n (s₀ : Finset (s.E n)), (∀ u ∈ s₀, u.val ∈ S) →
    ∑ u ∈ s₀, ‖(A.pt n u).sum‖ ^ 2 ≤ C * (s.q * B^2)^n.val

lemma Row.realPair {A' G' H' : Leaf s} {S : Set s.Ω}
    (h : Row A G H) (h' : Row A' G' H')
    (b : H.Blank S) (b' : H'.Blank S) (r : A.RealPair A' Set.univ) :
    G.RealPair G' S := by
  intro n t ht
  have e := congrArg Complex.im (congrArg₂ (· + ·) (h.trace n t) (h'.trace n t))
  rw [b n t ht, b' n t ht, ← Finset.sum_add_distrib, Complex.im_sum] at e
  simp_rw [← add_mul, Complex.mul_im, Complex.ofReal_im, fun u => r n u trivial] at e
  simp at e ⊢
  linarith


lemma Row.mean {S : Set s.Ω} {B : ℝ} (h : Row A G H) (b : H.Blank S)
    (hB : 0 ≤ B) (hA : A.Bound Set.univ B)
    (r : ℕ) (hr : ∀ n (u : s.E n), (A.pt n u).card ≤ r) :
    G.Mean S (B * Real.sqrt s.q) := by
  refine ⟨(s.p * (r : ℝ))^2, fun n s₀ h₀ => ?_⟩
  have bound (u : s.E n) : ‖(A.pt n u).sum‖ ≤ r * B ^ n.val := by
    apply le_trans (b := (A.pt n u).card * B ^ n.val)
    · simpa [Multiset.powerSum] using norm_powerSum (hA n u trivial) 1
    · gcongr; exact hr n u
  calc
    _ = ∑ t ∈ s₀, ‖∑ u : s.E n, (A.pt n u).sum * (kernel s.p (u*t) : ℂ)‖ ^ 2 :=
      Finset.sum_congr rfl fun t ht => by
        rw [← h.trace, b n t (h₀ t ht)]; simp
    _ ≤ (s.p * Fintype.card (s.E n) * (r * B ^ n.val)) ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)).trans (mean_square s.p _ bound)
    _ = _ := by
      rw [s.cardEq, mul_pow B, Real.sq_sqrt s.qpos.le, mul_pow s.q, mul_pow (B^2),
        pow_right_comm B]
      ring

end Leaf
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
