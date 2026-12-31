module

public import OAI.NumberTheory.Langlands.ED.Code.StarProof.Spend

/-!
# Stripe payments and orthogonality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

open scoped Ac

namespace StarProof

variable {n I J K : Type} [Fintype n]

variable [Division] [TorsionData] [Phases]

def admitGrid (s : Stripe I n) (S : Panel J) : Grid n (I × J) s.Coord :=
  fun x => of (fun a b => s.val S a b x)

def testGrid (s : Stripe I n) (S : Panel J) : Grid n s.Coord (I × J) :=
  fun x => of (fun b a => S.w a.2 * s.val S a b x)

variable [UnaryLaws]

lemma ordered {d} (hd : 0 < d) (u) :
    ∃ b : Module.Basis (Fin d.toNat) K0 (code d u), ∀ i, b i = orderedWord d u i := by
  have h : Nonempty (Module.Basis (Fin d.toNat) K0 (code d u)) :=
    ⟨Module.finBasisOfFinrankEq _ _ (UnaryLaws.finrank hd u)⟩
  exact ⟨Classical.choice h, by simp [orderedWord,h]⟩

variable {S : Panel J} {s : Stripe I n}

section
variable [PhaseLaws]

lemma unroll {d u} (hd : 0 < d) (f : code d u) (y) :
    (fun t => phase t y * interpolate d u t f.val y) ∈ code d (u+y) := by
  have ne : (d : P) ≠ 0 := by exact_mod_cast hd.ne'
  have h := code_shift f.property (y/d)
  rw [mul_div_cancel₀ _ ne] at h
  convert (code _ _).smul_mem (phase (u/d) y)⁻¹ h using 1
  funext t
  simp only [interpolate_apply, phase_add_left, Pi.smul_apply, smul_eq_mul]
  field_simp [phase_ne]

variable [Fintype I] [Fintype J]

lemma orthogonal (ok : S.OK) (hs : s.Good S) (x : n → P)
    (f : I → P → K0) (hf : ∀ i,
      (fun t => phase t (s.row ⬝ᵥ x) * f i t) ∈ code s.d (s.u i + s.row ⬝ᵥ x)) (b) :
    ∑ a : I × J, f a.1 (S.pt a.2) * testGrid (s.comp S) S x b a = 0 := by
  classical
  obtain ⟨i,k⟩ := b
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · let g := orderedWord (s.comp S).d ((s.comp S).u i) k
    have hg := unroll ((s.good_comp S).mpr hs).1 g ((s.comp S).row ⬝ᵥ x)
    have h := code_add_mul (hf i) hg
    rw [show s.d + (s.comp S).d = Fintype.card J by simp [Stripe.comp],
      show s.u i + s.row ⬝ᵥ x + ((s.comp S).u i + (s.comp S).row ⬝ᵥ x) = -(∑ j, S.pt j) by
        simp [Stripe.comp]; abel] at h
    rw [← ok.ann h]
    apply Finset.sum_congr rfl
    intro j _
    rw [testGrid,of_apply]
    simp [Stripe.val, g, Stripe.comp]
    field_simp [phase_ne]
  · intro i' _ ne
    simp [testGrid, Stripe.val, ne]
  · simp

lemma vest_zero (ok : S.OK) (hs : s.Good S) (x : n → P) :
    testGrid (s.comp S) S x * admitGrid s S x = 0 := by
  classical
  ext b c
  let g := orderedWord s.d (s.u c.1) c.2
  let f i t := if i = c.1 then interpolate s.d (s.u c.1) t g.val (s.row ⬝ᵥ x) else 0
  rw [mul_apply, Finset.sum_congr rfl (fun _ _ => mul_comm ..)]
  refine orthogonal ok hs x f ?_ b
  intro i
  by_cases e : i = c.1
  · subst i; simpa [f] using unroll hs.1 g (s.row ⬝ᵥ x)
  · simp only [f, e, ite_false, mul_zero]
    exact (code _ _).zero_mem

end

variable [TorsionLaws] [InfiniteLaws] [Fintype I] [Fintype J]

lemma vestSplits (ok : S.OK) (hs : s.Good S) :
    Splits s.width s.row (s.val S) := by
  classical
  constructor
  · intro a b
    by_cases e : a.1 = b.1
    · let f := orderedWord s.d (s.u b.1) b.2
      rw [Stripe.width]
      convert gamma_of_unary (interpolate_mem hs.1 f.property (S.pt a.2)) s.row using 1
      funext x; simp [Stripe.val, e, f]
    · rw [show s.val S a b = 0 by funext; simp [Stripe.val,e]]
      exact (gamma _).zero_mem
  · intro _ b d hd h hh
    obtain ⟨i,j⟩ := b
    obtain ⟨b,e⟩ := ordered hs.1 (s.u i)
    obtain ⟨c,hc,eq⟩ := interpolate_split hs.1 ok.distinct hs.2 (b.coord j) hd hh
    refine ⟨fun a => if a.1 = i then fun x => c a.2 (s.row ⬝ᵥ x) else 0, ?_, ?_⟩
    · intro a
      dsimp only
      split
      · rw [Stripe.width, ← sub_smul]
        exact gamma_of_unary (hc _) _
      · exact (gamma _).zero_mem
    · rintro ⟨k,r⟩ x
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · by_cases ne : i = k
        · subst k
          have h := congrFun (eq (b r)) (s.row ⬝ᵥ x)
          simpa [Module.Basis.coord_apply, Finsupp.single_apply, Stripe.val, ← e] using h
        · simp [Stripe.val, ne, Ne.symm ne]
      · intro i' _ ne
        simp [ne]
      · simp

variable [Division.Laws]

lemma admitLM (ok : S.OK) (hs : s.Good S) :
    LM (0 - -s.width) (twice (double s.row)) (admitGrid s S) := by
  rw [zero_sub,neg_neg]
  exact spend (vestSplits ok hs)

lemma testRE (ok : S.OK) (hs : s.Good S) :
    RE (s.width - 0) (twice (double s.row)) (testGrid s S) := by
  rw [sub_zero]
  exact (spend (scaleSplits (vestSplits ok hs) (fun a => S.w a.2) (fun _ => ok.nz _))).transpose

variable {C : Ac.{0}} {T : Target C} {A : Diagram n C} (ha : IsPencil T Set.univ A)
include ha

lemma paid (ok : S.OK) (hs : s.Good S) :
    PaidMono A (s.inc S A) ∧ PaidEpi A (s.test S A) :=
  ⟨(admitLM ok hs).paid ha,(testRE ok hs).paid ha⟩

lemma short [PencilExtension.{0}] [PhaseLaws] (hT : T.Effective) (ok : S.OK) (hs : s.Good S) :
    T.short (s.inc S A) ((s.comp S).test S A) := by
  refine SplitSeq.short ha hT ⟨admitLM ok hs,testRE ok ((s.good_comp S).mpr hs),
    vest_zero ok hs,?_⟩
  have e : s.d.toNat + (s.comp S).d.toNat = Fintype.card J := by
    rcases hs with ⟨_,_⟩; unfold Stripe.comp; dsimp; omega
  simp [Stripe.Coord, ← mul_add, e]

end StarProof

end OAI.NumberTheory.Langlands.ED.Code
