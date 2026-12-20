module

public import OAI.NumberTheory.BSD.MRP.Parity.Cut
public import OAI.NumberTheory.BSD.C05.Sep.PermCost
public import Mathlib.Algebra.BigOperators.Expect
import OAI.NumberTheory.BSD.C05.Flags.Push

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.MRP.Parity
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR
open scoped BigOperators

variable {C : Stage} [C.Full] {V : C.Obj}

section

variable {D : Type}

private lemma grade_pi [Fintype D] {f : D → V.Cut → V.Cut} (hm : ∀ d, Monotone (f d))
    (hl : ∀ Q, ∑ d, len (f d Q) = Fintype.card D * len Q) :
    Grade (Nat.card D) (fun Q => Cut.pi (fun d => f d Q)) where
  mono := fun _ _ h _ hx d => hm d h (hx d)
  nonneg := Nat.cast_nonneg _
  len_eq Q := by rw [Cut.len_pi, hl, Nat.card_eq_fintype_card]
  top := by
    refine eq_of_len_eq le_top ?_
    conv_rhs => rw [← Cut.pi_top]
    rw [Cut.len_pi, Cut.len_pi, hl, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma push_of_pi [Finite D] {f : D → V.Cut → V.Cut} {c : ℝ}
    (h : Grade c (fun Q => Cut.pi (fun d => f d Q))) (d : D) :
    Push c (f d) := by
  classical
  have he : Function.Surjective (eval (fun _ => V) d) :=
    fun x => ⟨single _ d x, by simp⟩
  simpa only [one_mul, Function.comp_def, Cut.eval_map_pi] using
    (Hom.push_map he).comp h.toPush
end

variable {ι S U k : Type} [CommRing k] [Fintype ι]
  (ρ : (U → k) →+* V.End) (q : U → S) (π : S → Equiv.Perm ι)
  (T : U → ι → GLbit k)

/-! ### Flags -/

/-- Repeat; express in new basis. -/
def startF (F : V.Flt) : (C.copies (Bits ι) V).Flt :=
  (basisEnd ρ T⁻¹).mapF (Flt.copies (Bits ι) F)

/-- Output of the first grading. -/
def firstF (d : Bits ι) : V.Flt → V.Flt := pushF (firstCut ρ T d)

/-- Output of both gradings. -/
def pencilF (d : Bits ι) : V.Flt → V.Flt := pushF (pencilCut ρ q π T d)

lemma grade_pi_firstCut :
    Grade (Nat.card (Bits ι)) (fun Q => Cut.pi fun d => firstCut ρ T d Q) := by
  classical
  exact grade_pi (firstCut_mono ρ T) (sum_len_firstCut ρ T)

lemma push_firstCut (d : Bits ι) :
    Push (Nat.card (Bits ι)) (firstCut ρ T d) :=
  push_of_pi (grade_pi_firstCut ρ T) d

lemma grade_pi_pencilCut :
    Grade (Nat.card (Bits ι)) (fun Q => Cut.pi fun d => pencilCut ρ q π T d Q) := by
  classical
  exact grade_pi (pencilCut_mono ρ q π T) (sum_len_pencilCut ρ q π T)

lemma push_pencilCut (d : Bits ι) :
    Push (Nat.card (Bits ι)) (pencilCut ρ q π T d) :=
  push_of_pi (grade_pi_pencilCut ρ q π T) d

lemma cut_startF (F : V.Flt) (t : ℝ) :
    cut (startF ρ T F) t = start ρ T (cut F t) := by
  rw [startF, Hom.cut_mapF (basisEnd_bijective ..).2, Flt.cut_copies]
  rfl

lemma cut_firstF (d : Bits ι) (F : V.Flt) (t : ℝ) :
    cut (firstF ρ T d F) t = firstCut ρ T d (cut F t) :=
  (push_firstCut ..).cut_pushF F t

lemma cut_pencilF (d : Bits ι) (F : V.Flt) (t : ℝ) :
    cut (pencilF ρ q π T d F) t = pencilCut ρ q π T d (cut F t) :=
  (push_pencilCut ..).cut_pushF F t

lemma simple_firstF (d : Bits ι) {F : V.Flt} (h : Simple F) :
    Simple (firstF ρ T d F) :=
  h.pushF (push_firstCut ..)

lemma simple_pencilF (d : Bits ι) {F : V.Flt} (h : Simple F) :
    Simple (pencilF ρ q π T d F) :=
  h.pushF (push_pencilCut ..)

lemma pi_pencilF (F : V.Flt) :
    Flt.pi (fun d => pencilF ρ q π T d F) =
      pushF (fun Q => Cut.pi fun d => pencilCut ρ q π T d Q) F := by
  refine cut_ext fun t => ?_
  simp only [Flt.cut_pi, cut_pencilF, (grade_pi_pencilCut ..).toPush.cut_pushF]

section
attribute [local instance] keyOrder
variable [Fintype (Bits ι)]

lemma pi_firstF (F : V.Flt) :
    Flt.pi (fun d => firstF ρ T d F) =
      (sectors fun _ => V).grF (startF ρ T F) := by
  refine cut_ext fun t => ?_
  simp only [Flt.cut_pi, cut_firstF, firstCut, pi_coordinate, Blocks.cut_grF, cut_startF]

lemma pencilF_eq_grF (d : Bits ι) (F : V.Flt) :
    pencilF ρ q π T d F =
      (blocks ρ (tau π d ∘ q)).grF (firstF ρ T d F) := by
  refine cut_ext fun t => ?_
  rw [cut_pencilF, Blocks.cut_grF, cut_firstF, pencilCut, sideCut_eq_grade]

lemma expect_len_pencilF (F : V.Flt) :
    𝔼 d, len (pencilF ρ q π T d F) = len F := by
  rw [Fintype.expect_eq_sum_div_card, ← Flt.len_pi, pi_pencilF,
    (grade_pi_pencilCut ..).len_pushF, Nat.card_eq_fintype_card,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero))]

lemma expect_size_sq_pencilF (F : V.Flt) :
    𝔼 d, size (pencilF ρ q π T d F) ^ 2 = size F ^ 2 := by
  rw [Fintype.expect_eq_sum_div_card, ← Flt.size_sq_pi, pi_pencilF,
    (grade_pi_pencilCut ..).size_pushF_sq, Nat.card_eq_fintype_card,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero))]
end

/-! ### Metric bounds -/

/-- Bounds on the output family, compared to the input. -/
structure Estimates [Fintype (Bits ι)] [Fintype S] {X : S → C.Obj}
    (π : S → Equiv.Perm ι) (e : V ≅ₒ C.pi X)
    (F : V.Flt) (Y : Bits ι → V.Flt) (K : ℝ) : Prop where
  perm : 𝔼 d, permCost π (e.mapF (Y d)) ≤ permCost π (e.mapF F)
  width (c : S → ℝ) :
    (sectors X).width (e.mapF F) c ≤
      (𝔼 d, (sectors X).width (e.mapF (Y d)) c) +
        K * Real.sqrt (permCost π (e.mapF F)) * size ((sectors X).flag c)
  len_sq : 𝔼 d, (len (Y d) - len F) ^ 2 ≤ K ^ 2 * permCost π (e.mapF F)

class Estimate : Prop where
  apply (m : ℕ) : ∃ K : ℝ, 0 < K ∧
    ∀ {C : Stage} [C.Full] [C.Rational] {V : C.Obj}
      {ι S U k : Type} [CommRing k] [Fintype ι] [Fintype (Bits ι)] [Fintype S]
      (ρ : (U → k) →+* V.End) (q : U → S) (π : S → Equiv.Perm ι)
      (T : U → ι → GLbit k)
      {X : S → C.Obj} (e : V ≅ₒ C.pi X)
      (F : V.Flt) (P : (U → k) → Prop),
      V.vol = 1 →
      (∀ I, e.hom.comp (proj ρ q I) = (maskHom X I).comp e.hom) →
      (∀ f, P f → ∀ t, (ρ f).Stable (cut F t)) →
      Separated q π T m P →
      Localized q T P →
      Estimates π e F (fun d => pencilF ρ q π T d F) K

end OAI.NumberTheory.BSD.MRP.Parity
