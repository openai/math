module

public import OAI.NumberTheory.Langlands.ED.LowerFamily
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-!
# Scaling horizontally (`fc:probes:scale`)

Starting from an all-width family, adjoin factors on the left.
Here the additional factors have open upper domains containing zero.
This suffices for our use of the scaling lemma. For simplicity, we
only consider such domains, although the manuscript uses a weaker
condition on domains. On the other hand neutrality is not needed:
the degree of a new factor never contributes to the weight-two part.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Scalar

open CategoryTheory.Langlands

open ArithmeticIntersections Filter Polynomial

variable [Division] {R : Arith} {d e : Type} [Fintype d] [Fintype e]

/-- Scaling degree conclusions for a tagged family. -/
structure Scales (s : Scalar R) (p : d → Bool)
    (D : Set (Width d)) (A : Diagram d R.B) : Prop extends Family s D A where
  zero : 0 ∈ D
  closed : StretchClosed D p
  rank : Constant p (euler brank D A)
  degree : Quadratic p (euler bdeg D A)

variable {s : Scalar R} {p : d → Bool}
  {D : Set (Width d)} {E : Set (Width e)}
  {A : Diagram d R.B} {B : Diagram e R.B}

variable [PencilExtension.{0}] [R.Coherent]

theorem Family.scales (ha : s.Family Set.univ A) :
    s.Scales (fun _ => true) Set.univ A where
  toFamily := ha
  zero := Set.mem_univ _
  closed := StretchClosed.univ _
  rank W z := by rw [ha.rank_constant, ha.rank_constant W]
  degree W := pathPoly_quadratic (a := bdeg (A 0)) (b := 0)
    (c := ha.isDegree.poly.diff 0 W) (fun z => by
      rw [stretch_true, ha.degree_affine, map_smul, smul_eq_mul, mul_zero, add_zero])

theorem Family.weight_eq (ha : s.Family Set.univ A) (W : Matrix d d ℂ) :
    weight (fun _ => true) (euler bdeg Set.univ A) W = ha.isDegree.poly.diff 0 W := by
  rw [weight, pathPoly_eq (p := C (bdeg (A 0):ℂ) + C (ha.isDegree.poly.diff 0 W) * X^2)]
  · simp [coeff_C_mul, coeff_X_pow]
  intro z
  rw [stretch_true, ha.degree_affine, map_smul]
  simp
  ring

namespace Scales

theorem state (ha : s.Scales p D A) : ConeState (weight p (euler bdeg D A)) :=
  (ha.degree_stretch ha.zero ha.closed).state (by decide : 0 < 2) ha.degree

variable {H : Diagram (e ⊕ d) R.B}

omit [R.Coherent] in
private theorem box_path (ha : s.Scales p D A) (hb : s.Family E B)
    (hx : IsBox s.target (tensorBi _) E D B A H)
    (V : Matrix e e ℂ) (W : Matrix d d ℂ) :
    pathPoly (fun z => euler bdeg (joint E D) H
      (stretch (Sum.elim (fun _ => false) p) z (sumMat V W))) =
    C (euler brank E B V) * pathPoly (fun z => euler bdeg D A (stretch p z W)) +
    C (euler bdeg E B V * euler brank D A W) := by
  apply pathPoly_eq
  intro z
  rw [stretch_sum, stretch_false, hb.split_degree ha.toFamily hx, ha.rank W z,
    eval_add, eval_mul, eval_C, eval_C, (ha.isDegree.poly.stretched p W).path]

omit [R.Coherent] in
theorem split_weight (ha : s.Scales p D A) (hb : s.Family E B)
    (hx : IsBox s.target (tensorBi _) E D B A H)
    (V : Matrix e e ℂ) (W : Matrix d d ℂ) :
    weight (Sum.elim (fun _ => false) p) (euler bdeg (joint E D) H) (sumMat V W) =
      euler brank E B V * weight p (euler bdeg D A) W := by
  rw [weight, ha.box_path hb hx, coeff_add, coeff_C_mul]
  simp [weight]

theorem adjoin (ha : s.Scales p D A) (hb : s.Family E B) (hb0 : 0 ∈ E)
    (hx : IsBox s.target (tensorBi _) E D B A H) :
    s.Scales (Sum.elim (fun _ => false) p) (joint E D) H := by
  classical
  let g : e ⊕ d → Bool := Sum.elim (fun _ => false) p
  have f := hb.box ha.toFamily hx
  have h0 := zero_mem_joint hb0 ha.zero
  have hg := (StretchClosed.none E).joint ha.closed hb.upper ha.upper
  have hi := (Width.positive_one (d := e)).sum (Width.positive_one (d := d))
  refine ⟨f,h0,hg,?_,?_⟩
  · have u := (f.rank_stretch h0 g).growth (k := 0) hi (Eventually.of_forall fun q => by
      unfold g
      rw [← Width.sum_smul, mat_sum]
      simp only [stretch_sum, stretch_false, hb.split_rank ha.toFamily hx, ha.rank _ _]
      generalize (_ : ℂ) * (_ : ℂ) = c
      rw [pathPoly_eq (p := C c) (by simp)]
      simp)
    intro W z
    have t := (f.isRank.poly.stretched g W).constant_of_degree (u W)
    exact (t z).trans ((t 1).symm.trans (by rw [stretch_one]))
  · apply (f.degree_stretch h0 hg).growth hi
    apply Eventually.of_forall
    intro q
    rw [← Width.sum_smul, mat_sum, ha.box_path hb hx]
    exact (natDegree_add_le ..).trans
      (max_le (natDegree_C_mul_le _ _ |>.trans (ha.degree _)) (by rw [natDegree_C]; decide))

end Scales

/-- Scaling lemma for adjoining an arbitrary family containing zero
to an all-width one. -/
theorem Family.box_scales {H : Diagram (d ⊕ e) R.B}
    (ha : s.Family D A) (ha0 : 0 ∈ D) (hb : s.Family Set.univ B)
    (hx : IsBox s.target (tensorBi _) D Set.univ A B H) :
    s.Scales tag (joint D Set.univ) H :=
  hb.scales.adjoin ha ha0 hx

end OAI.NumberTheory.Langlands.ED.Scalar
