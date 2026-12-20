module
public import OAI.NumberTheory.BSD.RADCOM.EC.RR.Axis
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.RR
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Frame

/-!
# The doubling trick

On a power of elliptic curves, suppose after pulling a line L back by
doubling, it has diagonal form in Pic:

    ∑ j, dⱼ θ(xⱼ) + P(xⱼ,tⱼ).

Then:

* If all dⱼ nonzero, H of L is concentrated in degree #{j : dⱼ < 0}.
* If dⱼ = 0, some twist L - θ(xⱼ) + θ(xⱼ - b) has H vanishing.

Indeed doubled L has the asserted properties by unary RR and Künneth;
the twist changes tⱼ to tⱼ - 2b, so we can make it nonzero. Then
use H-injectivity of pullback by doubling.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.RRAux
open CategoryTheory AG AG.Space

variable {ι : Type} [Fintype ι]
variable {E : Curve} {F : Type} [Field F] {c : ι → Color}

public lemma pic_pt (L : Line (pt F)) : L.pic = 0 := by
  obtain ⟨s,hs⟩ := (Universal.pt F).ff.line L
  exact Line.pic_eq_zero.mpr ⟨s, hs.mem, hs.unit⟩

private lemma pic_const {Y Z : Space F} (b : pt F ⟶ Z) (L : Line Z) :
    (Y.toPt ≫ b).pic L.pic = 0 := by
  rw [comp_pic, ← Line.pic_pull L b, pic_pt, map_zero]

variable [E.Smooth F]

/-- Doubled line has a diagonal form in Pic with degrees d. -/
@[expose] public def DoubleModel (L : Line (E.powX F c)) (d : ι → ℤ) : Prop :=
  ∃ t : ∀ j, pt F ⟶ (coord E c j).X F,
    (L.pull (2 • 𝟙 _)).pic =
      ∑ j, (d j • (E.axisLine F c j).pic +
            ((coord E c j).poincare (E.axis F c j) (toPt _ ≫ t j)).pic)

/-- Degree of cohomological concentration. -/
@[expose] public def index (d : ι → ℤ) : ℕ :=
  ∑ j, if d j < 0 then 1 else 0

private def factor (d : ℤ) (b : pt F ⟶ E.X F) : Line (E.X F) :=
  d • E.theta F + E.poincare (𝟙 _) (toPt _ ≫ b)

private lemma hasDiv (d : ℤ) (b : pt F ⟶ E.X F) :
    (factor d b).HasDiv d ((E.points F).symm (-b)) := by
  rw [factor, Line.HasDiv, (E.points F).apply_symm_apply, neg_neg,
    map_add, map_zsmul, E.pic_poincare, id_pic, pic_const,
    translate, sub_smul, one_smul, add_zero, ← add_sub_assoc,
    add_sub_right_comm]

variable {L : Line (E.powX F c)} {d : ι → ℤ}
variable {t : ∀ j, pt F ⟶ (coord E c j).X F}

private def term (d : ι → ℤ) (j : ι) (b : pt F ⟶ (coord E c j).X F) :=
  d j • (E.axisLine F c j).pic +
    ((coord E c j).poincare (E.axis F c j) (toPt _ ≫ b)).pic

private def extLine (d : ι → ℤ) (t : ∀ j, pt F ⟶ (coord E c j).X F) :
    Line (E.powX F c) :=
  ∑ j, (factor (d j) (t j)).pull (E.axis F c j)

private lemma extLine_pic : (extLine d t).pic = ∑ j, term d j (t j) := by
  rw [extLine, map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [factor, Line.pull_add, Line.pull_zsmul, Curve.pull_poincare,
    map_add, map_zsmul, term]
  rfl

section Twist

variable [CubeLaw]

omit [Fintype ι] in
private lemma pic_wall (j : ι) (b : pt F ⟶ (coord E c j).X F) :
    ((wall E c j b).pull (2 • 𝟙 _)).pic =
      ((wall E c j 0).pull (2 • 𝟙 _)).pic -
        ((coord E c j).poincare (E.axis F c j) (toPt _ ≫ (2 • b))).pic := by
  have e : (2 • 𝟙 _) ≫ E.axis F c j = 2 • E.axis F c j :=
    Hom.ext _ _ fun x => pi_nsmul_apply 2 x j
  rw [wall_zero, wall, Curve.axisLine, ← Line.pull_comp, Hom.comp_sub,
    ← Line.pull_comp, e]
  have e' : (2 • 𝟙 (E.powX F c)) ≫ toPt _ ≫ b = toPt _ ≫ b := rfl
  rw [e', Line.pic_pull, Line.pic_pull, Curve.pic_theta_sub, pic_const, add_zero,
    Curve.pic_poincare_nsmul_left, Hom.comp_nsmul, Curve.pic_poincare_nsmul_right]

omit [Fintype ι] in
private lemma term_twist (j : ι) (a b : pt F ⟶ (coord E c j).X F) :
    term d j (a-b) =
      term d j a - ((coord E c j).poincare (E.axis F c j) (toPt _ ≫ b)).pic := by
  rw [term, term, Hom.comp_sub, Curve.pic_poincare_sub_right, add_sub_assoc]

private lemma twist_model
    (h : (L.pull (2 • 𝟙 _)).pic = ∑ i, term d i (t i))
    (j : ι) (b : pt F ⟶ (coord E c j).X F) :
    ∃ t', t' j = t j - 2 • b ∧
      ((L - wall E c j 0 + wall E c j b).pull (2 • 𝟙 _)).pic =
        (extLine d t').pic := by
  classical
  let t' := Function.update t j (t j - 2 • b)
  have ht : t' j = t j - 2 • b := Function.update_self ..
  have s : (∑ i ∈ Finset.univ.erase j, term d i (t' i)) =
      ∑ i ∈ Finset.univ.erase j, term d i (t i) :=
    Finset.sum_congr rfl fun i hi =>
      congrArg (term d i) (Function.update_of_ne (Finset.mem_erase.mp hi).1 ..)
  refine ⟨t', ht, ?_⟩
  rw [Line.pull_add, Line.pull_sub, map_add, map_sub, pic_wall j b,
    ← add_sub_assoc, sub_add_cancel, h, extLine_pic,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  rw [ht, term_twist, s, add_sub_assoc]

end Twist

variable [EllInput] [IsAlgClosed F]

private lemma good_twist (a : pt F ⟶ E.X F) :
    ∃ b, a - (2:ℕ) • b ≠ 0 := by
  by_cases h : a = 0
  · obtain ⟨b,hb⟩ := EllInput.nonzero_double E F
    exact ⟨b, by rw [h, zero_sub, neg_ne_zero]; exact hb⟩
  · exact ⟨0, by rw [smul_zero, sub_zero]; exact h⟩

variable [Coh]
attribute [local instance] EllInput.projective

private lemma descend {q : ℕ} {M : Line (E.powX F c)}
    (h : (L.pull (2 • 𝟙 _)).pic = M.pic) (hM : Subsingleton (M.H q)) :
    Subsingleton (L.H q) := by
  have := power_projective E F c
  exact subsingleton_double _ (Coh.of_pic h hM)

variable [UnaryRR]

public lemma DoubleModel.concentrated (h : DoubleModel L d) (hd : ∀ j, d j ≠ 0) :
    L.Concentrated (index d) := by
  obtain ⟨t,ht⟩ := h
  have hp : (L.pull (2 • 𝟙 _)).pic = (extLine d t).pic := ht.trans extLine_pic.symm
  have hm : (extLine d t).Concentrated (index d) := by
    refine Coh.external_concentrated (fun j => factor (d j) (t j)) (fun j => if d j < 0 then 1 else 0) ?_
    intro j
    split
    · exact (hasDiv ..).concentrated_one ‹_›
    · exact (hasDiv ..).acyclic (lt_of_le_of_ne (le_of_not_gt ‹_›) (hd j).symm)
  intro i hi
  exact descend hp (hm i hi)

public lemma DoubleModel.twist [CubeLaw] (h : DoubleModel L d)
    (j : ι) (h0 : d j = 0) :
    ∃ b, (L - wall E c j 0 + wall E c j b).Vanishes := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨b,hb⟩ := good_twist (t j)
  obtain ⟨t',hj,hp⟩ := twist_model ht j b
  have hm : (extLine d t').Vanishes := by
    refine Coh.external_vanishes (fun i => factor (d i) (t' i)) j
      ((hasDiv ..).vanishes h0 ?_)
    simpa only [Ne, AddEquiv.map_eq_zero_iff, neg_eq_zero, hj] using hb
  exact ⟨b, fun i => descend hp (hm i)⟩

end OAI.NumberTheory.BSD.RADCOM.RRAux
