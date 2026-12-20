module

public import OAI.NumberTheory.BSD.AG.Grade.API
import OAI.NumberTheory.BSD.AG.Stage.SubBasic
import OAI.NumberTheory.BSD.AG.Widths.Add

/-!
# Multiplication and matrix lines

Simultaneous scaling by an integer squares on the lines up to
rigidified isomorphism. No validity hypotheses needed, if we do
not change the width argument.

We derive this with only the matrix line API: first apply the
rank-one rule on a coordinate to get scaling on theta itself.
(Equivalently, one could use cube directly.)
-/

namespace OAI.NumberTheory.BSD.AG.stage

open RankCircuits.EC (Geo)

variable [GradeAPI] (E : Geo) {A : Type} [CommRing A]

lemma theta_coord_smul (A : Type) [CommRing A] (i : Axis) (n : ℤ) :
    Rel ((Curve.θ (i.color.geo E)).pull (n • coord E A false {i} i))
      ((n^2) • (Curve.θ (i.color.geo E)).pull (coord E A false {i} i)) := by
  have hx : AGRow false i.color i.row := i.agRow
  have hr (j) : ((n • i.row) j).im = 0 := by
    rw [Finsupp.smul_apply, i.row_apply]; split <;> simp
  have hw : FMat.outer (n • i.row) = (n^2) • i.sq := by
    ext j k : 1
    simp [Axis.sq, FMat.outer_apply]
    ring
  have h := rel_line_outer E (0 : A) {i} (hx.zsmul n) (.inr hr)
    (fun j _ _ => .inr (hr j))
  rw [row_zsmul hx, row_axis, hw, line_axis_zsmul] at h
  exact h.symm

lemma theta_smul {t : Bool} {J : Scope} (i : Axis) (n : ℤ)
    {f : Hom (stage E A t J) (Curve (i.color.geo E))}
    (hf : f.comp (origin E A t J) = 0) :
    Rel ((Curve.θ (i.color.geo E)).pull (n • f))
      ((n^2) • (Curve.θ (i.color.geo E)).pull f) := by
  let fs (j : Axis) : Hom (stage E A t J) (Curve (j.color.geo E)) :=
    if e : i = j then e ▸ f else 0
  let g : Hom (stage E A t J) (stage E A false {i}) :=
    (base E A t J).pair (Hom.pi fun j => fs j)
  have hc : (coord E A false {i} i).comp g = f := by
    refine Hom.ext _ _ fun p => ?_
    rw [Hom.comp_apply, coord_false_apply _ (Finset.mem_singleton_self i)]
    change fs i p = _
    simp only [fs, dite_eq_left rfl]
  have ho : g.comp (origin E A t J) = origin E A false {i} := by
    refine hom_ext_false rfl (fun j hj => ?_)
    rw [Finset.mem_singleton] at hj
    subst j
    rw [← Hom.comp_assoc, hc, hf, coord_comp_origin]
  have h := (theta_coord_smul E A i n).pull ho
  rw [← Line.pull_comp, Hom.zsmul_comp, hc, Line.zsmul_pull, ← Line.pull_comp, hc] at h
  exact h

public lemma rel_pull_line_mul (u : A) (t : Bool) (J : Scope) (W : Width) (n : ℤ) :
    Rel ((line E u t J W).pull (mul E A t J n)) ((n^2) • line E u t J W) := by
  refine line_induction E u t J W
    (fun L => Rel (L.pull (mul E A t J n)) ((n^2) • L)) ?_ ?_ ?_ ?_
  · exact .of_eq (by rw [Line.zero_pull, smul_zero])
  · intro _ _ h h'
    rw [Line.add_pull, smul_add]
    exact h.add h'
  · intro _ h
    rw [Line.neg_pull, smul_neg]
    exact h.neg
  · intro c x _
    rw [← Line.pull_comp, row_comp_mul]
    exact theta_smul E ⟨c,false,0⟩ n row_comp_origin

public lemma rel_pull_line_mul_width (u : A) {t : Bool} (J : Scope) {W : Width}
    (hw : RawWidth t W) (n : ℤ) :
    Rel ((line E u t J W).pull (mul E A t J n)) (line E u t J ((n^2) • W)) :=
  (rel_pull_line_mul E u t J W n).trans (rel_line_zsmul E u J hw _).symm

end OAI.NumberTheory.BSD.AG.stage
