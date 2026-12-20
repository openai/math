module
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Basic
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Cube

/-! Product of point sections. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open AG AG.Space

variable {E : Curve} {F : Type} [Field F] [E.Smooth F] {ι : Type*}

namespace AG.Line.HasDiv

lemma thetaAt (a : E.Point F) : (E.thetaAt a.toProj).HasDiv 1 a :=
  translate_theta_neg a

lemma sum_thetaAt [CubeLaw] (S : Finset ι) (x : ι → E.Point F) :
    (∑ i ∈ S, E.thetaAt (x i).toProj).HasDiv S.card (∑ i ∈ S, x i) := by
  simpa using sum (S := S) (fun i _ => thetaAt (x i))

end AG.Line.HasDiv

namespace Curve

lemma zAt_eq_zero_point (x y : E.Point F) :
    E.zAt x.toProj (R := .of F F) y.toProj = 0 ↔ y = x := by
  rw [zAt_eq_zero]
  change y.toProj = x.toProj.map (RingHom.id F) ↔ _
  rw [Proj.map_id]
  exact (E.project F).injective.eq_iff

lemma prod_zAt_eq_zero_point (S : Finset ι) (x : ι → E.Point F) (y : E.Point F) :
    (∏ i ∈ S, E.zAt (x i).toProj) (R := .of F F) y.toProj = 0 ↔ ∃ i ∈ S, y = x i := by
  change Fn.eval (X := E.X F) (R := .of F F) y.toProj
    (∏ i ∈ S, E.zAt (x i).toProj) = _ ↔ _
  rw [map_prod, Finset.prod_eq_zero_iff]
  exact exists_congr fun _ => and_congr_right fun _ => zAt_eq_zero_point _ _

end Curve

lemma AG.Line.HasDiv.exists_section_points [CubeLaw]
    {L : Line (E.X F)} (S : Finset ι) (x : ι → E.Point F)
    (h : L.HasDiv S.card (∑ i ∈ S, x i)) :
    ∃ s ∈ L.sects, ∀ y : E.Point F,
        s (R := .of F F) y.toProj = 0 ↔ ∃ i ∈ S, y = x i := by
  obtain ⟨u, hu, hu'⟩ := Line.pic_eq.mp ((sum_thetaAt S x).pic_eq h)
  refine ⟨_, Line.mul_mem_sub hu (Line.prod_mem S _ (fun i _ => E.zAt_mem (x i).toProj)), ?_⟩
  intro y
  rw [Fn.mul_apply]
  have unit : IsUnit (u (R := .of F F) y.toProj) :=
    hu'.map (Fn.eval (X := E.X F) (R := .of F F) y.toProj)
  rw [unit.mul_right_eq_zero, Curve.prod_zAt_eq_zero_point]

end OAI.NumberTheory.BSD.RADCOM
