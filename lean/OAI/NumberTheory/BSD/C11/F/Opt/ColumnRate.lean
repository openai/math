module

public import OAI.NumberTheory.BSD.C11.F.Opt.Biquad
public import OAI.NumberTheory.BSD.C11.F.Line
public import OAI.NumberTheory.BSD.C11.F.Frame2
public import OAI.NumberTheory.BSD.C11.C.Lift.Transverse
public import OAI.NumberTheory.BSD.C12.Amp.LineDegree
import OAI.NumberTheory.BSD.AG.End.TurnLine
import OAI.NumberTheory.BSD.C12.Amp.ThetaDegree
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import OAI.NumberTheory.BSD.C09.Quaternion.Sums

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11

open AG AuxGeom
open scoped Quaternion Matrix RealInnerProductSpace AuxFast

variable {ι : Type} [Fintype ι]


structure ColumnRate (d : Line (pow (ι × Fin 2)).sp → QHerm (ι × Fin 2)) : Prop where
  degree (p) : Line.IsDegree (fun L => (d L).eval p)
  transverse (p) (i : ι) (w : Fin 2 → ℤ) (hw : IsCoprime (w 0) (w 1))
    (hp : pᴴ * QCol.ofInt (oneRow i w) = 0) :
    (d (θ (Map.row (oneRow i w)))).eval p = 0

structure ColumnLaw (d : Line (pow (ι × Fin 2)).sp → QHerm (ι × Fin 2)) (v : Score ι) : Prop where
  add (L K) : d (L+K) = d L + d K
  score : IsScore v
  mixed (x z) (L : Double (ι × Fin 2)) :
    (d L.line).eval (colProbe x z) = Score.mixed z x L v

def columnScore (d : Line (pow (ι × Fin 2)).sp → QHerm (ι × Fin 2)) : Score ι := Classical.epsilon (ColumnLaw d)

namespace ColumnLaw

variable {d : Line (pow (ι × Fin 2)).sp → QHerm (ι × Fin 2)} {v : Score ι} (h : ColumnLaw d v)
include h

lemma zero : d 0 = 0 := by simpa using (h.add 0 0).symm

lemma neg (L) : d (-L) = -d L :=
  eq_neg_of_add_eq_zero_left (by rw [← h.add, neg_add_cancel, h.zero])

lemma pure (f : Frame2) (z) (L K) :
    (d (f.pure L K).line).eval (colProbe f.x z) = Score.test z L v := by
  rw [h.mixed,f.mixed_pure]

open Pad

lemma padded [DecidableEq ι] (f : Frame2) (z) (L K) :
    ⟪d (f.pure L K).line, padded z f.x⟫ = weighted z L v := by
  simp only [inner_padded,h.pure,weighted_apply]

end ColumnLaw

lemma orthogonal_oneRow {p : QCol (ι × Fin 2)} (i : ι) (w : Fin 2 → ℤ)
    (h : w 0 • p (i,0) () + w 1 • p (i,1) () = 0) :
    pᴴ * QCol.ofInt (oneRow i w) = 0 := by
  classical
  ext ⟨⟩ ⟨⟩ : 1
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single i]
  · simpa [QCol.ofInt_apply, oneRow_apply, Fin.sum_univ_two] using congrArg star h
  · intro j hj
    simp [QCol.ofInt_apply, oneRow_apply, hj]

namespace Pad

open scoped Matrix.Norms.Frobenius

lemma transverse [DecidableEq ι] (f : Frame2) (i : ι) (z : ι → ℍ) :
    Transverse (oneRow i f.b) (padded z f.x) := by
  have ho (u : ι → ℍ) :
      (colProbe f.x u)ᴴ * QCol.ofInt (oneRow i f.b) = 0 := by
    refine orthogonal_oneRow _ _ ?_
    simp only [colProbe_apply, Frame2.x, Int.cast_smul_eq_zsmul, smul_smul, ← add_smul]
    simpa [dotProduct,Fin.sum_univ_two] using congrArg (fun k => k • u i) f.bi
  rw [Transverse, ← QHerm.eval_eq_zero_iff (padded_nonneg _ _), ← QHerm.inner_rankOne,
    real_inner_comm, inner_padded]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← QHerm.inner_rankOne, real_inner_comm, QHerm.inner_rankOne,
    QHerm.eval_rankOne, ho]
  simp

end Pad

namespace ColumnRate

variable {d : Line (pow (ι × Fin 2)).sp → QHerm (ι × Fin 2)}
    (h : ColumnRate d)
include h

lemma add (L K) : d (L+K) = d L + d K :=
  QHerm.ext_eval fun p => by rw [QHerm.eval_add]; exact (h.degree p).add ..

variable [DecidableEq ι]

private lemma transverse_single
    (p : QCol (ι × Fin 2)) (j : ι × Fin 2) (hz : p j () = 0) :
    (d (θ (Map.rowZI (Pi.single j 1)))).eval p = 0 := by
  obtain ⟨i,k⟩ := j
  let w : Fin 2 → ℤ := Pi.single k 1
  have he : Pi.single (i,k) (1:ZI) = fun t => (oneRow i w t : ZI) := by
    funext ⟨j,r⟩
    by_cases hj : j = i <;> simp [w,oneRow_apply,Pi.single_apply,hj]
  rw [he,Map.rowZI_intCast]
  refine h.transverse p i w ?_ (orthogonal_oneRow _ _ ?_)
  · exact ⟨1,1,by fin_cases k <;> simp [w]⟩
  · fin_cases k <;> simpa [w] using hz

private lemma transverse_diff
    (p : QCol (ι × Fin 2)) (i : ι) (hz : p (i,0) () = p (i,1) ()) :
    (d (θ (Map.rowZI (colZI ![-1,1] (Pi.single i 1))))).eval p = 0 := by
  have he : colZI ![-1,1] (Pi.single i 1) = fun t => (oneRow i ![-1,1] t : ZI) := by
    funext ⟨j,r⟩
    by_cases hj : j = i <;> simp [hj,oneRow_apply,colZI]
  rw [he,Map.rowZI_intCast]
  exact h.transverse _ _ _ ⟨0,1,by simp⟩ (orthogonal_oneRow _ _ (by simp [hz]))

variable [Curve.CoordAPI] [Curve.ThetaAPI] [Curve.CubeAPI] [Curve.TurnAPI]

lemma delta : ScoreDelta (fun u => d (θ (Map.rowZI u))) where
  par p u v := by
    dsimp only
    rw [map_add, map_sub, two_mul, two_mul]
    have e := ((h.degree p).isQuad auxCurve).parallelogram (Map.rowZI u).raw (Map.rowZI v).raw
    rwa [two_smul, two_smul] at e
  nonneg p u := (h.degree p).θ_nonneg (Map.rowZI u).raw
  rot p u := by
    change (d (θ (Map.rowZI (ZI.I • u)))).eval p = _
    rw [Map.rowZI_I]
    obtain ⟨e,-⟩ := Curve.exists_rot_iso (Map.rt_sq _) (Map.rowZI u).raw
    exact (h.degree p).iso e
  transverse := h.transverse_single

omit [DecidableEq ι] in
theorem law : ColumnLaw d (columnScore d) := by
  classical
  obtain ⟨v,hv,e⟩ := h.delta.factor h.transverse_diff
  apply Classical.epsilon_spec (p := ColumnLaw d)
  refine ⟨v,h.add,hv,fun x z L => ?_⟩
  let rhs : Double (ι × Fin 2) →+ ℝ :=
    ⟨⟨fun M => Score.mixed z x M v, by simp⟩, fun A B => by simp⟩
  have he : (h.degree (colProbe x z)).hom.comp Double.line = rhs := by
    apply FreeAbelianGroup.lift_ext
    intro u
    rw [AddMonoidHom.comp_apply,Double.line_of, map_nsmul, Line.IsDegree.hom_apply,
      e, two_smul, ← two_mul]
    exact (Score.mixed_of_apply z x u v).symm
  exact DFunLike.congr_fun he L

end ColumnRate
end OAI.NumberTheory.BSD.C11
