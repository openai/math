module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.PathFacts
public import OAI.NumberTheory.BSD.RADCOM.EC.RR.API
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.RR
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Division
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Positive
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Higher
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Sections
import OAI.NumberTheory.BSD.RADCOM.EC.C11.PathBlocks
import OAI.NumberTheory.BSD.RADCOM.EC.C11.PathMaps
import OAI.NumberTheory.BSD.RADCOM.EC.C11.PathDivisor
import OAI.NumberTheory.BSD.RADCOM.EC.H.Exact

/-! Surface restriction and PathFacts provider. -/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable [Cohigher] [Curve.ThetaPositive] [Curve.RR]

namespace IsMat
open PathDivisor

variable {L : Line surf} {B} (h : IsMat L B)
include h

omit [Cohigher] in
lemma surj_path {F : Type} [Field F] (q : FiberPt surf F)
    (a : Tor2) (w : BVec) (hw : IsCoprime (w 0) (w 1))
    (hp : BinPos (B - outer (perp w))) :
    Function.Surjective ((q.fiber (family (𝟙 _) L)).Γpull ((path a w).base q.φ)) := by
  let L' := q.fiber (family (𝟙 _) L) - (line a w).base q.φ
  have hwid : Wide q.φ L' (B - outer (perp w)) := by
    simp only [L', sub_eq_add_neg]
    exact (h.wide_family _).add (((width a w).wide _).neg)
  apply Line.Γpull_surjective_of_divisor _ (divisor a hw _) ((hwid.pos hp).1 1 (by decide))
  rw [show L' = _ - _ from rfl, sub_sub_cancel]
  exact Line.extend_mem _ _ (PathDivisor.mem a w)

lemma row_path [CubeLaw] [UnaryRR] (hp : BinPos B)
    (a : Tor2) (w : BVec) (hw : IsCoprime (w 0) (w 1)) :
    ∃ f ∈ (surfVB L B).hom (pathVB a w (L.pull (path a w)) (qval B w)),
      (BinPos (B - outer (perp w)) → Mat.SplitEpi f) ∧
      ∀ x, pathRow a w (L.pull (path a w)) (qval B w) x * f =
        surfRow L B (pathT a w x) := by
  have g := (h.pull_path a w).hasRel a w (hp.qval_pos h.symm (ne_zero_of_primitive hw))
  have e := family_pull (𝟙 _) L (path a w)
  rw [Category.comp_id] at e
  unfold HasRel at g
  nth_rw 1 [e] at g
  obtain ⟨f,hf,he,ef⟩ := (h.hasRel hp).restrict (path a w) g
    (fun hp' {_} _ q => h.surj_path q a w hw hp')
  refine ⟨f,hf,he,fun x => ?_⟩
  let ι := (tor x).pair (𝟙 surf)
  have k := congrArg (fun N => Matrix.map N ι.comap) ef
  rw [Matrix.map_mul] at k
  rw [surfRow, ← tor_path]
  exact k

end IsMat

public theorem provide_pathFacts
    [CubeLaw] [UnaryRR] [Unary] [JetDivision] : PathFacts where
  hasRel_path h hd a w := h.hasRel a w hd
  hasRel_surf h := h.hasRel
  pathRows_left h hd a w := h.rows_left hd a w
  pathRows_right h hd a w := h.rows_right hd a w
  surfRows_left := IsMat.rows_left
  pathRow_mul h hd h' hd' a w := h.row_mul hd a w h' hd'
  pathRow_zero h hd a := h.row_zero hd a
  pathRow_reindex h hd e a w := h.row_reindex hd a w e
  pathRow_blocks := IsTwist.row_blocks
  surfRow_path h := h.row_path

end OAI.NumberTheory.BSD.RADCOM.C11EC
