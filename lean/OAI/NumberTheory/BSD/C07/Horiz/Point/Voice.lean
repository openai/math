module

public import OAI.NumberTheory.BSD.C07.Horiz.Point.API
public import OAI.NumberTheory.BSD.C07.Horiz.Linear
public import OAI.NumberTheory.BSD.C07.Horiz.Point.Pencil
import OAI.NumberTheory.BSD.C07.Horiz.Action
import OAI.NumberTheory.BSD.Central.Point.Basic
import OAI.NumberTheory.BSD.Cat.Mat.Link

/-!
# The voice of a horizontal bundle
-/

open OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.Horiz
open AC AG

-- For Kalg instances.
attribute [-instance] IntermediateField.instSMulSubtypeMem IntermediateField.instModuleSubtypeMem

variable [UnaryAPI] [PlainAPI] [OKAPI]

section
variable (S : ArithSys) {E : Geo} {z : Axis}

public theorem Zop_smul [PlainLinear] (hz : z.div = true)
    {a b : ℚ} {s} (r : Kalg) (hs : s ∈ marks E ((b - a) • z.sq)) :
    Zop S.coord E z a b (r • s) = S.k.act r (Zop S.coord E z a b s) := by
  have hl : (plain S.coord E {z}).act (a • z.sq) (b • z.sq) (r • s) =
      S.k.act r ((plain S.coord E {z}).act (a • z.sq) (b • z.sq) s) := by
    rw [BLex.act, map_smul]
    exact (plain_isLinear S E (valid_sq hz a).1).map_smul _ _ _ _
  apply ((unaryIso S.coord E (unary_sq hz a)).cancel_right _ _).mp
  change _ ∘ᵦ unary _ _ _ _ _ = _ ∘ᵦ unary _ _ _ _ _
  rw [← unary_act S.coord (unary_sq hz _) (unary_sq hz _) (Submodule.smul_mem _ r hs),
    hl, KLin.act, KLin.act, ← Bundle.Hom.comp_assoc, KLin.comm, Bundle.Hom.comp_assoc,
    unary_act S.coord (unary_sq hz _) (unary_sq hz _) hs, Bundle.Hom.comp_assoc]

end

variable [EncodeAPI] [stage.GradeAPI]

public theorem Zop_short {A : AC} [A.Tensor] (C : A.Coord ⊤) {E : Geo} {z : Axis}
    (hz : z.div = true) {a b c : ℚ} {s t}
    (hs : s ∈ marks E ((b - a) • z.sq))
    (ht : t ∈ marks E ((b - a) • z.sq)) (hn : NoBase s t)
    (he : c - b = b - a) (ha : 0 < a) :
    ((Zop C E z a b s).obj.prod (Zop C E z a b t).obj).Short
      ((-(Zop C E z b c t).obj).desc (Zop C E z b c s).obj) := by
  let l (q : ℚ) : (AddFun.id A.C).Link (obj C E {z} (q • z.sq)).obj (Z C q).obj :=
    ⟨(unaryIso C E (unary_sq hz q)).obj⟩
  have rel {u v r} (hr : r ∈ marks E ((v - u : ℚ) • z.sq)) :
      (l u).relHom (l v)
        ((plain C E {z}).act (u • z.sq) (v • z.sq) r).obj (Zop C E z u v r).obj :=
    (AddFun.Link.relHom_iff _ _).mpr (congrArg Bundle.Hom.obj
      (unary_act C (unary_sq hz u) (unary_sq hz v) hr))
  exact ((rel hs).prod (rel ht)).short
    ((rel (by rwa [he])).neg.desc (rel (by rwa [he])))
    (plain_pencil C ((unary_sq hz a).pos ha) (step_sq hz a b)
      (he ▸ step_sq hz b c) hs ht hn)

public theorem pointVoice [PlainLinear] [MarkAPI] : PointVoice where
  P_Zop_smul S P _ _ hz _ _ _ r hs := by rw [Zop_smul S hz r hs, P.map_act]
  Zop_pencil S P _ _ hz _ _ _ _ _ hs ht hn he ha :=
    map_pencil P (Zop_short S.coord hz hs ht hn he ha)
  ZVoice_valid S E P z hz := {
    div := hz
    nonempty := Set.nonempty_Ioi
    upper := isUpperSet_Ioi _
    one _ := by
      dsimp only [ZVoice]
      rw [Zop_one _ _ hz, P.map_id]
    add _ _ hs ht := by
      dsimp only [ZVoice]
      rw [Zop_add _ hz hs ht, P.map_add]
    smul _ _ r hs := by
      dsimp only [ZVoice]
      rw [Zop_smul S hz r hs, P.map_act]
    mul _ _ _ ht hs := by
      dsimp only [ZVoice]
      rw [← P.map_comp, Zop_comp _ hz hs ht, mul_comm]
    basic ha := by
      refine map_pencil P (Zop_short _ hz ?_ ?_
        ((markZX_noBase E z).pow_left 2) (by simp) ha)
      · simpa [two_smul] using pow_mem_sections (markZ_mem E true z) 2
      · simpa [two_smul] using markX_mem E true z
  }

end OAI.NumberTheory.BSD.Horiz
