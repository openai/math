module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Plate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.UnaryConst
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat

/-!
# Sections don't vary in the film
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] (c : Trio) {X Y Z : c.B.R.N}

open Arith Bundle

lemma quiet [LevelSourceAPI] {x : c.S.pred X} (hx : c.lvl.constants.mem x) :
    ∃ Y, ∃ f : Mor Y X, x = c.S.map f ⊤ := by
  let A := c.B.R.ofN X
  let a : A.Cut := c.lvl.D.sub.incl x
  have h : A.Clear a := (c.lvl.const_iff x).mp hx
  have hn : h.asRat.subbundle.Neutral := neutral_iff.mpr (h.sat_neutral X.property)
  let f : Mor hn.inN X := (A.sat a).incl
  have r : c.B.R.nGen.map f = a.incl := h.asRat.subbundle_map
  refine ⟨_,f,c.lvl.D.sub.incl.injective ?_⟩
  rw [c.lvl.D.sub.incl.app_map, c.lvl.D.sub.incl.app_top]
  change a = (c.B.R.nGen.map f).push ⊤
  rw [r, Mor.push_top, Sb.range_incl]

variable [HaveTight]

lemma section_cover (w) (x : c.S.pred X) : c.J.mem (c.tape.sections w x) :=
  c.T.mem_atLevel.mpr fun _ _ =>
    c.lvl.mem_constants.mp (c.tape.onWires.sections_const w x) _

lemma sp_section [LevelSourceAPI] (z y) {t} (ht : 0 < t) (w) (x : c.S.pred X) :
    c.sp z ht (c.tape.sections w x) = c.sp y ht (c.tape.sections w x) := by
  obtain ⟨_,f,h⟩ := c.quiet (c.tape.onWires.sections_const w x)
  rw [h]
  unfold sp
  rw [view_eq,view_eq, ((c.match_top z).map f).generic, ((c.match_top y).map f).generic]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
