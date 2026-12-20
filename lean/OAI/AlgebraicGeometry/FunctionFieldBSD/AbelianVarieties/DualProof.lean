module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.RigidSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.RepSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.TanSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.HopSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualConsequences
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualExists
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualTorsion

/-!
# Dual theory
-/

open CategoryTheory OAI.AlgebraicGeometry.FunctionFieldBSD

namespace OAI.NumberTheory.Transcendence.AGp

lemma core [RigidTheory] [DualExistence] : DualTheory where
  exists_dual := DualExistence.exists_dual
  pair := IsDual.pair_core
  swap := IsDual.swap_core
  dim := DualExistence.dim
  isogenous := IsDual.exists_isogeny
  polar h := Bi.Rep.polar h.rep h.left
  diagonal h _ _ := fun hf => hf.diagonal h.bi_core
  row_injective h := Bi.Faithful.row_injective h.faithful
  base_row_injective h _ _ _ _ a d := Bi.Faithful.row_injective (Bi.Faithful.base h.faithful a d)
  torsion := IsDual.torsion_core
  universal h _ b := by have := b.geo; exact Bi.Rep.universal h.rep
  product := product_core
  descent a d _ := descent_core a d
  split := split_core
  cube a L := by
    obtain ⟨_,_,p⟩ := DualExistence.exists_dual a
    obtain ⟨_,hf⟩ := Bi.Rep.polar p.rep a L
    exact hf.cube p.bi_core
  mul := AbVar.mul_scheme

public instance [RigidTheory] [PicCore.Picard] [PicCore.Tangent] [Lift.AVUpper] :
    DualTheory := by
  have := dualExistence
  exact core

end OAI.NumberTheory.Transcendence.AGp
