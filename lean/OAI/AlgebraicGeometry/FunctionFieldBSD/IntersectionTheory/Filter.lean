module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Module
public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB
public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
public import OAI.NumberTheory.Transcendence.Geo.QC.Cohom
public import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Ideal.IsPrincipal
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Frame
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.IHomLine
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.DualVB
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.DimensionInvariant
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleQC
import OAI.NumberTheory.Transcendence.Geo.Cycle.Family
import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.LineQuotient
import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Devissage

/-!
# Line filtrations on regular curves

Ample generation gives a nonzero morphism from a positive-rank VB
to a line; its image is a line quotient.
-/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.ModSh

open OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

variable {X : Scheme.{0}} {V : X.Mod} {r : ℕ}

private lemma map_line (hv : V.VBOfRank (r+1)) {H : X.Line} (h : H.IsAmple) (x : X) :
    ∃ (L : X.Line) (u : V.Hom L.toMod), u x ≠ 0 := by
  obtain ⟨n, g⟩ := (h.eventually_generated hv.fdual.fp.qc hv.fdual.fp.ft).exists
  have : ∀ y, Nontrivial (X.𝒪 y) := fun y =>
    inferInstanceAs (Nontrivial (X.presheaf.stalk y))
  have : Nontrivial ((hv.fp.fdual.twist (H ^ n)) x) :=
    Module.nontrivial_of_finrank_pos ((Nat.succ_pos r).trans_eq (hv.fdual.finrank x).symm)
  obtain ⟨s, hs⟩ := g.avoid (x := x) bot_ne_top
  exact ⟨_, hv.fp.fdualTwistSections _ s, hs⟩

public theorem VBOfRank.exists_line_quotient [IsIntegral X] [IsLocallyNoetherian X]
    (hd : Order.krullDim X ≤ 1) (reg : ∀ x, IsRegularLocalRing (X.Os x))
    {H : X.Line} (h : H.IsAmple) (hv : V.VBOfRank (r+1)) :
    ∃ (A C : X.Mod) (i : A.Hom V) (p : V.Hom C),
      ShortExact i p ∧ A.VBOfRank r ∧ C.VBOfRank 1 := by
  obtain ⟨L, u, hu⟩ := map_line hv h (genericPoint X)
  have fp := hv.fp.range u L.qc
  have hit : genericPoint X ∈ supp u.range.mod :=
    Submodule.nontrivial_iff_ne_bot.mpr (mt LinearMap.range_eq_bot.mp hu)
  have rk : u.range.mod.VBOfRank 1 := by
    refine vbOfRank_iff_fp_basis.mpr ⟨fp, fun x => ?_⟩
    let J : Ideal (X.Os x) := u.range x
    have ne : J ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.mp
      ((genericPoint_specializes x).mem_closed (supp_closed fp) hit)
    have cx : Order.coheight x ≤ 1 :=
      WithBot.coe_le_coe.mp ((Order.coheight_le_krullDim x).trans hd)
    have := Scheme.isPrincipalIdealRing_os_of_regular cx
    have : IsDomain (X.Os x) := inferInstanceAs (IsDomain (X.presheaf.stalk x))
    exact ⟨(Module.Basis.singleton _ (X.Os x)).map (Ideal.isoBaseOfIsPrincipal ne)⟩
  have se := SES.range u
  exact ⟨_, _, _, _, ⟨se.inj, se.exact, se.surj⟩, se.rank_left hv rk, rk⟩

end OAI.NumberTheory.Transcendence.ModSh
