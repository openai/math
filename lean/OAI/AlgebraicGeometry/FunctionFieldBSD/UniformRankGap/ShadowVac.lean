module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Master
public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Shadow
public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Reservoir
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.SheafUnit
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.PushBC
import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC

/-! # Thick vacuum as surface restriction -/

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

variable {k : Type} [Field k] {d q : ℕ}

public lemma Panel.shadow_line (P : Panel k d) (n t : ℕ) :
    P.Shadow (P.F.H ^ t).toMod (P.more t (1 : (P.D n).TB Unit)) := by
  unfold Panel.more
  rw [show P.HD n ^ t = (P.ι n).lineMap (P.F.H ^ t) from (map_pow _ _ _).symm]
  have rep := Scheme.TB.rep_line ((P.ι n).lineMap (P.F.H ^ t))
  exact ⟨rep.neutral,_,((P.ι n).map𝒪.isBC_mapLine (P.F.H ^ t)).postcomp rep.equiv.toHom
    (fun x => (rep.equiv x).bijective)⟩

namespace Board

variable {B : Board k d q} {A wv R : ℕ} {U : B.Tilt R}
    {ι : Type} [Fintype ι] [DecidableEq ι] {V : (B.D (q*A)).TB ι}

public lemma VacPush.shadow (h : B.VacPush A wv U V) :
    B.Shadow (B.pool U wv) V := by
  obtain ⟨hv,⟨e⟩⟩ := h
  obtain ⟨u,hu⟩ := (B.shadow_line (R * (q*A)) wv).pb
  let g := (hu.fwdBC (U.totalD_cart _) ((B.F.H ^ wv).qc)).trans e.symm
  exact ⟨hv,_,((B.pool U wv).isBC_unit (B.ι _)).postcomp g.toHom
    (fun x => (g x).bijective)⟩

end Board
end OAI.AlgebraicGeometry.FunctionFieldBSD
