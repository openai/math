module
public import OAI.NumberTheory.BSD.C11.C.Axis.API
public import OAI.NumberTheory.BSD.C11.C.Gauge.API
public import OAI.NumberTheory.BSD.AG.Rel.Relative
public import OAI.NumberTheory.BSD.AG.Rel.Serre
public import OAI.NumberTheory.BSD.AG.Curve.Coord
public import OAI.NumberTheory.BSD.AG.Curve.Divisor
public import OAI.NumberTheory.BSD.AG.Curve.Monomial

import OAI.NumberTheory.BSD.C11.C.Axis.Match
import OAI.NumberTheory.BSD.C12.Amp.Lex
import OAI.NumberTheory.BSD.AG.VB.Affine
import OAI.NumberTheory.BSD.AG.VB.Detect

namespace OAI.NumberTheory.BSD.C11.Axis

open AG ShaFiniteness Stage AuxGeom

set_option autoImplicit false

open VB.Hom in
private lemma split (A : Type) [CommRing A] : AffEval.Split (Spec A) where
  retract := VB.retract_triv
  ses := by
    intro U V T f g h
    obtain ⟨s, hs⟩ := h.surj.rightInverse
    obtain ⟨p, hp⟩ := h.exists_lift (V.id - s.comp g) (by
      rw [comp_sub, ← assoc, hs, id_comp, comp_id, sub_self])
    refine ⟨p, s, h.inj.cancel ?_, hs, by rw [hp, sub_add_cancel]⟩
    rw [← assoc, hp, sub_comp, assoc, h.comp_zero, comp_zero, sub_zero, comp_id, id_comp]

private lemma rank [Serre] (ι : Type) [Fintype ι] {C : Stage}
    (F : LexMod (powChart ι) C) (e : F.Exact) : F.HomRank := by
  classical
  refine e.homRank fun V => ?_
  obtain ⟨n, r, f, h⟩ := ((Serre.standard ι).embed V).exists
  exact ⟨_, _, f, h⟩

variable [_root_.OAI.NumberTheory.BSD.C11.AuxGeom.Basic]
  [_root_.OAI.NumberTheory.BSD.AG.Curve.CoordAPI] [_root_.OAI.NumberTheory.BSD.AG.Curve.ThetaAPI]
  [_root_.OAI.NumberTheory.BSD.AG.Curve.CubeAPI] [_root_.OAI.NumberTheory.BSD.C11.Tors.PtAPI]
  [_root_.OAI.NumberTheory.BSD.AG.Curve.NegAPI] [_root_.OAI.NumberTheory.BSD.AG.Curve.DivisorAPI]
  [_root_.OAI.NumberTheory.BSD.AG.Curve.MonomialAPI] [_root_.OAI.NumberTheory.BSD.C11.GaugeAPI]
  [_root_.OAI.NumberTheory.BSD.C11.AuxGeom.Serre]

public theorem reconstruction : Reconstruction := by
  constructor
  intro C _ W k
  let : Action C Kalg := ⟨k⟩
  intro B c d
  exact reconstruct_square (rank _) (fun _ => base_point split)

public theorem recovery [FibAPI] : Recovery := by
  constructor
  intro C _ W k
  let : Action C Kalg := ⟨k⟩
  intro ι _ G t w S hg
  exact recover_walk hg (rank _ _ hg.exact)

end OAI.NumberTheory.BSD.C11.Axis
