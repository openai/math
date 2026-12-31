module

public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedSeq
public import OAI.NumberTheory.Langlands.ATBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SubSat
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.RankedLimit

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {C : Ac.{0}} {R S T : Arith} {F : AF C R.B} {G H : AF C S.B} {I : AF C T.B}
  {r s : ℝ}

namespace BasedAddMap

variable {m : BasedAddMap F G} {n : BasedAddMap F H}

private theorem cont (mr : m.ScalesRank r) (r0 : 0 ≤ r) (X : C) :
    Continuous (m.cut (X := X)) := by
  have sc : m.g.Scales r := ⟨m.exactG, mr, r0⟩
  have lip : LipschitzWith ⟨r, r0⟩ (m.g.sub (X := (F.bundle X).gen)) := by
    refine LipschitzWith.of_dist_le_mul fun _ _ => ?_
    rw [Sb.dist_eq, Sb.dist_eq]
    exact (sc.sbDist_mul ..).le
  exact (m.giso X).hom.continuous_push.comp lip.continuous

attribute [local instance] RankMetric.orderClosedTopology in
public theorem Fits.compatible_dense [R.IsDense]
    {c : AT m.c n.c} {e : AT G H}
    (h : m.Fits n c e)
    (mr : m.ScalesRank r) (ns : n.ScalesRank s) (r0 : 0 ≤ r) (s0 : 0 ≤ s) :
    m.Compatible n e := by
  intro X p
  apply closure_minimal (s := {q | (F.bundle X).Rational q}) _
    (isClosed_le
      ((S.gen.map (e.app X)).continuous_push.comp (cont mr r0 X))
      (cont ns s0 X)) (IsDense.dense _ p)
  rintro _ ⟨U, rfl⟩
  change ((G.bundle X).map (H.bundle X) (S.obj.map (e.app X))).push (m.cut _) ≤ n.cut _
  rw [← fiber_sub, ← fiber_sub, ← Bundle.fiber_push]
  apply Bundle.monotone_fiber
  rw [sub, ← Mor.seq_push, ← h, Mor.seq_push]
  exact Mor.push_mono _ (Mor.sends_iff_push.mp (c.sends_sub U))

private theorem fitting (m : BasedAddMap F G) (n : BasedAddMap F H) (c : AT m.c n.c) :
    ∃ e, m.Fits n c e := by
  let t := m.cAI.inv.seq ((c.pre (F.seq R.obj)).seq n.cAI.hom)
  refine ⟨⟨fun X => t.app X, fun f => t.natural f⟩, fun X => ?_⟩
  change _ = (m.ciso X).hom ≫ₐ (m.ciso X).inv ≫ₐ _
  rw [IsoA.hom_inv_seq]
  rfl

private theorem Fits.pre {c : AT m.c n.c} {e : AT G H} (h : m.Fits n c e)
    (j : BasedAddMap I F) : (j.seq m).Fits (j.seq n) (c.pre j.c) e := by
  intro X
  rw [seq_ciso, seq_ciso, IsoA.trans_hom, IsoA.trans_hom, AF.iso_hom, AF.iso_hom,
    Mor.seq_assoc, ← h, AT.pre_app, c.natural_seq]

public theorem restrict_AT_bijective [BasedUniqueAPI] [T.IsDense]
    (j : BasedAddMap I F) (m : BasedAddMap F G) (n : BasedAddMap F H)
    {a b : Bool} (small : I.FormGenerates a) (large : F.FormGenerates b)
    (sur : ∀ X, Function.Surjective (j.cut (X := X)))
    (mc : m.ContinuousForms) (nc : n.ContinuousForms)
    (mr : (j.seq m).ScalesRank r) (ns : (j.seq n).ScalesRank s)
    (r0 : 0 ≤ r) (s0 : 0 ≤ s) :
    Function.Bijective (fun c : AT m.c n.c => c.pre j.c) := by
  constructor
  · intro c d h
    refine BasedUniqueAPI.at_ext _ _ large fun X => ?_
    have eq : c.app (j.c (I.bundle X).obj) = d.app (j.c (I.bundle X).obj) :=
      congrArg (fun g => g.app (I.bundle X).obj) h
    apply (m.c.iso (j.ciso X)).hom_isIso.epic.cancel.mp
    rw [AF.iso_hom, c.natural, d.natural, eq]
  · intro c
    obtain ⟨e, h⟩ := fitting (j.seq m) (j.seq n) c
    have comp : m.Compatible n e := by
      intro X p
      obtain ⟨q, rfl⟩ := sur X p
      rw [← seq_cut, ← seq_cut]
      exact h.compatible_dense mr ns r0 s0 q
    obtain ⟨d, _, _, hd⟩ := BasedUniqueAPI.additive m n e large (fun _ => mc) (fun _ => nc) comp
    refine ⟨d, BasedUniqueAPI.at_ext (j.seq m).toAddMap (j.seq n).toAddMap small ?_⟩
    intro X
    exact ((j.seq n).ciso X).hom_isIso.monic.cancel.mp ((hd.pre j X).trans (h X).symm)

end BasedAddMap

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
