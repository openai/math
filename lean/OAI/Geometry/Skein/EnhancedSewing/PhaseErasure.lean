import OAI.CategoryTheory.BigradedDG.Morita.Kunneth
import OAI.Geometry.Skein.EnhancedSewing.ForgettingPhases

/-!
Erasing phases commutes with the unary and binary actions on diagrams.
-/

namespace OAI.Geometry.Skein.EnhancedSewing

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {P : TangleCategories}
section
variable {h : PhaseMode} {s t u : PhasedSite h}

abbrev PhaseData.trivial (a : s.site.obj) : PhaseData (s := s.forget) a where
  phase := 1
  compatiblePhase := ⟨fun _ => rfl, fun _ _ _ => continuousWithinAt_const, by simp⟩
  collar := ⟨⟨1/2, by norm_num⟩, fun _ _ => rfl⟩
  compactSupport := by simp

lemma PhaseData.dim_unique {s : PhasedSite .bare} {a} (p q : PhaseData (s := s) a) : p = q := by
  have e : p.phase = q.phase :=
    (p.compatiblePhase.bare_eq_one rfl).trans (q.compatiblePhase.bare_eq_one rfl).symm
  cases p; cases q; cases e; rfl

abbrev UnaryOp.forget (p : UnaryOp s t) : UnaryOp s.forget t.forget where
  underlying := p.underlying
  phaseData x := PhaseData.trivial (s := t) (p.underlying.obj x.tangle)
  «over» x := (x.compatiblePhase.bare_eq_one rfl).symm
  out _ _ _ _ := rfl

abbrev BinaryOp.forget (p : BinaryOp s t u) : BinaryOp s.forget t.forget u.forget where
  underlying := p.underlying
  phaseData x y := PhaseData.trivial (s := u) (p.underlying.obj x.tangle y.tangle)
  overL x _ := (x.compatiblePhase.bare_eq_one rfl).symm
  overR _ y := (y.compatiblePhase.bare_eq_one rfl).symm
  out _ _ _ _ _ _ := rfl

lemma UnaryOp.bare_ext {s t : PhasedSite .bare} {p q : UnaryOp s t}
    (e : p.underlying = q.underlying) :
    p = q := by
  cases p; cases q; cases e
  congr 1
  exact funext fun _ => PhaseData.dim_unique ..

lemma BinaryOp.bare_ext {s t u : PhasedSite .bare} {p q : BinaryOp s t u}
    (e : p.underlying = q.underlying) :
    p = q := by
  cases p; cases q; cases e
  congr 1
  exact funext fun _ => funext fun _ => PhaseData.dim_unique ..

lemma PhaseLift.push_one (L : PhaseLift P) (p : UnaryOp s t) {x y}
    (a : (L.phased.C s).cohomHom x y) :
    (L.drop t).mapCohomology ((L.phased.one p).mapCohomology a) = (P.one p.underlying).mapCohomology
      ((L.drop s).mapCohomology a) :=
  ((L.phased.one p).compose_h _ _).symm.trans
    (((L.forget_unary p).map a).trans ((L.drop s).compose_h _ _))

lemma PhaseLift.push_binaryOp (L : PhaseLift P) (p : BinaryOp s t u)
    {x x' y y'} (a : (L.phased.C s).cohomHom x x') (b : (L.phased.C t).cohomHom y y') :
    (L.drop u).mapCohomology ((L.phased.binaryOp p).mapCohomology (i := (x, y)) (i' := (x', y'))
        (Morita.crossProduct a b)) =
      (P.binaryOp p.underlying).mapCohomology (i := (x.tangle, y.tangle))
        (i' := (x'.tangle, y'.tangle))
        (Morita.crossProduct ((L.drop s).mapCohomology a) ((L.drop t).mapCohomology b)) := by
  rw [← Morita.QuasiFunctor.compose_h, (L.forget_binary p).map]
  exact (((L.drop s).tensor (L.drop t)).compose_h (i := (x, y)) (i' := (x', y'))
      (P.binaryOp p.underlying) _).trans
    (congrArg ((P.binaryOp p.underlying).mapCohomology (i := (x.tangle, y.tangle)) (i' := (x'.tangle, y'.tangle))) (Morita.Kunneth.crossProduct_h ..))

def PhaseErasure.Traces (L : PhaseLift P) (d : PhaseErasure L.phased) : Prop :=
  ∀ (s : PhasedSite .lifted) {x y} (a : (L.phased.C s).cohomHom x y),
    (L.drop s.forget).mapCohomology ((d.forgetPhase s).mapCohomology a) = (L.drop s).mapCohomology a

end

variable {L : PhaseLift P} {d : PhaseErasure L.phased}
variable {s t u : PhasedSite .lifted}

lemma PhaseErasure.Traces.erase_one (tr : d.Traces L) (p : UnaryOp s t)
    {x y} (a : (L.phased.C s).cohomHom x y) :
    (d.forgetPhase t).mapCohomology ((L.phased.one p).mapCohomology a) =
      (L.phased.one p.forget).mapCohomology ((d.forgetPhase s).mapCohomology a) := by
  apply (L.bare t.forget _ _).injective
  rw [tr, L.push_one]
  have h := L.push_one p.forget ((d.forgetPhase s).mapCohomology a)
  rw [tr] at h
  exact h.symm

lemma PhaseErasure.Traces.erase_binaryOp (tr : d.Traces L) (p : BinaryOp s t u)
    {x x' y y'} (a : (L.phased.C s).cohomHom x x') (b : (L.phased.C t).cohomHom y y') :
    (d.forgetPhase u).mapCohomology ((L.phased.binaryOp p).mapCohomology (i := (x, y))
        (i' := (x', y')) (Morita.crossProduct a b)) =
      (L.phased.binaryOp p.forget).mapCohomology (i := (x.forget, y.forget))
        (i' := (x'.forget, y'.forget))
        (Morita.crossProduct ((d.forgetPhase s).mapCohomology a)
            ((d.forgetPhase t).mapCohomology b)) := by
  apply (L.bare u.forget _ _).injective
  rw [tr, L.push_binaryOp]
  have h :=
    L.push_binaryOp p.forget ((d.forgetPhase s).mapCohomology a) ((d.forgetPhase t).mapCohomology b)
  rw [tr, tr] at h
  exact h.symm

end

end OAI.Geometry.Skein.EnhancedSewing
