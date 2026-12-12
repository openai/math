module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Atoms.BoundaryInput
public import OAI.AlgebraicGeometry.ZilberPink.AG.LocalOps

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank

variable [DomainLaws] [PureDomainLaws] {s : System} {J : PointedDomain} {S B : Flank s}

lemma passage (sng : JacobiPresentation s J S B) (k : GeometricPeriods B)
    {X : Type} [Var X] [QForm X]
    {j : X → sng.Base} (hj : OpenImm j) (cm : ∀ x, J.CM (j x) → QPt x)
    {r : X → S.X} (qr : QMorph r)
    (hits : ∀ x y, sng.π y = j x → S.π (sng.r y) = r x)
    (x : X) {v : X → k.C.T} {w : X → k.P.I → ℂ}
    (qv : QMorphAt v x) (qw : QMorphAt w x)
    (g : ∀ᶠ x' in qnhds x, ∀ y, sng.π y = j x' →
      k.Side (v x') (w x') ∧ k.Awaits sng y (v x') (w x')) :
    Nonempty (Passage sng k) := by
  have h := g.and (qv.eventually.and qw.eventually)
  obtain ⟨U,sub,o,d,m⟩ := mem_qnhds.mp h
  have : Fact (ZLC U) := ⟨o.zlc⟩
  have : Fact (Defined U) := ⟨d⟩
  have : Nonempty U := ⟨⟨_,m⟩⟩
  exact ⟨{
    X := U
    j := U.domRestrict j
    r := U.domRestrict r
    v := U.domRestrict v
    w := U.domRestrict w
    openImm := hj.comp o.openImm_val
    cm := fun y h => (qpt_subtype y).mpr (cm _ h)
    qr := qr.comp qmorph_val
    qv := qmorph_restrict (fun _ hy => (sub hy).2.1)
    qw := qmorph_restrict (fun _ hy => (sub hy).2.2)
    hits := fun h => hits _ _ h
    side := fun y =>
      (DomainLaws.proj_surj J s _ (j y)).elim (fun t e => ((sub y.property).1 t e).1)
    awaits := fun {y t} e => ((sub y.property).1 t e).2 }⟩

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
