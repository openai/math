module

public import OAI.AlgebraicGeometry.ZilberPink.AG.QDescent
public import OAI.AlgebraicGeometry.ZilberPink.AG.Basic
import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-!
# Galois descent — API guide

* `QCart`: `qcart` hom is fpqc, universally open. qmodel reduced. `QMorph`
  arrows unique (`qonPts_injective`), properties descend if fpqc.
* `QSupport`: `qsupp x` underlying scheme point on qmodel. Fibers are
  qconj orbits (`exists_qconj`). `countable_qpt`, qmodel countable.
* `QConj`: `Defined.zcl`, Zariski continuity.
* `QSch`: qsupp is surjective open quotient (Zariski).
  `qsch s = qsupp '' s`; preimage returns s iff Defined s.
  Closed/open/locally closed/constructible sets descend.
  `countable_defined_zk`.
* `QPt`: `QPt x` iff comes from qmodel qbar-point iff qsupp x closed;
  `ofRat`/`QPt.rat`.
  `zcl_qpt` (dense in Defined constructible).
  `qpt_of_countable`, `qpt_countable`. `Comp.defined`.
  `Defined.zi_iff`, orbits irreducible.
* `Iso`: `IsoMorph f`.
* `QSubtype`: `Imm.exists_qform`, subtype QForm given
  `[Fact (ZLC s)] [Fact (Defined s)]`, `qmorph_val`.
* `QDescent`: `qmorph_iff` (Morph + equivariance),
  `qmorph_of_qpt_dense`, `Imm.qmorph_comp_iff`,
  immersion property descends.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

lemma qpt_complex {x : ℂ} : QPt x ↔ x ∈ qbar := by
  simpa only [QPt,qconj_complex] using Fields.fixed_iff_mem qbar x

end OAI.AlgebraicGeometry.ZilberPink.AG
