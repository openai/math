module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.MumfordTate
public import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalFiltration
import OAI.NumberTheory.Transcendence.Groups.Root.Descent
import OAI.NumberTheory.Transcendence.Groups.Torus.Conjugate

/-!
# Flags at toric points

Re-use Root.Descent and an argument of Root.Geometric.torus.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] TorusTheory.assemblyStep

lemma QGrp.tor_cochar {G : QGrp} (ht : G.Tor) (μ : ℂˣ →* G) (hm : Regular μ)
    (σ : GalC) (hσ : Fixes σ qbar) (t : ℂˣ) :
    G.gal σ (μ t) = μ (twist σ t) := by
  obtain ⟨g,hg,e⟩ := Root.conj_cochar_descent G.closed (G.rational.of_rat qbar)
    (G.std.comp μ) hm.subtype_val (fun _ => (μ _).property)
  have ee := e σ hσ t
  change twist σ (g * (μ t).val * _) = g * (μ _).val * _ at ee
  rw [(ht.commute hg (μ t).property).eq, (ht.commute hg (μ (twist σ t)).property).eq,
    mul_inv_cancel_right,mul_inv_cancel_right] at ee
  exact Subtype.ext ee

lemma Hodge.Toric.defined_flag {G : QGrp} {h : Hodge G} (ht : h.Toric) (p) :
    DefinedOver qbar (SetLike.coe (h.F p)) := by
  rw [h.F_eq,DeligneAction.F_eq]
  refine h.defined_part G.id onFlag ?_ _
  have hr : Regular onFlag := regular_id.prodMk regular_const
  intro σ hσ t
  exact (congrArg h.mumfordTate.inc.hom
    (QGrp.tor_cochar ht (h.localize.hom.comp onFlag)
      (h.localize.regular.comp hr) σ hσ t)).symm
