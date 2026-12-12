module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Routes.Density
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Routes.RiemannExistence
import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Chen.EtaleComparison
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Etale

/-!
# Geometric routes: injectivity

Use realization from `OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Chen.EtCompare`, and its method of
`trail_injective`. Geometric finite-cover probes work to distinguish here
too because each such cover spreads to an arithmetic cover with a compatible
injection on fibers.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Model

open OAI.NumberTheory.Transcendence Curves Analytic _root_.AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Chen.Et Fieldlet Route

attribute [local instance] Connectivity.assemblyStep ret irr

variable {X : SchFT qbar} {k : Fieldlet} (M : Model X k)
variable (C : Cover X)
local notation "s" => algebraMap qbar ℂ

-- See EtCompare (`ptFinite`).
local instance (x : X.pt pinTop) : Finite (Pfiber C.f.pt x) :=
  (FinCovering.of_proper (C.f.hom.isProperMap_an C.f.over)
    (C.f.hom.isLocalHomeomorph_an C.f.over)).finite_fiber x

local notation "act" => Covering.action (C.covering s)

variable [Smooth X.π] [PathConnectedSpace (X.pt pinTop)] {x y : X.pt pinTop}

lemma arrival_act {l : Fieldlet} (N : Model C.V l) (g : N.V.X ⟶ M.V.X)
    [IsFinite g] [Etale g] (comm : ∀ u, g.pt (N.ar u) = M.ar (C.f.pt u))
    (p : ProPath x y) (u : Pfiber C.f.pt x) (hu : g.pt (N.ar u.val) = M.ar x) :
    arrival g (cross M.ar p) (N.ar u.val) hu = N.ar ((act).proAct p u).val := by
  generalize e : (act).proAct p u = v
  obtain ⟨u,rfl⟩ := u
  obtain ⟨v,rfl⟩ := v
  obtain ⟨q,hq⟩ := (Covering.proAct_eq_iff ..).mp e
  change q.map (cpt C.f) = p at hq
  rw [← hq]
  exact M.arrival_map N g C.f comm q

lemma act_eq (p q : ProPath x y) (e : cross M.ar p = cross M.ar q)
    (u : Pfiber C.f.pt x) : (act).proAct p u = (act).proAct q u := by
  obtain ⟨l,N,g,_,_,comm⟩ := M.cover C.f
  have h := (comm u.val).trans (congrArg M.ar u.property)
  apply Subtype.ext
  apply N.ar_injective
  rw [← M.arrival_act C N g comm _ _ h, e, M.arrival_act C N g comm _ _ h]

lemma inj_rat (x₀ : X.ratPt) (p q : ProPath (X.ratMap pinTop x₀) y)
    (e : cross M.ar p = cross M.ar q) : p = q := by
  have := (X.connected_complex_pt_iff pinTop).mp inferInstance
  apply ProPath.ext
  intro A hA T a
  obtain ⟨D,_,u,g,hg,rfl⟩ := realize s (x := x₀) T a hA
  rw [hg.proAct, hg.proAct, M.act_eq D p q e]

/-- The image is exactly the geometric (color 1) routes,
and geometric profinite paths inject. -/
public theorem exact_routes : Exact M.ar M.base where
  inj {x y} p q e := by
    obtain ⟨x₀⟩ := (Connectivity.dense_rat X pinTop).nonempty
    let r : ProPath (X.ratMap pinTop x₀) x := .of (.mk (PathConnectedSpace.somePath ..))
    have t := M.inj_rat x₀ (r.trans p) (r.trans q) (by rw [cross_trans, cross_trans, e])
    simpa [← ProPath.trans_assoc] using congrArg r.symm.trans t
  onto := M.onto_cross

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Model
