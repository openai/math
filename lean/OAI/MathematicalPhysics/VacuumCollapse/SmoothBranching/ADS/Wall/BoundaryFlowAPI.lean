module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryRecentre

/-!
# Temporal coordinates by threading

This file gives contracts for compact coordinate coverage results
used in the reflecting construction.

* Given a future `Piece`, with its foot parametrized by a subset
  of the spatial disk including a collar of the rim, we can get
  coordinates over its entire compact core (`weave`).
* Hence a convenient single-chart description of any compact portion
  after the initial slice in a reflecting development (`stadium`).
* A similar result for the bulk limit, compact portions of an ordinary
  Cauchy development (`bulk`).
* Also, all spanning slices in a reflecting development are Cauchy.

Cf. in particular the filling, compact stability and recentering
steps of ADj–m.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped Topology ContDiff Matrix

/-- Threading chart conditions. The coordinates respect the disk: physical
interior for its interior, wall on its boundary. Time coordinate temporal
and vertical lines timelike, wall marking has constant angle along columns.
On the compact core, columns reach the foot (`B`). -/
structure Weave (Q : Wall (flat 4)) (k : ℕ∞ω) (U K : Set (V 4)) (B : Set (V 3)) :
    Prop where
  sub : K ⊆ U
  relOpen : RelOpen U tube
  good : Q.Good k U
  temporal : Q.h.TemporalOn (fun p : V 4 => p 0) U
  time : ∀ p ∈ U, Q.h.time p (tx 1 0)
  column : ∀ p ∈ K, 0 ≤ p 0 ∧ sp p ∈ B ∧ ∀ t ∈ Icc 0 (p 0), tx t (sp p) ∈ K
  angle : ∀ p ∈ Q.face K, (Q.mark p).2 = (Q.mark (tx 0 (sp p))).2

class FlowAPI : Prop where
  /-- Thread a piece. -/
  weave {P : Piece} {k l : ℕ∞ω} {B σ}
      (low : 30 ≤ l)
      (high : l + 10 ≤ k)
      (ok : P.Ok k)
      (foot : P.Foot k B σ)
      (sub : B ⊆ disk)
      (width : ∀ θ : sph 2, B ∈ 𝓝[disk] θ.val)
      (face : ∀ z ∈ B, P.W.Ω (σ z) = 0 ↔ z ∉ interior disk)
      (ang : Function.Injective (fun θ : sph 2 => (P.W.mark (σ θ.val)).2)) :
    ∃ Q U g, Weave Q l U (g '' P.K) B ∧ P.W.Copy Q l P.K g ∧ EqOn (g ∘ σ) (tx 0) B

  /-- Thread a development over a prescribed future compact set. -/
  stadium {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M} {K : Set M}
      (h : W.Whole U σ)
      (hc : IsCompact K)
      (hs : K ⊆ W.h.chronFuture U (σ '' disk)) :
    ∃ Q D L f, Weave Q ∞ D L disk ∧ sheet ⊆ L ∧ IsCompact L ∧
      (∀ p ∈ L, 0 < p 0 → Q.Down L p) ∧
      Q.Emb W ∞ D U f ∧ EqOn (f ∘ tx 0) σ disk ∧
      ∀ x ∈ K, ∃ p ∈ L, 0 < p 0 ∧ L ∈ 𝓝[tube] p ∧ f p = x

  recentre {M : Mfd 4} {W : Wall M} {U : Set M} {σ τ : V 3 → M} :
    W.Whole U σ → W.Span τ → MapsTo τ disk U → W.Whole U τ

  /-- Thread for the bulk limit. -/
  bulk {M : Mfd 4} {g : Lor M} {σ : V 3 → M} {U K : Set M}
      (reg : g.Regular ∞ U)
      (cd : Cd (flat 3) M ∞ σ)
      (emb : Topology.IsEmbedding σ)
      (space : ∀ z, (g.first (flat 3) σ z).PosDef)
      (cauchy : g.Cauchy U (range σ))
      (compact : IsCompact K)
      (sub : K ⊆ U) :
    ∃ e : OpenPartialHomeomorph M (V 4),
      K ⊆ e.source ∧ e.source ⊆ U ∧
      CdOn M (flat 4) ∞ e e.source ∧ CdOn (flat 4) M ∞ e.symm e.target ∧
      g.TemporalOn (fun x => e x 0) e.source ∧
      (∀ p ∈ e.target, g.time (e.symm p) (jac (flat 4) M e.symm p *ᵥ tx 1 0)) ∧
      (∀ z, σ z ∈ e.source → e (σ z) = tx 0 z) ∧
      (∀ x ∈ e.source, 0 ≤ e x 0 ↔ x ∈ g.future U (range σ)) ∧
      (∀ x ∈ e.source, e x 0 ≤ 0 ↔ x ∈ g.past U (range σ))

namespace Whole
export FlowAPI (recentre stadium)
end Whole

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall
