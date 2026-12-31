module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear

/-!
# Adapted charts

In coordinates with temporal first coordinate, a `Lor` can be
constructed from just the matrix field via `ofSlice`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

section
open SmoothBranching.Extensions

variable {a : V 4 → Mat 4 4} {S : Set (V 4)} {k : ℕ∞ω}

theorem goodOn_ofSlice (hs : ∀ x ∈ S, Sliced (a x)) (hc : ContinuousOn a S) :
    (ofSlice a).GoodOn S :=
  goodOn_flat.mpr ⟨fun x hx => (hs x hx).good, hc.cone_ofSlice hs⟩

theorem regular_ofSlice (hs : ∀ x ∈ S, Sliced (a x)) (ho : IsOpen S)
    (hc : ContDiffOn ℝ k a S) : (ofSlice a).Regular k S :=
  regular_flat.mpr ⟨goodOn_ofSlice hs hc.continuousOn, ho, hc⟩

theorem temporalAt_proj_iff {g : Lor (flat 4)} {x : V 4} {i : Fin 4} :
    g.TemporalAt (fun p : V 4 => p i) x ↔ (g.cone x).temporal (Pi.single i 1) := by
  let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have he (v) : (jac (flat 4) line L x *ᵥ v) 0 = Pi.single i 1 ⬝ᵥ v := by
    rw [jac_mulVec, L.fderiv, single_one_dotProduct]
    rfl
  exact ⟨fun h v hv hv' => (he v) ▸ h.pos v hv hv',
    fun h => ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr L.contDiff.contDiffAt,
      fun v hv hv' => (he v).symm ▸ h v hv hv'⟩⟩

theorem temporalOn_ofSlice (hs : ∀ x ∈ S, Sliced (a x)) :
    (ofSlice a).TemporalOn (fun p : V 4 => p 0) S :=
  fun x hx => temporalAt_proj_iff.mpr (hs x hx).temporal

variable {g : Lor (flat 4)}

theorem GoodOn.eq_ofSlice (hg : g.GoodOn S)
    (ht : g.TemporalOn (fun p : V 4 => p 0) S) :
    (∀ x ∈ S, Sliced (g.mat x)) ∧ EqOn g.cone (ofSlice g.mat).cone S :=
  ⟨fun x hx => (hg.good x hx).sliced (temporalAt_proj_iff.mp (ht x hx)),
    fun x hx => ((hg.good x hx).slice_eq (temporalAt_proj_iff.mp (ht x hx))).symm⟩

end

variable {M : Mfd 4} {g : Lor M} {k : ℕ∞ω} {U : Set M} {x : M}

theorem exists_flatChart (ho : IsOpen U) (hr : CdOn M M k id U)
    (hx : x ∈ U) (hg : (g.cone x).Good) :
    ∃ e : OpenPartialHomeomorph M (V 4), x ∈ e.source ∧ e.source ⊆ U ∧
      e x = 0 ∧ IsChart M k e ∧ (g.inChart e).cone 0 = Cone.minkowski 4 := by
  obtain ⟨A, hd, he⟩ := hg.exists_minkowski
  obtain ⟨e, hx, hs, hz, hc, hj⟩ := exists_chart_with_jac ho hr hx hd
  refine ⟨e, hx, hs, hz, hc, ?_⟩
  change (g.cone (e.symm 0)).pull _ = _
  rw [hj, ← hz, e.left_inv hx, he]

theorem Regular.exists_flatChart (hg : g.Regular k U) (hx : x ∈ U) :
    ∃ e : OpenPartialHomeomorph M (V 4), x ∈ e.source ∧ e.source ⊆ U ∧
      e x = 0 ∧ IsChart M (k + 1) e ∧ (g.inChart e).cone 0 = Cone.minkowski 4 :=
  Lor.exists_flatChart hg.isOpen hg.reg hx (hg.good _ hx)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
