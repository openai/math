module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.BC
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Medium
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallRecordHeadline

/-!
# Sweep stages for wall records

* `WindowAPI`: choose a collar setting (`Lens`) ready for the sweeps,
  with a target window that can be realized. Includes markers for
  distinction (smooth mode) and the causality and average properties.
* `StudioAPI`: in such a setting, setup for compact PEC sweeps and
  the recording process. In addition to local control and regularity,
  we will require a slope response on an aperture by controls available
  in a mask around the optical foot, as well as the corresponding
  support property.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology Bichar
open scoped ContDiff Matrix Matrix.Norms.Elementwise

open TopologicalSpace

/-- A window. The target domain N covers all of the new part of the marked
wall (in spanDom). Each report there can be realized in an extension,
with the old record unchanged. -/
structure Window {X : Universe} (r : Runaway X) (L : Lens) (v : Set (V 4))
    (η : ℝ) (b : sph 2 → ℝ) (N : Set cyl) : Prop where
  taper : Taper L.mode r b
  isOpen : IsOpen N
  available : N ⊆ L.targets v
  span : spanDom r b = X.dom ∪ N
  strip_subset : strip r.d b ⊆ N
  gap_eq : ∀ q, L.B.gap (L.station q) = gap r.d q
  low : ∀ q ∈ strip r.d b, ∀ x, (tx 0 x, L.station q) ∈ L.B.links → L.B.A x < η
  realize {ι : Type} (label : ι ↪ ℝ) (Y : ι → Pane) :
    (∀ i, L.Perfect v (Y i)) →
      ∃ a : ι → Arm X.M,
        (∀ i, Extension L.mode r b (a i)) ∧
        (∀ i, EqOn (a i).τ (X.W.stress X.U) X.dom ∧ EqOn (a i).τ (L.report (Y i)) N) ∧
        (L.mode.smooth → Future.Separated (-3) (fun i => (a i).physical))

class WindowAPI : Prop where
  choose {M : Mode} {X : Universe} {r : Runaway X} :
    Setup M r → ∃ L : Lens, L.mode = M ∧ L.Focus ∧ ∀ v, L.Vent v → ∀ η, 0 < η →
      ∃ b N, Window r L v η b N

/-- Control sweeps and the masked directions available. -/
structure Studio (E : Type) [AddCommGroup E] [Module ℝ E] where
  U : Set E
  play : E → Pane
  vent : Set (V 4)
  σ : ℝ
  directions : (V 3 → ℝ) → Submodule ℝ E

namespace Studio

variable {E : Type} [AddCommGroup E] [Module ℝ E] (S : Studio E) (L : Lens)

abbrev g (u : E) : Met :=
  (S.play u).g

def τ (u : E) : Signal :=
  L.report (S.play u)

abbrev D : Set cyl :=
  L.targets S.vent

variable [TopologicalSpace E]

structure Sound : Prop where
  open_control : IsOpen S.U
  zero : 0 ∈ S.U
  vent : L.Vent S.vent
  pos : 0 < S.σ
  perfect : ∀ u ∈ S.U, L.Perfect S.vent (S.play u)

  start : S.g 0 = L.B.g₀
  tends : ∀ u ∈ S.U, TendsCOn 4 (𝓝 u) S.g (S.g u) L.B.K

  uniform : ContinuousOn (fun u => UniformFun.ofFun ((S.D L).domRestrict (S.τ L u))) S.U

  through : Through L.mode (S.D L) S.U (S.τ L)

  regular : ∀ u ∈ S.U, ∀ (C : Screen), C.Valid → ∀ x ∈ C.D, C.e x ∈ S.D L →
    TendsCAt L.mode.reg (𝓝 u) (fun w => C.read (S.τ L w)) (C.read (S.τ L u)) x ∧
    ∀ n, L.mode.Allows n → Future.StableAt (sampleJets (S.τ L) C n) (u, x)

  /-- Aperture access. Use any mask containing the issuing foot strictly. -/
  radial : ∀ u ∈ S.U, ∀ (C : Screen), C.Valid → ∀ x ∈ C.D, C.e x ∈ S.D L →
    let p := L.station (C.e x)
    let f := L.B.foot (S.g u) p
    0 < L.B.gap p → ∀ m, Box.Mask S.σ m → m f < L.B.A f →
      Radial L.mode (Submodule.prod (S.directions m) ⊥) (sampleJets (S.τ L) C) (u, x)

  /-- Invisibility outside the causal future of the mask. -/
  support : ∀ u ∈ S.U, ∀ w ∈ S.U, ∀ m, Box.Mask S.σ m → w - u ∈ S.directions m →
    ∀ q ∈ S.D L,
      (∀ x, tx 0 x ∈ L.B.Past (S.g u) (L.station q) → L.B.A x < m x) →
        S.τ L w q = S.τ L u q

end Studio

class StudioAPI : Prop where
  build {L : Lens} :
    L.Focus →
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : TopologicalSpace E),
      IsTopologicalAddGroup E ∧ ContinuousSMul ℝ E ∧ IsCompletelyMetrizableSpace E ∧
      ∃ S : Studio E, S.Sound L

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record
