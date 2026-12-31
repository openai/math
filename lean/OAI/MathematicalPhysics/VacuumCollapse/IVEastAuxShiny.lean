module

public import OAI.MathematicalPhysics.VacuumCollapse.IVDualMachine
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.EastStation
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBWindLabel
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Isotropic regularity of auxiliary machines
-/

set_option autoImplicit false
public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

variable {k j : ℕ} {P : ℝ}

theorem SmoothBranching.Ha.PB.Track.profile {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u : Ground E} {v : Ultra.Hy (Ground E)}
    (h : PB.Track P k u v) (hl : j < k) : Profile j u :=
  have q := Iso_class (h.of_le (show j+1 ≤ k from hl)).iso.choose_spec isOpen_univ
  ⟨contDiff_iff_contDiffAt.mpr fun _ => q.at trivial, fun _ => h.per _ trivial⟩

variable [LabelAPI] [ClipAPI] [RegAPI]

theorem SmoothBranching.Ha.Label.auxShiny {s u} (h : Label s P k u)
    (γ : ℕ) (a : Aux) (hj : j+3 ≤ k) :
    (s.auxMach γ a u).Shiny P j := by
  have hk := h.level
  have eq : k - 2 + 2 = k := by omega
  have g : Label s P (k-2+2) u := eq.symm ▸ h
  have e := g.wind γ a le_rfl (by
    have : 200010 ≤ ((k-2 : ℕ) : ℝ) := by exact_mod_cast show 200010 ≤ k-2 by omega
    exact le_trans (by norm_num [Machine.threshold]) this)
  have f := (PB.Forecast.refl g).weather γ
  have le : j < k-2 := by omega
  exact ⟨h.one,e.layout,e.period,(f.lc a).profile le,
    fun i _ => (f.sensor a i).profile le,
    fun i _ => (f.sender a i).profile le⟩

namespace Stabilization

theorem East.Base.auxShiny {θ γ s u} (h : East.Base θ γ P k s u) (a : Aux) :
    (East.aux γ P s u a).m.Shiny P (k-14) :=
  have hk := h.low
  ((PB.stationE h.hall).label h.one (n := k) (by omega) le_rfl).auxShiny γ a (by omega)

end Stabilization

end
end

end OAI.MathematicalPhysics.VacuumCollapse
