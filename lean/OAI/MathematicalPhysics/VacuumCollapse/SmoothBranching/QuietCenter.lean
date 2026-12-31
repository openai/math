module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchFlipData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWideAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalDev
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorGeoDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Smooth centers for past stability and incoming realization

`QuietCenter` specifies that data have a smooth aligned past leg.
The leg's bottom runs to Scri; the given Cauchy data are horizontally
continued with exact isotropic Schwarzschild data instead.

`Past.Stability` is the conclusion, as a contract, of the Wide
past-stability argument (Iq1.1, via the W6a strategy of CLK). The
regularity threshold may depend on this center. There is no further
hypothesis about the end or the asymptotics of a perturbed datum;
every smooth vacuum datum with small Wide distance at this finite order
is included.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open _root_.Filter Topology
open scoped _root_.ContDiff

def QuietCenter (d : Data) : Prop :=
  d.SmoothVac ∧
  ∃ m R e c K v, ∃ φ : V 3 → V 3,
    Quiet.Past ∞ m R e c K v ∧ Quiet.Aligned m R c ∧ e.StaticEnd m R ∧
    Function.Bijective φ ∧ ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ (Function.invFun φ) ∧
    (∃ r, ∀ x, r ≤ rad x → φ x = x) ∧ d.flipK = e.pullback φ

lemma Data.staticEnd_pullback_flip {d e : Data} {m R : ℝ} {φ : V 3 → V 3}
    (he : e.StaticEnd m R)
    (hφ : ∃ r, ∀ x, r ≤ rad x → φ x = x)
    (hd : d.flipK = e.pullback φ) : ∃ r, d.StaticEnd m r := by
  obtain ⟨r, hr⟩ := hφ
  refine ⟨max R (r+1), fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := max_le_iff.mp hx
  have heq : φ =ᶠ[𝓝 x] id :=
    (continuous_rad.continuousAt.eventually
      (lt_mem_nhds ((lt_add_one r).trans_le h2))).mono fun y hy => hr y hy.le
  have hp : e.pullback φ x = e x := by
    simp [pullback, Coord.pullback, pull, heq.jacmat_eq, heq.eq_of_nhds, jacmat_id, Data.h, Data.k]
  rw [← d.flipK_flipK, hd]
  simp only [flipK, Data.h, Data.k, hp, he x h1, schwarzschild, neg_zero]

lemma QuietCenter.static {d : Data} (h : QuietCenter d) : ∃ m r, 0 ≤ m ∧ d.StaticEnd m r := by
  obtain ⟨m,R,e,c,K,v,φ,hp,_,he,_,_,_,hφ,hd⟩ := h.2
  obtain ⟨r,hr⟩ := Data.staticEnd_pullback_flip he hφ hd
  exact ⟨m,r,hp.mass,hr⟩

lemma QuietCenter.wide [WideAPI] {d : Data} (h : QuietCenter d) (j : ℕ) : Wide j d := by
  obtain ⟨_,_,_,hs⟩ := h.static
  exact .of_static h.1 hs

namespace Past

def Complete (d : Data) : Prop :=
  ∀ (N : Mfd 4) (g : Lor N) (U : Set N) (σ : V 3 → N),
    g.MG U σ → g.data σ = d → g.PastComplete U

class Stability : Prop where
  exists_open {d : Data} : QuietCenter d →
    ∃ j₀ : ℕ, ∀ j ≥ j₀, ∃ u, WideOpen j u ∧ d ∈ u ∧ ∀ e ∈ u, Complete e

end Past

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
