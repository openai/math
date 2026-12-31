module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Weight.CenterWeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.WDZ.WDZAPI

/-!
# Outgoing damping with radial weights

A rate condition directly in Hamilton time. As for the unweighted estimate
(`Damping.HamiltonBound`), the ray can go in either time direction but must
start outgoing, up to a small tolerance. With size-weight Ω, the price for
transfer is modified by Ω(start)/Ω(end).

For asymptotically stationary metrics it suffices to have the rate at each
end (the end weights are normalized profiles). There is also a uniformity
lemma for compactness arguments in parametrix estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Render Cyl Ultra Set
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Topology
sb_fix_matrix

def Slant (k : ℕ) (Ω : Weight) (g : Tensor) : Prop :=
  ∃ c > 0, ∃ C > 0, WDZ.HamiltonBound Ω.val c C k g

theorem Slant.of_le {k l : ℕ} {Ω : Weight} {g : Tensor} (h : Slant k Ω g)
    (hl : l ≤ k) : Slant l Ω g := by
  obtain ⟨c,hc,C,hC,hb⟩ := h
  exact ⟨c,hc,C,hC, fun t z hx hd hn hw s hs =>
    hb t z hx hd hn hw s ⟨hs.1,hs.2.trans (Nat.cast_le.mpr hl)⟩⟩

theorem Weight.Proper.wdzLog {Ω : Weight} (h : Ω.Proper) : WDZ.Log Ω.val Ω.omega where
  pos _ _ := Ω.pos _
  diff _ hx := (h.smooth_val hx).differentiableAt (by simp)
  eq _ hx i := h.rpd_val i hx

/-- A profile test. The closeness here is pointwise; in use, bounds through
higher orders force better convergence on compact sets in the puncture. -/
def SlantProfile (k : ℕ) (g : Hy Tensor) (Ω : Hy Weight) (i : Hy ℤ)
    (g₀ : Tensor) (Ω₀ : Weight) : Prop :=
  (cdGauge 3).mem g₀ ∧ Good g₀ ∧ Ω₀.Proper ∧ Slant k Ω₀ g₀ ∧
    Near (𝓝 g₀) (scroll i g) ∧ Near (𝓝 Ω₀.omega) (scroll i Ω.omega)

class SlantAPI : Prop where
  roll {k : ℕ} {g : Tensor} {Ω : Weight} :
    (cdGauge 3).mem g → Good g → Ω.Proper → Slant k Ω g →
    ∀ i : ℤ, Slant k (Ω.roll i) (scroll i g)
  stationary {k p : ℕ} {g : Tensor} {Ω : Weight} :
    0 < p → Echo p g → (cdGauge 3).mem g → Damping.Damped k g →
    Ω.Proper → Slant k Ω g
  large {g : Tensor} : (cdGauge 3).mem g → WDZ.Robust g →
    ∀ k : ℕ, ∀ᶠ σ in Filter.atTop, Slant k (Weight.ofPerm σ) g
  ends {k : ℕ} {g : Tensor} {Ω : Weight} :
    (cdGauge 3).mem g → Good g → Ω.Proper →
    (∀ i : Hy ℤ, (∀ n : ℕ, Ev (n < i.natAbs)) →
      ∃ g₀ Ω₀, SlantProfile k g Ω i g₀ Ω₀) →
    Slant k Ω g
  uniform {k : ℕ} {g : Hy Tensor} {Ω : Hy Weight} {D : ℝ} :
    g ≲g[cdGauge 3] 1 → Ev (Ω.Control 2 D) →
    (∀ i : Hy ℤ, ∃ g₀ Ω₀, SlantProfile k g Ω i g₀ Ω₀) →
    ∃ c > 0, ∃ C > 0, ∀ (i : Hy ℤ) (g₀ : Tensor) (Ω₀ : Weight),
      SlantProfile k g Ω i g₀ Ω₀ → WDZ.HamiltonBound Ω₀.val c C k g₀

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone
