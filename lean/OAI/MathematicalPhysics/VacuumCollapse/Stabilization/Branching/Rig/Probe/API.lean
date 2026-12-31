module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe.RigMRankDotJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe.RigMRankScatter
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Aperture
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe.Sleeve
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe

/-!
# Port for rank probes

At a hypothetical failure of the stationarity/infinite-rank test from Ma3,
we get symbolic differentiation rules annihilating the reading. There are
two kinds of rules:

* single-wave: pure metric jet, plane TT polarization;
* beat: arbitrary pure jet of scattering Hamiltonian and spin slot.

The probes can be taken private (avoid protected sets Z) under a geometric
aperture hypothesis through a point. See Mb, Md3.

Only threshold k on regularity of the metric here; for the readings we don't
need levels higher than implicit in `CanProbe`.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Probe

open SmoothBranching.Bichar SmoothBranching.Cyl SmoothBranching.Render Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

variable {p n : ℕ}

/-- Fields vanishing near each protected point. -/
def away (Z : Set (V 4)) : Submodule ℝ (Cell p n) where
  carrier := {u | ∀ z ∈ Z, u.val =ᶠ[𝓝 z] 0}
  zero_mem' _ _ := by simp
  add_mem' hu hv z hz := by simpa using (hu z hz).add (hv z hz)
  smul_mem' a _ hu z hz := by simpa using (hu z hz).const_smul a

theorem mem_away {Z : Set (V 4)} {u : Cell p n} : u ∈ away Z ↔
    ∀ z ∈ Z, u.val =ᶠ[𝓝 z] 0 := Iff.rfl

/-- Symbolic probe rules for an ambient scalar reading F at m. -/
structure Rules (α ν : ℝ) (m : Cell p n) (F : Cell p n → ℝ) : Prop where
  plane {c : Ch} {y : V 4} {Z : Set (V 4)}
      (ha : Aperture α p m.val ν (place c y) {place c y} Z)
      {j : ℕ} (hj : j + 8 ≤ n)
      {E : Mat 4 4} (hf : pull (back c m.val y) E = eta 4) :
    ∃ w₀ : V 3, rad w₀ = 1 ∧ ∀ᶠ w in 𝓝 w₀, rad w = 1 →
      ∀ H : Mat 4 4, H.IsSymm → (∀ i, H i 0 = 0) → H *ᵥ tx 0 w = 0 → H.trace = 0 →
        ∃ D : Dot m, D.In (away Z) ∧ D.Has F 0 ∧
          D.Jet j (fun m => back c m.val)
            (fun z => (tx 1 (-w) ⬝ᵥ (E⁻¹ *ᵥ (z - y))) ^ j • pull H E⁻¹) y
  scatter {c : Ch} {a t b : ℝ} {e : Phase} {k : Fin 3} {Z : Set (V 4)}
      (ha : Aperture α p m.val ν (place c (tx t e.1)) (trace c m.val a t b e) Z)
      (ht : t ∈ uIoo a b) (hl : Lives (back c m.val) t e a) (hr : Lives (back c m.val) t e b)
      (hk : ∀ s ∈ uIcc a b, (ray (back c m.val) t e s).2 k ≠ 0)
      {j : ℕ} (hj : j + 8 ≤ n)
      (r : V 3) (C σ : ℝ) (hs : 1 < j → σ = 0) :
    ∃ D : Dot m, D.In (away Z) ∧ D.Has F 0 ∧
      D.Jet j (fun u => beat (back c m.val) (back c u.val) a t b)
        (fun y => C * (r ⬝ᵥ (y.1 - e.1)) ^ j) e ∧
      (0 < j → D.Has (fun u =>
        Spin.turnAngle k (back c u.val) a (ray (back c m.val) t e a) b) σ)

class API : Prop where
  threshold (n : ℕ) (hn : coreLevel ≤ n) :
    ∃ k : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ {α ν : ℝ}, ν ∈ Ioo 0 ε →
        ∀ {p : ℕ} {m : Cell p n}, Render.Reg α p m.val → IsCd k m.val →
          ∀ {F : Cell p n → ℝ}, CanProbe α p n F m.val → Rules α ν m F

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe
