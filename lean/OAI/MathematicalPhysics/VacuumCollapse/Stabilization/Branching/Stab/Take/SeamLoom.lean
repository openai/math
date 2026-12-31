module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.SeamMajor
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Phi.Stack
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take

open scoped Names

open_stabilization_methods

/-!
# Slab wellposedness: qualifications for the spectral theory

The WP problem here evolves waves coupled to slots. Initial data are
specified for the slots and, crucially, the *cusp-subtracted* field.
Besides forcing, inputs include tapes. The qualifications license
a spectral reduction on such data spaces: besides WP and its
quantitative variants, they give strong data gains for the difference
between evolution and an operator with power decay.

See `Venue` for details on qualifications, `Law` for the definitions
of the data and evolution. See Hf1–2.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab

open Set Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

open SmoothBranching.Ultra Phi

/-- Improved Eulerian estimate with a smaller tape growth allowance. -/
structure SharpEuler [Tracks] {θ : Turf} (τ : Take θ) (a z : ℝ) (k : ℕ)
    (R M : ℝ) : Prop where
  nonneg : 0 ≤ M
  bound {s : Song θ} {l : ℝ}
    (hs : τ.FlowOn true (Icc a z) s)
    (hx : stGauge θ θ.mid (τ.slice a s) l)
    (hp : Cusp.tape θ τ.P ((max k 1 : ℕ) * τ.rates.κ) R s.tape l)
    (hr : ‖s.rates‖ ≤ l)
    (hf : Ground.WS (θ.mid - 1) 0 (Icc a z) s.force l)
    (hf' : Ground.Iso (θ.S - 200 - k) (Icc a z) s.force l) :
    Ground.Iso (θ.S - 400 - k) (Icc a z) s.u (M * l) ∧
      Gauge.ofNorm.cube θ.pitch (Icc a z) s.slots (M * l)

class Loom [Cusp.Engine] [Tracks] : Prop where
  ready {θ : Turf} {τ : Take θ} {f : Ground (Ten ℝ)} {p : Props} :
    τ.Playing f → Check p τ → τ.Ready
  attic {θ : Turf} {τ : Take θ} {p : Props} :
    τ.Golden → Check p τ → τ.Venue θ.attic
  limit {θ : Turf} {τ : Take θ} {f : Ground (Ten ℝ)}
    {σ : Hy (Take θ)} {p : Props} {C : ℝ} :
    τ.Playing f → Check p τ →
    τ.Near σ → Ev σ.Basic → Ev (CheckB p σ C) →
    τ.Limit σ

  board {θ : Turf} {b : Budget} {B : Hy Box} {p : Hy Props}
    {σ : HC (Take θ)} {P : ℝ} :
    Stack b B p σ → Ev (B.dim ≤ 10) → Ev (B.At (σ.P = P)) →
    σ.u ≲g[b, (Ground.Iso θ.sound univ).box B] 1 →
    σ.slots ≲g[b, (Gauge.ofNorm.cube θ.pitch univ).box B] 1 →
    σ.rem ≲g[b, (Ground.Wave θ.crown univ).box B] 1 →
    Board b P B σ θ.roof
  board_attic {θ : Turf} {b : Budget} {B : Hy Box} {p : Hy Props}
    {σ : HC (Take θ)} {P : ℝ} :
    Stack b B p σ → Ev (B.dim ≤ 10) → Ev (B.At (σ.P = P)) →
    σ.u ≲g[b, (Ground.Iso θ.sound univ).box B] 1 →
    σ.slots ≲g[b, (Gauge.ofNorm.cube θ.pitch univ).box B] 1 →
    σ.rem ≲g[b, (Ground.Wave ((θ.S : ℝ) + 80000 * θ.B) univ).box B] 1 →
    Board b P B σ θ.attic

  close {θ : Turf} {b : Budget} {P : ℝ} {B : Hy Box}
    {σ : HC (Take θ)} {h : ℕ} :
    Board b P B σ h → Ev (B.axes = {0}) → B.len 0 ≺[b] 1 →
    Close b (vertex ∅ σ) (vertex {0} σ) h

  near_stack {θ : Turf} {τ : Take θ} {f : Ground (Ten ℝ)}
    {σ : Hy (Take θ)} {p : Props} {C : ℝ} :
    τ.Playing f → Check p τ →
    τ.Near σ → Ev σ.Basic → Ev (CheckB p σ C) →
    Stack .base (Box.unit ∅) p σ
  build {θ : Turf} {τ : Take θ} {f : Ground (Ten ℝ)}
    {B : Hy Box} {σ : HC (Take θ)} {p : Props} {C R : ℝ} :
    τ.Playing f → Check p τ →
    Ev (B.dim ≤ θ.B) → 0 < R →
    (∀ s : Hy (Finset ℕ), Ev (s ⊆ B.axes) → τ.Near (vertex s σ)) →
    Ev (B.At σ.Basic) →
    Ev (B.At (CheckB p σ C)) →
    Ev (∃ h j : ℝ, B.At (σ.k = h ∨ σ.k = j)) →
    σ.k⁻¹ ≲g[Gauge.ofNorm.box B] 1 →
    σ.setup.wires ≲g[(Ha.Setup.iso (2 * θ.S)).box B] 1 →
    σ.u ≲g[(Ground.Iso θ.sound univ).box B] 1 →
    σ.slots ≲g[(Gauge.ofNorm.cube θ.pitch univ).box B] 1 →
    σ.rates ≲g[Gauge.ofNorm.box B] 1 →
    σ.tape ≲g[(Page.ink (θ.S ^ 4) R).box B] 1 →
    Stack .base B p σ

  /-- A witness to closeness by a short edge. -/
  edge {θ : Turf} {τ : Take θ} {f : Ground (Ten ℝ)}
    {σ : Hy (Take θ)} {p : Props} {C : ℝ} :
    τ.Playing f → Check p τ →
    τ.Near σ → Ev σ.Basic → Ev (CheckB p σ C) →
    ∃ (B : Hy Box) (σ' : HC (Take θ)), Ev (B.axes = {0}) ∧ B.len 0 ≺₀ 1 ∧
      Ev (vertex ∅ σ' = τ) ∧ Ev (vertex {0} σ' = σ) ∧
      Board .base τ.P B σ' θ.roof

  sharp {θ : Turf} {b : Budget} {σ : Hy (Take θ)} {p : Hy Props}
    {k : ℕ} {a z R : ℝ} :
    Stack b (Box.unit ∅) p σ →
    σ.u ≲g[b, Ground.Iso (θ.S - 100) univ] 1 →
    σ.slots ≲g[b, Gauge.ofNorm.cube θ.pitch univ] 1 →
    k ≤ θ.B → 0 < R → a < z → Ev (σ.Start true a) →
    ∃ M : Hy ℝ, M ≲[b] 1 ∧ Ev (σ.SharpEuler a z k R M)

  sharp_near {θ : Turf} {τ : Take θ} {σ : Hy (Take θ)} {p : Props}
    {C R : ℝ} {k : ℕ} :
    τ.Golden → Check p τ →
    τ.Near σ → Ev σ.Basic → Ev (CheckB p σ C) →
    k ≤ θ.B → 0 < R →
    ∃ M : ℝ, Ev (σ.SharpEuler (-σ.P) (2 * σ.P) k R M)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take
