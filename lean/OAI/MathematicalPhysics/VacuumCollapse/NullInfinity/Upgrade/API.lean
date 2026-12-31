module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Defs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManConformalBridge

/-!
# Securing a vacuum buffer

Assume the cap fields are regular through the compact bent leg and solve
only **inside** it, with a bottom data margin. Obtain cap fields
agreeing there (metric and scale) with a two-sided vacuum neighborhood. This in particular avoids
assuming coherence of solution germs at null faces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Upgrade

set_option autoImplicit false

noncomputable section
open SmoothBranching
open SmoothBranching.Cartan SmoothBranching.Quiet Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

@[expose] public section

structure Regular (j : ℕ∞ω) (c : Cap) (p : V 4) : Prop where
  cd_g : ContDiffAt ℝ j c.g p
  cd_Ω : ContDiffAt ℝ j c.Ω p
  cd_d : ContDiffAt ℝ j c.d p
  slice : Sliced (c.g p)

structure Fields (j : ℕ∞ω) (c : Cap) (K : Set (V 4)) : Prop where
  reg {p} : p ∈ K → ∀ᶠ q in 𝓝 p, Regular j c q
  inside {p} : p ∈ interior K → c.Vacuum 6 p

/-- The two face inequalities at a future corner.
No transversality or eikonal hypotheses (beyond outflow) are needed here. -/
structure Quadrant (c : Cap) (K : Set (V 4)) (f : V 4 → ℝ) : Prop where
  compact : IsCompact K
  regular {p} : p ∈ K → ContDiffAt ℝ 1 f p
  shape {p} : p ∈ K →
    ∀ᶠ q in 𝓝 p, q ∈ K ↔ 0 ≤ q 0 ∧ 0 ≤ c.Ω q ∧ 0 ≤ f q
  scri {p} : p ∈ K → c.Ω p = 0 → Outflow c c.Ω p
  side {p} : p ∈ K → f p = 0 → Outflow c f p

/-- Equality on a neighborhood. Its closure gives agreement of jets. -/
def Agree (c c' : Cap) (p : V 4) : Prop :=
  c'.g =ᶠ[𝓝 p] c.g ∧ c'.Ω =ᶠ[𝓝 p] c.Ω

structure Through (k : ℕ∞ω) (c c' : Cap) (K : Set (V 4)) : Prop where
  vacuum {p} : p ∈ K → ∀ᶠ q in 𝓝 p, c'.Vacuum k q
  jets {p} : p ∈ K → ∃ᶠ q in 𝓝 p, Agree c c' q

/-- Bottom points are `tx 0 x ∈ K`. Have physical data on the
inner portion; on the outer portion (around the bend) an actual
solution germ. At the seam use a full bottom slice. -/
structure Input (j : ℕ∞ω) (c : Cap) (K : Set (V 4)) (R : ℝ) (d : Data) : Prop
    extends Fields j c K where
  inner {x} : tx 0 x ∈ K → rad x ≤ R →
    (c.Ω =ᶠ[𝓝 (tx 0 x)] fun _ => 1) ∧
      ∀ᶠ y in 𝓝 x, ContDiffAt ℝ j d y ∧ d.VacAt y ∧
        (tx 0 y ∈ K → Coord.sliceData c.physical 0 y = d y)
  seam {x} : tx 0 x ∈ K → rad x = R → ∀ᶠ y in 𝓝 x, tx 0 y ∈ K
  outer {x} : tx 0 x ∈ K → R ≤ rad x → c.Vacuum 6 (tx 0 x)

structure Upgraded (k : ℕ∞ω) (c c' : Cap) (K : Set (V 4)) (R : ℝ) (d : Data) : Prop
    extends Through k c c' K where
  inner {x} : tx 0 x ∈ K → rad x ≤ R →
    ∀ᶠ y in 𝓝 x, c'.Ω (tx 0 y) = 1 ∧ Coord.sliceData c'.physical 0 y = d y
  outer {x} : tx 0 x ∈ K → R ≤ rad x → Agree c c' (tx 0 x)

class API : Prop where
  past {k : ℕ∞ω} (hk : 6 ≤ k) (hl : k ≤ ∞)
    {c : Cap} {K v R d} (h : Input (k+14) c K R d) (shape : PastShape c K v) :
    ∃ c', Upgraded k c c' K R d ∧ PastShape c' K v
  future {k : ℕ∞ω} (hk : 6 ≤ k) (hl : k ≤ ∞)
    {c : Cap} {K f R d} (h : Input (k+14) c K R d) (shape : Quadrant c K f)
    (no_triple : ∀ p ∈ K, p 0 = 0 → f p = 0 → c.Ω p ≠ 0) :
    ∃ c', Upgraded k c c' K R d ∧ Quadrant c' K f

/-! ## Elementary jet readback -/

structure Trace (c c' : Cap) (p : V 4) : Prop where
  metric : c'.g p = c.g p
  scale : c'.Ω p = c.Ω p
  dg : fderiv ℝ c'.g p = fderiv ℝ c.g p
  do' : fderiv ℝ c'.Ω p = fderiv ℝ c.Ω p
  normal : Coord.gradUp c'.g c'.Ω p = Coord.gradUp c.g c.Ω p
  hess : Coord.hessian c'.g c'.Ω p = Coord.hessian c.g c.Ω p

end

variable {j k : ℕ∞ω} {c c' : Cap} {K : Set (V 4)} {p : V 4}
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

public lemma Regular.of_le (h : Regular j c p) (le : k ≤ j) : Regular k c p :=
  ⟨h.cd_g.of_le le, h.cd_Ω.of_le le, h.cd_d.of_le le, h.slice⟩

public lemma Fields.near (h : Fields (k+14) c K) (hk : 2 ≤ k) (hp : p ∈ K) :
    ∀ᶠ q in 𝓝 p, Regular 2 c q :=
  (h.reg hp).mono fun _ r => r.of_le (hk.trans le_self_add)

public lemma Through.near (t : Through k c c' K) (hk : 2 ≤ k) (hp : p ∈ K) :
    ∀ᶠ q in 𝓝 p, Regular 2 c' q :=
  (t.vacuum hp).mono fun _ r =>
    ⟨r.cd_g.of_le hk, r.cd_Ω.of_le hk, r.cd_d.of_le hk, r.sliced.self_of_nhds⟩

lemma hess (h : ∀ᶠ q in 𝓝 p, Regular 2 c q) :
    ContinuousAt (Coord.hessian c.g c.Ω) p := by
  have r := h.self_of_nhds
  have m : Coord.IsMetricAt 1 c.g p :=
    ⟨r.cd_g.of_le (by decide), h.mono (fun _ a => a.slice.isSymm), r.slice.det_ne⟩
  exact (m.hessian_contDiffAt (r := 0) r.cd_Ω).continuousAt

lemma trace_of (agree : ∃ᶠ q in 𝓝 p, Agree c c' q)
    (a : ∀ᶠ q in 𝓝 p, Regular 2 c q)
    (b : ∀ᶠ q in 𝓝 p, Regular 2 c' q) : Trace c c' p := by
  have r := a.self_of_nhds
  have s := b.self_of_nhds
  have g := tendsto_nhds_unique_of_frequently_eq s.cd_g.continuousAt r.cd_g.continuousAt
    (agree.mono fun _ h => h.1.eq_of_nhds)
  have o := tendsto_nhds_unique_of_frequently_eq s.cd_Ω.continuousAt r.cd_Ω.continuousAt
    (agree.mono fun _ h => h.2.eq_of_nhds)
  have z : (2 : ℕ∞ω) ≠ 0 := by decide
  have dg := tendsto_nhds_unique_of_frequently_eq (s.cd_g.continuousAt_fderiv z)
    (r.cd_g.continuousAt_fderiv z) (agree.mono fun _ h => h.1.fderiv_eq)
  have d := tendsto_nhds_unique_of_frequently_eq (s.cd_Ω.continuousAt_fderiv z)
    (r.cd_Ω.continuousAt_fderiv z) (agree.mono fun _ h => h.2.fderiv_eq)
  exact ⟨g, o, dg, d, by unfold Coord.gradUp pd; rw [g, d],
    tendsto_nhds_unique_of_frequently_eq (hess b) (hess a)
      (agree.mono fun _ h => Coord.hessian_congr h.1 h.2)⟩

public lemma Through.trace (t : Through k c c' K) (hk : 2 ≤ k)
    (h : Fields (k+14) c K) (hp : p ∈ K) : Trace c c' p :=
  trace_of (t.jets hp) (h.near hk hp) (t.near hk hp)

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Upgrade
