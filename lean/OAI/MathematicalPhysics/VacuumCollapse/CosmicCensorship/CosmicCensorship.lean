module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Programmed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Proof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalProgramFast
public import Mathlib

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship

open SmoothBranching Set Filter Topology
open scoped ContDiff

variable {N : Mfd 4}

/-- An intrinsic test of incompleteness. Along every future-complete light ray,
transverse light rays launched with parallel initial velocities eventually
have finite remaining affine length, with a finite limit. -/
def FiniteArrival (g : Lor N) (M : Set N) : Prop :=
  ∀ p, Cau.Plus.Light g p → Ici 0 ⊆ g.life M p →
  ∀ W : ℝ → V 4, Cau.Plus.Light g ⟨p.base, W 0⟩ → bil (g.mat p.base) p.vec (W 0) < 0 →
    N.ParallelOn g.mat (g.pos M p) W (Ici 0) →
    let w : ℝ → Tangent N := fun t => ⟨g.pos M p t, W t⟩
    (∀ᶠ t in atTop, BddAbove (g.life M (w t))) ∧
      ∃ L : ℝ, Tendsto (fun t => sSup (g.life M (w t))) atTop (𝓝 L)

/-- A causal geodesic ending in finite parameter with unbounded curvature.
The two normalizations give a null ray and a unit timelike geodesic. -/
def Singular (g : Lor N) (M : Set N) (massive : Bool) : Prop :=
  ∃ a < (0 : ℝ), ∃ γ : ℝ → Tangent N,
    g.GeoOn γ (Ioo a 0) ∧
    (∀ t ∈ Ioo a 0, (γ t).base ∈ M ∧ g.IsCausal (γ t) ∧ (γ t).vec ≠ 0 ∧
      g.normSq (γ t) = if massive then -1 else 0) ∧
    ∀ K : ℝ, ∃ᶠ t in 𝓝[<] (0 : ℝ), K < t ^ 2 * |g.kretsch (γ t).base|

attribute [-instance] CompleteLattice.toCompletePartialOrder in
/-- The same metric extends smoothly through a nonempty future Cauchy
horizon. The original spacetime is exactly the domain of dependence. -/
def SmoothExtension (g : Lor N) (M : Set N) (σ : V 3 → N) : Prop :=
  ∃ S, M ⊂ S ∧ g.Vacuum ∞ S ∧ g.StronglyCausal S ∧ g.PastSet S M ∧
    g.depend S (range σ) = M ∧
    g.horizon S (range σ) = S ∩ frontier M ∧ (S ∩ frontier M).Nonempty

/-- Joint failure of weak and strong cosmic censorship on a nonempty open
set of smooth asymptotically flat vacuum data. Every event can signal a
future-complete null ray, including events arbitrarily near the singularities.
The same maximal globally hyperbolic development admits a smooth extension. -/
theorem cosmicCensorship :
    ∀ᶠ j : ℕ in atTop, ∃ u, WideOpen j u ∧ u.Nonempty ∧
      ∀ d ∈ u, HasDev (fun _ g M σ =>
        g.PastComplete M ∧ (∀ x ∈ M, g.Seen M x) ∧ FiniteArrival g M ∧
        (∀ massive, Singular g M massive) ∧ SmoothExtension g M σ) d := by
  obtain ⟨_, hf, program⟩ := (programmableVisibility 100 le_rfl).exists_of
  obtain ⟨s, hs, ha, hb⟩ := hf.exists_script
  obtain ⟨_, _, j₀, sweep⟩ := program s hs ha hb
  filter_upwards [eventually_ge_atTop j₀] with j hj
  obtain ⟨c, hc⟩ := sweep j hj
  obtain ⟨⟨_, _, mem, _⟩, _⟩ := hc.reference
  refine ⟨c.wide, hc.wide_open, ⟨_, mem⟩, ?_⟩
  intro d hd
  obtain ⟨mg, data, P, cylinder, S, h, B, D, F, a, γ, story⟩ := hc.outcome d hd
  have cf := story.causal
  refine ⟨_, _, _, _, mg, data, story.complete,
    fun x hx => (cf.intrinsic x hx).mp (story.visible x hx), ?_, ?_, ?_⟩
  · intro p hp hl W hw hneg hpar
    obtain ⟨_, _, _, _, _, _, hfin, ht⟩ := story.further.affine p hp hl W hw hneg hpar
    exact ⟨hfin, _, ht⟩
  · intro b
    have em := cf.emitters b
    exact ⟨a b, em.neg, γ b, em.geo,
      fun t ht => ⟨em.mem t ht, em.causal t ht, em.ne t ht, em.norm t ht⟩, em.k_fast⟩
  · have pass := cf.smooth
    have boundary : (S ∩ frontier _).Nonempty := pass.frontier_eq.symm ▸ pass.nonempty
    refine ⟨S, ⟨pass.subset, ?_⟩, pass.vacuum, pass.strong, pass.past,
      pass.depend_eq, pass.horizon_eq.trans pass.frontier_eq.symm, boundary⟩
    obtain ⟨x, hx, hfront⟩ := boundary
    exact fun sub => hfront.2 ((IsOpen.interior_eq mg.isOpen).symm ▸ sub hx)

end OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship
