module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConnectorDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEDefs

/-!
# Geodesics, maximal flow, and normal sets

A geodesic on a time set is a phase-space curve satisfying both equations of motion everywhere
on the set (`GeoOn`). We only use affine parameters here; arbitrary signature of the velocity,
including zero velocity.

`g.life U p` and `g.flow U p` give the maximal open life interval and geodesic through phase
point `p` at time zero, in the regular region `U`. As usual the flow is total with unspecified
values off this interval; `g.Lives U p t` means membership. `g.pos U p t` denotes the position.
Under an isometric embedding, the life interval grows and the longer flow extends the original
via tangent map.

`g.exp U` takes the position at time one. In a normal open set it has inverse `g.log U` with
both endpoints as arguments; normality here includes geodesic convexity.

See `Lor.Geo.API` for results (assuming a contract class, discharged later).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Set
open scoped Matrix

section
namespace Lor

variable {M : Mfd 4} (g : Lor M) (U : Set M)

/-! ### Tangent predicates -/

/-- Timelike, future-directed. -/
abbrev Time (p : Tangent M) : Prop := g.time p.base p.vec

/-- Causal, future-directed or zero. -/
abbrev IsCausal (p : Tangent M) : Prop := g.causal p.base p.vec

/-- Signed. -/
abbrev normSq (p : Tangent M) : ℝ := bil (g.mat p.base) p.vec p.vec

def UnitTime (p : Tangent M) : Prop := g.Time p ∧ g.normSq p = -1

/-! ### Geodesics -/

/-- A curve tangent to the geodesic spray on `I`. Derivatives within `I`. -/
def GeoOn (γ : ℝ → Tangent M) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, M.HasCovWithinAt g.mat (fun r => (γ r).base) (fun r => (γ r).vec) (γ t).vec 0 I t

/-- Evolution in phase space over `U`. -/
def geoEvolution : Evolution (Tangent M) where
  domain := {z | z.2.base ∈ U}
  Sol γ I := g.GeoOn γ I ∧ MapsTo (fun t => (γ t).base) I U

/-- Can travel from time zero through time `t` within `U`, starting at `p`. -/
def Lives (p : Tangent M) (t : ℝ) : Prop := (g.geoEvolution U).Lives 0 p t

/-- Maximal affine time interval, for `g.Regular 2 U` and `p.base ∈ U`. -/
def life (p : Tangent M) : Set ℝ := {t | g.Lives U p t}

lemma mem_life {p : Tangent M} {t : ℝ} : t ∈ g.life U p ↔ g.Lives U p t := .rfl

def flow (p : Tangent M) (t : ℝ) : Tangent M := (g.geoEvolution U).flow 0 p t

abbrev pos (p : Tangent M) (t : ℝ) : M := (g.flow U p t).base

/-- Causal geodesic past-completeness, orienting each geodesic future. -/
def PastComplete : Prop := ∀ p : Tangent M, p.base ∈ U → g.IsCausal p → Iic 0 ⊆ g.life U p

/-! ### Exponential map -/

def exp (p : Tangent M) : M := g.pos U p 1

/-- Logarithm in a normal open set. -/
def log (x y : M) : Tangent M :=
  ⟨x, Classical.epsilon fun v => g.Lives U ⟨x, v⟩ 1 ∧ g.exp U ⟨x, v⟩ = y⟩

@[simp] lemma log_base (x y : M) : (g.log U x y).base = x := rfl

/-- Geodesically convex, totally normal open set. -/
structure Normal : Prop extends g.Regular 2 U where
  lives_log {x y} : x ∈ U → y ∈ U → g.Lives U (g.log U x y) 1
  exp_log {x y} : x ∈ U → y ∈ U → g.exp U (g.log U x y) = y
  log_exp {p} : g.Lives U p 1 → g.log U p.base (g.exp U p) = p
  cdAt_log {x y} : x ∈ U → y ∈ U →
    CdAt (M ×ᵐ M) (M.TM reg₂) 1 (Function.uncurry (g.log U)) (x, y)

/-! ### Basic lemmas -/

variable {g U}
variable {W : Set M} {p : Tangent M} {γ : ℝ → Tangent M} {I J : Set ℝ} {s t : ℝ}

lemma GeoOn.hasVelWithinAt (h : g.GeoOn γ I) (ht : t ∈ I) :
    HasVelWithinAt M (fun r => (γ r).base) (γ t).vec I t := (h t ht).1

lemma GeoOn.mono (h : g.GeoOn γ I) (hs : J ⊆ I) : g.GeoOn γ J :=
  fun t ht => (h t (hs ht)).mono hs

lemma lives_iff :
    g.Lives U p t ↔ ∃ γ, g.GeoOn γ (uIcc 0 t) ∧
      MapsTo (fun r => (γ r).base) (uIcc 0 t) U ∧ γ 0 = p := by
  unfold Lives Evolution.Lives geoEvolution
  exact exists_congr fun _ => and_assoc

lemma GeoOn.lives_zero_start (h : g.GeoOn γ I)
    (hU : MapsTo (fun r => (γ r).base) I U) (ht : uIcc 0 t ⊆ I) : g.Lives U (γ 0) t :=
  lives_iff.mpr ⟨_, h.mono ht, hU.mono_left ht, rfl⟩

lemma Lives.exists_geo (h : g.Lives U p t) :
    ∃ γ, g.GeoOn γ (uIcc 0 t) ∧ MapsTo (fun r => (γ r).base) (uIcc 0 t) U ∧
      γ 0 = p ∧ γ t = g.flow U p t := by
  obtain ⟨γ, ⟨hγ, hU⟩, h0, ht⟩ := Evolution.Lives.exists_sol h
  exact ⟨γ, hγ, hU, h0, ht⟩

@[simp] lemma flow_zero (g : Lor M) (U : Set M) (p : Tangent M) : g.flow U p 0 = p :=
  Evolution.flow_self _ _ _

@[simp] lemma pos_zero (g : Lor M) (U : Set M) (p : Tangent M) : g.pos U p 0 = p.base :=
  congrArg Tangent.base (g.flow_zero U p)

lemma Lives.pos_mem (h : g.Lives U p t) : g.pos U p t ∈ U := by
  obtain ⟨γ, _, hU, _, ht⟩ := h.exists_geo
  rw [pos, ← ht]
  exact hU right_mem_uIcc

lemma Lives.base_mem (h : g.Lives U p t) : p.base ∈ U := by
  obtain ⟨_, _, hU, rfl⟩ := lives_iff.mp h
  exact hU left_mem_uIcc

lemma Lives.of_mem (h : g.Lives U p t) (hs : s ∈ uIcc (0 : ℝ) t) : g.Lives U p s := by
  obtain ⟨_, hγ, hU, rfl⟩ := lives_iff.mp h
  exact hγ.lives_zero_start hU (uIcc_subset_uIcc left_mem_uIcc hs)

lemma Lives.mono (h : g.Lives U p t) (hU : U ⊆ W) : g.Lives W p t := by
  obtain ⟨_, hγ, hmaps, rfl⟩ := lives_iff.mp h
  exact hγ.lives_zero_start (hmaps.mono_right hU) Subset.rfl

lemma Lives.uIcc_subset (h : g.Lives U p t) : uIcc 0 t ⊆ g.life U p := fun _ => h.of_mem

lemma Lives.zero (h : g.Lives U p t) : g.Lives U p 0 := h.of_mem left_mem_uIcc

lemma life_mono (h : U ⊆ W) : g.life U p ⊆ g.life W p := fun _ ht => Lives.mono ht h

lemma life_ordConnected (g : Lor M) (U : Set M) (p : Tangent M) :
    (g.life U p).OrdConnected := by
  constructor
  rintro x hx y hy z ⟨hxz, hzy⟩
  rcases le_total z 0 with h|h
  · exact Lives.of_mem hx (mem_uIcc.mpr (.inr ⟨hxz, h⟩))
  · exact Lives.of_mem hy (mem_uIcc.mpr (.inl ⟨h, hzy⟩))

lemma reverse_geoOn : g.reverse.GeoOn γ I ↔ g.GeoOn γ I := .rfl
lemma reverse_lives : g.reverse.Lives U p t ↔ g.Lives U p t := .rfl
lemma reverse_life : g.reverse.life = g.life := rfl
lemma reverse_flow : g.reverse.flow = g.flow := rfl
lemma reverse_pos : g.reverse.pos = g.pos := rfl
lemma reverse_exp : g.reverse.exp = g.exp := rfl
lemma reverse_log : g.reverse.log = g.log := rfl

end Lor
end

/-- First variation / Gauss lemma (both endpoints allowed to move). -/
class GaussAPI : Prop where
  gauss {M : Mfd 4} {g : Lor M} {U : Set M} {p : Tangent M}
      (h : g.Regular 2 U) (hl : g.Lives U p 1) (a : V (4 + 4)) :
      bil (g.mat (g.exp U p)) (g.flow U p 1).vec
          (jac (M.TM h.reg₂) M (g.exp U) p *ᵥ a) =
        bil (g.mat p.base) p.vec (((vprod 4 4).symm a).1 + M.connect g.mat p a)

namespace Lor.Regular
export GaussAPI (gauss)
end Lor.Regular

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
