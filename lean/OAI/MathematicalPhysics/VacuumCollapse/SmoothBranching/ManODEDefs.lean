module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# ODE conventions

An `Evolution` here is specified by a domain (a subset of time × state) and
a solution predicate on sets of times. Use

* `ode D v` on normed spaces, `mode M D v` on manifolds.

The RHS `v` of such an ODE takes a *pair* (time, state). On manifolds its values
are given in preferred charts. Solutions are defined with within-derivatives, so
a solution on a closed interval does not come with an extension.

`P.Good` says an evolution is wellposed with continuous dependence in an open domain;
this will hold for ODEs with locally Lipschitz RHS in coordinates. Use

* `P.Lives s x t` : solution started at time `s` in state `x` lives until time `t`;
* `P.flow s x t` : state reached then;
* `P.life s x` : the maximal time interval.

The interface below works in both time directions.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

open Set

structure Evolution (X : Type*) where
  domain : Set (ℝ × X)
  Sol : (ℝ → X) → Set ℝ → Prop

/-- ODE on a normed space. -/
def ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set (ℝ × E)) (v : ℝ × E → E) : Evolution E where
  domain := D
  Sol γ I := ∀ t ∈ I, (t, γ t) ∈ D ∧ HasDerivWithinAt γ (v (t, γ t)) I t

/-- ODE on the C¹ locus of its RHS. -/
def odeC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℝ × E → E) : Evolution E :=
  ode {p | ContDiffAt ℝ 1 v p} v

/-- ODE on a manifold. -/
def mode {n : ℕ} (M : Mfd n) (D : Set (ℝ × M)) (v : ℝ × M → V n) :
    Evolution M where
  domain := D
  Sol γ I := ∀ t ∈ I, (t, γ t) ∈ D ∧ HasVelWithinAt M γ (v (t, γ t)) I t

namespace Evolution

variable {X : Type*} (P : Evolution X)

def Lives (s : ℝ) (x : X) (t : ℝ) : Prop :=
  ∃ γ, P.Sol γ (uIcc s t) ∧ γ s = x

open Classical in
def flow (s : ℝ) (x : X) (t : ℝ) : X :=
  if h : P.Lives s x t then h.choose t else x

def life (s : ℝ) (x : X) : Set ℝ := {t | P.Lives s x t}

def flowMap (p : ℝ × X × ℝ) : X := P.flow p.1 p.2.1 p.2.2

def flowSet : Set (ℝ × X × ℝ) := {p | P.Lives p.1 p.2.1 p.2.2}

variable {P} {s t u : ℝ} {x : X} {γ δ : ℝ → X} {I J : Set ℝ}

lemma mem_life : t ∈ P.life s x ↔ P.Lives s x t := Iff.rfl

lemma flow_self (P : Evolution X) (s : ℝ) (x : X) : P.flow s x s = x := by
  unfold flow
  split
  · rename_i h
    exact h.choose_spec.2
  · rfl

lemma Lives.exists_sol (h : P.Lives s x t) :
    ∃ γ, P.Sol γ (uIcc s t) ∧ γ s = x ∧ γ t = P.flow s x t :=
  ⟨_, h.choose_spec.1, h.choose_spec.2, by rw [flow, dite_eq_left h]⟩

lemma Lives.symm (h : P.Lives s x t) : P.Lives t (P.flow s x t) s := by
  obtain ⟨γ, hγ, -, he⟩ := h.exists_sol
  rw [uIcc_comm] at hγ
  exact ⟨γ, hγ, he⟩

variable [TopologicalSpace X]

/-- Wellposed evolution, with open flow domain and continuous dependence. -/
structure Good (P : Evolution X) : Prop where
  mono {γ : ℝ → X} {I J : Set ℝ} : P.Sol γ I → J ⊆ I → P.Sol γ J
  congr {γ δ : ℝ → X} {I : Set ℝ} : P.Sol γ I → EqOn δ γ I → P.Sol δ I
  maps {γ : ℝ → X} {I : Set ℝ} {s : ℝ} : P.Sol γ I → s ∈ I → (s, γ s) ∈ P.domain
  continuousOn {γ : ℝ → X} {I : Set ℝ} : P.Sol γ I → ContinuousOn γ I
  unique {γ δ : ℝ → X} {I : Set ℝ} {s : ℝ} :
    IsPreconnected I → P.Sol γ I → P.Sol δ I → s ∈ I → γ s = δ s → EqOn γ δ I
  lives_refl {s : ℝ} {x : X} : (s, x) ∈ P.domain → P.Lives s x s
  lives_trans {s t u : ℝ} {x : X} :
    P.Lives s x t → P.Lives t (P.flow s x t) u → P.Lives s x u
  sol_flow (s : ℝ) (x : X) : P.Sol (P.flow s x) (P.life s x)
  isOpen_flowSet : IsOpen P.flowSet
  continuousOn_flowMap : ContinuousOn P.flowMap P.flowSet

namespace Good

variable (h : P.Good)
include h

lemma start (hl : P.Lives s x t) : (s, x) ∈ P.domain := by
  obtain ⟨γ, hγ, rfl⟩ := hl
  exact h.maps hγ left_mem_uIcc

lemma finish (hl : P.Lives s x t) : (t, P.flow s x t) ∈ P.domain :=
  h.start hl.symm

lemma isOpen_domain : IsOpen P.domain := by
  have e : P.domain = (fun p : ℝ × X => (p.1, p.2, p.1)) ⁻¹' P.flowSet :=
    Set.ext fun _ => ⟨h.lives_refl, h.start⟩
  rw [e]
  exact h.isOpen_flowSet.preimage
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_fst))

lemma isOpen_life (s : ℝ) (x : X) : IsOpen (P.life s x) :=
  h.isOpen_flowSet.preimage
    ((continuous_const (y := s)).prodMk ((continuous_const (y := x)).prodMk continuous_id))

lemma lives_of_sol (hI : IsPreconnected I) (hγ : P.Sol γ I) (hs : s ∈ I) (ht : t ∈ I) :
    P.Lives s (γ s) t :=
  ⟨γ, h.mono hγ (hI.ordConnected.uIcc_subset hs ht), rfl⟩

lemma eq_of_sol (hI : IsPreconnected I) (hγ : P.Sol γ I) (hs : s ∈ I) (ht : t ∈ I) :
    P.flow s (γ s) t = γ t :=
  h.unique hI
    (h.mono (h.sol_flow s (γ s)) (fun _ hu => h.lives_of_sol hI hγ hs hu))
    hγ hs (P.flow_self ..) ht

lemma uIcc_life (ht : P.Lives s x t) : uIcc s t ⊆ P.life s x := by
  obtain ⟨γ, hγ, rfl⟩ := ht
  exact fun _ hu => h.lives_of_sol isPreconnected_uIcc hγ left_mem_uIcc hu

lemma isPreconnected_life (s : ℝ) (x : X) : IsPreconnected (P.life s x) :=
  (ordConnected_of_uIcc_subset_left (x := s) (fun _ => h.uIcc_life)).isPreconnected

lemma lives_flow (ht : P.Lives s x t) : P.Lives t (P.flow s x t) u ↔ P.Lives s x u :=
  ⟨h.lives_trans ht, fun hu =>
    h.lives_of_sol (h.isPreconnected_life s x) (h.sol_flow s x) ht hu⟩

lemma flow_flow (ht : P.Lives s x t) (hu : P.Lives s x u) :
    P.flow t (P.flow s x t) u = P.flow s x u :=
  h.eq_of_sol (h.isPreconnected_life s x) (h.sol_flow s x) ht hu

lemma flow_back (ht : P.Lives s x t) : P.flow t (P.flow s x t) s = x :=
  (h.flow_flow ht (h.lives_refl (h.start ht))).trans (P.flow_self ..)

end Good

end Evolution

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
