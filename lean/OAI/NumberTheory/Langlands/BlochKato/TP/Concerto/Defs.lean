module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Pi
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Cuts

/-!
# Abstract Banach prefix systems with Gear tests

Paper 9 TP, Arch enhancement attempt.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Set Filter
open scoped NNReal ENNReal Topology

/-- Ambient prefix spaces indexed by axis and level.
The balls use weight `w`: radius `r` in a stream means
radius `w k * r` in its level `k` prefix.
Gear for an edge uses prefix level `k` at one endpoint
and `lag e k` at the other.
No laws bundled besides typing and weight positivity.
-/
structure Concerto (E : Point) (w : ℕ → ℝ≥0) where
  X : ℕ → ℕ → Type
  [add : ∀ x k, AddCommGroup (X x k)]
  [mod : ∀ x k, Module E.R (X x k)]
  voice : ∀ x k, ACloud E (X x k)
  lower : ∀ x {j k}, j ≤ k → X x k →ₗ[E.R] X x j
  w_pos : ∀ k, 0 < w k
  Edge : ℕ → ℕ → Type
  lag : ∀ {x y}, Edge x y → ℕ → ℕ
  gear : ∀ {x y} (e : Edge x y) (k : ℕ), Set (X x k × X y (lag e k))

namespace Concerto

attribute [instance] add mod

variable {E : Point} {w : ℕ → ℝ≥0} (C : Concerto E w)

abbrev Stream (x : ℕ) := ∀ k, C.X x k
abbrev Score := ∀ x, C.Stream x
abbrev Test := ∀ x y, Set (C.Edge x y)

variable {x y : ℕ}

/-- Compatible all pairs. -/
def Compatible (u : C.Stream x) : Prop :=
  ∀ ⦃j k⦄ (h : j ≤ k), C.lower x h (u k) = u j

/-- Weighted growth gauge on streams. -/
def line (x) : ACloud E (C.Stream x) :=
  ACloud.pi fun k => (C.voice x k).reweight _ (C.w_pos k)

theorem compatible_compact (x) :
    E.Compact {u : C.Stream x | C.Compatible u} := by
  unfold Compatible
  simp only [ofPred_forall]
  have S := (C.line x).stone
  refine S.iInter fun j => S.iInter fun k => S.iInter fun h => ?_
  refine S.equalizer (C.voice x j).stone ?_ (fun _ _ => rfl)
  exact fun m u => (C.lower x h).map_smul (E.of m) (u k)

theorem cuts_compatible (x) : (C.line x).Cuts (C.Compatible) where
  zero _ _ _ := map_zero _
  sub _ _ hu hv _ _ h := by rw [Pi.sub_apply,Pi.sub_apply,map_sub,hu h,hv h]
  desmul hn _ hu j k h := by
    apply (C.voice x j).torsion hn
    beta_reduce
    rw [← map_nsmul]
    exact hu h
  compact r := (C.line x).stone.inter ((C.line x).compact _) (C.compatible_compact _)
  move _ hu m := (C.compatible_compact _).stable m hu
  reflect _ := E.valid.reflect (C.line x).stone (C.compatible_compact _)

/-- Weighted growth and compatibility. -/
def tune (x) : ACloud E (C.Stream x) := (C.cuts_compatible x).space

def stage : ACloud E C.Score := ACloud.pi C.tune

theorem mem_tune {u : C.Stream x} :
    u ∈ (C.tune x).tame ↔ u ∈ (C.line x).tame ∧ C.Compatible u :=
  (C.cuts_compatible x).tame

theorem tune_ball {u : C.Stream x} {r} :
    u ∈ (C.tune x).ball r ↔
      (∀ k, u k ∈ (C.voice x k).ball (w k*r)) ∧ C.Compatible u :=
  Iff.rfl

theorem stage_ball {z : C.Score} {r} :
    z ∈ C.stage.ball r ↔ ∀ x, z x ∈ (C.tune x).ball r := Iff.rfl

theorem tune_eval {u : C.Stream x} (h : u ∈ (C.tune x).tame) (k) :
    u k ∈ (C.voice x k).tame := by
  simpa only [ACloud.reweight_tame] using ACloud.pi_eval _ (C.mem_tune.mp h).1 k

theorem stage_eval {z : C.Score} (h : z ∈ C.stage.tame) (x) :
    z x ∈ (C.tune x).tame := ACloud.pi_eval _ h x

def costGear (e : C.Edge x y) (u : C.Stream x) (v : C.Stream y) (k : ℕ) : ℝ≥0∞ :=
  E.cost {m | (m • u k, m • v (C.lag e k)) ∈ C.gear e k}

/-- The single-edge horizontal equation. -/
def Horizontal (e : C.Edge x y) (u : C.Stream x) (v : C.Stream y) : Prop :=
  Tendsto (C.costGear e u v) atTop (𝓝 0)

/-- Active-vertex support, with all selected horizontal equations
between active vertices. -/
def Plays (S : Finset ℕ) (t : C.Test) (z : C.Score) : Prop :=
  (∀ x ∉ S, z x = 0) ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ e ∈ t x y, C.Horizontal e (z x) (z y))

def Solution (S : Finset ℕ) (t : C.Test) (z : C.Score) : Prop :=
  z ∈ C.stage.tame ∧ C.Plays S t z

def Ball (S : Finset ℕ) (t : C.Test) (r : ℝ≥0) : Set C.Score :=
  C.stage.ball r ∩ {z | C.Plays S t z}

/-- Certificate that the solution gauge exists. -/
def Ready (S : Finset ℕ) (t : C.Test) : Prop :=
  C.stage.Cuts (C.Plays S t)

open Classical in
/-- Gauge of analytic solutions (junk unless `Ready`). -/
def hall (S : Finset ℕ) (t : C.Test) : ACloud E C.Score :=
  if h : C.Ready S t then ACloud.Cuts.space h else C.stage

variable {C} {S : Finset ℕ} {t : C.Test}

theorem Ready.ball (h : C.Ready S t) (r) : (C.hall S t).ball r = C.Ball S t r := by
  rw [hall,dite_eq_left h]
  rfl

theorem Ready.tame (h : C.Ready S t) {z} :
    z ∈ (C.hall S t).tame ↔ C.Solution S t z := by
  rw [hall,dite_eq_left h]
  exact ACloud.Cuts.tame h

variable (C)

/-- The projection on solutions: discard non-retained vertices. -/
def keep (S : Finset ℕ) : C.Score →ₗ[E.R] C.Score where
  toFun z x := if x ∈ S then z x else 0
  map_add' u v := by funext x; by_cases h : x ∈ S <;> simp [h]
  map_smul' r u := by funext x; by_cases h : x ∈ S <;> simp [h]

theorem keep_apply (S : Finset ℕ) (z : C.Score) (x : ℕ) :
    C.keep S z x = if x ∈ S then z x else 0 := rfl

def Recovers (S S' : Finset ℕ) (t : C.Test) : Prop :=
  Set.BijOn (C.keep S') {z | C.Solution S t z} {z | C.Solution S' t z}
end Concerto

end OAI.NumberTheory.Langlands.BlochKato.TP
