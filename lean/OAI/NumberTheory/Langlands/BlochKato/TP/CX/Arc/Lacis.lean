module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Stagehand
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Fretwork

/-!
# Vertical inlay map on Issue data

The `desk` in the hall with patch settings (0,C). Show
compatibility with raising to (a,C), dropping to (0,0)
and going to shallower depth. Show the dropped value
recovers nominal intake.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

private lemma lined {E : Point} {T : Zoom E}
    {A B : ℕ → Type} [∀ n, AddCommGroup (A n)] [∀ n, Module E.R (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module E.R (B n)]
    {f : ∀ n, A n →ₗ[E.R] B n} {x : T.Obj A} {y : T.Obj B}
    (h : ∀ᶠ w in T.env, f (T.idx w) (T.rep x w) = T.rep y w) :
    T.lin f x = y :=
  T.ext ((T.rep_lin f x).mp (h.mono fun _ e t => t.trans e))

open ENV Gazette FIN CMP

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]
  {s : Theater K p}
  {I : Type} [Fintype I] [DecidableEq I] {S : Shader p I}

variable (b : Band s S) (J : Finset ℕ) (B : Board) (D : NNReal)

local notation "Q" => b.bench J B D
local notation "night" x:arg => -drip K x (FIN.Route.cold (FIN.Bench.toRoute Q))

def lace (i : ↥J) : s.g.Issue s.T I →ₗ[s.T.target.R] vcCable s.T (Q) i :=
  s.g.desk s.T (b.hall i 0 B.C) (night i)

namespace Concert

variable {b J B D} {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]}
  {v : s.g.Medium I} {t : s.g.Medium MonoT}
  (h : Concert b ρ v t)
include h

theorem lace_climb (ha : 0 ≤ B.a) (i : ↥J) (σ : s.g.Issue s.T I) :
    vcClimb s.T (Q) i (lace b J B D i σ) = seats b J B D i σ := by
  have step : S.Step 0 B.C B.a B.C := ⟨fun _ => ha, fun _ => le_rfl⟩
  unfold vcClimb
  apply lined
  exact h.shift i step (coldFare b J B D i) σ

theorem lace_drop (hc : 0 ≤ B.C) (i : ↥J) (σ : s.g.Issue s.T I) :
    vcDrop s.T (Q) i (lace b J B D i σ) = s.g.desk s.T (b.hall i 0 0) (night i) σ := by
  have step : S.Step 0 B.C 0 0 := ⟨fun _ => le_rfl, fun _ => hc⟩
  unfold vcDrop
  apply lined
  exact h.shift i step (coldFare b J B D i) σ

theorem lace_short (i : ↥J) (D' : NNReal) (le : D ≤ D') (σ : s.g.Issue s.T I) :
    vcShort s.T (Q) i D' le (lace b J B D' i σ) = lace b J B D i σ := by
  unfold vcShort
  apply lined
  exact h.exiting_any (B := B) (D := D') 0 i (deeper_cold _ _ le) (coldFare b J B D i) σ

theorem nominal_read {x : ℕ} {σ : s.g.Issue s.T I} {d e : ℝ}
    (z : s.g.desk s.T (b.hall x 0 0) (s.g.line x d e) σ = 0) :
    s.g.intake s.T x d e σ = 0 := by
  rw [desk_line] at z
  have step : S.Step 0 0 0 0 := ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  have eq := (h.toPlays.fall_view x step).tap_drape s.T (h.toPlays.lit ..)
    ((h.climate I _).silent (LoomTree.nil x)) h.pin d e (s.g.issue s.T x σ)
  rw [z, map_zero, intake_pack] at eq
  apply pack_injective s.T s.g.F I ∅ (fun _ => s.g.line x d e)
  rw [map_zero]
  exact eq.symm

theorem lace_read (hc : 0 ≤ B.C) {i : ↥J} {σ : s.g.Issue s.T I}
    (z : vcDrop s.T (Q) i (lace b J B D i σ) = 0) :
    s.g.intake s.T i D D σ = 0 := by
  apply h.nominal_read
  have night_eq : (night i) = s.g.line i D D := drip_cold ..
  rw [← night_eq, ← h.lace_drop hc]
  exact z

end Concert

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
