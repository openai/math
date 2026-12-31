module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Twinned
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Primed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Chord
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Strong
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Crew
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Bench.Bench
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Score

/-!
# Tate nullity bridge

Given high-width synchronization and the FIN Tate section criterion,
vanishing of the rate at one prime implies vanishing at the other.
API for the outer part of the D1 bootstrap.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Local Studio CMP FIN ENV Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

abbrev Tier (A : Stage K) (p : ℕ) [Fact p.Prime] :=
  ENV.Staff (A.spools.warp p) Unit

abbrev stageDay (A : Stage K) {p : ℕ} [Fact p.Prime] (T : Tier A p) : Day K A.E :=
  ⟨p, A.spools.warp p, T⟩

structure Sail (A : Stage K) (S : Finset VPlace) {p : ℕ} [Fact p.Prime]
    (T : Tier A p) : Prop where
  safe : Armor.Safe p S
  sound : Armor.Sound (Shader.square ℚ p 1) S
  kit : ∃ (k : BKF.Kit p Unit) (O : Coat (.ofKit k) T),
    k.Tate ∧ O.Crew (Shader.square ℚ p 1) S

/-- Tate criterion conclusion; use with rate as in FIN Criteria.Tate. -/
def Reading (A : Stage K) (S : Finset VPlace) (J : Finset ℕ) {p : ℕ} [Fact p.Prime]
    (T : Tier A p) (r : ℝ) : Prop :=
  ∀ᶠ b in boards, ∀ᶠ D in atTop,
    ∀ w ∈ S, w ≠ arch →
      ∀ᶠ t in atTop, ∀ᶠ t' in atTop, ∀ le : t ≤ t',
        Rack.Detect (Bench.rack ⟨⟨J,S,b,D⟩,T⟩ w t t' le) p r

variable (K) in
def RibbonAPI : Prop :=
  ∀ {A : Stage K}, A.Primed → Armor.Strong A → (∀ U, (A.F U).Chord) →
    ∀ {S : Finset VPlace} {J : Finset ℕ} {y : ℕ}, J.card = 4 → y ∉ J →
    ∀ {Z : Zoom A.E}
      {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime] {T : Tier A p} {T' : Tier A p'},
      Twinned Z ⟨A.P,A.b⟩ (stageDay A T) (stageDay A T') S y →
      Sail A S T → Sail A S T' →
      ∀ {r r'}, Reading A S J T r → Reading A S J T' r' → (r = 0 ↔ r' = 0)

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
