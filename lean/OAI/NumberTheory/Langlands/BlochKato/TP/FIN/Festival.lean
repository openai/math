module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Criteria
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Aglow
public import OAI.NumberTheory.Langlands.BlochKato.TP.Illustrated
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Ready
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Kit.Wing.WingInk

/-!
# FIN result at a seated kit

This interface collects assumptions also used across sub-blocks of the
proof. Crown instantiates, varying e.g. J as needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio CMP Local ENV BKF

section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

structure Festival (A : Stage K) (p : ℕ) [Fact p.Prime]
    (I : Type) [Fintype I] [DecidableEq I] where
  S : Finset VPlace
  v : ↥S
  J : Finset ℕ
  h : ℝ
  B : Album A.nominal
  witness : Affix A.F B
  kit : Kit p I
  wing : kit.Wing
  ρ : AbsGal ℚ →* Matrix I I ℤ_[p]
  g : Gleam p (A.spools.warp p) (tack K)
  tier : ENV.Staff (A.spools.warp p) I
  coat : Coat (Shader.ofKit kit) tier

namespace Festival

variable {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  (F : Festival A p I)

abbrev ink := F.wing.ink F.ρ

structure Conclusions : Prop where
  vTest : F.B.Lit → ∀ r, F.ink.Seed arch r →
    Criteria.V A p F.B F.ink F.tier F.S F.h F.J F.v r
  detect : F.kit.Tate → Criteria.Tate A p F.B F.ink F.tier F.S F.h F.J F.v


variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]

structure Hyp : Prop where
  ready : A.Ready
  chord (U) : (A.F U).Chord
  strong : Armor.Strong A
  checked : F.B.Checked A.b
  illustrated : F.witness.Illustrated

  scene : Scene F.S F.h
  v_p : F.v.val = (rat p).toPlace
  card : F.J.card = 4
  width : ∀ x ∈ F.J, A.b x = 1

  safe : Armor.Safe p F.S
  sound : Armor.Sound F.ρ F.S
  wing : F.wing.Sound.{0}
  res : ∀ u, F.ρ ((base p).galMap u) = F.kit.ρ u
  ink : F.ink.Good F.S F.v
  vicinal : F.g.Vicinal
  det : Aglow.Detect A F.g
  horiz : Aglow.Horizontal A F.g
  seated : F.coat.Seated F.ρ F.S F.g
  warren : F.coat.Warren F.ρ F.S F.g F.wing

end Festival
end

def CriteriaAPI (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  [Stabilizers K] [SecondCountableTopology K] [HasContact K] : Prop :=
  ∀ {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    (F : Festival A p I), F.Hyp → F.Conclusions

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
