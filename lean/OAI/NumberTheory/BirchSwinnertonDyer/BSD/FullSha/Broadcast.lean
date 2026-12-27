module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MarkerPlay

/-!
# Properties of an archimedean mask
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Obs P2 P2.H
open scoped SimpleScore

variable {A : Arith} {k : Knob} {s : Stage k} {Y : Type} [AddCommGroup Y] [BitSpace Y]

structure Broadcast (D : BitDeck A) (Z : A.C) (tick : ZMod s.r →+ Y)
    (W : SimpleScore (Cut (D.obj (Y × ZMod s.r)))) : Prop where
  rational : W.Rational
  nonneg : 0 ≤ W
  cap : W ≤ SimpleScore.const (3 * s.L)
  cost : W.cost ≤ s.P ^ (10 * k.a)
  signal : s.L ^ (-2 : ℝ) ≤ W.d₁ (D.spin s tick ▶ₐ W)
  bump (Γ : Type) [BitSpace Γ] :
    D.bump Z s Γ Y ▶ₐ W.cylR (D.mark Z (Cassette s Γ)) = W.cylR _
  absorb {α Γ : Type} [BitSpace α] [BitSpace Γ]
    (hl : Real.log (Nat.card Γ) ≤ (k.u : ℝ)^8 * Real.log s.P)
    {q : α → Γ} (hq : Slice q) (f : Γ → Y) :
    (D.shift Z (ZMod s.r) (f ∘ q) ▶ₐ (D.dab Z s q ⊠ₐ W)).d₁
      (D.dab Z s q ⊠ₐ W) ≤ s.L ^ (-30 : ℝ)

theorem Broadcast.absorb_label {D : BitDeck A} {Z : A.C} {tick : ZMod s.r →+ Y}
    {W : SimpleScore (Cut (D.obj (Y × ZMod s.r)))} (b : Broadcast D Z tick W)
    {Γ : Type} [BitSpace Γ] [AddCommGroup Γ]
    (hl : Real.log (Nat.card Γ) ≤ (k.u : ℝ)^8 * Real.log s.P)
    (q : (Fin s.m → ℤ) →+ Γ) (e : Fin s.m → ℤ) (f : Γ → Y) :
    (D.shift Z (ZMod s.r) (f ∘ Cassette.tag q e) ▶ₐ (D.label Z q e ⊠ₐ W)).d₁
      (D.label Z q e ⊠ₐ W) ≤ s.L ^ (-30 : ℝ) :=
  b.absorb hl (Cassette.slice_tag q e) f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
