module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Wallet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.SelfRead
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Mask
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.SignalPair

/-!
# Cost criterion for a Mask
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

open Function Studio Scale Filter CX

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : Batch}


/-- Left teeth lie along a ray and right teeth along the joint sampling ray. -/
def Duo.Receives (c : Duo I K) {q : ℕ} [Fact q.Prime] {J : Type} [DecidableEq J]
    (r : Rotor K q J) (v : K) : Prop :=
  ∃ t : RowSeq I ℝ, ∀ᶠ n in uf.f,
    (∀ j : Duo.single c.a c.u n, rayL r n (t n j.1) (Duo.label c.a c.u j)) ∧
    (∀ j : Duo.single c.b c.u n, rayR r n (t n j.1) v (Duo.label c.b c.u j))

variable {R : Type} [Ring R] {F : Fabric R (HD I K)}

/-- Wallet prices needed from a mask for sampling.

For the cost of labels we put all critical-width chart configurations in scope,
and ask that the normalized label minus the compact sample is tiny. The normalizer
is free to be chosen by the mask, but must work for all matrix entries at once.
Real constants are cheap. `selfRead` reads in chart coordinates.
-/
structure Mask.Copper (m : Mask F) (p : Panel K) (w : Wallet F)
    (coef : Aqp I →+* F.Op F ∅ 0) : Prop where
  constant {d} : Pocket p d → ∀ x : ℝ, w.cheap d (F.selfRead (coef (Aqp.const I x)) d)
  loss {q : ℕ} [Fact q.Prime] {J : Type} [Fintype J] [DecidableEq J]
      (r : Rotor K q J) (v : K) (c : Duo I K) {d} :
    r.Sound → c.Receives r v → Pocket p d →
    (p.bed I).w d c.x = HP.width c.a.pole → (p.bed I).w d c.y = HP.width c.b.pole →
    ∃ normalizer : Aqp c.cells, ∀ j k : J, ∃ z : Aqp c.cells,
      (∀ᶠ n in uf.f, ∀ a, z.val n a = r.X (c.ζ a) j k) ∧
      w.tiny d (F.selfRead (m.map c (normalizer*z - Aqp.const c.cells (r.U v j k))) d)

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
