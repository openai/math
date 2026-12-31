module

public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Ignition
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Bill
public import OAI.NumberTheory.Langlands.PinAPI
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Kindle API

Cartridge and pin alignment on a compact tape at Artin Lie quotient.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open ArithmeticIntersections FundamentalCurve Tower ID

structure Kindle {B : Base} [B.Valid] (T : Tower B) (q : LieQuotient T.K)
    (w : ℝ) {μ : Type} (a : μ → ℝ)
    (t : Tape B.P 0.54) (l : t.Label q.G) (c : Cartridge μ (t.T w).Cut) : Prop where
  mult : t.mult = 1
  uses : t.uses = Set.univ
  isTape : (Level.lie q).IsTape l
  pristine : Pristine c (t.T w).Clear
  tells : c.Tells UFrame.omega.ultra w a (breadth 0 a)⁻¹
  tellsAt (f : Profile q.G) :
    c.TellsAt UFrame.omega.ultra w a (breadth 0 a)⁻¹ (l.kernel w f) f.mass

class KindleAPI : Prop where
  exists_kindle {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]
    [SecondCountableTopology T.K] (F : GField)
    {μ : Type} [Finite μ] [Nonempty μ] {w : ℝ} {a : μ → ℝ}
    (hw : 0 < w) (ha : ∀ i, 0 < a i) (rat : ∀ i, ∃ x : ℚ, (x : ℝ) = a i) :
    let q := LieQuotient.artin T.K F
    ∃ t l c, Kindle T q w a t l c ∧
      ∀ p : Pin, 0 < p → p.Through F → (c.pin p).ge 1 = kPin q l w p

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
