module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Reading
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Defs

/-! # Primitive (integral-entry) matrix supply: input for 3.13 -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet Budget

structure Prim (W : Coh) (F : NF) extends
    W.Reading Mold.Basic (fun A => A.Prim F) where
  rational {X Y : Mold} {A : X.Mat Y} :
    A.Prim F → W.Rational (obj X) (obj Y) (map A)
  pole_le {X Y : Mold} {A : X.Mat Y} {h : ℝ} :
    A.Prim F → 0 ≤ h → Pays (h • Bill.atRP none) (entries A) →
    W.pole (obj X) (obj Y) (map A) ≤ h * W.r (obj X)

namespace Prim
variable {W : Coh} {F : NF} (P : W.Prim F) {p : Nat.Primes}

/-- A place reads calibration on integral-entry scalar sequences.
Does not require any particular weight. -/
def ScaleReads (v : Abs (some p)) (q : W.Place) : Prop :=
  ∀ ⦃t t' : ℝ⦄ ⦃z : ℕ → KB⦄, 0 < t → t < t' →
    (Mold.num z).Prim F → Low v (-t') (scalar z) →
    q.spec t (1 ⊞ 1) (P.map (Mold.num z)).graph =
      q.spec t (1 ⊞ 1) ((1 : W.G.Ob).inl 1).im

/-- Calibration at one sector (presented by an absolute value). -/
structure Calibrated (v : Abs (some p)) (q : W.Place) : Prop where
  reads : P.ScaleReads v q
  weight : q.weight = (v.restr F).weight

/-- At least one calibrated sector. -/
def Ready : Prop :=
  ∃ (p : Nat.Primes) (v : Abs (some p)) (q : W.Place), P.Calibrated v q

end Prim
end OAI.NumberTheory.BSD.RADCOM.Coh
