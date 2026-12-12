module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LogSym
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.BinaryBounds
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Algebra

/-!
# Cost estimates with split bundle
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds

open OAI.NumberTheory.Transcendence Matrix Coefficients

variable {r : ThermalInput} {s t : GrowthTerm}

open Polynomial LogLattice

variable {A ι n : Type} [CommRing A] [HeightBound A] [Finite ι] [DecidableEq n] [Fintype n]

instance : HeightBound (SplitBundle A ι n) :=
  .map fun K => (K.δ, K.S, K.T, K.num, K.Q)

namespace WithinBound

variable {K : SplitBundle A ι n}

lemma rack {a b c d e : GrowthTerm} (hδ : WithinBound r K.δ a) (hS : WithinBound r K.S b)
    (hT : WithinBound r K.T c) (hn : WithinBound r K.num d) (hQ : WithinBound r K.Q e) :
    WithinBound r K (a.join (b.join (c.join (d.join e)))) :=
  hδ.pair (hS.pair (hT.pair (hn.pair hQ)))

lemma rackδ (h : WithinBound r K t) : WithinBound r K.δ t := h.1
lemma rackS (h : WithinBound r K t) : WithinBound r K.S t := h.2.1
lemma rackT (h : WithinBound r K t) : WithinBound r K.T t := h.2.2.1
lemma rackNum (h : WithinBound r K t) : WithinBound r K.num t := h.2.2.2.1
lemma rackQ (h : WithinBound r K t) : WithinBound r K.Q t := h.2.2.2.2

variable [Algebra ℚ A] [BoundedScalars A]

variable [BoundedArithmetic A] {k : ℕ}

lemma logSymBound :
    BoundExists fun q => ∀ {r} {k : ℕ} {x : SplitBundle A ι (Fin 2)},
      WithinBound r k s → WithinBound r x t → WithinBound r (x.sym k) q := by
  start_ticket
  intro r k x hk hx
  exact WithinBound.rack (hk.binaryGrade hx.rackδ) (hk.binaryGL hx.rackS) (hk.binaryGL hx.rackT)
    (.pi fun _ => hk.binaryTangent (hx.rackNum.ap _)) (hk.binaryForm hx.rackQ)

lemma logSym {x : SplitBundle A ι (Fin 2)} (hk : WithinBound r k s) (hx : WithinBound r x t) :
    WithinBound r (x.sym k) ((logSymBound (A := A) (ι := ι) (s := s) (t := t)).bill) :=
  logSymBound.pay hk hx

end WithinBound

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds
