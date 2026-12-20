module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionDefs
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Renew
open OAI.NumberTheory.HeckeWeil.AR Sheet MeasureTheory

variable {W : Coh} {G : QGroup}

abbrev Hat (W : Coh) := W.C.Ob → W.G.Cut → W.G.Cut

/-- A slot with an induction operation for codes, satisfying rank,
degree, order, and metric laws. -/
structure Induces (Φ : CoreAction W G) (S : W.C.Ob) (ρ : ℝ) (P : Profile G) (hat : Hat W) :
    Prop where
  bundle : W.Bundle S
  pos : 0 < ρ
  rank : W.r S = ρ * P.mass
  clear {A X} (h : W.Clear A X) : hat A X = (W.η.ob S).full * X
  reg {A X} (h : Φ.Code A X) : W.Reg (S * A) (hat A X)
  length {A X} (h : Φ.Code A X) : len (hat A X) = W.r S * len X
  deg {A X} (h : Φ.Code A X) :
    W.deg (S * A) (hat A X) = len X * W.d S + W.deg A X * (ρ * P.comass)
  mono {A X Y} (hx : Φ.Code A X) (hy : Φ.Code A Y) :
    X ≤ Y → hat A X ≤ hat A Y
  inf {A X Y} (hx : Φ.Code A X) (hy : Φ.Code A Y) :
    hat A (X ⊓ Y) = hat A X ⊓ hat A Y
  sup {A X Y} (hx : Φ.Code A X) (hy : Φ.Code A Y) :
    hat A (X ⊔ Y) = hat A X ⊔ hat A Y
  dist_eq {A X Y} (hx : Φ.Code A X) (hy : Φ.Code A Y) :
    dist (hat A X) (hat A Y) = W.r S * dist X Y
  map {A X B f} (hx : Φ.Code A X) (hb : W.Neutral B) (hf : W.Integral A B f) :
    hat B (f.map X) = ((W.η.ob S).id * f).map (hat A X)
  right {A X B} (hx : Φ.Code A X) (hb : W.Neutral B) :
    hat (A * B) (X * (W.η.ob B).full) = hat A X * (W.η.ob B).full
  bound {A X D} (hx : Φ.Code A X) (hd : W.Bundle D) (he : W.η.ob D = W.η.ob A)
    (hreg : W.Reg (S * D) (hat A X))
    {g : Z G → ℝ} (hg : Continuous g)
    (h : ∀ z ∈ closure P.support,
      W.Reg D (Φ.tr A X z) ∧ W.deg D (Φ.tr A X z) ≤ g z) :
    W.deg (S * D) (hat A X) ≤ len X * W.d S + ρ * ∫ z, g z * P z ∂kappa G

end OAI.NumberTheory.BSD.RADCOM.Renew
