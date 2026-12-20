module

public import OAI.NumberTheory.BSD.C13.Conserve.Tiles
public import OAI.NumberTheory.BSD.C12.Test.Degree
public import OAI.NumberTheory.BSD.C12.BLex.Width
public import OAI.NumberTheory.BSD.C12.BLex.Linear
public import OAI.NumberTheory.BSD.C06.LexCut.RWidth
public import OAI.NumberTheory.BSD.Cat.Qlen
public import OAI.NumberTheory.BSD.C03.Slope.Conv

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)
open Filter Topology
open scoped Quaternion

namespace OAI.NumberTheory.BSD.C13
open AG EP

section

variable {E : Geo} {J : Scope} {A : AC} {S : Split J}
  {F : BLex (widthChart E J) A} {ι : Type}

namespace Inlay

variable {T : Tiles} {L : Light S F}
variable (I : Inlay T L)

/-- Masked packet rank. -/
def maskRank (X : F.gen.Cut) (n : ℕ) (i : T.α n) (W : Width) : ℝ :=
  HeckeWeil.AR.qlen (((I.mask n i).comap X).eval W)

variable [A.Tensor] (P : Probes E A.N)

/-- Quaternionic rank pairing of the masked packet. -/
def maskPair (X : F.gen.Cut) (n : ℕ) (i : T.α n) (W : Width) : QPair :=
  P.gen.H F.gen W - P.gen.H ((I.mask n i).comap X).sub W

/-- Mask stability and calibration for a packet on diagonal marker widths. -/
structure Admissible (d : Pairs S ι) (a c : ι → ℚ) (X : F.RCut) : Prop where
  stable : I.Stable X.toCut
  rank (j : ι) (n : ℕ) (i : T.α n) :
    let r := I.maskRank X.toCut n i
    let W := d.center a c 0
    r W = a j * (r (W + (d.y j).sq) - r W) + c j * (r (W + (d.z j).sq) - r W)
  residual (j : ι) :
    Tendsto
      (fun n => ∑ i, (I.maskPair P X.toCut n i (d.center a c 0)).diag
        ((d.y j).qrow - T.rep n i • (d.z j).qrow))
      atTop (𝓝 0)

end Inlay

/-- Ambient calibration of reference axes.
The common diagonal score `r` can be the ambient rank. -/
structure Light.Anchored [A.Tensor] (L : Light S F) (P : Probes E A.N)
    (d : Pairs S ι) (W : Width) : Prop where
  lam_eq : d.lam = L.lamp.lam
  mem (j : ι) : d.mu j ∈ L.lamp.refs
  calib (j : ι) (b : Fin 4) :
    ∃ m ∈ L.lamp.refs, L.lamp.mark m = b ∧
      ∃ r : ℝ, (P.dH F W).entry m (d.mu j) = r • qb b ∧
        (P.dH F W).entry m m = r ∧ (P.dH F W).entry (d.mu j) (d.mu j) = r

end

open scoped ComplexOrder in
class ConserveAPI : Prop where
  conserved
    {E : Geo} {J : Scope} {A : AC} [A.Tensor] [A.Tilted] [A.Ntensor]
    {S : Split J} {F : BLex (widthChart E J) A}
    {k : A.KLin Kalg} {L : Light S F} {T : Tiles} {I : Inlay T L}
    {P : Probes E A.N} {ι : Type} {d : Pairs S ι} {a c : ι → ℚ}
    {X : F.RCut} {B : Width}
    (adm : I.Admissible P d a c X)
    (hp : P.Good k.N)
    (lin : F.IsLinear k)
    (good : ∀ W, S.pos W → F.Good W)
    (anch : L.Anchored P d (d.center a c 0))
    (pos : S.Positive (d.coef a c))
    (base : GoodWidthIn S.m B) (nn : 0 ≤ B)
    (tail : S.inTail B (d.center a c 0))
    (flat : ∀ W, S.inTail B W → X.Good W)
    (mass : d.Conserved a c (fun W => (F.eval W).mass))
    (bound : ∃ M, ∀ t, (F.eval (d.center a c t)).call 0 ≤ M) :
    d.Conserved a c X.degree

namespace Inlay.Admissible
export ConserveAPI (conserved)
end Inlay.Admissible

end OAI.NumberTheory.BSD.C13
