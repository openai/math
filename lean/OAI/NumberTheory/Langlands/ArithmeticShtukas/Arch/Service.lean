module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Tune
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Chorus
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ScanLaw

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open DG LatticeModifications Emission PIT Supply Filter
open scoped Ac

/-! Warm PEG speech through motion. API. -/

open _root_.CategoryTheory

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I}

/-- Service for bare warm W in any station. -/
structure Service (x : Years K S) (U : UFrame I) (c : Seal.Mode)
    (p : x.Buttons) (s : ℕ → ℕ) (F : Face) (m : S.Records) : Prop where
  unit : chant x U c F m (Rest x) = 𝟙 _
  sum {a b d : Note x} (eq : ∀ i, d.voice i = a.voice i + b.voice i) :
    chant x U c F m d = chant x U c F m a + chant x U c F m b
  seq {a b d : Note x} (eq : ∀ i, d.voice i = a.voice i ≫ₐ b.voice i) :
    chant x U c F m d = chant x U c F m a ≫ chant x U c F m b
  incl {n r} : x.Incl U p s F m n r → Nonempty (InclPeg x U c F m n)
  change {n r} (h : x.Incl U p s F m n r) (peg : InclPeg x U c F m n) (a : Note x) :
    ((bareDepot K c).incl U x F m n).h.map (chant x U c F m a) ≫ peg.iso.hom =
      peg.iso.hom ≫ chant x U c F n a
  sample {L : Type} {D : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
    {π : (D.bind Z).Reindex U} :
    x.Choir π p s F m → Nonempty (SamplePeg x π c F m)
  air {J : Type} {T : Theme J} {V : UFrame J} {y : Years K T}
    {b : U.Branch V} {k : Shift x b y} {q : y.Buttons} {n r} :
    k.Air p q s F m n r → Nonempty (AirPeg k c F m n)
  chain {J L : Type} {T : Theme J} {V : UFrame J} {y : Years K T}
    {b : U.Branch V} {k : Shift x b y} {q : y.Buttons}
    {D : UFrame L} {R : Theme L} {z : Years K R} {t : z.Buttons}
    {d : V.Branch D} {l : Shift y d z} {j : Shift x (b.trans d) z} {n o a a' r} :
    k.Chains l j →
    k.Air p q s F m n a → l.Air q t s F n o a' → j.Air p t s F m o r →
    ∀ (xy : AirPeg k c F m n) (yz : AirPeg l c F n o) (xz : AirPeg j c F m o),
    ∃ e : (((bareDepot K c).emit k F m n).h ⋙ ((bareDepot K c).emit l F n o).h) ≅
        ((bareDepot K c).emit j F m o).h,
      e.hom.app (W x U c F m) ≫ xz.iso.hom =
        ((bareDepot K c).emit l F n o).h.map xy.iso.hom ≫ yz.iso.hom

class ServiceAPI : Prop where
  works {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} (c : Seal.Mode) {p : x.Buttons} {s F m} :
    x.Grown U p s F m → Service x U c p s F m

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch
