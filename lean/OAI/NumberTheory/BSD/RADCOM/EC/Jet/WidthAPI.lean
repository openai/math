module
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Basic
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Bpf
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Defs

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open CategoryTheory AG

class WidthKernel : Prop where
  /-- Koszul surjectivity in the acyclic range. No positivity on L,M required. -/
  bpf {E : Curve} {A : Type} [CommRing A] [E.Smooth A]
    {I : OptI A} {ι : Type} {c : ι → Color} {s : Finset ι}
    {T L M : HMat ι}
    (hT : T.Standard I.isSome c) (hL : L.Standard I.isSome c) (hM : M.Standard I.isSome c)
    (hTs : T.On s) (hLs : L.On s) (hMs : M.On s) (hpos : (T-L-M).PosDefOn s)
    {u v x : (E.powX A c).Fn}
    (hu : u ∈ (E.width I c L).sects) (hv : v ∈ (E.width I c M).sects)
    (hb : Bpf u v) (hx : x ∈ (E.width I c T).sects) :
    ∃ a ∈ (E.width I c (T-L)).sects, ∃ b ∈ (E.width I c (T-M)).sects, x = u*a + v*b

  /-- Triangle through two independent coordinate walls. -/
  triangle {E : Curve} {A : Type} [CommRing A] [IsLocalRing A] [E.Smooth A]
    {I : OptI A} {ι : Type} {c : ι → Color} {s : Finset ι}
    {T L M : HMat ι}
    (hT : T.Standard I.isSome c) (hL : L.Standard I.isSome c) (hM : M.Standard I.isSome c)
    (hTs : T.On s) (hLs : L.On s) (hMs : M.On s) (hpos : (T-L-M).PosDefOn s)
    (hL0 : 0 ≤ L) (hM0 : 0 ≤ M)
    {u v x : (E.powX A c).Fn}
    (hu : u ∈ (E.width I c L).sects) (hv : v ∈ (E.width I c M).sects)
    (hx : x ∈ (E.width I c T).sects)
    {d : Color} {i j : ι} (hij : i ≠ j) (his : i ∈ s) (hjs : j ∈ s)
    (hi : c i = d) (hj : c j = d)
    {P Q : (d.curve E).Proj A} {r t k : ℕ} (hk : r+t ≤ k)
    (hur : Associated u ((E.axisAt A d c i).comap ((d.curve E).zAt P) ^ r))
    (hvt : Associated v ((E.axisAt A d c j).comap ((d.curve E).zAt Q) ^ t))
    (hxk : (E.axisAt A d c i + E.axisAt A d c j).comap ((d.curve E).zAt (P+Q)) ^ k ∣ x) :
    ∃ a ∈ (E.width I c (T-L)).sects, ∃ b ∈ (E.width I c (T-M)).sects, x = u*a + v*b

end OAI.NumberTheory.BSD.RADCOM.Curve
