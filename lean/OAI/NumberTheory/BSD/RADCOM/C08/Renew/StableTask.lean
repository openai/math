module

public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Event
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Ready

public section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}

structure CutSystem (F : PhaseRF W S G) (C : W.C.Ob) (h : ℝ)
    (Y : Z G → W.G.Cut) (U : Box → ℝ → W.G.Cut) : Prop where
  coeff : W.Neutral C
  reg (z) : W.Reg C (Y z)
  len_Y (z) : len (Y z) = h
  stable (B) : ((F.fam.right C).slot B).Stable S (U B)
  len_U (B w) : len (U B w) = W.r (F.fam.S B w) * h
  res {A B} (hA : A ≤ B) (w) :
    (W.η.arr ((F.fam.right C).res B A w)).map (U B w) = U A w
  cross {p : Nat.Primes} (hp : p ∈ S) {d : ℝ} (hd : 0 ≤ d)
    {B A : Box} (ha : Box.Cross p d B A) (w) :
    ((F.fam.right C).cross p d B A w).map
      ((W.place p).spec d (F.fam.S B w * C) (U B w)) =
      (W.place p).spec d (F.fam.S A w * C) (U A w)
  leak (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {B : Box} {P : Profile G} {z}, P ≤ B.profile → P.ThinAt z δ → ∀ w,
      gap (U B w)
        (F.slotKer B w P * (W.η.ob C).full ⊔ (W.η.ob (F.fam.S B w)).full * Y z)
        ≤ ε * (F.fam.ρ * P.mass)

class StableRankTheory : Prop where
  le [EvalTheory] {W : Coh} [W.Here] [W.Scaled] [W.TorComplete]
    {S : GoodSet} {G : QGroup} {R : Rotation (W.evalBase S) G}
    {F : PhaseRF W S G} (hr : F.Ready R)
    {C h Y U} (hc : CutSystem F C h Y U) {B x} (hx : F.Stable B x) (w) :
    len (x w) * h ≤ len (U B w ⊓ x w * (W.η.ob C).full)

end OAI.NumberTheory.BSD.RADCOM.Renew
