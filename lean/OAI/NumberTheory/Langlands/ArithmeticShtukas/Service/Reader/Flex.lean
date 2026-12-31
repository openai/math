module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.WideFilm.Panel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Bonus
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WidthRatio
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.InStep

/-!
# Elastic moves; squares at timed readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {G : GGov g L}

open Vice

variable {s : Stage g.d.N} {Ang : Type} {P : Nat.Primes}

namespace Service.Reader

structure Flexible (Q : WideService g.setup L P)
    (v : Variable L G.script Multiplier)
    (R : Q.service.Reader (v.stock G) s Ang) (x : s.Packet) (Ω : UFrame Ang) : Prop where
  reel : Q.reel.Grows id
  stock : v.Grows Subtype.val
  step : R.InStep Q v x Ω

def Frames (Q : WideService g.setup L P)
    (v : Variable L G.script Multiplier)
    (R : Q.service.Reader (v.stock G) s Ang) (m : Seal.Mode) (x y : s.Packet)
    (Ω : UFrame Ang) : Prop :=
  ∀ {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V}
    {B : Book s Ang P J} {d e w W r},
    B.Time x Ω b d w → B.Time x Ω b e W → WidthRatio d e r →
    ∀ {p : Spark g} {A} {i : G.Pad U},
      p.Short → G.Works p A i →
      Q.reels.Panel (v.pair d e) m p.face A (Q.service.pages y p B)
        (wide w) (wide W) (R.close B b d w) (R.close B b e W) i

end Service.Reader

variable {m : Seal.Mode}
variable {I : Type} {U : UFrame I}

variable {p : Spark g} {A : Face}
variable {v : Variable L G.script Multiplier}

variable {Q : WideService g.setup L P}
variable {x y : s.Packet} {Ω : UFrame Ang}

variable {R : Q.service.Reader (v.stock G) s Ang}

lemma Service.Reader.Frames.final
    (f : R.Frames Q v m x y Ω)
    {d e : I → Multiplier} {r} (q : WidthRatio d e r) (ν : I → Multiplier)
    {i : G.Pad U}
    (hp : p.Short) (hi : G.Works p A i) :
    Q.reels.Panel (v.pair d e) m p.face A (Q.service.logPages Ang y p ν)
      (wide (width d ν)) (wide (width e ν))
      (R.finalMove x U Ω d ν) (R.finalMove x U Ω e ν) i :=
  f (timing _ _ _ _ _ _) (timing _ _ _ _ _ _) q hp hi

end OAI.NumberTheory.Langlands.ArithmeticShtukas
