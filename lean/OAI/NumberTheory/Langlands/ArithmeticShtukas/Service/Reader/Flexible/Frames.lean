module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Flex
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Open
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Horizontal
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
public import OAI.NumberTheory.Langlands.Price.InitialAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.WidthRatio.Stretch
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.WideFilm.PanelProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice.Book.Time.TimeWidth
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore

/-!
# Framing a flexible reader
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {G : GGov g L}
variable {m : Seal.Mode}
variable {v : Variable L G.script Multiplier}

variable {s : Stage g.d.N} {Ang : Type} {P : Nat.Primes}
variable {Q : WideService g.setup L P}
variable {x y : s.Packet} {Ω : UFrame Ang}

open Vice
variable {R : Q.service.Reader (v.stock G) s Ang}

open Rush

lemma Service.Reader.Flexible.frames
    [PairYears.HorizontalLaw] [Lab.BookLaw] [Price.InitialAPI]
    (f : R.Flexible Q v x Ω) (law : (bareDepot L m).Law)
    (o : R.Open x y Ω) : R.Frames Q v m x y Ω := by
  intro I J U V b B d e w W r t u h p A i hp hi
  have ha := hi.pal.1.trans hi.pal.2
  have shot := (o.finale t hp ha).shot p.nonempty hi
  have shot' := (o.finale u hp ha).shot p.nonempty hi
  have al := f.step (t.post (stageStep V)) (u.post (stageStep V)) h.le
  exact WideFilm.panel (P := v.pair d e) (q := Q.reels) (e := v.coupon d)
    ((t.widthRatio u h).stretches_real f.reel) shot shot'
    ((h.stretches f.stock).spans U) al law

end OAI.NumberTheory.Langlands.ArithmeticShtukas
