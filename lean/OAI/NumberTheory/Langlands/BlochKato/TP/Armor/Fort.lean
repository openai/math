module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Strong
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Gust
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Clips

/-!
# Extra wind ingredients for A2
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]

structure Fort (S : Stage K) : Prop extends Strong S where
  cycler (U) : Cycler (S.F U)

lemma clips_digit (S : Stage K) (p : ℕ) [Fact p.Prime] (m : ℕ) :
    Clips (p^m) (S.F (digit p m)) :=
  clips S.spools fun x => by rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

lemma clips_digits (S : Stage K) (p : ℕ) [Fact p.Prime] (m : ℕ) (ι : Type) [Finite ι] :
    Clips (p^m) (S.F (digits p m ι)) :=
  clips S.spools fun x => funext fun i => show p^m • x i = 0 by
    rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
