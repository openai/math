module

public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Pantry
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandDefs
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ArcRYRibbon
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Plain
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
XP Era width geometry at a static palette and an exposure donor (both
the short unary and the clearing joint palette). Assume log lengths are
in the absolute range with 1 unit headroom.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel

open LatticeModifications Supply FieldSetup Filigree Moray

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    {p : Nat.Primes}

structure Sky (g : Config F) (p : Nat.Primes) (c : g.clock.Color) : Prop where
  top : g.d.Range g.clock (Real.log p - 1) c
  rat : g.clock.RatLen c

variable {c : g.clock.Color}

lemma Sky.range (h : Sky g p c) : g.d.Range g.clock (Real.log p) c :=
  h.top.mono (sub_le_self _ zero_le_one)

lemma Sky.of_short (good : p ∉ g.S₀)
    (h : g.d.Short g.clock c) (hr : g.clock.RatLen c) : Sky g p c := by
  refine ⟨h.range.mono ?_,hr⟩
  have m : (6:ℝ) ≤ p.val := by exact_mod_cast Nat.succ_le_of_lt (g.good good).large
  have x : (3:ℝ) ≤ Real.log ((p.val:ℝ) ^ 2) := by
    apply (Real.exp_le_exp).mp
    rw [Real.exp_log (by positivity), show (3:ℝ) = (↑(3:ℕ):ℝ) * 1 by norm_num,
      Real.exp_nat_mul]
    calc
      _ ≤ (3:ℝ) ^ (3:ℕ) := by gcongr; exact Real.exp_one_lt_d9.le.trans (by norm_num)
      _ ≤ 6 ^ (2:ℕ) := by norm_num
      _ ≤ _ := by gcongr
  rw [Real.log_pow] at x
  norm_num at x
  linarith

abbrev belt {α : Type} (X : Col → α) (B : Face) : Set α := X '' B

variable (l : g.setup.Scope p) {X : Col → g.clock.Color} {B : Face}

lemma pinned (X : Col → g.clock.Color) (j) :
    Pinned (g.arcRise l) (g.plainLag l 0 X) j := by
  change (⟨_,g.tags p (g.d.highFold 0).turn⟩ : l.Quake) = ⟨_,fun _ => Coil.beta p⟩
  apply congrArg (Scope.Quake.mk _)
  funext i
  rcases i with (i|i)|i
  · exact Tag.F_zero _
  · exact Tag.F_zero _
  · exact Fin.elim0 i

lemma fits (sky : ∀ a ∈ B, Sky g p (X a)) :
    (g.plainLag l 0 X).Fits B :=
  Config.plain_fits (g.tags_standard l _ _) (fun a ha => (sky a ha).range)

/-- Same compact belt and terrain gathering every slot. -/
lemma cove (sky : ∀ a ∈ B, Sky g p (X a)) {G : Face} {j}
    (sub : G ⊆ B) (slot : G.slots = {j}) :
    Cove (g.arcRise l) (belt X B) (g.plainLag l 0 X) G j where
  fits := (fits l sky).mono sub
  slots := slot
  pins := pinned ..
  belt := by
    refine ⟨((B.finite_toSet).image _).isCompact, ?_⟩
    rintro _ ⟨a,ha,rfl⟩
    exact (fits l sky).legal.chamber a ha
  colors _ ha := ⟨_,sub ha,rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel
