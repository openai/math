module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Still
public import OAI.NumberTheory.Langlands.UFrame.Branch.Far
import Mathlib.Analysis.SpecificLimits.Basic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Nub.DeepOver.Spring

/-!
# Weather of the vertical era frames

Allow even composite appointments going to a vertical frame first and
there taking a vertical reading. Record just what we need to authorize
the contacts: weather, angle booking and data like width growth.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open LatticeModifications Supply Rush Filter

variable {I J : Type} {U : UFrame I} {V : UFrame J}

section


variable {n : ℕ} {s : Stage n} {p : Nat.Primes}

/-- Eligibility data about a vertical booking (endpoint book and
widths). -/
structure Projects (y : s.Packet) (r : U.Branch V)
    (k : J → s.Packet → ℤ) (z : J → Cyc.Pt p) (W : J → ℝ) : Prop where
  sound : Nub.SoundOver r y k z
  far : r.Far W

variable {y : s.Packet} {r : U.Branch V} {k : J → s.Packet → ℤ} {z : J → Cyc.Pt p} {W : J → ℝ}

namespace Projects

lemma pre (h : Projects y r k z W) {N : Type} {Z : UFrame N} (a : Z.Branch U) :
    Projects y (a.trans r) k z W :=
  ⟨h.sound.pre a, h.far.pre a⟩

lemma active (h : Projects y r k z W) : (Screening.sweep r k z).Active U y :=
  Screening.sweep_active h.sound

lemma ci (h : Projects y r k z W) : V.CI :=
  ⟨⟨_, tendsto_nat_ceil_atTop.comp h.far.lim⟩⟩

end Projects

end

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    {p : Nat.Primes}
    (b : Spark g) (l : g.setup.Scope p)
    {s : Stage g.d.N}

abbrev program (y : s.Packet) (k : J → s.Packet → ℤ) (z : J → Cyc.Pt p) :=
  fun j => g.coast l y (k j) (z j) b.colors

lemma Projects.good {y : s.Packet} {r : U.Branch V} {k : J → s.Packet → ℤ} {z : J → Cyc.Pt p} {W}
    (h : Projects y r k z W) (hb : b.Short) (f : Face) (β) :
    GoodStage (fork r β) f (program b l y k z) :=
  h.sound.deep.goodStage l (breezy b hb f) _

/-- For a composite voyage: any end-station
deck of the smaller fork for the composite voyage can also be used
in the room on that last leg's fork. -/
lemma subfork {N : Type} {Z : UFrame N} (a : Z.Branch U) (r : U.Branch V) :
    fork (a.trans r) ⊤ ≤ fork r ⊤ := by
  intro t h
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨s, hs, e⟩ | e
  · exact .inl ⟨s.roll a, Tempo.Valid.play _ hs, e⟩
  · exact .inr e

end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
