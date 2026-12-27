module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PencilDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Filter
open scoped PowerSeries

/-- Coefficients in F. -/
def SeriesAtLevel (s : Qbar⟦X⟧) (F : Level) : Prop :=
  ∀ n, PowerSeries.coeff n s ∈ F.toIntermediateField

/-- Exponential coefficient growth with a finite set of bad places. -/
def SeriesGrowth (s : Qbar⟦X⟧) : Prop :=
  ∃ p : Pole, p.IsPin ∧ 0 ≤ p ∧
    ∀ (v : AbsPlace) (n : ℕ), v.abs (PowerSeries.coeff n s) ≤ Real.exp ((n+1) * p (.inl v))

namespace Pencil

/-- The multiplication table descends to the given level. -/
def AtLevel (P : Pencil) (F : Level) : Prop :=
  ∀ g h m, P.table g h m ∈ F.toIntermediateField

/-- All chosen Taylor data at x descend to the given level. -/
structure GoodPoint (P : Pencil) (x : P.Point) (F : Level) : Prop where
  tX : SeriesAtLevel (P.tX x) F
  tY : SeriesAtLevel (P.tY x) F
  tGen : ∀ g, SeriesAtLevel (P.tGen x g) F

/-- Our choices of formal parameters/frames are arithmetically tame. -/
class IsArith (P : Pencil) : Prop where
  goodPoint (x : P.Point) : ∃ F, P.GoodPoint x F
  growth_tX (x : P.Point) : SeriesGrowth (P.tX x)
  growth_tY (x : P.Point) : SeriesGrowth (P.tY x)
  growth_tGen (x : P.Point) (g : P.Gen) : SeriesGrowth (P.tGen x g)

end Pencil

/-- Primitives for the reference law. Invalid pin markers are interpreted by score zero. -/
inductive Marker {ι : Type} (P : ι → Pencil) where
  | pin (d : Pole)
  | jet (i : ι) (x : (P i).Point)

namespace Marker

variable {ι κ : Type} {P : ι → Pencil} {Q : κ → Pencil}

def Valid : Marker P → Prop
  | pin d => d.IsPin ∧ 0 < d
  | jet .. => True

def AtLevel (m : Marker P) (F : Level) : Prop :=
  match m with
  | pin d => d.IsPin ∧ 0 < d → d.AtLevel F
  | jet i x => (P i).GoodPoint x F

/-- Relabel along a pencil-preserving map of finite families. -/
def map (f : ι → κ) (h : ∀ i, P i = Q (f i)) : Marker P → Marker Q
  | pin d => pin d
  | jet i x => jet (f i) (h i ▸ x)

end Marker

variable {P : Pencil} {x : P.Point} {F L : Level}

theorem SeriesAtLevel.mono {s : Qbar⟦X⟧} (hs : SeriesAtLevel s F) (h : F ≤ L) :
    SeriesAtLevel s L :=
  fun n => h (hs n)

theorem eventually_finsupp_level {α : Type*} (s : α →₀ Qbar) :
    ∀ᶠ F : Level in atTop, ∀ a, s a ∈ F.toIntermediateField := by
  have : ∀ᶠ F : Level in atTop, ∀ a : s.support, s a ∈ F.toIntermediateField := by
    apply eventually_all.mpr
    intro a
    obtain ⟨F,hF⟩ := Level.exists_mem (s a)
    exact (eventually_ge_atTop F).mono (fun _ h => h hF)
  filter_upwards [this] with F h a
  by_cases ha : s a = 0
  · rw [ha]; exact zero_mem _
  · exact h ⟨a, Finsupp.mem_support_iff.mpr ha⟩

namespace Pencil

theorem AtLevel.mono (hs : P.AtLevel F) (h : F ≤ L) : P.AtLevel L :=
  fun _ _ _ => h (hs ..)

theorem eventually_atLevel (P : Pencil) : ∀ᶠ F in atTop, P.AtLevel F :=
  eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_finsupp_level _

theorem GoodPoint.mono (hx : P.GoodPoint x F) (h : F ≤ L) : P.GoodPoint x L :=
  ⟨hx.tX.mono h, hx.tY.mono h, fun g => (hx.tGen g).mono h⟩

theorem eventually_goodPoint (P : Pencil) [P.IsArith] (x : P.Point) :
    ∀ᶠ F in atTop, P.GoodPoint x F := by
  obtain ⟨F,h⟩ := IsArith.goodPoint x
  exact eventually_atTop.mpr ⟨F, fun _ => h.mono⟩

end Pencil

namespace SeriesAtLevel

variable {s t : Qbar⟦X⟧}

theorem zero : SeriesAtLevel 0 F := by simp [SeriesAtLevel]
theorem C {a : Qbar} (h : a ∈ F.toIntermediateField) :
    SeriesAtLevel (PowerSeries.C a) F := by
  intro n
  rw [PowerSeries.coeff_C]
  split <;> simp [h]
theorem one : SeriesAtLevel 1 F := by
  simpa using C (one_mem F.toIntermediateField)

theorem add (hs : SeriesAtLevel s F) (ht : SeriesAtLevel t F) :
    SeriesAtLevel (s + t) F := by
  intro n
  rw [map_add]
  exact add_mem (hs _) (ht _)

theorem sub (hs : SeriesAtLevel s F) (ht : SeriesAtLevel t F) :
    SeriesAtLevel (s - t) F := by
  intro n
  rw [map_sub]
  exact sub_mem (hs _) (ht _)

theorem mul (hs : SeriesAtLevel s F) (ht : SeriesAtLevel t F) :
    SeriesAtLevel (s * t) F := by
  intro n
  rw [PowerSeries.coeff_mul]
  exact sum_mem fun _ _ => mul_mem (hs _) (ht _)

theorem pow (hs : SeriesAtLevel s F) (n : ℕ) : SeriesAtLevel (s ^ n) F := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hs

end SeriesAtLevel

theorem Pencil.GoodPoint.term (hx : P.GoodPoint x F) (m : P.Mon) :
    SeriesAtLevel (P.term x m) F :=
  ((hx.tGen _).mul (hx.tX.pow _)).mul (hx.tY.pow _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
