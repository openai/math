module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings.Brisk

/-!
# Winding the differential on the omission band

Given paired shores, the lanes at the finite band from depth zero
to the soundings. Their differential, when the blocks respect this
band.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings
open _root_.CategoryTheory CategoryTheory P2 Shore P3.Paired

variable {R : Realization} (s : Soundings) (X : Pair (Shore R) ℤ) (p : Nat.Primes)

abbrev bobbin (i : ℤ) :=
  ((X.R i).floorBand 0 p).B 0 (s.β p i)

open Log

def shelve {A : Type*} [Ring A] (f : Bool → Raw A) : BinSum (f true) (f false) where
  pt := Raw.sum f
  fst := Raw.sumProj f true
  snd := Raw.sumProj f false
  inl := Raw.sumIncl f true
  inr := Raw.sumIncl f false
  inl_fst := Raw.sumIncl_proj _
  inl_snd := Raw.sumIncl_proj_ne (by decide)
  inr_fst := Raw.sumIncl_proj_ne (by decide)
  inr_snd := Raw.sumIncl_proj _
  total := by simpa using Raw.sum_total f

abbrev bobbins : Sums (s.bobbin X p) :=
  fun i => shelve fun b => s.bobbin X p (if b then i-1 else i)

abbrev yarn (i : ℤ) := (rat R).obj (s.bobbin X p i)

abbrev skein : Sums (s.yarn X p) :=
  fun i => (s.bobbins X p i).image (rat R)

structure Runs : Prop where
  low (k i) : (X.blocks.get k i).Allows p 0 0
  high (k i) : (X.blocks.get k i).Allows p (s.β p i) (s.β p (k.dst i))

variable {s X p}

def Runs.wind (h : s.Runs X p) : Blocks (s.yarn X p) :=
  .of fun k i => ((X.blocks.get k i).band p).app (h.low k i) (h.high k i)

lemma Runs.wind_get (h : s.Runs X p) (k : Tag) (i : ℤ) :
    h.wind.get k i = ((X.blocks.get k i).band p).app (h.low k i) (h.high k i) :=
  Blocks.of_apply ..

lemma Brisk.runs (h : s.Brisk X) {S : Finset Nat.Primes}
    (e : Seas X S) (hp : p ∉ S) :
    s.Runs X p :=
  ⟨fun k i => e.get k i p hp, fun k i => by simpa using h.stream k i p 0 le_rfl⟩

open Wide Wide.Band.Hom

private lemma square {C : Type*} [Category C] [Preadditive C]
    {A B D E : Band C} {f : A ⟶ B} {g : B ⟶ E} {i : A ⟶ D} {j : D ⟶ E}
    {a b d e : ℝ}
    {f₀ : f.Allows 0 0} {g₀ : g.Allows 0 0} {i₀ : i.Allows 0 0} {j₀ : j.Allows 0 0}
    {f₁ : f.Allows a b} {g₁ : g.Allows b e} {i₁ : i.Allows a d} {j₁ : j.Allows d e}
    (h : f ≫ g + i ≫ j = 0) :
    f.app f₀ f₁ ≫ g.app g₀ g₁ + i.app i₀ i₁ ≫ j.app j₀ j₁ = 0 := by
  rw [app_app, app_app, ← app_add, Band.Hom.congr_app h, app_zero]

lemma Runs.wind_diff (h : s.Runs X p) : IsDiff h.wind := by
  have z := (X.map (finiteBand R p)).isDiff
  constructor <;> intro i <;> dsimp only [wind, Blocks.of] <;> refine square ?_
  · exact z.aa i
  · exact z.ab i
  · exact z.pa i
  · exact z.pb i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings
