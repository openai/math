module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Color
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Atlas


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P2 P2.Count P2.Primary Model

open _root_.CategoryTheory CategoryTheory Limits SharedCat Filter Real
open scoped ENNReal Classical

abbrev Plan (σ : Scale) (F : Level) :=
  H2.Atlas.{0} (CountCat σ) (fun v : FPlace F => F.mass (.finite v))

variable {σ : Scale} {F : Level}

/-- Place in the addressed sector. -/
def InPart (v : FPlace F) : Sector → Prop
  | .whole p => v.p = p
  | .single E w => ∃ h : E ≤ F, Level.below h (.finite v) = .finite w

def Belongs (w : AbsPlace) : Sector → Prop
  | .whole p => w.base = .finite (ratPlace p)
  | .single E v => w.res E = .finite v

/-- Tests on cost and reductions. In particular `le` is tested
throughout the interval, not just at its endpoint. -/
def tests (A : Plan σ F) (X : CountCat σ) : LocTests (A.gen.Cut X) where
  costLe U r := 0 ≤ r ∧ A.ht U ≤ ENNReal.ofReal r
  span a X Y Z := ∀ v, InPart v a → ∀ D : ℝ, 0 ≤ D →
    A.red v D X ≤ A.red v D Y ⊔ A.red v D Z
  le a d X Y := ∀ v, InPart v a → ∀ D : ℝ, 0 ≤ D → D ≤ d →
    A.red v D X ≤ A.red v D Y

def codim {C : Type*} [Category* C] [Abelian C] [Length C] {X : C} (Y : Subobject X) : ℝ :=
  len X - size Y

/-- Identity-through between widths. -/
def widen (F : Level) (c : Coords σ) (u w : ℝ) : wire F c u ⟶ wire F c w :=
  feed F u w 1

/-- A group of rows to test at a depth; source width not specified
(used with `OK`). -/
structure Sheet {σ : Scale} (c : Coords σ) where
  d : Coords σ
  w : ℝ
  M : Mat c d
  h : ℝ

def Sheet.OK {c : Coords σ} (T : Sheet c) (F : Level) (u : ℝ) : Prop :=
  u ≤ T.w ∧ Allowed σ F (T.w-u) T.M ∧ 0 ≤ T.h

/-- Criterion to deduce one row test from a finite family.
Each target row is a linear combination of source rows; coefficients
in the field, integral on the indicated sector, with a valuation
bonus from cells where source thickness is insufficient.
`B` specifies band only; thicknesses come from the tasks and
may include zero (no information). -/
def Derive (F : Level) (a : Route) (D : ℝ) (B : FreqBox) {c : Coords σ}
    {ι : Type*} [Fintype ι] (T : ι → Sheet c) (U : Sheet c) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in σ.f, ∀ j, ∃ z : ∀ i, (T i).d n → Qbar,
    (∀ k, U.M n j k = ∑ i, ∑ r, z i r * (T i).M n r k) ∧
    ∀ i r, z i r ∈ F.toIntermediateField ∧
      ∀ w : AbsPlace, Belongs w a.target →
        w.abs (z i r) ≤ 1 ∧ ((T i).h < U.h →
          w.abs (z i r) ≤ exp (-(σ.k n : ℝ) *
            (D / exp B.x + (U.h - (T i).h) * logPeriod a.prime + ε)))

/-- Local eval kernels (without axioms). -/
structure Lens (A : Plan σ F) where
  eval (v : FPlace F) (D : ℝ) (c : Coords σ) (u : ℝ) (B : FreqBox) (s : Shade F) :
    (A.loc v D).Cut (wire F c u)

/-- The pulled evaluation condition on a group of rows. -/
def Lens.row {A : Plan σ F} (L : Lens A)
    (v : FPlace F) (D u : ℝ) (B : FreqBox) (s : Shade F) {c : Coords σ}
    (T : Sheet c) : (A.loc v D).Cut (wire F c u) :=
  if h : 0 < T.h then
    (A.loc v D).pull (feed F u T.w T.M) (L.eval v D T.d T.w (B.resize T.h h) s)
  else ⊤

/-- Two different colors of one unramified level. -/
def Separate (p : Nat.Primes) (s t : Shade F) : Prop :=
  ∃ (E : Level) (he : E ≤ F), E.Unram p ∧ ∃ g k, g ≠ k ∧
    s = .ofTint (.single E g) he ∧ t = .ofTint (.single E k) he

/-- Active joint ranks test, used only within one log period. -/
def Independent {ι : Type*} (p : Nat.Primes) (I : Finset ι)
    (B : ι → FreqBox) (s : ι → Shade F) : Prop :=
  (∃ x, ∀ i ∈ I, (B i).band ⊆ Set.Ico x (x + logPeriod p)) ∧
    (I : Set ι).Pairwise (fun i j => Disjoint (B i).band (B j).band ∨
      Separate p (s i) (s j))

/-- The colors of the shade all address the target. -/
def Lands (a : Route) (s : Shade F) : Prop :=
  ∀ σ : GQ, F.res σ ∈ s.colors → σ ∈ a.group

lemma lands_tint (a : Route) (ok : a.tint.Good F) :
    Lands a (Shade.ofTint a.tint ok) := by
  intro σ
  rw [Shade.colors_ofTint,Tint.res_mem_fiber ok]
  cases a with
  | whole => exact fun _ => trivial
  | single E v g => exact fun h => congrArg (fun k => k • v) h

/-- Local slot interface. Row rule dominates crossing-free
matrix calculations at one shade. A separate clause gives
crossing on the evaluation kernels themselves. -/
structure Pane (A : Plan σ F) extends Lens A where
  through (v) {D} (hD : 0 ≤ D) {c d : Coords σ} {u w} (hu : 0 ≤ u) (hw : u ≤ w)
      {M : Mat c d} (hM : Allowed σ F (w - u) M) (B s) :
    eval v D c u B s ≤ (A.loc v D).pull (feed F u w M) (eval v D d w B s)
  through_widen (v) {D} (hD : 0 ≤ D) (c : Coords σ) {u w} (hu : 0 ≤ u) (hw : u ≤ w) (B s) :
    (A.loc v D).pull (widen F c u w) (eval v D c w B s) = eval v D c u B s
  anti (v) {D} (hD : 0 ≤ D) (c) {u} (hu : 0 ≤ u) {B C : FreqBox} (h : B ≤ C) (s) :
    eval v D c u C s ≤ eval v D c u B s
  le_single (v) {D} (hD : 0 ≤ D) (c) {u} (hu : 0 ≤ u) (B) (s : Shade F) {g} (hg : g ∈ s.colors) :
    eval v D c u B s ≤ eval v D c u B (.single F g)
  row_le {ι : Type} [Fintype ι] (v) {D} (hD : 0 ≤ D) (a : Route) (ok : a.tint.Good F)
      (s : Shade F) (lands : Lands a s) (hv : InPart v a.sec)
      {u} (hu : 0 ≤ u) (B) {c : Coords σ} (T : ι → Sheet c) (U : Sheet c)
      (hT : ∀ i, (T i).OK F u) (hU : U.OK F u) (test : Derive F a D B T U) :
    (⨅ i, toLens.row v D u B s (T i)) ≤
      toLens.row v D u B s U
  cross (v) {D} (hD : 0 ≤ D) (a : Route) (ok : a.tint.Good F) (hv : InPart v a.sec)
      (hr : a.Unram) (c) {u} (hu : 0 ≤ u) (i : ℤ) (B C : FreqBox)
      (band : (B.trans (i * logPeriod a.prime)).band = C.band)
      (lt : B.h < C.h) (dur : D ≤ B.crossDur a.prime C) :
    eval v D c u C (.ofTint (a.turn i) (a.turn_allowed ok i)) ≤
      eval v D c u B (.ofTint a.tint ok)
  joint (v) {D} (hD : 0 ≤ D) (c) {u} (hu : 0 ≤ u)
      {ι : Type} (I : Finset ι) (B : ι → FreqBox) (s : ι → Shade F)
      (sep : Independent v.p I B s) (act : ∀ i ∈ I, (B i).Active v.p u) :
    codim (⨅ i ∈ I, eval v D c u (B i) (s i)) = D * ∑ i ∈ I, (s i).units c * (B i).μ

/-- Generic slot data in an atlas. -/
structure Ship (A : Plan σ F) where
  lenPres : A.gen.inc.LenPres
  [lim : PreservesFiniteLimits A.gen.inc]
  [colim : PreservesFiniteColimits A.gen.inc]
  ker (c : Coords σ) (u : ℝ) (B : FreqBox) (s : Shade F) :
    A.gen.Cut (wire F c u)

@[instance_reducible] def Ship.world {A : Plan σ F} (S : Ship A) : World σ F where
  C := A.gen.C
  inc := A.gen.inc
  lim := S.lim
  colim := S.colim
  lenPres := S.lenPres
  box c u B g := S.ker c u B (.single F g)
  loc c u := tests A (wire F c u)

/-- Slot result, with local tests, eval kernels and losses.
We bundle to keep dependence on S2 proofs small. -/
structure Fleet (A : Plan σ F) (t : Tariff) extends Pane A, Ship A where
  good : toShip.world.Good
  ker_eq (c) {u} (hu : 0 ≤ u) (B s) :
    ker c u B s = ⨅ g ∈ s.colors, toShip.world.box c u B g
  finite (c) {u} (hu : 0 ≤ u) (B s) : A.ht (ker c u B s) ≠ ⊤
  cost (c) {u} (B : FreqBox) (h : B.μ ≤ u) (s : Shade F) {H} (hH : Generators s.K H) :
    (A.ht (ker c u B s)).toReal ≤ t.price s H B (s.units c) u
  red_le (v) {D} (hD : 0 ≤ D) (c) {u} (hu : 0 ≤ u) (B s) :
    A.red v D (ker c u B s) ≤ eval v D c u B s
  red_eq (v) {D} (hD : 0 ≤ D) (c) {u} (B : FreqBox) (h : B.Active v.p u) (s) :
    A.red v D (ker c u B s) = eval v D c u B s
  codim_ker (c) {u} (B : FreqBox) (h : B.μ ≤ u) (s) :
    codim (ker c u B s) = s.units c * B.μ
  deficit (c) {u} (B : FreqBox) (h : B.μ ≤ u) (s : Shade F)
      {H} (hH : Generators s.K H)
      (T : Finset (FPlace F)) (D : FPlace F → ℝ) (hD : 0 ≤ D) :
    ∑ v ∈ T, F.mass (.finite v) * (D v * (s.units c * B.μ) - codim (eval v (D v) c u B s)) ≤
      t.price s H B (s.units c) u
  period (c) (hc : cap F c = 1) {u} (hu : 0 ≤ u) :
    Period t.r (Set.Iic F) u (toShip.world.loc c u) (toShip.world.cut c u) true

namespace Fleet
variable {A : Plan σ F} {t : Tariff} (S : Fleet A t)

-- Definitional equality of `S.world.C` with `A.gen.C` is by design.
abbrev world := S.toShip.world

lemma ker_ofTint (c) {u} (hu : 0 ≤ u) (B) (a : Tint) (ok : a.Good F) :
    S.ker c u B (.ofTint a ok) = S.world.dye c u B a := by
  rw [S.ker_eq c hu, Shade.colors_ofTint]
  rfl
end Fleet

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot
