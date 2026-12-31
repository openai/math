module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Trio
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Venue

/-!
# Policy at actual measurements

* Whole shoot: actual station over all years.
  Approved docket at tempos rolled from entry,
  then hybrid and final tempos.
* Still: one sample (last row station).
  Canonical single card desk (Film.pad).
  Exactly row clipping of final station in whole shoot.

Each on full palette. (A desk is each stock even
without face chosen; we use full-face visibility.)
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Rush Filter Topology

variable {E : Type} [Field E] [NumberField E] {L : Ac.{0}} [Tensor L]
variable {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
variable {I J : Type} {U : UFrame I}
variable {S : Script}

variable (q : Film l L S)

/-- Whole-shoot desk policy: exposed years, accelerated years,
hybrid of those. -/
def shootRoll (V : UFrame J) (t : Tempo (Rush.stage V)) (F : Face) (T : J → Terrain l y) :=
  trio (q.finalPatch T) t (finalTempo V) F

/-- At a still: approval of the canonical desk (We don't
use any extensions here.) -/
def Still (F : Face) (r : Terrain l y) :=
  (q.patch (fun _ => r)).OK {(q.pad F r).card} (q.pad F r).data

variable [Serre.Available.{0}]

/-- Basic station validity: ages on desks and at stills;
approval & sampling eligibility at final desk. -/
structure Shooting (V : UFrame J) (t : Tempo (Rush.stage V))
    (d : q.Dials) (s : ℕ → ℕ) (F : Face) (T : J → Terrain l y) (W : J → ℝ) : Prop where
  desks : ValidRoll (shootRoll q V t F T) (q.finalYears W) (d.finalButtons W) s F
  last : Board (shootRoll q V t F T) (q.finalPad V F T)
  still : ∀ᶠ j in V.f, Still q F (T j) ∧
    (q.years _).Age Rush.frame (d.buttons (fun _ => W j)) s
      {(q.pad F (T j)).card} F (q.pad F (T j)).data
  samples : (q.finalYears W).Choir (W := V) (Z := fun _ => Rush.frame) (.id _)
      (d.finalButtons W) s F (q.finalPad V F T).data

/-- The sample arrow to the catalog of stills.
Eligibility: above. -/
abbrev prints (D : Depot L) (V : UFrame J) (F : Face) (T : J → Terrain l y) (W : J → ℝ) :
    (D.hub (q.finalYears W) F (q.finalPad V F T)).C ⟶
      (q.collection D V F F T W).book.C :=
  D.scan (W := V) (Z := fun _ => Rush.frame) (q.finalYears W) (.id _) F _

variable {R : Theme I} {x : Years L R} {V : UFrame J} {b : U.Branch (Rush.stage V)}

/-- Authentic projection into a book of stills.
* Specializes coefficients via an emission.
* Accelerates by deck-to-deck inclusion.
* Then samples.

Components: exposure `D.emit`, acceleration `a`, sampling `prints`. -/
structure Projects (D : Depot L) (e : x.Buttons) (d : q.Dials)
    (s : ℕ → ℕ) (F : Face) (T : J → Terrain l y) (W : J → ℝ)
    (k : Shift x b (q.finalYears W)) (i : R.Pad U)
    (f : (D.hub x F i).C ⟶ (q.collection D V F F T W).book.C) (r : ℝ) : Prop where
  shooting : Shooting q V (i.tempo.roll b) d s F T W
  path :
    ∃ m,
      Board (shootRoll q V (i.tempo.roll b) F T) (i.roll b m) ∧
      k.Air e (d.finalButtons W) s F i.data m r ∧
      ∃ a, Via D (q.finalYears W) (shootRoll q V (i.tempo.roll b) F T) F
          (i.roll b m) (q.finalPad V F T) a ∧
        f = (D.emit k F i.data m ≫ a) ≫ prints q D V F T W

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
