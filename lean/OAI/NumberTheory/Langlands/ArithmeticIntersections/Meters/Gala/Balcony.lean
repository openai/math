module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Gala.Encore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ReceiptSoft
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.MarqueeCrest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Troupe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Gala.Valid.Oak
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Spectacle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Gala.Valid.Elm

/-!
# At full house, recall to the stage
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]


open Arith Measurements Reel Node Selection

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable [Full B.R] [HaveSun] [VerticalSystem]

namespace Gala
variable {E : Finset Nat.Primes} {g : Gala B E}
variable {T : PlaceTower} {s : Story.Schedule} {a : Archive B}

open BX
open scoped Troupe NNReal

variable [Troupe] {u : Basis} (hg : g.Valid s T a)
    (full : g.FullHouse) (h : g.d.U = u.U)
include hg full

section
open Physical

theorem physical_recall (d : DialWeight u.single) :
    Encore h (album d T).tailor := hg.encore full h ready

/-- Any crest (including any fixed steepness)
gets its own flag, realized in budget and recalling those same values. -/
theorem crest_recall (d : DialWeight u.single)
    (t w : PosReal) (x : Reading) (c : Crest) :
    ∃ y : g.A.R.generic ((phys T h d).swatch.stage.row t (u.atlas w x.lab)),
      (∀ b ∈ x.budget, g.A.R.rowCost y ≤ ((t * (w * b) : ℝ) : EReal)) ∧
      dist y 0 ^ 2 = t * (w * x.mass c) ∧ Snow 0 y ∧
      ∀ (p : E) (r : ℝ), 0 ≤ r →
        g.Recall p ((award d t w x c).glimpse p r) ((g.A.prime p).canSun (dilate r y)) := by
  obtain ⟨y,proj,b,e,z⟩ := flag_award d _ t w x c (hg.air h)
  exact ⟨y,b,e,z,fun p _ hr => hg.request full h
    (award_sailed d t w x c) (award_listed d t w x c) proj p hr⟩

end


open Ordinary

theorem ordinary_recall (o : Frame u) :
    Encore (h.trans o.prop.symm) (album o T s E).tailor :=
  hg.encore full _ ready

/-- Same shooting flags recover the shots taken at finite slope. -/
theorem soft_recall (o : Frame u) (t) (p : E) (i : (agenda o T s E).shots.Name) (r : ℝ≥0) :
    g.Recall p (((drum o t).softShot i.val).glimpse p r)
      ((((ord s T h o).tape.run t).casting p).shot i r) := by
  have b := hg.air (h.trans o.prop.symm)
  exact hg.request full _ ((drum o t).soft_illum _ i.prop).sailed
    ((drum o t).soft_listed i.val)
    ((drum o t).soft_projected _ i.prop b (ready.filmed b i t)) p r.prop


omit full

theorem physical_spectacle (d : DialWeight u.single) (t w) :
    Spectacle (shellRun ((phys T h d).swatch.tape.run t) w) E Physical.rate (t*w) :=
  ((hg.matinee_phys h d).spectacle t).shell (u.rate_atlas w)

theorem ordinary_spectacle (o : Frame u) (t) :
    Spectacle ((ord s T h o).tape.run t) E o.val.labScale.rate t :=
  (hg.matinee_ord h o).spectacle t

end Gala
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
