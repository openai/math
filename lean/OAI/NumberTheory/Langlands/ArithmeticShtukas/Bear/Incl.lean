module

public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Dial
import OAI.NumberTheory.Langlands.QuotesUtil
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Slide
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Climb
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Angle

/-! Movement of sensors under Incl. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications PIT Supply Cuisine Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Theme I}
variable (x : Years K S) (U : UFrame I) (c : Seal.Mode) (F : Face) (m : S.Records)
variable {Z : Type}

open Lab
open scoped Ac

abbrev postIncl (x : Years K S) (U : UFrame I) (c : Seal.Mode) (F : Face) (m n : S.Records) :
    (x.venue U c F m).C ⟶ (x.venue U c F n).C :=
  (bareDepot K c).incl U x F m n

variable {x U c F m} {n : S.Records} {p : x.Buttons} {s : ℕ → ℕ} {r : ℝ}

private theorem shows [BareLaw] (h : x.Incl U p s F m n r)
    ⦃z⦄ (hz : z ∈ F.cone.tube) :
    (postIncl x U c F m n).Shows
      ((x.venue U c F m).P.price z) ((x.venue U c F n).P.price z) r := by
  have a := (BareLaw.valid K c).base (U := U) (x := x) (p := p) (s := s)
  exact ((a.incl h).open_quotes hz).shows (a.bench h.src) (a.bench h.tgt) hz hz

variable {wide wide' : Qty → Prop} {R : Recipe U (x.lamp m) Z} {R' : Recipe U (x.lamp n) Z} {z : Z}
  {v : seed x U F m} {X : (x.venue U c F m).C.Obj} {X' : (x.venue U c F n).C.Obj}

theorem climb [DayLaw] [Forge.DialLaw] [BareLaw] [CanvasLaw] [CastLaw]
    (h : x.Incl U p s F m n r)
    (snd : Sounds x U c F m wide R z)
    (snd' : Sounds x U c F n wide' R' z)
    (cross : SlideCross F wide R R')
    (i : (x.stage U).Includes F m F n)
    (peg : (showSeed x U c F m).post (postIncl x U c F m n).h ≅
      (showSeed x U c F n).pre (i.seeds F.plainHead.eff))
    {u : (showSeed x U c F m).obj v ⟶ X}
    {u' : (showSeed x U c F n).obj ((i.seeds F.plainHead.eff).obj v) ⟶ X'}
    (hu : Bears x U c F m wide R z v u)
    (hu' : Bears x U c F n wide' R' z ((i.seeds F.plainHead.eff).obj v) u') :
    Align ((postIncl x U c F m n).h.map u) u' (Graph.Rep.isoAt peg v) := by
  obtain ⟨_,a⟩ := h.src
  obtain ⟨_,b⟩ := h.tgt
  have prod := a.polished.toProduction
  have l := Face.daylot_ok (A := F) (s := s) (fun _ => id)
  exact slider_climb snd snd' cross (shows h) peg prod b.polished.toProduction
    (a.beacon l) (a.mate b h.aug l prod.toSetup) (a.slider b h.aug l prod.toSetup)
    F.window_enters F.window_covers hu hu'

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
