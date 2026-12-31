module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Commute
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Day
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Inc
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Path
import OAI.NumberTheory.Langlands.LatticeModifications.Crossing

/-!
Daylight warrants rank stations and passage
at the main tempo.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]

variable {G : GGov g L}
variable {x y : Parlor g} {i j : G.Pad mainU}

lemma OpenPad.fits (hi : OpenPad G x i) {f : Face} (hf : f ⊆ x.shape) :
    (G.gPatch x.toRamp).Fits fixedBand f x.shape i :=
  Theme.Patch.fits (by rw [hi.face]; exact ⟨hf,le_rfl⟩) hi.time hi.member.2

variable {q : Fuel} (high : GUp G q (loose g))
include high

lemma foyer (hx : Allowed x) {f : Face} (ne : f.Nonempty) (hf : f ⊆ x.shape) :
    (G.years _).Ground fixedBand (G.coupon _) g.dimensions (G.gPatch x.toRamp) f x.shape :=
  ⟨(high.dawn hx.toVariegated).sunrise _,ne,hf⟩

lemma safe_rank : RankSafe G :=
  fun _ hx => validDocket ((high.dawn hx.toVariegated).sunrise _)

lemma open_apt (hx : Allowed x) (hi : G.GApt x.toRamp i) (t : i.tempo = mainTempo) :
    OpenPad G x i :=
  ⟨hx, board_fits (foyer high hx hx.nonempty le_rfl)
      (Theme.Patch.fits hi.pal ⟨hi.in_time,t⟩ hi.works),
    le_antisymm hi.pal.2 hi.pal.1⟩

lemma fit_extension (hi : OpenPad G x i) (hy : Allowed y) (e : x ≤ y) :
    (G.gPatch y.toRamp).Fits fixedBand x.shape y.shape i := by
  refine Theme.Patch.fits (by rw [hi.face]; exact ⟨le_rfl,e.sub⟩) hi.time ?_
  exact ((high.noon mainU).settled.ext hi.allowed.toVariegated hy.toVariegated e
    hi.member.1.toUnder).mp hi.member.2

variable [Serre.Available.{0}] {D : Depot L}

/-- A rank entry crossing between palettes, given expansion. -/
lemma enters_inc [Theme.GrowLaw] (l : D.BasicLaw) (hi : OpenPad G x i)
    (hj : OpenPad G y j) (e : x ≤ y) (hit : Expands G D x.shape y j) :
    Enters G D x y i j (G.inc D (g.district (loose g) _) x y i j) := by
  refine ⟨hi,hj,e,hit,_, via_walk l (foyer high hj.allowed hi.allowed.nonempty e.sub)
    (fit_extension high hi hj.allowed e) (hj.fits e.sub) ?_ ?_, rfl⟩
  · rw [hi.face, hj.face]
    exact e.sub
  · rw [hi.time.2, hj.time.2]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
