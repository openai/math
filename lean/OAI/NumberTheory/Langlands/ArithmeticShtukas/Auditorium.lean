module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Stockroom
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RUp.Relax
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Loop.LoopTrack
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.StandardLaw.Main
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Loop.Ringing.LoopWalk

/-!
# Ringing of stationary palettes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission Lab

variable {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {I : Type} {U : UFrame I}
    {L : Ac.{0}} [Tensor L]
    [Serre.Available.{0}]
    {R : RGov g K L}

open Loop
variable {p : AbsPlan g K} {q : Fuel} {n : ℕ}
  {x y : Swatch g} {A : Face}

abbrev Gov.wellSeated (R : RGov g K L) (p : AbsPlan g K)
    (A : Face) (x : Swatch g) (i : R.Pad mainU) :=
  Fits (R.backdrop p x) A x.shape i

omit [Serre.Available] in
lemma Gov.Seat.canvas {i} (hi : R.Seat p n x i) : x.Canvas p mainU :=
  District.Pal.eligible hi.pal

namespace RUp

variable (h : RUp R q) (ok : p.OK)
include h

omit [Serre.Available] in
lemma sun (ok : p.OK) (U : UFrame I) :
    R.Noon U q (County.absolute p).district :=
  h.noon ok

include ok

variable [StandardLaw]

omit [Serre.Available] in
lemma ringing (hx : x.Canvas p mainU) (ne : A.Nonempty) (s : A ⊆ x.shape) :
    Ringing mainU R.year R.buttons g.dimensions (R.backdrop p x) A x.shape :=
  ⟨StandardLaw.main_valid.ci, (h.sun ok _).ground hx ne s,
    (h.sun ok _).ground (Swatch.Canvas.static hx _) ne s⟩

omit [Serre.Available] in
lemma vacant [Theme.GrowLaw] (hx : x.Glow p mainU n) :
    ∃ i, R.Seat p n x i := by
  have hx' : x.Canvas p mainU := District.Pal.eligible hx
  obtain ⟨m,e⟩ := (h.sun ok _).full hx' |>.era.valid.has_stop
    (b := x.shape) ⟨le_rfl,le_rfl⟩ StandardLaw.main_valid 0
  exact ⟨⟨_,_,_,m⟩,⟨hx,e⟩,ok,rfl⟩

variable [Theme.GrowLaw] {D : Depot L}

lemma around_expand (l : D.Law) {i}
    (hx : x.Canvas p mainU) (hy : y.Canvas p mainU) (le : x ≤ y)
    (hi : R.wellSeated p A x i)
    (ne : A.Nonempty) (s : A ⊆ x.shape) :
    R.around D p A x i = R.around D p A y i :=
  (h.ringing ok hx ne s).expand l hi (h.ringing ok hy ne (s.trans le.1)) le.1
    ((h.sun ok (two mainU)).stretch (Swatch.Canvas.static hx _) (Swatch.Canvas.static hy _)
      (Swatch.mono le _) ne s).opens

omit ok [Serre.Available] [StandardLaw] [Theme.GrowLaw] in
lemma clearSeat {i} (hi : R.Seat p n x i) :
    R.Seat p.vista.plain n x i := by
  have r := County.Retreat.plain (I := MainIdx) (p := p)
  exact ⟨⟨⟨hi.pal.slots,hi.pal.stars, fun i hx => r.color (hi.pal.all i hx)⟩,
    h.retreat (c := .absolute p) (x := x.ramp _) ⟨hi.canvas,hi.ok⟩ hi.apt r⟩,
    r.ok (U := mainU) hi.ok,hi.tempo⟩

omit ok in
lemma around_plain (l : D.Law) {i} (hi : R.Seat p n x i) :
    R.around D p x.shape x i = R.around D p.vista.plain x.shape x i := by
  let r := h.ringing hi.ok hi.canvas hi.canvas.nonempty le_rfl
  have j := h.clearSeat hi
  exact r.expand l hi.apt (h.ringing j.ok j.canvas hi.canvas.nonempty le_rfl) le_rfl
    (h.stretch (c := .absolute p) (U := two mainU) (x := x.ramp _)
       ⟨Swatch.Canvas.static hi.canvas _,hi.ok⟩ hi.canvas.nonempty le_rfl
      County.Retreat.plain).opens

end RUp
end OAI.NumberTheory.Langlands.ArithmeticShtukas
