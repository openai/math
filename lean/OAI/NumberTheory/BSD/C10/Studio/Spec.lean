module
public import OAI.NumberTheory.BSD.C10.Pair.Core
public import OAI.NumberTheory.BSD.C10.Local.Sites
public import OAI.NumberTheory.BSD.C10.Outer.GrowLim
public import OAI.NumberTheory.BSD.C10.Sec.Ranks

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10
open HeckeWeil.AR ShaFiniteness Stage Slot Transport
open scoped ShaFiniteness.Stage.Transport.External

variable {e : Engine}

namespace PairSeed

variable (d : PairSeed e)

/-- Fixed output factors on `I`. -/
abbrev cloth (I : Idx) := Obj.tensor fun _ : I => d.S.lim

/-- Output factors plus exterior. -/
abbrev material (I : Idx) (E : e.L.Obj) := d.cloth I ⊗ₒ E

abbrev materialSlot (I : Idx) (E : e.L.Obj) (i : I) :
    Slot d.S.lim (d.material I E) :=
  (Slot.left _ _).comp (single (fun _ => d.S.lim) i)

abbrev pigment (I : Idx) (E : e.L.Obj) : e.External :=
  .ofLim e.ultra (d.material I E)

abbrev dye (I : Idx) (E : e.L.Obj) :=
  Formula e (d.root.pow I).cfg (d.pigment I E)

/-- A pair endpoint (`true`: top, `false`: bottom). -/
def rim (b : Bool) : Formula e (d.root.pow (.of Bool)).cfg (d.S ⊗ₓ d.S) :=
  if b then d.top d.pair else d.bot d.pair

/-- Place a pair endpoint formula. -/
def dyePair (b : Bool) (I : Idx) (E : e.L.Obj) (u : Bool ↪ I)
    (p : Slot (d.S.lim ⊗ₒ d.S.lim) (d.material I E)) : d.dye I E :=
  ((d.rim b).tr (d.root.cfg.inj _ _ u)).growLim p

end PairSeed

structure Studio (d : PairSeed e) (s : Sites e.L) where
  paint {I : Idx} {E} (t : d.dye I E) : s.Family I E
  len_paint {I : Idx} {E} (t : d.dye I E) (θ) :
    len (paint t θ) = (d.root.pow I).p.rank ((d.root.pow I).X θ) t
  paint_bot (I : Idx) (E) : paint (⊥ : d.dye I E) = ⊥
  paint_top (I : Idx) (E) : paint (⊤ : d.dye I E) = ⊤
  paint_inf {I : Idx} {E} (t u : d.dye I E) : paint (t ⊓ u) = paint t ⊓ paint u
  paint_sup {I : Idx} {E} (t u : d.dye I E) : paint (t ⊔ u) = paint t ⊔ paint u
  paint_mapLim {I : Idx} {E F} (f : E ⟶ₒ F) (t : d.dye I E) :
    paint (t.mapLim ((d.cloth I).id ⊗ₕ f) : d.dye I F) =
      fun θ => ((s.host θ).id ⊗ₕ f).map (paint t θ)
  paint_comapLim {I : Idx} {E F} (f : E ⟶ₒ F) (t : d.dye I F) :
    paint (t.comapLim ((d.cloth I).id ⊗ₕ f) : d.dye I E) =
      fun θ => ((s.host θ).id ⊗ₕ f).comap (paint t θ)
  paint_dyePair (b : Bool) (I : Idx) (E) (u : Bool ↪ I)
      (p : Slot (d.S.lim ⊗ₒ d.S.lim) (d.material I E))
      (pl : p.comp (left _ _) = d.materialSlot I E (u false))
      (pr : p.comp (right _ _) = d.materialSlot I E (u true)) :
    paint (d.dyePair b I E u p) = s.pair b E (u false) (u true)
  total (I : Idx) {E} {U : s.Family I E} (h : s.Adm U) :
    ∃ t : d.dye I E, U = paint t

class StudioAPI : Prop where
  studio {e : Engine} [e.Good] [e.N.CenterBasic] [e.N.SpreadBase] {d : PairSeed e} (h : d.Core) :
    ∃ s : Sites e.L, s.Good ∧ s.noise = d.noise ∧
      s.avg = d.noise.E (d.massAt d.pair 0) ∧ Nonempty (Studio d s)

namespace PairSeed
export StudioAPI (studio)
end PairSeed

end OAI.NumberTheory.BSD.C10
