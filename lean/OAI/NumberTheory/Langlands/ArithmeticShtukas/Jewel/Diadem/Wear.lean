module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Diadem
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Shell.Strung
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Poll.Current
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Lit
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.BarePlan.BareUse

/-! # Wearing a diadem -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory Filter LatticeModifications Clearance Stereo Supply Latitude Mountain Cuisine Emission VHS

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {G : GGov g K} {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Diadem
variable {c : Diadem g} {D : Dress G U}
  {d : Deck U} {m : (G.script.theme I).Records}


structure Wear (c : Diadem g) (D : Dress G U) : Prop where
  cut : c.Cut
  same : c.Same D
  awake : VHS.Lit c.b G U D.p
  current : D.poll.Current c.b c.t D.p

omit [Serre.Available] in
theorem fx (c : Diadem g) : Visible c.b c.faces.fx := visible ..

omit [Serre.Available] in
theorem fy (c : Diadem g) : Visible c.b c.faces.fy := visible ..

namespace Wear
variable (w : c.Wear D) (here : Here c.b G d m)
include w

theorem space : (c.shell D m).h.Valid U := by
  have e : (c.shell D m).h.toConfig = c.k.cfg D.x :=
    congrArg (fun B => { c.k.cfg D.x with B := B }) w.same.symm
  rw [e]
  exact w.cut.sound.toFits.cfg

include here

theorem ready : Tide.Ready U D.p (sequence g) c.faces m :=
  w.current.ready here _

theorem active : Tide.Active c.sigma m (c.recipe D m) :=
  w.current.active here _ w.cut.aperture

theorem price :
    (c.recipe D m).Good (m.station U c.faces.face) c.sigma.Wide (VHS.fee c.b c.i c.a) :=
  w.current.price here _ w.cut.aperture

theorem placed : (c.shell D m).Placed D.p := by
  have r := w.ready here
  have a := w.active here
  refine ⟨⟨r, ⟨w.space, ?_, ?_⟩, VHS.strait_sound _ _ w.cut.fee w.cut.aperture,
    a.live, ?_, ?_⟩, w.cut.wide⟩
  · exact (Here.age w.awake here c.fx).grown
  · exact (Here.age w.awake here c.fy).grown
  · exact BarePlan.Lasts.bounty a.kept.left r.l Finset.subset_union_left
  · exact BarePlan.Lasts.bounty a.kept.right r.r Finset.subset_union_right

end Wear
end Diadem
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
