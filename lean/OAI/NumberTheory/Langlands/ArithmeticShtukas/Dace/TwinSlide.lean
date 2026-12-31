module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.DeskSlide
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.JointYear
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.TwinStamp
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteSupport

/-!
# Sliding to products
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley DG _root_.CategoryTheory Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]

variable {t : Twin}

omit [Serre.Available] in
private lemma wr_square {I : Type} {M : Machine I} {U : UFrame I}
    {a b x y : Batch M.N} {t s : Region M} {f : Tape M a b} {g : Tape M x y}
    (u : f.Uses U t) (v : g.Uses U s) (d : ∀ᶠ i in U.f, Disjoint (s i) (t i))
    (c : Batch M.N) :
    (((g.wl a).wr c).seq ((f.wr y).wr c)).Same U
      (((f.wr x).wr c).seq ((g.wl b).wr c)) := by
  rw [← Tape.wr_seq, ← Tape.wr_seq]
  exact (u.interchange v (d.mono fun _ e => e.symm)).symm.wr _

theorem twin_slide (ready : Rigged a t) (p : JointTest a t) :
    Nonempty (Slide (canon a t) (mark a t) p) := by
  obtain ⟨_,h⟩ := ready
  have d : Disjoint t.fx.slots t.fy.slots := by
    rw [h.good.left,h.good.right]
    simpa using h.good.ne
  obtain ⟨_,x,y,z⟩ := h.age
  obtain ⟨f,m,u⟩ := twin_match _ _ x.scenery d x.decks y.decks z.decks
  exact ⟨{
    hop v := (f.wr (a.bow.grain v.y v.X).box).wr p.val.box
    matches' v := (m.wr (a.bow.grain v.y v.X).box).wr p.val.box
    comm {v w} g := by
      have s : g.shoot.tape.Uses a.U (yd a).scenery.regionSeed :=
        g.legal.supports.mono (fun _ e _ _ => e)
      exact wr_square u s x.scenery.region_disjoint p.val.box
  }⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
