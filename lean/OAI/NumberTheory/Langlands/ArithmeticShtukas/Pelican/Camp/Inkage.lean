module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Bandolier
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Camp.Unfold

/-! Spots at unfolded sleeves and static pay movement -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG LatticeModifications Supply PIT Emission Shuttle Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {M : Type}

variable {F G H : Face}

variable {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    {s : ℕ → ℕ} {d : ℕ} {x y : Panel} [GeneralizedBooleanAlgebra M]

variable {c : Course M s d x y} {p : Camp c a}

open Probe DG.Brand
open scoped Fuel
variable [Db.Law]

variable [Fuel] [S.Pulls] [a.U.CI] [o.U.CI]
variable {δ : ℝ} {t : Tour c u}


open Brine

namespace Camp

variable (p) (v : c.D.Addressing a) (i : c.D.Input a) (m : c.X)

abbrev silk := a.bow.M.value (p.tusk.billS v.1 (decode i) (c.xline m))

@[instance_reducible] def stitch :
    Spot (p.silk v i m) (p.lineItem v.1 (decode i) m) :=
  match v with
  | ⟨⟨none,_⟩,_⟩ =>
    p.ax.pupil (arena a x.F) (squeeze r) (larger (decode i)) (c.xline m)
  | ⟨⟨some X,Y⟩,_⟩ =>
    (p.inlet ⟨some X,Y⟩).pupil (little a x.F) (squeeze r) (decode i) (c.xline m)

namespace Good

variable {p} (h : p.Good)

include h
lemma neat : (p.stitch v i m).Clear := by
  have see := h.seesInlet v i m
  rcases v with ⟨⟨_|X,Y⟩,q⟩
  · exact h.rootInk.pupil_clear (larger (decode i)) (c.xline m) see
  · exact (h.inletInk _).pupil_clear (decode i) (c.xline m) see

lemma shortS : p.tusk.ShortS v.1 (decode i) (c.xline m) :=
  (h.neat v i m).short


lemma penned {i j : c.D.Input a} (f : a.bow.Arrow x.F (small r) (decode i) (decode j)) :
    ∃ q,
      (p.stitch v i m).Seen (p.stitch v j m) (p.pen v.1 f m) q ∧
      Landed v.1.lead.μ q (p.tusk.billTape v.1 f (c.xline m)).fire := by
  have I := h.seesInlet v i m
  have J := h.seesInlet v j m
  rcases v with ⟨⟨_|X,Y⟩,w⟩
  · refine ⟨_, h.rootInk.pupil_send (c.xline m) ((widen r).drift f) I J, ?_⟩
    exact p.ax.trawls (bay_big r) (boost r) ((widen r).drift f) (c.xline m)
  · refine ⟨_, (h.inletInk _).pupil_send (c.xline m) f I J, ?_⟩
    exact (p.inlet _).trawls (bay_small r) (boost r) f (c.xline m)

lemma stroked {m n : c.X} (e : c.xline m ⟶ c.xline n) :
    ∃ q,
      (p.stitch v i m).Seen (p.stitch v i n) (p.stroke v.1 (decode i) e) q ∧
      Landed v.1.lead.μ q (p.tusk.tickTape v.1 (decode i) e).fire := by
  have I := h.seesInlet v i m
  have J := h.seesInlet v i n
  rcases v with ⟨⟨_|X,Y⟩,w⟩
  · refine ⟨_, h.rootInk.pupil_tick (larger (decode i)) e I J, ?_⟩
    exact p.ax.bobs h.rootInk.opens.passive _ (larger (decode i)) e
  · refine ⟨_, (h.inletInk _).pupil_tick (decode i) e I J, ?_⟩
    exact (p.inlet _).bobs (h.inletInk _).opens.passive _ _ e

abbrev dynS := p.tusk.slotS v.1 (decode i) (c.xline m) (h.shortS v i m)
abbrev cuffS :=
  push v.1.carry (h.margin v.1 (decode i) m) *
    sig ((h.carried v.1).cuff (h.neat v i m))

abbrev moveS {i j : c.D.Input a} (f : a.bow.Arrow x.F (small r) (decode i) (decode j)) :=
  p.tusk.payS v.1 (c.xline m) f (h.shortS v i m) (h.shortS v j m)

abbrev jumpS {m n : c.X} (e : c.xline m ⟶ c.xline n) :=
  p.tusk.tickS v.1 (decode i) h.rootInk.opens.passive e (h.shortS v i m) (h.shortS v i n)


lemma cuffS_fits :
    Fits (h.cuffS v i m)
      ((p.stopsX.rail.see m).obj ((p.designS v.1).ob (c.D.actor i)))
      (Bill.carrier (h.dynS v i m)) :=
  ((h.margin_ok v.1 (decode i) m).push _).trans (Brand.fits _)

lemma cuffS_edge {i j : c.D.Input a} (f : a.bow.Arrow x.F (small r) (decode i) (decode j)) :
    Across (h.cuffS v i m) (h.cuffS v j m)
      ((p.stopsX.rail.see m).map ((p.designS v.1).h.map ((subStand a x.F).pass f)))
      ((arena a y.F).send (h.moveS v m f)) := by
  rw [p.edge_string]
  refine ((h.margin_edge v.1 f m).push _).trans ?_
  obtain ⟨q,s,r⟩ := h.penned v m f
  exact (across _ _).mpr ((h.carried v.1).cuff_fare _ _ s r)


lemma cuffS_tick {m n : c.X} (f : Monom (x.deg s d) m.1 n.1) :
    Across (h.cuffS v i m) (h.cuffS v i n)
      ((p.stopsX.rail.jump (i := m) (j := n) f).app ((p.designS v.1).ob (c.D.actor i)))
      ((arena a y.F).send (h.jumpS v i f.edge)) := by
  rw [p.tick_chime]
  refine ((h.margin_tick v.1 (decode i) f.edge).push _).trans ?_
  obtain ⟨q,s,r⟩ := h.stroked v i f.edge
  exact (across _ _).mpr ((h.carried v.1).cuff_fare _ _ s r)

end Good
end Camp

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
