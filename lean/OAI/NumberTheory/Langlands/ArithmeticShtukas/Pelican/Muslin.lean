module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Fuel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Salary
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.ProbeAudit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tusk

/-! Two sleeve designs -/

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


abbrev little (a : Room K r) (F : Face) := a.dock F (small r)

namespace Address

variable (v : Address a.bow F G (joint r))

abbrev main := v.right.enlarge Layout.sub₂

abbrev lead := a.guide v.main v.V

abbrev carry := v.lead.send (arena a G)

abbrev weave : Winch a.bow F (small r) (big r) := v.tWinch

abbrev send := v.weave.send (little a F) (arena a F)
end Address

namespace Camp

variable (p) (v : Address a.bow x.F y.F (joint r))

abbrev inlet := v.weave.inlet p.ax

abbrev tinyLamp := (p.inlet v).lamp (little a x.F) (squeeze r)

@[instance_reducible]
def lantern :=
  match v.left with
  | none => p.ax.lamp (arena a x.F) (squeeze r)
  | some _ => (p.tinyLamp v).comp p.deflate

abbrev designS :=
  (v.carry.post (shape ℚ (x.deg s d))).comp (p.lantern v)

namespace Good

variable {p} (h : Good p) (v : c.D.Addressing a)

abbrev static : a.br.Spool :=
  ⟨_,(h.dy.opens .big).short (tUnit _) (y := v.1.main) (h.visibleY v c.y₀)⟩

abbrev bunk : Winch a.bow x.F (big r) (big r) :=
  .lay (Wind.id _) (h.static v)

abbrev fast := (h.bunk v).send (arena a x.F) (arena a x.F)

abbrev designT :=
  (h.fast v).comp (v.1.send.comp p.deflate)

variable (j : Address a.bow x.F y.F (joint r))

include h
omit [Db.Law] in
lemma inletOpens : (p.inlet j).Opens (little a x.F) := by
  rcases j with ⟨_|j,z⟩
  · exact h.dx.opens .small
  · exact h.dx.shift_opens _

variable [Fuel] [S.Pulls] [a.U.CI]

omit [Db.Law] in
lemma woven : j.weave.Tight (little a x.F) (arena a x.F) :=
  (Winch.clear (h.dx.opened .small) (h.dx.opened .big) le_rfl
    (h.dx.opens .big) (h.inletOpens j)).tight

omit [Db.Law] in
lemma laid : (h.bunk v).Tight (arena a x.F) (arena a x.F) :=
  (Winch.clear_lay (h.dx.opened .big) _).tight

lemma carried : j.lead.Tight (arena a y.F) :=
  (a.small_guide ..).tight (h.dy.opened .big)

lemma inletInk : (p.inlet j).Inked (little a x.F) (squeeze r) :=
  (h.inletOpens j).inked (h.dx.opened .small).ready (bay_small r)

lemma rootInk : p.ax.Inked (arena a x.F) (squeeze r) :=
  (h.dx.opens .big).inked (h.dx.opened .big).ready (bay_big r)


lemma safeLantern :
    (probeAudit (x.deg s d) a.br.C).Safe (center a x.F) a.br.metal.price (p.lantern j) := by
  have z := mem_mid x.F
  unfold Camp.lantern
  split
  · exact (dash_inked h.rootInk (full (h.dx.opened .big)) z).safe
  · exact (dash_inked (h.inletInk j) (full (h.dx.opened .small)) z).safe.pre (h.back.bounded z)

lemma safeS :
    (probeAudit (x.deg s d) (home a y.F)).Safe (center a x.F) (center a y.F) (p.designS j) :=
  (h.safeLantern j).probePost _ ((h.carried j).bounded _)

lemma costT : Affordable (h.designT v) := by
  have z := mem_mid x.F
  have g := mb_comp (h.back.bounded z) ((h.woven v.1).bounded z)
  exact mb_comp (g.trans (zone_bound (h.dx.opened .big) (v.1.weave.safe z) z))
    ((h.laid v).bounded z)

lemma safeT :
    (Audit.single (home a x.F)).Safe (center a x.F) (center a x.F) (h.designT v) := by
  rintro _ rfl
  rw [DGCat.Obj.eta_comp]
  exact h.costT v


omit [Fuel] [Db.Law] [S.Pulls] [a.U.CI] in
lemma seesWeave (i : c.D.Input a) (t : c.X) :
    p.ax.Sees (v.1.weave.word (decode i).y) (c.xline t) := by
  have n := (h.xtoll _ (core i) v t).1.1
  have e : (v.1.weave.word (decode i).y).width =
      (decode i).y.width + v.1.xword.width := by
    rcases v with ⟨⟨_|_,_⟩,_⟩
    · exact (add_zero _).symm
    · rfl
  unfold Aperture.Sees
  rw [e]
  exact n

omit [Fuel] [Db.Law] [S.Pulls] [a.U.CI] in
lemma seesInlet (i : c.D.Input a) (t : c.X) :
    (p.inlet v.1).Sees (decode i).y (c.xline t) :=
  (Winch.sees ..).mpr (h.seesWeave v i t)

omit [Db.Law] in
lemma gives : Bill.Gives a x.F :=
  (Winch.clear (w := .boost (Bill.down r)) (h.dx.opened .big) (h.dx.opened .cache) le_rfl
    (h.dx.opens .cache) (h.dx.opens .big)).tight

omit [Db.Law] in
lemma takes : Bill.Takes a x.F :=
  (Winch.clear (w := .boost (Bill.up r)) (h.dx.opened .cache) (h.dx.opened .big) le_rfl
    (h.dx.opens .big) (h.dx.opens .cache)).tight

omit [Db.Law] in
lemma widening_ok : Widen a x.F :=
  (Winch.clear (w := .boost (widen r)) (h.dx.opened .small) (h.dx.opened .big) le_rfl
    (h.dx.opens .big) (h.dx.opens .small)).tight


lemma stock : (subStand a x.F).Offers (center a x.F) :=
  offersSmall (h.dx.opened .small) (h.dx.titled .small) (h.dx.opened .big)
    h.widening_ok h.up.equivalence

lemma surplus : (cabinet a x.F y.F).Offers (jp a x.F y.F) :=
  offers (h.warm.opened .joint) (h.warm.titled .joint)

end Good
end Camp
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
