module
public import OAI.NumberTheory.EllipticRank.Desk.Ask
public import OAI.NumberTheory.EllipticRank.Desk.Luxury
public import OAI.NumberTheory.EllipticRank.Desk.Result
public import OAI.NumberTheory.EllipticRank.Rebase.Upgrade

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] Knobs.prod Knobs.pi

namespace Roost
open FQ
variable (z : Roost) {x y : ℝˢ} {s : Slot}
attribute [local implicit_reducible] Params.ports Params.loft Params.basic Params.bigger Params.cuff
open Flux

attribute [local implicit_reducible] Span.sheets Rolling.trial
open Low OAI.NumberTheory.RankCircuits.XTR
namespace Hit
variable {z} {p : Concert} [Rooted z.M] (d : z.Hit p)

variable {r : Rolling z.M} {h : r.Sound} (o : Outcome (d.file h))
attribute [local implicit_reducible] file

lemma low_dim : (o.b.out.V 1).dim = 1 := by
  have := o.pages
  rw [o.b.out.dim_V_mass (by trop),Scale.res_one,o.render.one,mul_one]

/-- Rendered emits restricted to final unit tape. -/
abbrev cut (i : d.t.N) := o.b.out.restrict (o.menu i) 1

attribute [local legal] Outcome.legal_menu
@[legal] lemma legal_cut : Legal (d.cut o) := by
  unfold cut
  legal

lemma matches_cut (i : d.t.N) :
    (o.render.V 1).Matches (d.seat (d.t.emit d.x i)) (d.cut o i) :=
  o.menu_matches i 1

lemma ratio {U : d.room.obj.Sub} {u}
    (e : (o.render.V 1).Matches (d.seat U) u) :
    Carry (U.dim / d.room.obj.dim) u.dim := by
  apply Carry.transit d.scope.le
    ((d.seat_dim U).div d.amountCarry (ne_of_gt d.mint.pos))
  have v := e.dim
  unfold Tune.Span at v
  rw [o.render.unit] at v
  exact v

private lemma flip {v x y : ℝˢ} (h : x =ₐ[v] y) : y =ₐ[v] x := by trop

/-- These cuts receive the template emissions with the required meet length control. -/
lemma forwards : Forwards (d.t.emit d.x) (d.cut o) where
  bot {i} e := (d.matches_cut o i).eq (o.render.V 1).bot (by rw [e,d.seat_bot])
  top {i} e := (d.matches_cut o i).eq (o.render.V 1).top (by rw [e,d.seat_top])
  mono e := (d.matches_cut o _).le (d.matches_cut o _) (d.seat_mono e)
  dim i j := by
    rw [d.low_dim,div_one]
    apply flip
    refine d.ratio o ?_
    rw [d.seat_inf]
    exact (d.matches_cut o i).inf (d.matches_cut o j)

/-- Mesh prices survive rendering; upgrade completes station prices. -/
lemma price : PricePage o.b.out :=
  haveI := o.pages
  o.b.out.upgrade rfl rfl rfl o.render.one z.sheet z.net
    (o.meshSale _ (d.meshSale h) rfl)

variable (ok : ∀ p, Anchorage (o.factory p))

/-- Package a station at prescribed parameters. -/
abbrev dock : Dock z.finish :=
  ⟨⟨o.b.engine,o.b.paper,o.b.ink⟩,o.pages,o.render.one,o.discount,d.price o,ok _,o.grid⟩

/-- Applying readability yields certificate, with good extensions by menu. -/
lemma album : Nonempty (Album (d.dock o ok).station p) := by
  obtain ⟨b,s,hs,e⟩ := d.reads d.x d.legal d.size d.cheap (d.cut o) (d.legal_cut o)
    (d.low_dim o) (d.forwards o)
  refine ⟨⟨b,fun v l a => o.menu (s v l a),?_,fun _ _ _ => o.good _ (d.good_menu h _),e⟩⟩
  legal

lemma history (scan : r.SoundScan) (g : Gauges z.M) :
    History (d.dock o ok).station.toTrial :=
  ⟨z.M,inferInstance,r,d.b,d.scope,o.b,o.render,o.pages,rfl,g,scan,z.lane_bound,z.sound.test_L⟩

include d in
/-- A hit, rendering contract, sound rebasing and gauges suffice for station with album and
history. -/
lemma redeemed (lux : Luxury) (h : r.Sound) (scan : r.SoundScan) (g : Gauges z.M) :
    ∃ a : Dock z.finish, Nonempty (Album a.station p) ∧ History a.station.toTrial := by
  have pocket : d.scope.L.Pocket := (inferInstanceAs Igneous.Camp.main.G.Pocket)
  obtain ⟨b,k⟩ := lux (d.file h) pocket
  exact ⟨d.dock b k,d.album b k,d.history b k scan g⟩

end Hit
end Roost
end OAI.NumberTheory.EllipticRank.Desk
