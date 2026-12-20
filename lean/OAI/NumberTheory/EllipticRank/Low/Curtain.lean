module
public import OAI.NumberTheory.EllipticRank.Low.Cast

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square
open Obj Cable

namespace Ask
variable {z : Plates false} {r : Scope z.toParams} (a : Ask z r)

theorem fresh_menu (i) : a.frosty (a.menu i) :=
  ⟨a.contained (a.range i).1 (a.range i).2,a.funds.menu i⟩

def card (i : a.S) : a.kit.out.C.Zone a.tinwire :=
  a.b.ice _ (a.fresh_menu i)

attribute [local legal] legal_menu

theorem legal_card : Legal a.card := by
  unfold card; legal

theorem hit_card (i) : a.b.pale.Hit (a.menu i) (a.card i) :=
  a.b.hit_ice _

theorem observe (i x) : (a.gate x).Matches
    (z.restrict (a.menu i) x) (a.kit.out.restrict (a.card i) x) := by
  let c := a.hit_card i
  let v := a.hit_v x
  let d := a.hit_den
  let w := z.restrict (a.menu i) x
  have e := (a.pale x).has w
  apply (a.pale x).test.mpr
  refine ⟨e,?_⟩
  have eq : a.b.white (a := a.tinwire) w.zone =
      a.b.white (a.menu i) ⊓ a.b.white (z.v x) ⊔ a.b.white z.den :=
    Film.byFrame fun j => by
      rw [a.b.frame_white e, Film.frame_sup, Film.frame_inf,
          a.b.frame_white c.has,a.b.frame_white v.has,a.b.frame_white d.has]
      rfl
  change Screens (a.b.white (a := a.tinwire) w.zone) _
  rw [eq]
  exact (c.screens.inf v.screens).sup d.screens

theorem good (i) (h : GoodCut z a.grid (a.menu i)) :
    GoodCut a.kit.out a.lineup (a.card i) :=
  let e := a.hit_card i
  a.performance.good h (a.observe i) (a.b.beat_zero (a.fresh_menu i) e h.ht)
    (fun A => e.carries (a.engine.track A) e (h.track A))
    (fun M => e.carries (a.lineup.strut M) e (h.strut M))

def roof := a.b.s.spool.roof a.b.t a.tinwire

theorem bounded_low : Bounded a.kit.out a.lineup a.W a.roof := by
  have k := a.contained a.den_le le_rfl
  have h : a.b.pale.Hit a.top a.roof := by
    refine ⟨k,?_⟩
    have e : a.b.pale.echo (a := a.tinwire) a.top = ⊤ :=
      Film.byFrame fun _ => (a.b.frame_white k _).trans a.n_eq.symm
    rw [e]
    exact Spool.roof_screens
  refine ⟨fun _ => Spool.roof_all _, a.b.beat_zero ⟨k,a.funds.top⟩ h a.bounded.zero,
    fun A => a.hit_den.carries (a.engine.track A) a.hit_den (a.bounded.den_track A),
    fun _ => Spool.roof_all _,fun _ => Spool.roof_all _,?_⟩
  have span := h.span
  rw [show (a.b.pale.room a.tinwire).d = z.den from a.d_eq] at span
  rw [show a.kit.out.den = ⊥ from rfl,Zone.dim_bot,sub_zero]
  exact span.eq (a.performance.unit_mul (a.performance.tune.fix_res a.mod)) a.bounded.dimension

abbrev win : Outcome a where
  b := a.kit
  pages := a.pass_pages
  render := a.performance
  discount := a.discount_low
  grid := a.lineup
  menu := a.card
  legal_menu := a.legal_card
  menu_matches := a.observe
  good := a.good
  top := a.roof
  top_all := Spool.roof_all
  bounded := a.bounded_low
  total := a.performance.total a.total
  strut := a.maps_strut
  ht_MM := a.ht_MM

end Ask
