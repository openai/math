module
public import OAI.NumberTheory.EllipticRank.Low.Print
public import OAI.NumberTheory.EllipticRank.Low.Transfer

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square
open Obj Cable

theorem zone_double_pair {plain} (z : Plates plain) {x y} (p) (U : (z.V x ×ₕ z.V y).Sub) :
    ((z.V₂ x p ×ₕ z.V₂ y p).hull (z.red₂ p U.zone)).zone = z.red₂ p U.zone := by
  change _ ⊓ ((z.red₂ p (z.v x)).prod (z.red₂ p (z.v y))) ⊔ (z.den₂ p).prod (z.den₂ p) = _
  rw [← z.red_den]
  unfold Chassis.red₂
  rw [← z.Q.red_prod,← z.Q.red_prod,inf_eq_left.mpr (z.Q.red_mono p U.hi),
    sup_eq_left.mpr (z.Q.red_mono p U.lo)]

theorem Booth.Facet.gentle {b : Booth} {p w} {X : b.Q.H.Obj} (h : b.Facet p w X) :
    h.gate.Gentle := ⟨fun e k => h.roll e k,fun e k => h.back e k⟩

namespace Ask
variable {z : Plates false} {r : Scope z.toParams} (a : Ask z r)

theorem match_double (x p) {U u} (e : (a.gate x).Matches U u) :
    (a.gateD x p).Matches (z.onDouble p U) (a.kit.out.onDouble p u) := by
  rw [gateD_eq]
  apply (a.ruby x p).test.mpr
  rw [zone_double,zone_double]
  exact a.b.hit_red p ((a.pale x).test.mp e)

theorem match_pair (x y p) {U u} (e : ((a.gate x).prod (a.gate y)).Matches U u) :
    ((a.gateD x p).prod (a.gateD y p)).Matches
      ((z.V₂ x p ×ₕ z.V₂ y p).hull (z.red₂ p U.zone))
      ((a.kit.out.V₂ x p ×ₕ a.kit.out.V₂ y p).hull (a.kit.out.red₂ p u.zone)) := by
  rw [gateD_eq,gateD_eq,Lamp.Lit.gate_prod]
  rw [show (a.gate x).prod (a.gate y) = _ from (a.pale x).gate_prod (a.pale y)] at e
  apply Lamp.Lit.test _ |>.mpr
  rw [zone_double_pair z,zone_double_pair a.kit.out]
  exact a.b.hit_red p ((Lamp.Lit.test _).mp e)

set_option maxHeartbeats 500000 in
abbrev performance : Render z r a.kit where
  tune := a.b.tune
  unit := rfl
  one := rfl
  V := a.gate
  V₂ := a.gateD
  gentle_V₂ x p := (a.glaze x p).gentle
  Vy x p := (a.middle x p).gate
  gentle_Vy x p := (a.middle x p).gentle
  Y s p m := (a.gem s p m).gate
  gentle_Y s p m := (a.gem s p m).gentle
  Y₂ s p := (a.first s p).gate
  gentle_Y₂ s p := (a.first s p).gentle
  Lens s t p := (a.face s t p).gate
  gentle_Lens s t p := (a.face s t p).gentle
  film := a.film
  tray s p q m := (a.first s p).match_into (z.tray s p q m)
  cost := a.span_cost
  permit := rfl
  vx x y A := a.maps_carry (z.vx x y A) (a.funds.vx x y A)
  ev s x := a.maps_carry (z.ev s x) (a.funds.ev s x)
  br s A := a.maps_carry (z.br s A) (a.funds.br s A)
  res s t := a.maps_carry (z.res s t) (a.funds.res s t)
  rad s u := a.maps_carry (z.rad s u) (a.funds.rad s u)
  vy p x y A := (a.middle x p).maps_down (a.middle y p) (z.vy p x y A)
  vy₂ p x y A := (a.glaze x p).maps_down (a.glaze y p) (z.vy₂ p x y A)
  ey s p x := (a.middle x p).maps_down (a.gem s p .canon) (z.ey s p x)
  resY s t p m := (a.gem s p m).maps_down (a.gem t p m) (z.resY s t p m)
  radY s p m u := (a.gem s p m).maps_down (a.gem s p m) (z.radY s p m u)
  fly s p m n A := (a.gem s p m).maps_down (a.gem s p n) (z.fly s p m n A)
  ey₂ s p x := (a.glaze x p).maps_down (a.first s p) (z.ey₂ s p x)
  ver₂ s p A := (a.first s p).maps_down (a.first s p) (z.ver₂ s p A)
  res₂ s t p := (a.first s p).maps_down (a.first t p) (z.res₂ s t p)
  lo s t p := (a.gem s p .canon).maps_down (a.face s t p) (z.lo s t p)
  hi s t p := (a.gem t p .canon).maps_down (a.face s t p) (z.hi s t p)
  focus s t u v p := (a.face s t p).maps_down (a.face u v p) (z.focus s t u v p)
  beam s t p A B := (a.face s t p).maps_down (a.face s t p) (z.beam s t p A B)
  cut p x y := (a.middle x p).maps_down (a.middle y p) (z.cut p x y)
  arc p x u v := (a.middle x p).maps_down (a.middle x p) (z.arc p x u v)
  pour s p q m := by
    have h := ((a.first s p).sub (z.tray s p q m)).maps_down (a.gem s p m) (z.pour s p q m)
    rw [Booth.Facet.gate_sub] at h
    exact h
  slice := a.slice
  double := a.match_double
  red_pair := a.match_pair

end Ask
