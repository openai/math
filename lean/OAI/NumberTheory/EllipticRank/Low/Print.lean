module
public import OAI.NumberTheory.EllipticRank.Low.Cabinet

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

set_option maxHeartbeats 1000000 in
abbrev ink : Printing a.sheets where
  permit := z.permit
  Y s p m := (a.gem s p m).obj
  Y₂ s p := (a.first s p).obj
  Lens s t p := (a.face s t p).obj
  tray s p q m := (a.first s p).into (z.tray s p q m)
  cost := a.tab
  vx x y A := a.carry (z.vx x y A) (a.funds.vx x y A)
  ev s x := a.carry (z.ev s x) (a.funds.ev s x)
  br s A := a.carry (z.br s A) (a.funds.br s A)
  res s t := a.carry (z.res s t) (a.funds.res s t)
  rad s u := a.carry (z.rad s u) (a.funds.rad s u)
  vy p x y A := (a.middle x p).down (a.middle y p) (z.vy p x y A)
  vy₂ p x y A := (a.glaze x p).down (a.glaze y p) (z.vy₂ p x y A)
  ey s p x := (a.middle x p).down (a.gem s p .canon) (z.ey s p x)
  resY s t p m := (a.gem s p m).down (a.gem t p m) (z.resY s t p m)
  radY s p m u := (a.gem s p m).down (a.gem s p m) (z.radY s p m u)
  fly s p m n A := (a.gem s p m).down (a.gem s p n) (z.fly s p m n A)
  ey₂ s p x := (a.glaze x p).down (a.first s p) (z.ey₂ s p x)
  ver₂ s p A := (a.first s p).down (a.first s p) (z.ver₂ s p A)
  res₂ s t p := (a.first s p).down (a.first t p) (z.res₂ s t p)
  pour s p q m := ((a.first s p).sub (z.tray s p q m)).down (a.gem s p m) (z.pour s p q m)
  lo s t p := (a.gem s p .canon).down (a.face s t p) (z.lo s t p)
  hi s t p := (a.gem t p .canon).down (a.face s t p) (z.hi s t p)
  focus s t u v p := (a.face s t p).down (a.face u v p) (z.focus s t u v p)
  beam s t p A B := (a.face s t p).down (a.face s t p) (z.beam s t p A B)
  cut p x y := (a.middle x p).down (a.middle y p) (z.cut p x y)
  arc p x u v := (a.middle x p).down (a.middle x p) (z.arc p x u v)
  legal_Y := by legal
  legal_Y₂ := by legal
  legal_Lens := by legal
  legal_tray := by legal
  legal_cost := by legal
  legal_vx := by legal
  legal_ev := by legal
  legal_br := by legal
  legal_res := by legal
  legal_rad := by legal
  legal_vy := by legal
  legal_vy₂ := by legal
  legal_ey := by legal
  legal_resY := by legal
  legal_radY := by legal
  legal_fly := by legal
  legal_ey₂ := by legal
  legal_ver₂ := by legal
  legal_res₂ := by legal
  legal_pour := by legal
  legal_lo := by legal
  legal_hi := by legal
  legal_focus := by legal
  legal_beam := by legal
  legal_cut := by legal
  legal_arc := by legal

abbrev kit : KitParts r.drop := ⟨a.engine,a.paper,a.ink⟩

end Ask
