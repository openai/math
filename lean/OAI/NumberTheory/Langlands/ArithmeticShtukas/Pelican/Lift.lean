module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Tusk.Twin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Pennant

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open LatticeModifications PIT
open scoped Ac
open Galley

local infixl:70 " ☆ " => Folio.mul

namespace Lanyard

variable {K : Ac} [Tensor K] {I J : Type} [Serre.Available.{0}]
  {x : Cruise K I} {y : Cruise K J} {b : x.U.Branch y.U} {H : Helm x y b}
  {p q r s t u : Batch x.M.N} {p' q' r' s' t' u' : Batch y.M.N}
  (a : Folio H p p') (c : Folio H q q') (d : Folio H r r')
  (e : Folio H s s') (v : Folio H t t') (w : Folio H u u')

theorem bendFly :
    (a ☆ c ☆ d).Wing (a ☆ (c ☆ d)) (bend ..) (bend ..) :=
  a.assoc c d

theorem swapFly :
    (a ☆ c).Wing (c ☆ a) (swap ..) (swap ..) :=
  a.braid c

theorem rakeFly :
    (a ☆ c ☆ d).Wing (a ☆ d ☆ c) (rake ..) (rake ..) :=
  (bendFly ..).trans (((swapFly ..).wl _).trans (bendFly ..).symm)

theorem hoeFly :
    (a ☆ (c ☆ d)).Wing (c ☆ (a ☆ d)) (hoe ..) (hoe ..) :=
  (bendFly ..).symm.trans (((swapFly ..).wr _).trans (bendFly ..))

theorem slipFly :
    (a ☆ c ☆ (d ☆ e)).Wing (a ☆ d ☆ (c ☆ e)) (slip ..) (slip ..) :=
  (bendFly ..).trans (((hoeFly ..).wl _).trans (bendFly ..).symm)

theorem fenderFly :
    (a ☆ c ☆ d ☆ (e ☆ v ☆ w)).Wing (a ☆ (c ☆ d ☆ (e ☆ v)) ☆ w)
      (fender ..) (fender ..) :=
  (bendFly ..).symm.trans ((((bendFly ..).wr _).trans (bendFly ..)).wr _)

end Lanyard

open Supply Probe Podium Lanyard

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {x : Brine K S U} {z : Bow x} {r : S.Routes} {F G : Face}
  {σ τ : Type} {d : σ → ℕ} {d' : τ → ℕ}

namespace Tusk

variable {J : Type} {V : UFrame J} {y : Brine K S V} {w : Bow y}
  {b : U.Branch V} {g : SSP.Gate x.W y.W} {H : Flight z w b g}
variable {a : Tusk z r F G d d'} {c : Tusk w r F G d d'} (v : Mate H a c)
variable {u : Address z F G (joint r)} {u' : Address w F G (joint r)}
  (q : Twin H u u')
  {e : z.Cell F (small r)} {e' : w.Cell F (small r)}
  (p : Bird H e e')
  (t : Line ℚ d) (s : Line ℚ d')

/-! Pocketing the address. -/

theorem Twin.splitSFly (i : Disjoint F.slots G.slots) :
    (q.bud i).box.Wing (q.leftS.box ☆ q.baseS.box) (u.splitS i) (u'.splitS i) :=
  Bud.unpack _ _ _ _ _
    (Palm.Pas.inv (f := fun _ => tLUnit _) (g := fun _ => tLUnit _) q.palm.lunit)

theorem Twin.splitTFly (i : Disjoint F.slots G.slots) :
    (q.bud i).box.Wing (q.leftT.box ☆ q.rightT.box) (u.splitT i) (u'.splitT i) :=
  Bud.unpack _ _ _ _ _
    (Palm.Pas.inv (f := fun _ => tRUnit _) (g := fun _ => tRUnit _) q.palm.runit)


theorem Twin.lossTFly :
    (p.bud.box ☆ q.leftT.box).Wing (q.baseT p).box (u.lossT e) (u'.lossT e') := by
  cases q with
  | @plain d d' h =>
    exact ((Bud.void ((Twin.plain (H := H) (F := F) (d := d) (d' := d') h).leftT)
      (fun _ => .refl _) (fun _ => .refl _) H.helm.unit.pas_aid).wl p.bud.box).trans p.bud.box.right
  | @pair c c' d d' l w r v =>
    let twin := Twin.pair (H := H) (c := c) (c' := c') (d := d) (d' := d') l w r v
    exact (Bud.unpack p.bud twin.leftT (twin.baseT p)
      (fun _ => .refl _) (fun _ => .refl _) (Palm.pas_aid _)).symm

namespace Mate

theorem lossSFly :
    (q.leftS.box ☆ v.X.reel t).Wing (v.xsReel q t) (a.lossS u t) (c.lossS u' t) := by
  cases q with
  | @plain d d' h =>
    exact ((Bud.void ((Twin.plain (H := H) (F := F) (d := d) (d' := d') h).leftS)
      (fun _ => .refl _) (fun _ => .refl _) H.helm.unit.pas_aid).wr (v.X.reel t)).trans (v.X.reel t).left
  | pair => exact Folio.Flies.refl _

theorem patchSFly :
    ((q.bud a.split).box ☆ v.X.reel t).Wing (v.xsReel q t ☆ q.baseS.box)
      (a.patchS u t) (c.patchS u' t) :=
  ((q.splitSFly a.split).wr _).trans ((rakeFly ..).trans ((v.lossSFly q t).wr _))

theorem patchTFly :
    (v.Y.stamp ☆ (q.bud a.split).box).Wing (q.leftT.box ☆ (v.Y.stamp ☆ q.rightT.box))
      (a.patchT u) (c.patchT u') :=
  ((q.splitTFly a.split).wl _).trans (hoeFly ..)


abbrev knotS := v.X.stamp ☆ (q.bud a.split).box ☆ (p.bud.box ☆ v.X.reel t)

abbrev knotT := v.Y.stamp ☆ (q.bud a.split).box ☆ (p.bud.box ☆ v.Y.reel s)

theorem aftSFly :
    (v.knotS q p t).Wing (v.billS q p t ☆ q.baseS.box)
      (a.aftS u e t) (c.aftS u' e' t) :=
  (slipFly ..).trans (((v.patchSFly q t).wl _).trans (bendFly ..).symm)

theorem aftTFly :
    (v.knotT q p s).Wing ((q.baseT p).box ☆ v.billT q s)
      (a.aftT u e s) (c.aftT u' e' s) :=
  ((v.patchTFly q).wr _).trans ((slipFly ..).trans (((swapFly ..).trans (q.lossTFly p)).wr _))


theorem foreSFly :
    (v.film q p t s).Wing (v.Y.stamp ☆ v.knotS q p t ☆ v.Y.reel s)
      (a.foreS u e t s) (c.foreS u' e' t s) :=
  (((swapFly ..).wr _).wr _).trans (fenderFly ..)

theorem foreTFly :
    (v.film q p t s).Wing (v.X.stamp ☆ v.knotT q p s ☆ v.X.reel t)
      (a.foreT u e t s) (c.foreT u' e' t s) :=
  ((rakeFly ..).wl _).trans (fenderFly ..)

theorem rudderSFly :
    (v.Y.stamp ☆ (v.billS q p t ☆ q.baseS.box) ☆ v.Y.reel s).Wing (v.film q p t s)
      (a.rudderS u e t s) (c.rudderS u' e' t s) :=
  (((v.aftSFly q p t).symm.wl _).wr _).trans (v.foreSFly q p t s).symm

theorem rudderTFly :
    (v.X.stamp ☆ ((q.baseT p).box ☆ v.billT q s) ☆ v.X.reel t).Wing (v.film q p t s)
      (a.rudderT u e t s) (c.rudderT u' e' t s) :=
  (((v.aftTFly q p s).symm.wl _).wr _).trans (v.foreTFly q p t s).symm

end Mate
end Tusk
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
