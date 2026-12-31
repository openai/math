module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Canopy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Medal

/-!
# Yoke computation: at a strip, revenue assemblies prescribe the placement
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

variable {t : Twin} {σ : Strait t} {ρ : Jacquard a M} {τ : Jacquard o M} {Ω : M}

abbrev ocean (a : Room K r) (t : Twin) := a.raw.harbor a.U t.face a.recd

abbrev bridge (e : Link a o) (t : Twin) :
    Projector (ocean a t) (ocean o t) e.b :=
  e.k.calendar.harbor t.face _ _

abbrev mirror (e : Link a o) (t : Twin) :=
  Flash.combined e.b (ocean o t).H

open Projector

abbrev front (h : (bridge e t).Plugged) (n : Mint (mirror e t)) : MintHere a :=
  plaque n h.flash.left

abbrev back (n : Mint (mirror e t)) : MintHere o :=
  plaque n (Flash.right e.b (ocean o t).H)

theorem good_front (h : (bridge e t).Plugged) {n : Mint (mirror e t)}
    (k : n.Good 1) : (front h n).Good 1 :=
  good_plaque k h.flash.left_scales

theorem good_back {n : Mint (mirror e t)} (k : n.Good 1) : (back n).Good 1 :=
  good_plaque k (Flash.right_scales ..)

abbrev payment (h : (bridge e t).Plugged) (n : Mint (mirror e t))
    {d : (bridge e t).Band} {x : LotBatch a} {y : LotBatch o}
    (s : Strip d x y) (ok : Holds (ocean a t) x) :=
  n.up.map ((s.place h).total ok).hom

theorem paid [MedalLaw] [LengthComplete (mirror e t).C]
    (k : Ticket e σ ρ τ)
    (a₀ : Abundant σ ρ Ω) (o₀ : Abundant σ τ Ω)
    (h : (bridge e t).Plugged) (n : Mint (mirror e t))
    {d : (bridge e t).Band} {x : LotBatch a} {y : LotBatch o} {q : Qty}
    (w : σ.Wide q) (hx : Buoyant t.face q x) (hy : Buoyant t.face q y)
    (s : Strip d x y) (ok : Holds (ocean a t) x) :
    ((coin ρ Ω q x).map (front h n).up).Visa
      ((coin τ Ω q y).map (back n).up) (payment h n s ok) := by
  obtain ⟨_,_,_,sx⟩ := hx
  obtain ⟨_,_,_,sy⟩ := hy
  obtain ⟨_,f,_⟩ := k.liveLeft
  obtain ⟨_,g,_⟩ := k.liveRight
  have := a₀.funds.complete
  have := o₀.funds.complete
  exact visa_plaque (x := coin ρ Ω q x) (y := coin τ Ω q y)
    (N := mirror e t) (X := till a) (Y := till o) (f := h.flash.left)
    (g := Flash.right e.b (ocean o t).H) n h.flash.left_scales (Flash.right_scales ..)
    (a₀.funds.collects Ω (f.earns w sx)) (o₀.funds.collects Ω (g.earns w sy))
    ((s.place h).total ok) (k.cross h s w sx ok)

set_option backward.isDefEq.respectTransparency.types false in
/-- Window germ from specified mint. -/
structure Visit (σ : Strait t) (v : JointWord a t) (D : MintHere a) where
  good : D.Good 1
  draw : DrawHere a t D
  p : JointTest a t
  wide : σ.Wide (price p (header v))
  white : day p (header v)

variable {v : JointWord a t} {D : MintHere a}

abbrev Visit.win (x : Visit σ v D) : Window σ v D.metal :=
  ⟨D.lift,x.good,x.draw,x.p,x.wide,x.white⟩

abbrev Visit.core (x : Visit σ v D) := lot (canon a t) x.p (heartwood v)

abbrev Visit.qty (x : Visit σ v D) := price x.p (header v)

lemma Visit.buoy (x : Visit σ v D) (a₀ : Abundant σ ρ Ω) :
    Buoyant t.face x.qty x.core :=
  a₀.flush.buoy (u := heartwood v) x.white

variable {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    (W : u.Awake t.face (joint r))

/-- Computation on the paired tick of two windows. -/
def Calculates (h : (bridge e t).Plugged) (n : Mint (mirror e t))
    (x : Visit σ v (front h n)) (y : Visit σ (W.echo v) (back n)) : Prop :=
  y.qty = x.qty ∧ ∃ (c : x.win.look ≅ (e.pass t.face (joint r)).h ⋙ y.win.look)
    (d : (bridge e t).Band) (s : Strip d x.core y.core) (ok : Holds (ocean a t) x.core),
    x.win.center.inv ≫ c.hom.app _ ≫ y.win.look.map (carried v W).hom ≫ y.win.center.hom =
      payment h n s ok

variable [WakeLaw] [Db.Law] [S.Pulls] [a.U.CI] [o.U.CI]
    [PrismLaw] [Probe.PricingAPI] [InkLaw] [Rollout.Tools]
    [MedalLaw] [LengthComplete (mirror e t).C]

theorem agree_of_calculates (k : Ticket e σ ρ τ)
    (a₀ : Abundant σ ρ Ω) (o₀ : Abundant σ τ Ω)
    (h : (bridge e t).Plugged) (n : Mint (mirror e t))
    (x : Visit σ v (front h n)) (y : Visit σ (W.echo v) (back n))
    (z : Calculates W h n x y) :
    x.win.Agrees y.win (F := (e.pass t.face (joint r)).h) (W.start v (.unit g)) ρ τ Ω := by
  obtain ⟨p,c,_,s,ok,q⟩ := z
  apply Window.crown W x.win y.win a₀ o₀ c
  rw [q]
  have hy := y.buoy o₀
  rw [p] at hy
  change ((coin ρ Ω x.qty x.core).map (front h n).up).Visa
    ((coin τ Ω y.qty y.core).map (back n).up) _
  rw [p]
  exact paid k a₀ o₀ h n x.wide (x.buoy a₀) hy s ok

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
