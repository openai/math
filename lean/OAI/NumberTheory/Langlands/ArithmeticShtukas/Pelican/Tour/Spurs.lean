module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Tour.Bridle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Buff

/-!
# Compatibility on matched addresses

Pointwise twinkles assemble to shimmer.
-/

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


open Hall

namespace Tour

variable (W : u.Awake (x.F ∪ y.F) (joint r))
variable {N : Pier} (h : t.Good δ)
    (α : Stage c.D a N.A H) (β : Stage c.D o N.O H)
    (L : Marker a o g x.F y.F → Leg (ports e x.F) N)
    (U : u.Awake H (big r))
    (i : c.D.Input a) (j : c.D.Input o)
    (b : PairCell t.wx.low (decode i) (decode j))
    (k : α.stops.Pos) (l : β.stops.Pos) (r₁ : α.buoy.T) (r₂ : β.buoy.T)


abbrev Radio (v : c.D.Tag a) (w : c.D.Tag o) :=
  Palm u.helm ((α.harp.tank v i k).target r₁) ((β.harp.tank w j l).target r₂)

abbrev Call :=
  ∀ (v : c.D.Addressing a) (w : c.D.Addressing o) (_ : t.Harness v w),
    Radio (u := u) α β i j k l r₁ r₂ v.tag w.tag

abbrev Heard {v v' : c.D.Tag a} {w w' : c.D.Tag o}
    (f : c.D.Send v v') (g : c.D.Send w w')
    (p : Radio (u := u) α β i j k l r₁ r₂ v w)
    (p' : Radio (u := u) α β i j k l r₁ r₂ v' w') :=
  ∃ q q', p.Rel p' q q' ∧
    ((α.harp.tank v i k).spot r₁).Seen ((α.harp.tank v' i k).spot r₁)
      ((α.harp.scan i k r₁).h.map (c.D.ship f)) q ∧
    ((β.harp.tank w j l).spot r₂).Seen ((β.harp.tank w' j l).spot r₂)
      ((β.harp.scan j l r₂).h.map (c.D.ship g)) q'

abbrev high := stopLeg (e := e) α β k l

abbrev chord (m) :=
  tip ((high (e := e) α β k l).comp (L m)) (c.D.actor i) b.puff.signal


structure Twinkles
    (tag : Brand (Enh (home a H) o.br.C))
    (p : Call (t := t) α β i j k l r₁ r₂) : Prop where
  stop : (high (e := e) α β k l).Fits
  meter : (meterLeg (e := e) (g := g) α β r₁ r₂ tag).Fits
  glitter {v w} (d : t.Harness v w) :
    Glitters α β U (α.harp.tank v.tag i k) (β.harp.tank w.tag j l)
      tag (chord α β L i j b k l (h.mark d)) (p v w d)
  heard {v v' w w'} (d : t.Harness v w) (d' : t.Harness v' w')
      (f : c.D.Send v.tag v'.tag) (g : c.D.Send w.tag w'.tag)
      (tr : (d.pair W).bud.Trades (d'.pair W).bud f.shoot g.shoot) :
    Heard α β i j k l r₁ r₂ f g (p v w d) (p v' w' d')


abbrev Pulsing :=
  ∀ i j b l r₂, ∃ k r₁ tag p, Twinkles W h α β L U i j b k l r₁ r₂ tag p

variable {W h α β L U i j b k l r₁ r₂}

@[instance_reducible]
def play (p : Call (t := t) α β i j k l r₁ r₂) :
    ∀ {q} (d : t.Lead q), Radio (u := u) α β i j k l r₁ r₂ d.left d.right
  | _,.matched e => p _ _ e


lemma Twinkles.shimmer {tag p}
    (x : Twinkles W h α β L U i j b k l r₁ r₂ tag p) (r : t.Roster) :
    Shimmer (r.spine W) α β (L ∘ r.marks h) U i j b.puff.signal k l r₁ r₂ tag
      (fun q => play p (r q)) := by
  have gl {q} (d : t.Lead q) :
      Glitters α β U (α.harp.tank d.left i k) (β.harp.tank d.right j l)
        tag (chord α β L i j b k l (d.marker h)) (play p d) := by
    obtain ⟨e⟩ := d
    exact x.glitter e
  refine ⟨x.stop,x.meter,fun q => gl _, ?_⟩
  have hear {q q'} (d : t.Lead q) (d' : t.Lead q')
      (f : c.D.Send d.left d'.left) (g : c.D.Send d.right d'.right)
      (tr : (d.jointPair W).bud.Trades (d'.jointPair W).bud f.shoot g.shoot) :
      Heard α β i j k l r₁ r₂ f g (play p d) (play p d') := by
    obtain ⟨e⟩ := d
    obtain ⟨e'⟩ := d'
    exact x.heard e e' f g tr
  intro q q' f
  obtain ⟨g,tr,ac⟩ := ((r q).jointPair W).issue ((r q').jointPair W) f
  obtain ⟨_,_,k⟩ := hear (r q) (r q') f g tr
  exact ⟨g,_,_,ac,k⟩

lemma Pulsing.accord [Stable N.A] [Stable N.O] {P P'}
    (p : Pulsing W h α β L U)
    (left : ∀ {v w} (d : t.Harness v w), (L (h.mark d)).a = α.design v.tag)
    (right : ∀ {v w} (d : t.Harness v w), (L (h.mark d)).o = β.design w.tag)
    (fits : ∀ m, (L m).Fits)
    (hl : α.Sound P) (hr : β.Sound P')
    (z : t.Roster) :
    Accord (z.spine W) α β (L ∘ z.marks h) := by
  have eq {q} (l : t.Lead q) :
      (L (l.marker h)).a = α.design l.left ∧ (L (l.marker h)).o = β.design l.right := by
    obtain ⟨d⟩ := l
    exact ⟨left d,right d⟩
  refine ⟨fun q => (eq (z q)).1,fun q => (eq (z q)).2, fun _ => fits _,?_⟩
  intro i
  obtain ⟨Y,k⟩ := Echo.exists_right u (decode i).X
  let j : c.D.Input o := encode ⟨t.wx.low.echo (decode i).y,Y⟩ (core i).2
  let b : PairCell t.wx.low (decode i) (decode j) := .pair _ k.some
  refine ⟨j,_,b.puff.fits,fun l m => ?_⟩
  obtain ⟨_,_,_,_,tw⟩ := p i j b l m
  exact ⟨_,_, (tw.shimmer z).carry (fun q => (eq (z q)).1) hl hr⟩

end Tour
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
