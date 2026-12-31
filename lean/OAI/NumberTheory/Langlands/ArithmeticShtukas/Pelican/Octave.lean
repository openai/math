module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Audit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Beaming
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Dial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Rail.Tick
import OAI.NumberTheory.Langlands.Cuts.LayerCut

/-!
# An octave

Arrange for an action via a dial. Cells give action designs X → U.
Their rail combines sampling on X with tests ("stops") U → Y.
Meter: a light out of Y, used along a tail.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open _root_.CategoryTheory Filter DG LatticeModifications Cache Probe

set_option backward.isDefEq.lazyProjDelta false

/-- Sampling category, linear. -/
structure Choir (X : DGCat.{0}) where
  Index : Type
  [cat : SmallCategory Index]
  [add : Preadditive Index]
  [lin : Linear ℚ Index]
  seed : Index ⥤ X.Obj

attribute [instance] Choir.cat Choir.add Choir.lin

structure Stops (U Y : DGCat.{0}) where
  rail : Rail U Y
  test : rail.shape.Obj → Enh U Y
  test_h (i) : (test i).h = rail.see i

structure Tuner (Y : DGCat.{0}) where
  metal : Metal
  σ : Type
  [fin : Fintype σ]
  d : σ → ℕ
  light : Light Y metal d
  zone : Set (σ → ℚ)

attribute [instance] Tuner.fin

namespace Stops

variable {U Y : DGCat.{0}}

abbrev Pos (s : Stops U Y) := s.rail.shape.Obj

def Clear (s : Stops U Y) : Prop :=
  ∀ a b, (∀ i j, Y.NoNeg (s.rail.spot a i) (s.rail.spot b j)) → s.rail.Focus a b


@[instance_reducible]
def one (Y : DGCat.{0}) : Stops Y Y where
  rail := Rail.single Y
  test _ := Y.eta
  test_h _ := DGCat.eta_h _

lemma clear_one (Y : DGCat.{0}) : (one Y).Clear :=
  fun _ _ h => Rail.focus_single (h () ())

variable {ι : Type}

@[instance_reducible]
def probe (d : ι → ℕ) (S : Set (ι → ℚ)) (Y : DGCat.{0}) :
    Stops (cat ℚ d Y) Y where
  rail := Rail.patch d S Y
  test i := (vert Y (corner d i.val)).enh
  test_h _ := Strict.enh_h _

lemma clear_probe [Finite ι] [SubLine.PatchAPI.{0}] [Stable Y]
    {d : ι → ℕ} {S} (p : SubLine.Patch S) : (probe d S Y).Clear :=
  fun _ _ h => Rail.focus_patch p (fun _ m _ n => h ⟨_,m⟩ ⟨_,n⟩)

end Stops

variable {X U Y : DGCat.{0}}

namespace Tuner

variable (t : Tuner Y)

abbrev Z := t.metal.C
abbrev price := t.metal.price
abbrev Label := ↥t.zone
abbrev read := battery t.light t.zone
abbrev scan := Scanner.scan t.metal t.light

def Pure (y : Y.Obj) : Prop :=
  ∀ i : t.Label, t.metal.ok ((t.read i).ob y)

variable [Stable Y]

structure Live (p : Price Y.triCat) : Prop where
  dash : Dash p t.light
  zone : t.zone ∈ atTop

namespace Live

variable {t} {p : Price Y.triCat} (h : t.Live p) {x y : Y.Obj}

include h

lemma good : t.scan.Good := h.dash.scan

lemma warm (k : t.Pure x) : t.scan.Warm x := by
  refine mem_of_superset h.zone fun i m => ?_
  have a := Metal.ok_zero h.good.metal (k ⟨i,m⟩)
  exact a

lemma neg (a : t.Pure x) (b : t.Pure y) : Y.NoNeg x y :=
  h.good.noNeg (h.warm a) (h.warm b)

lemma sep (a : t.Pure x) (b : t.Pure y)
    (f g : x ⟶ y) (e : ∀ i, (t.read i).h.map f = (t.read i).h.map g) : f = g :=
  h.good.faithful (h.warm a) (h.warm b) f g (mem_of_superset h.zone fun i m => by
    have k := e ⟨i,m⟩
    rw [read,battery,meter_h] at k
    exact k)

lemma beacon [Price.RelationAPI] [Price.Brody] [ForecastAPI] [BoxedAPI] [PricingAPI] :
    Beacon p t.price t.read := h.dash.beacon h.zone

end Live
end Tuner

variable [Stable X] [Stable U] [Stable Y]

structure Octave (X U Y : DGCat.{0}) [Stable X] [Stable U] [Stable Y] where
  x : Price X.triCat
  u : Audit U Y
  y : Price Y.triCat
  choir : Choir X
  stops : Stops U Y
  tuner : Tuner Y

namespace Octave

variable (o : Octave X U Y)

abbrev rail := (Rail.atGen o.choir.seed U).comp o.stops.rail
abbrev Slot := o.rail.shape.Obj
abbrev vv (i : o.choir.Index) := o.choir.seed.obj i

structure Tuned : Prop where
  rep : Repertoire o.x o.choir.seed
  up : o.u.Detects
  yp : o.y.DirectComplete
  clear : o.stops.Clear
  live : o.tuner.Live o.y

structure Clear (F : Enh X U) : Prop where
  bounded : o.u.Safe o.x o.y F
  pure : ∀ s, o.tuner.Pure (o.rail.spot F s)

theorem focus {o : Octave X U Y} [RoofLaw] (t : Tuned o)
    {F G : Enh X U} (f : o.Clear F) (g : o.Clear G) :
    o.rail.Focus F G := by
  have p (i j) : o.stops.rail.Focus (F.ob (o.vv i)) (G.ob (o.vv j)) :=
    t.clear _ _ (fun k l => t.live.neg (f.pure (i,k)) (g.pure (j,l)))
  exact (Rail.focus_atGen (t.up.ties t.rep t.yp f.bounded g.bounded
    (fun i j => (p i j).noNeg))).comp p

variable {r : Type}

lemma separated {o : Octave X U Y} [RoofLaw]
    (t : Tuned o) {F : r → Enh X U} (f : ∀ x, o.Clear (F x)) :
    Dial.Separated o.rail o.tuner.read F where
  focus x y := focus t (f x) (f y)
  neg x y i j := t.live.neg ((f x).pure i) ((f y).pure j)
  sep x y i j := t.live.sep ((f x).pure i) ((f y).pure j)

  zneg x y i j l := o.tuner.price.noNeg ((f x).pure i l).1 ((f y).pure j l).2

abbrev Score (J : DGCat.{0}) (r : Type) :=
  Dial J o.tuner.Z o.Slot o.tuner.Label r

/-- An octave playing on raw cell arrows, matching joint sensors at every slot. -/
structure Plays [SmallCategory r] {J : DGCat.{0}} [Stable J]
    (p : Price J.triCat) (a : r ⥤ J.Obj)
    (F : r → Enh X U) (d : o.Score J r) : Prop where
  clear : ∀ x, o.Clear (F x)
  responds : d.Resonates o.rail o.tuner.read a F
  bounded : d.Bounded p o.tuner.price

variable {o} {J : DGCat.{0}} [Stable J] {p : Price J.triCat}
    [SmallCategory r] [Preadditive r] [Linear ℚ r]
    {a : r ⥤ J.Obj} {F : r → Enh X U} {d : o.Score J r}
    [RoofLaw] [Price.RelationAPI] [Price.Brody] [ForecastAPI] [BoxedAPI] [PricingAPI]

theorem Plays.redirect {J' : DGCat.{0}} [Stable J'] {p' : Price J'.triCat} {G : Enh J' J}
    {r' : Type} [SmallCategory r'] {a' : r' ⥤ J'.Obj} {χ : r' → r} {w : r' → Brand J.Obj}
    (pl : o.Plays p a F d) (t : o.Tuned)
    (rep : Repertoire p a) (g : p'.MapBounded p G.h)
    (start : ∀ x, Brand.Fits (w x) (G.ob (a'.obj x)) (a.obj (χ x))) :
    o.Plays p' a' (F ∘ χ) (d.redirect G χ w) where
  clear x := pl.clear (χ x)
  bounded := pl.bounded.redirect g χ w
  responds :=
    ⟨pl.responds.hum.redirect start,fun f => Dial.plays_redirect start (a'.map f)
      (pl.responds.plays_all (separated t pl.clear) pl.bounded rep t.live.beacon t.yp
        t.live.good.metal.complete.direct)⟩

end Octave
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
