module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Machine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.SkyGood
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.EN.Atlas
public import OAI.NumberTheory.Langlands.WireRange
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# The ordinary first engine

We turn any Sky with the ordinary rates into an Engine at the finite
places of the chosen tower. In particular world height agrees with engine
cost, and cut specialization literally reads as solar specialization.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open EN Arrows Arrows.Scene

variable {o : OrdFrame} {B : Base} (T : PlaceTower) {N : Sky o.kit B.R}

abbrev Rated (N : Sky o.kit B.R) : Prop := ∀ A, N.gen.rate A = o.labScale.rate A

namespace Rated

variable (hN : Rated N)

lemma ratesOK (hN : Rated N) : RatesOK N.gen o.plan.N :=
  fun _ h => (hN _).trans h

abbrev world (T : PlaceTower) (N : Sky o.kit B.R) (n : ℕ) :=
  N.world (fun v : FinPlace (T.K n) => B.place _ v.toPlace)

variable [B.Regular] [N.Good]

local instance goodWorld (n : ℕ) : GoodWorld (world T N n) :=
  N.good_world _ fun _ _ h =>
    Base.Regular.coprime _ (fun e => h (Place.finite.inj e))

variable [EmAtlasTheorem]

abbrev atlas (hN : Rated N) (n : ℕ) :=
  (world T N n).atlas o.plan hN.ratesOK fun v => by
    change 0 < (B.place _ v.toPlace).weight
    rw [Base.Regular.weight]
    exact v.toPlace.weight_pos

variable [AtlasTheorem]

abbrev ar (hN : Rated N) (n : ℕ) := (hN.atlas T n).ar

/-- Ordinary engine. -/
@[instance_reducible] def engine (hN : Rated N) : Engine o T where
  G := (hN.ar T 0).G
  L n := (hN.ar T n).L
  gen := (hN.ar T 0).gen
  win n := (hN.ar T n).win
  win_law n := (hN.ar T n).win_law
  sp n := (hN.ar T n).sp
  sp_strict n := (hN.ar T n).sp_strict
  sp_natural n := (hN.ar T n).sp_natural
  d := (hN.ar T 0).d
  d_bdd := (hN.ar T 0).d_bdd
  d_usc := (hN.ar T 0).d_usc
  d_bot := (hN.ar T 0).d_bot
  d_top_ne_bot := (hN.ar T 0).d_top_ne_bot
  d_bip := (hN.ar T 0).d_bip
  d_iso := (hN.ar T 0).d_iso
  angle n X U V s a b := by
    simp_rw [← Base.Regular.weight (B := B) (F := (T.K n).toLField)]
    exact (hN.ar T n).angle X U V s a b

lemma flat (n : ℕ) : ((hN.engine T).ar n).Flat where
  d_nonpos := ((world T N n).flat_atlas _ hN.ratesOK (hN.atlas T n).n_pos).ar.d_nonpos
  d_top := ((world T N n).flat_atlas _ hN.ratesOK (hN.atlas T n).n_pos).ar.d_top

@[instance_reducible] def shift (n : ℕ) : ((hN.engine T).ar n).Stationary :=
  { (hN.atlas T n).stationary with }


/-- Generic indicators on the rows. -/
abbrev indicators (hN : Rated N) :=
  (emScene N.gen _ hN.ratesOK).indicators

/-- Local windows (can be asked for any place). -/
abbrev windows (hN : Rated N) (v : B.R.Place) :=
  (emScene _ o.plan (hN.ratesOK.solar (N.sun v))).windows

lemma mass (F : GField) (m : o.Axes) (W : o.Width) :
    rk (⊤ : (hN.engine T).Slab F m W) = m.r F * W.w := by
  change (len hN.indicators.D).sb (⊤ : Sb (hN.indicators.gen (wire F m W).row)) = _
  rw [Length.sb_top, hN.indicators.len_wire, hN]
  exact vec_rate ..

variable {A : ALab o.kit} (w : o.plan.Wire A)

abbrev generic (x : Sb (hN.indicators.gen w.row)) : Em N.gen A :=
  hN.indicators.lens.readWire w x

lemma height_generic (x : Sb ((hN.engine T).gen w.row)) :
    N.height (hN.generic w x).state = (hN.engine T).h x := by
  rw [generic, Lens.state_readWire]
  refine (WorldLaw.height_push (W := world T N 0) ..).trans ?_
  exact (neg_neg _).symm

abbrev locRead (v : B.R.Place) {a b : ℝ} (x : Sb ((hN.windows v).win w.row a b)) :
    Em (N.loc v) A :=
  ((hN.windows v).lens a b).readWire w x

lemma state_sp (n : ℕ) (v : FinPlace (T.K n))
    (x : Sb ((hN.engine T).gen w.row)) (a b : ℝ) :
    (hN.locRead w (B.place _ v.toPlace) ((hN.engine T).sp n v x a b)).state =
      warm (N.sun _ (dilate (b-a) (hN.generic w x).state)) a := by
  rw [locRead, generic, Lens.state_readWire, Lens.state_readWire,
    ← push_dilate, (N.sun _).map_push, ← push_warm]
  congr 1
  have e := (hN.atlas T n).read_sp hN.indicators
    (fun v => hN.windows (B.place _ v.toPlace)) v (X := w.row) x a b
  refine (congrArg Em.state e).trans ?_
  rw [Em.state_shift]
  rw [← Em.state_dilate]
  rfl

end Rated
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
