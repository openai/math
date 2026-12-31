module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Gamma
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Stand
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Cross
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Switch
public import OAI.NumberTheory.Langlands.LatticeModifications.KerfNoon
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Adapter

/-!
## Transferring a resize through Width-Gamma
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine DG Cache Filter Topology

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]

open Stand
open scoped Ac
variable {P : PairYears K S} {s : P.Slides} {r : ℝ}
  (h : P.Regular U r s)
  {M : Type} [GeneralizedBooleanAlgebra M]

/-- A pair of compatible mints. -/
def Partners (F : Face) (Y : Gleaner P.wide U m) (Z : Gleaner P.yr U m) : Prop :=
  Y.Good 1 ∧ Z.Good 1 ∧
  Nonempty (Draw P.wide U F m Y) ∧ Nonempty (Draw P.yr U F m Z) ∧
  ∃ φ : Z.metal.C ⟶ Y.metal.C, φ.Shows Z.metal.price Y.metal.price r ∧
    Nonempty (Z.up ⋙ φ.h ≅ h.incl.inRoll ⋙ Y.up)

lemma meal_sq {bt n} (a : P.Both U bt n F m)
    {b b' : Batch (P.yr.machine m).N} (f : Tape (P.yr.machine m) b b') :
    mealMap U (P.wide.lamp m) f ≫ shorten h m b' =
      shorten h m b ≫ h.incl.inRoll.map (mealMap U (P.yr.lamp m) f) := by
  refine h.relayable.down_nat' _ _ _ (a.ok b) _ _ _ (a.ok b')
    (f.map (P.wide.lamp m)) (f.map (P.yr.lamp m)) ?_
  exact h.usable.mono fun i hi => hi.choose_spec.natural ((P.yr.machine m).fire i (f.val i))

/-- The plate before choosing a width. -/
abbrev throughNoon (c : S.Scenery) (m : S.Records) (U : UFrame I) (F : Face)
    (v : (c.noonSeeds m U F).Obj) (p : Sheet (c.machine m).N Idle) : Sheet (c.machine m).N Idle :=
  (c.stamp m F).sheet Idle * (c.noonHedge m U F).grove.sheet v * p

lemma transfer {bt n} (a : P.Both U bt n F m)
    (gamma : P.GammaWidth U F m h)
    {Y : Gleaner P.wide U m} {Z : Gleaner P.yr U m}
    (partners : Partners h F Y Z)
    {R : Row M (Stand.venue P.wide U F m).C.Obj}
    {T : Row M (Stand.venue P.yr U F m).C.Obj}
    {v : (P.yr.scenery.noonSeeds m U F).Obj} (z : R.src ≅ (gen P.wide U F m).obj v)
    (z' : T.src ≅ (gen P.yr U F m).obj v)
    {p} (mix : P.Sampled U F m p) {ow ob}
    {c : Recipe U (P.wide.lamp m) M} {d : Recipe U (P.yr.lamp m) M}
    {Ω ℓ b}
    {f : Tape (P.yr.scenery.machine m) (throughNoon P.yr.scenery m U F v p).box b}
    (ew : Earns P.wide U m F c Ω R v z.hom ⟨p,ow⟩ ℓ b f)
    (eb : Earns P.yr U m F d Ω T v z'.hom ⟨p,ob⟩ ℓ b f) :
    let Γ := see P.wide U F m Y ⟨p,ow⟩
    let X : (Stand.venue P.yr U F m).C.Obj ⥤ (Stand.venue P.wide U F m).C.Obj :=
      (P.widen U .direct F m).h
    Switched Y.up
      (due P.wide U m c Ω ℓ b)
      ((due P.yr U m d Ω ℓ b).map h.incl.inRoll)
      (shorten h m b)
      (R.map Γ)
      ((T.map X).map Γ)
      (Γ.map (z.hom ≫ (P.resize U F m .direct).app v ≫ X.map z'.inv)) := by
  rcases partners with ⟨yw,yb,⟨y⟩,⟨u⟩,φ,k,⟨j⟩⟩
  obtain ⟨w,ew⟩ := ew
  obtain ⟨w',eb⟩ := eb
  obtain ⟨i,iw⟩ := ew Y yw y
  obtain ⟨i',ib⟩ := eb Z yb u
  let plate := throughNoon P.yr.scenery m U F
  let shortenPlate := shorten h m (plate v p).box
  let Square := Aligned (P.widen U .direct F m).h j
    ((P.resize U F m .direct).app v) shortenPlate
  refine switch (z := z) (z' := z') (b := j) (s := shortenPlate)
    iw ib ?_ (meal_sq h a f)
  refine adapt_draw w (fun Γ α =>
    Square Γ α (see P.yr U F m Z ⟨p,ob⟩) (take u _ _ w').hom) ?_ y
  intro y
  refine adapt_draw w' (Square _ (y.iso _ _ w).hom) ?_ u
  intro u
  -- Instantiate Gamma, restating it with the neutral plate to control reduction.
  let Γ := (bill P.wide U F m).studio.seen F.cone .direct Y ⟨p,ow⟩
  let Γ' := (bill P.yr U F m).studio.seen F.cone .direct Z ⟨p,ob⟩
  have hi : ∃ e : (P.widen U .direct F m).h ⋙ Γ ≅ Γ' ⋙ φ.h,
      ∀ i (live : F.plainHead.Live (plate i p).tag),
        Γ.map ((P.resize U F m .direct).app i) ≫
            e.hom.app ((P.yr.plate U .direct F m).gen.obj i) ≫
            (φ.h.mapIso (u.iso i ⟨p,ob⟩ live) ≪≫ j.app _).hom =
          (y.iso i ⟨p,ow⟩ live).hom ≫ Y.up.map (h.raw (m := m) (plate i p)) :=
    gamma p mix ow ob Y Z yw yb y u φ k j
  -- Abstract even liveness at the neutral plate, avoiding a direct test w vs w'.
  suffices ∀ _ : F.plainHead.Live (plate v p).tag, _ from this w
  exact fun live => hi.imp fun _ g => g v live

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
