module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap.Ground
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Focus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap.Face
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.piComplex.PiParts

/-!
# Receiving the arithmetic signal

Match the ground cochain engines to the arithmetic side of the stage.
We use the strict section into the turned-back ordinary star (`Face`),
the cochain-model restriction QE and the commutation of turning with
wiring.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

open BSD.Common BSD.SharedCat Replay Engine Cascade Layers BSDSpec.Laurent.Layers Unwire
open _root_.CochainComplex CochainComplex mappingFiber Opposite

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes} (r : Ref K)
  {J : Type*} [Category.{0} J] (a : Tag J K S)

private def glass (x : EFin K S ℤ) :
    Face ((singleLoc S ℤ r).obj x.obj) ((ordinary S r).wing.flip.obj x) where
  Y := x.obj.localCochains r
  p := piComplex.parts (fun v : SPlace K S => (x.obj.loc r v.val).cochains)
  loc := x.obj.locMap r
  arrow := piComplex.lift_π _
  middle := Iso.refl _
  side _ := Iso.refl _
  match_arrow v := by
    rw [← Category.assoc]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

private def cross {x y : EFin K S ℤ} (f : x ⟶ y) :
    (glass r x).Step (glass r y) ((singleLoc S ℤ r).map f.hom)
      ((ordinary S r).wing.flip.map f) where
  y := f.hom.localCochains r
  onSide := piComplex.ι_map (fun v : SPlace K S => (f.hom.loc r v.val).cochains)
  loc := CRep.locMap_naturality r f.hom
  middle := (Category.id_comp _).trans (Category.comp_id _).symm
  side _ := (Category.id_comp _).trans (Category.comp_id _).symm

private theorem match_side
    (A : Engine (Domain K S ℤ) (Modules ℤ))
    (X : Side (Broad.loc S r ℤ) (Modules ℤ)) (h : A.F = X.center)
    (hx : Ready (Broad.narrow X).wing) :
    ((Functor.const J).obj A ⋙ Engine.pre (EFin.incl K S ℤ)) = fixed none hx := by
  rcases A with ⟨f,_,_⟩
  obtain rfl : f = X.center := h
  rfl

private theorem center_match :
    small ℤ r (none : Tag J K S) = fixed none (ordinary_polished S r).ready :=
  match_side r (compact S ℤ r) (Broad.ordinary S r ℤ) rfl _

private theorem front_bridge (P) :
    Bridge P (small ℤ r a) (fixed a (ordinary_polished S r).ready) := by
  cases a with
  | none => rw [center_match]; exact Bridge.refl _
  | some b =>
    exact spread_bridge P {
      app := fun x => Functor.whiskerLeft b (glass r x).point
      naturality := fun _ _ f => NatTrans.ext (funext fun j =>
        NatTrans.congr_app (cross r f).point_nat (b.obj j))
    } (fun j x => (glass r x).point_quasi (b.obj j))

private theorem back_bridge (P) :
    Bridge P (small ℤ r a) (fixed a (ambient_polished S r).ready) :=
  (front_bridge r a P).trans (Bridge.symm (Bridge.step
    (fixedMap a _ _ (resRoute S r).wing)
    (fun _ _ _ => fixed_quasi _ _ _ _ _ _ (fun _ _ => resRoute_quasi ..))))

variable {D : Type 1} [LargeCategory D] [Abelian D]

section Wire

variable {C E : Type 1} [LargeCategory C] [Abelian C]
  [LargeCategory E] [Preadditive E] {V : Type} [Finite V]
  (W : C ⥤ D) [W.Additive]

private def listenComm (t : Task J V) :
    (listen C t).flip ⋙ post J W ≅ post _ W ⋙ (listen D t).flip :=
  match t with
  | none => Functor.isoWhiskerLeft
      ((evaluation (Leg V)ᵒᵖ _).obj (op .star))
      (Functor.compConstIso J (W.mapHomologicalComplex _)).symm
  | some b => Functor.isoWhiskerRight (turnComm V W)
      ((Functor.whiskeringLeft _ _ _).obj b)

private theorem wire_bridge (t : Task J V)
    {X : Wing V E C} {Y : Wing V E D} (hx : Ready X) (hy : Ready Y)
    (e : Y.flip ≅ X.flip ⋙ post _ W) (P) :
    Bridge P (fixed t hx ⋙ Engine.post W) (fixed t hy) := by
  let g := Functor.isoWhiskerLeft X.flip (listenComm W t)
  let k := Functor.isoWhiskerRight e.symm (listen D t).flip
  let i : spread (fixed t hx ⋙ Engine.post W) ≅ spread (fixed t hy) := g ≪≫ k
  exact spread_bridge P i.hom fun j M => by infer_instance

private theorem Bridge.ship [PreservesFiniteLimits W] [PreservesFiniteColimits W]
    {A B : J ⥤ Engine E C} {P} (h : Bridge P A B) :
    Bridge P (A ⋙ Engine.post W) (B ⋙ Engine.post W) := by
  induction h with
  | refl => exact Bridge.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  | rel _ _ g =>
    obtain ⟨f, hf⟩ := g
    refine Bridge.step (Functor.whiskerRight f _) fun j M h => ?_
    have := hf j M h
    exact (inferInstance : QuasiIso ((W.mapHomologicalComplex _).map ((f.app j).app M)))

end Wire

variable (W : Modules ℤ ⥤ D) [W.Additive]
  [PreservesFiniteLimits W] [PreservesFiniteColimits W]

theorem floor_bridge (P) :
    Bridge P (floor r a W) (fixed a (art_polished S r W).ready) :=
  ((back_bridge r a P).ship W).trans (wire_bridge W a _ _
    ((flipFunctor _ _ _).mapIso (wiredWingIso W (Layers.ambient S r))) P)

theorem clear_day (t : Almanac S r) (x : EFin K S ℤ) (h : Day t x) (b) :
    Clear t (art S r W) b x := by
  rcases b with ⟨_|v⟩
  · trivial
  intro arch i hi
  let y := (eRes S r v).obj x
  have hz := ModuleCat.isZero_iff_subsingleton.mpr (h v arch (i-1) (by omega))
  exact (W.map_isZero (hz.of_iso
    (asIso (loopH y.obj.cochains (i-1) i (by omega))).symm)).of_iso (zoneIso r W v y i)

/-! ## Recovery theorem -/

variable {r W} {t : Almanac S r} {d : ℤ}
  {pg : Side (eRes S r) D} {e : Route (art S r W) pg}
  (s : Stage t (eRack S r) e d)
  (supply : t.Supply)

include supply

/-- The engine-level comparisons; in particular one can use
`Line.bridge`, `Line.quick_under` on both tasks. -/
theorem floor_line : Line s a (floor r a W) where
  supply := supply
  inputs := floor_bridge r a W
  resolves := floor_resolves r a W t
  clear := clear_day r W t

variable {R : Type} [CommRing R] (u : Style)

/-- Finite read-out with wire-level comparison.
With shape of finite past, any pinned candidate recovers
the unwired diagram via `Pins.dq`. -/
theorem receive (x : J ⥤ FiniteBd K S R) (l : Queue J K S)
    (keeps : Keeps t d l x) (ok : Allowed t u a x) :
    Pins W (capture s a l u x) (feed (small R r a) x) :=
  (floor_line a s supply).pins l W _ (over R r a W) (small_linear R r a) u x
    (small_fin r a x) keeps ok

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap
