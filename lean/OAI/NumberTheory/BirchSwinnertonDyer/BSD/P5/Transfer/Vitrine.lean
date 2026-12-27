module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Lift.Vitriol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Braid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Buoy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.InkSlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.PushTame


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P5.Transfer

open P4 OpenPort Depth Wide Laurent Log Invariant _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol

variable {C : Context}

-- Give homomorphism groups the subspace rank topology.
local instance : RankCat (RawOver (block C)) := .pull (RawOver.forget _)

/-- Growth control on forgetting. -/
abbrev tint (C : Context) : TameSys (RawOver (block C)) :=
  C.tame.pull (RawOver.forget _)

lemma tint_preserves (C : Context) :
    (tint C).Preserves (tameSys _) (InkCat.fromRaw C) where
  obj _ := trivial
  map _ _ h := (preserve_stellar C.R.W).map_all h

namespace Braid
variable (x : Braid C) (d : Port)

lemma wash : Lift.All (block C) x.pool.frame := ⟨x.over_frame, x.over_E⟩

lemma deep (v) : Lift.OnBand (block C) (x.pool.coords.band v) where
  incl k l := bandIncl_over C _ x.over_frame v k l
  proj k l := bandProj_over C _ x.over_frame v k l

@[reducible] def original := x.pool.model (places d) 0 (apex d).property

lemma deeper : Lift.OnModel (block C) (x.original d) :=
  let q := model_tame C _ x.over_frame (places d) 0 (apex d).property
  ⟨fun i => q.Γ.obj ⟨(), i⟩, fun i => q.Y.obj ⟨(), i⟩,
    hem_of_tame C q.incl, hem_of_tame C q.proj,
    hem_of_tame C q.ret, hem_of_tame C q.sec,
    fun i => q.gen (fun _ => i) (.const ..) ()⟩

@[reducible] def stain : x.wash.wide.Coords :=
  Lift.coords (x.wash.frame.canPush (RawOver.forget (block C))) (c := x.pool.coords) x.deep

@[reducible] def green : Model x.stain (places d) 0 :=
  Lift.model (x.wash.frame.canPush (RawOver.forget (block C))) (M := x.original d) (x.deeper d)

variable (Y : Primary)

@[reducible] def hue (b : Y.obj.ι) :
    ((x.prim Y).wash.wide.band arch) ⟶ x.bare.wash.wide.band arch :=
  (x.over_badge d Y b).lift ((x.prim Y).wash.band arch) (x.bare.wash.band arch)

lemma fits_hue (b) : (x.hue d Y b).Fits 1 := (x.badge d Y b).fits

end Braid

namespace Firm

variable {I : Type} {d : I → Port} {x : I → Braid C} (h : Firm d x)

include h

lemma wash_tame : Frame.Tame (tint C) Place.sizeR (reach d)
    (fun i => (x i).wash.frame) :=
  Lift.Reflect.frame _ h.clear.frame

lemma green_tame : Model.Tame (tint C) Place.sizeR (reach d)
    (fun i => (x i).green (d i)) :=
  Lift.Reflect.model _ (fun i => (x i).wash.frame.canPush _)
    (h.clear.model (sea d (.refl _)).small (PoleCtrl.zero _) (fun i => (apex (d i)).property))

lemma hue_tame (Y : Primary) (b) :
    Band.MapTame (tint C) (reach d) (fun i => (x i).hue (d i) Y b) :=
  fun _ _ r e => ⟨(h.betaRow_tame Y (.const ..) b r e).app⟩

variable {u : I → ℝ} (r : Lin u (reach d))

/-- The supported cost wide system. -/
@[reducible] def sonar : Sounding (InkCat C) (sea d r) :=
  ⟨_, _, (h.wash_tame.mono r.poly).push (tint_preserves C)⟩

/-- Its literal Laurent model. -/
@[reducible] def buoy : Buoy (h.sonar r) :=
  ⟨_, _, (h.green_tame.mono r.poly).push (tint_preserves C) (fun i => (x i).wash.frame.canPush _)⟩

/-- Betti row signals. -/
@[reducible] def glass (Y : Primary) :
    Glass Y.obj.ι ((h.prim Y).sonar r) (h.bare.sonar r) :=
  let mv : Moderate (reach d) (fun _ => arch.sizeR) := .const ..
  ⟨_, fun b => ((h.hue_tame Y b).push (tint_preserves C) _ _
    ((h.prim Y).wash_tame.band mv) (h.bare.wash_tame.band mv)
    (.one _) (fun i => (x i).fits_hue (d i) Y b)).mono r.poly,
   fun b i => ((x i).fits_hue (d i) Y b).push _ _ _⟩

variable (v : (sea d r).Channel)

lemma raw (k l : Cut u) (i) (z : ℂ) :
    (InkCat.propU C).map (((h.buoy r).raw v k l).atI i) =
    (glimmer z).map ((grotto (x i).pool (v i)).write (k i) (l i)) :=
  (glimmer_static z ((litGallery (x i).pool (v i)).write (k i) (l i))).symm

lemma take (k l : Cut u) (i) (z : ℂ) :
    (InkCat.propU C).map (((h.buoy r).take v k l).atI i) =
    (glimmer z).map ((grotto (x i).pool (v i)).read (k i) (l i)) :=
  (glimmer_static z ((litGallery (x i).pool (v i)).read (k i) (l i))).symm

lemma project (i) (z : ℂ) :
    (InkCat.propU C).map (((h.buoy r).project v).atI i) =
    (glimmer z).map (wetProj (d i) (x i).pool (v i)) := by
  rw [wetProj, glimmer_static]
  refine MatSystem.hom_ext (Mat.ext (fun y j => ?_))
  have a := DSeq.σι_comp_apply (((h.sonar r).wide i).areas ((sea d r).s i))
    (v i) ((h.buoy r).model i).proj y j
  have b := DSeq.σι_comp_apply ((x i).pool.wide.areas ((sea d r).s i))
    (v i) ((x i).original (d i)).proj y j
  exact (congrArg (InkCat.U C).map a).trans ((congrArg (stellar C.R.W).map b).symm)

variable (Y : Primary)

lemma color (b : Y.obj.ι) (k l : Cut u) (i) :
    (InkCat.U C).map (((h.glass r Y).color b k l).cell i) =
      (stellar C.R.W).map (((x i).badge (d i) Y b).band.app
        (((x i).badge (d i) Y b).fits.refl (k i))
        (((x i).badge (d i) Y b).fits.refl (l i))) :=
  congrArg (InkCat.U C).map (Band.Hom.push_app _ _ _ _
    (((x i).fits_hue (d i) Y b).refl _) (((x i).fits_hue (d i) Y b).refl _))

lemma polar (b : Y.obj.ι) (i) (z : ℂ) :
    (InkCat.propU C).map (((h.glass r Y).polar ((h.prim Y).buoy r) (h.bare.buoy r) b).atI i) =
      (glimmer z).map ((x i).badge (d i) Y b).wet := by
  rw [Badge.wet, glimmer_static]
  refine MatSystem.hom_ext ?_
  let A := (x i).prim Y
  let B := (x i).bare
  let m := (x i).hue (d i) Y b
  have f := m.push_laurent (InkCat.fromRaw C)
    ((A.wash.frame.canPush _).band arch) ((B.wash.frame.canPush _).band arch)
    (A.stain.band arch) (B.stain.band arch)
  have g := m.push_laurent (RawOver.forget (block C))
    ((A.wash.frame.canPush _).band arch) ((B.wash.frame.canPush _).band arch)
    (A.stain.band arch) (B.stain.band arch)
  rw [← Band.Hom.faithfulPush_eq] at g
  have e := ((x i).badge (d i) Y b).matches_band.trans (congrArg DSeq.Hom.mat g)
  exact (congrArg (Mat.map (InkCat.U C)) (congrArg DSeq.Hom.mat f)).trans
    (congrArg (Mat.map (stellar C.R.W)) e.symm)

end Firm
end BSD.P5.Transfer

end OAI.NumberTheory.BirchSwinnertonDyer
