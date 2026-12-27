module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.HolLog.LogMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.Cadence.SceneLight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TheoryF
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.ComplexSm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.WeightRes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.Shine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RQI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.HolQI

/-!
# Smooth Kähler purity on the Godement side
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate

namespace Scene

variable {X : Type} [TopologicalSpace X] (C : Scene X)

abbrev aura : Sheaf.Band C.deRham where
  F := C.F
  G p := (C.F p).comap C.deRhamBar
  bar := C.deRhamBar
  invol := C.deRhamBar_involutive
  fg p x a h := by
    change C.deRhamBar x (C.deRhamBar x a) ∈ C.F p x
    rwa [C.deRhamBar_involutive]
  gf _ _ _ := id

theorem dRToRΓ_along (p) : (C.dRF p).Along (C.F p).RΓ C.dRToRΓ.H :=
  C.dRToRΓ_qi.along (C.dRToRΓ_F p) (C.dRToRΓ_F_qi p)

theorem pure_iff_aura :
    C.dR.Pure 0 C.dRF (fun p => (C.dRF p).comap C.dRBar) ↔ C.aura.Pure 0 := by
  refine DG.Pure.transfer C.dRToRΓ.H C.dRToRΓ_along ?_
  intro p
  have b : Function.Involutive C.dRBar := C.dRBar_dRBar
  have d : ((C.dRF p).comap C.dRBar).Along (C.dRF p) C.dRBar.H :=
    DG.along_of_bijective b.bijective fun _ => Iff.rfl
  have t := Sheaf.Map.along_RΓ C.aura.invol (C.aura.fg p) (C.aura.gf p)
  refine ((d.trans (C.dRToRΓ_along p)).trans t).congr fun x => ?_
  change C.deRhamBar.RΓ.H _ = _
  rw [← DG.Hom.H_comm C.dRToRΓ_bar]
  obtain ⟨z,hz,rfl⟩ := DG.exists_cl _ x
  rw [DG.Hom.H_cl,DG.Hom.H_cl]
  exact congrArg C.dRToRΓ.H (DG.cl_congr (b z))

end Scene

end BSD.Plate

/-!
# Logarithmic comparison theorem
-/

namespace BSD.Plate

namespace SNC

open BSD.Common CategoryTheory Filter Set _root_.Topology Topology
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) (r : R →+* ℂ)
  {L : SNC R} {x : K.X.space.pt r} {y : K.U.space.pt r}

theorem broadcast_separate : (K.broadcast r).Separate :=
  fun _ _ _ _ h ha _ => K.sound_sep r h.ne' ha

variable {m : ℤ}

abbrev prismTarget (i : K.Station m) := (K.siteScene r i).aura

theorem site_oneTone (i : K.Station m) : (K.siteScene r i).OneTone :=
  Stage.oneTone_of_unit _ (Stage.deRhamUnit_qi _)

variable [GoodBase R] [LinearOrder K.D.I]

/-- Residue maps to the strata followed by inclusion into smooth forms. -/
def transmission (m) : K.Broadcasts r m :=
  fun i => ((K.station i).holSmooth r).composeLeft (K.D.weightRes (.hol r) m i)

theorem spectrum (m) :
    (K.broadcast r).Spectrum (K.prismTarget r) (K.transmission r m) :=
  (K.broadcast r).spectrum (K.prismTarget r)
    (K.signal_closed r)
    (fun i => (K.site_oneTone r i).spot)
    _ (K.D.weightRes_display (.hol r) m)
    _
    (fun i => (K.station i).holSmooth_qi r)
    (fun i => (K.station i).holSmooth_maps_tail r)
    (fun i n => (K.station i).holSmoothF_qi r n)

theorem received (m) : K.Received r (K.transmission r m) where
  display := (K.spectrum r m).display
  linear i y := (((K.station i).holSmooth_linear r) y).composeLeft
    (K.D.weightRes_linear (.hol r) m i y)
  tone := K.site_oneTone r
  reads i y p h s := by
    have e : K.D.weightRes (.hol r) m i y (K.register r p m h s) = _ :=
      p.weightRes_log (v := .hol r) i y h.mem s.prop.le
    change (K.station i).holSmooth r y (K.D.weightRes (.hol r) m i y _) = _
    rw [e]
    split
    · exact (K.station i).holSmooth_one r y
    · exact map_zero _

theorem broadcast_tuned : K.Tuned r :=
  K.tuned_of_received r fun m => ⟨_,K.received r m⟩

omit [LinearOrder K.D.I] in
theorem clear : (K.broadcast r).Clear := by
  let := K.D.anyOrder
  exact K.broadcast_clear r (K.broadcast_separate r) (K.broadcast_tuned r)

omit [LinearOrder K.D.I] in
theorem sound_qi : (K.sound r).QI :=
  (K.clear r).qi_emit

theorem prism (m) :
    (K.broadcast r).Prism (K.prismTarget r) (K.transmission r m) :=
  (K.received r m).prism (K.clear r) (K.broadcast_tuned r)
    _ (fun _ => rfl) (K.spectrum r m)

end SNC

end BSD.Plate

/-!
# Factoring through Cadence
-/

namespace BSD.Plate

namespace HolLog

open SNC
open scoped BSD.Common.Analytic
local notation "r" => RingHom.id ℂ

variable (K : SNC ℂ) (D : Dia (SNC ℂ))

@[instance_reducible] def resonance : HolLog.Hom (Cadence r) where
  app K := (K.sound r).RΓ
  natural u := DFunLike.congr_fun <|
    (Sheaf.Map.RΓ_comp _ _).symm.trans <|
    (congrArg Sheaf.Map.RΓ (sound_natural r u)).trans (Sheaf.Map.RΓ_comp _ _)

theorem resonance_linear : resonance.Linear ℂ :=
  fun K => (K.sound_linear r).RΓ

theorem resonance_sm :
    ((Cadence.toSm r).app K).comp (resonance.app K) =
      (K.U.holSmooth r).RΓ.comp (restrict.app K) :=
  (Sheaf.Map.RΓ_comp _ _).symm.trans <|
    (congrArg Sheaf.Map.RΓ (K.sound_open r)).trans (Sheaf.Map.RΓ_comp _ _)

theorem resonance_qi : (resonance.app K).QI :=
  Sheaf.Map.QI.RΓ (K.sound_qi r)

theorem resonance_toSm : (Cadence.toSm r).comp resonance = toSm :=
  Theory.Hom.ext fun K => DFunLike.congr_fun (resonance_sm K)

theorem via_toSm : (toSm.app K).QI := by
  rw [← resonance_toSm]
  exact (Cadence.toSm_qi K r).comp (resonance_qi K)

theorem resonance_w (n) :
    (W.eval D n).Along (((Cadence.mh r).eval D).W n) (resonance.ev D) :=
  resonance.ev_weight_along D W (Cadence.mh r).W n n (fun _ => resonance_qi _)
    (fun i => (((D.X i).broadcast r).emit_w _).RΓ)
    (fun i => (((D.X i).broadcast r).emit_w _).qi_restrict_RΓ (((D.X i).clear r).qi_w _))

theorem resonance_f (p) :
    ((F p).eval D).Along (((Cadence.mh r).eval D).F p) (resonance.ev D) :=
  resonance.ev_sub_along D (F p) ((Cadence.mh r).F p) (fun _ => resonance_qi _)
    (fun i => (((D.X i).broadcast r).emit_f _).RΓ)
    (fun i => (((D.X i).broadcast r).emit_f _).qi_restrict_RΓ (((D.X i).clear r).qi_f _))

end HolLog

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
