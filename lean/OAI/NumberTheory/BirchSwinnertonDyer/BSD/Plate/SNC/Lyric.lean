module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.Vista
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Actual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Valid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.DLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Slice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.J
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Maps

/-!
# Reading analytic logarithmic forms as smooth forms over the interior
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate

namespace SNC

open BSD.Common CategoryTheory Filter Set Topology
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) (r : R →+* ℂ)
  {L : SNC R} {x : K.X.space.pt r} {y : K.U.space.pt r}

/-- Read a log field on the interior. -/
abbrev glide : K.X.Raw →ₐ[ℂ] (K.air r).Form :=
  (K.float r).comp (K.X.slice r)

variable {a b : K.X.Raw} {i : ℤ} {f : K.X.space.All → ℂ}

theorem glide_slice (a) : K.glide r a = K.U.slice r (K.j.raw a) :=
  (QP.slice_raw r _ _).symm

theorem glide_part (i a) :
    K.glide r (K.X.part i a) = (K.air r).part i (K.glide r a) := by
  rw [glide,AlgHom.comp_apply,K.X.slice_part]
  exact (K.air r).pull_part ..

theorem glide_deg (h : K.X.Deg i a) : (K.air r).Deg i (K.glide r a) := by
  change (K.air r).part i _ = _
  rw [← K.glide_part,h.eq]

theorem twins_glide :
    K.Twins r x (K.glide r a) (K.glide r b) ↔ K.X.Match (K.D.punct (.hol r) x) a b := by
  rw [QP.Match,K.punct_iff r,glide_slice,glide_slice]
  exact eventually_congr (.of_forall fun y => K.j.raw_eq_iff ⟨r,y⟩ a b)

abbrev Reads (a : K.X.Raw) (x : K.X.space.pt r) : Prop :=
  K.D.Valid (.hol r) a x

theorem reads_fresh (h : K.Reads r a x) :
    ∀ᶠ y in K.skyline r x, (K.dome r).Good (K.X.slice r a) (K.rise r y) := by
  have hp : ∀ᶠ z in 𝓝 x, K.Reads r a z := h.eventually
  filter_upwards [(K.rise r).tendsto_up x |>.eventually hp] with y hy
  exact (K.X.fresh_iff r ..).mp (hy.fresh (K.rise_mem r y))

theorem above_glide (h : K.Reads r a x) :
    K.Above r (K.glide r a) x :=
  (K.reads_fresh r h).mono fun y hy => hy.pull (K.rise_smooth r y)

theorem d_glide (h : K.Reads r a x) :
    K.Twins r x ((K.air r).d (K.glide r a)) (K.glide r (K.X.d a)) := by
  change K.Twins r x _ (K.float r (K.X.slice r _))
  rw [K.X.slice_d]
  exact (K.reads_fresh r h).mono fun y hy => hy.d_pull (K.rise_smooth r y)

theorem glide_fn (f) : K.glide r (K.X.fn f) = (K.air r).fn (fun y => f (K.sky r y)) := by
  rw [glide_slice,K.j.raw_fn,K.U.slice_fn]; rfl

theorem glide_df (hf : (View.hol r).Reg f x) :
    K.Twins r x (K.glide r (K.X.df f)) ((K.air r).df (fun y => f (K.sky r y))) := by
  rw [← K.X.d_fn,← Stage.d_fn,← K.glide_fn]
  exact (K.d_glide r (.fn hf)).symm

theorem glide_dLog (hf : (View.hol r).Reg f x) :
    K.Twins r x (K.glide r (K.X.dLog f)) ((K.air r).dLog (fun y => f (K.sky r y))) := by
  change K.Twins r x (K.float r (K.X.slice r _)) _
  rw [K.X.slice_dLog]
  have h := ((K.X.reg_hol r f x).mp hf).smooth
  exact ((K.rise r).tendsto_up x |>.eventually h.eventually).mono
    (fun y hy => (K.rise_smooth r y).pull_dLog hy)

theorem glide_smul (f : K.X.space.All → ℂ) (a) :
    K.glide r (f • a) = (fun y => f (K.sky r y)) • K.glide r a := by
  rw [← K.X.fn_mul,map_mul,K.glide_fn,Stage.fn_mul]

theorem glide_surjective : Function.Surjective (K.glide r) := by
  intro a
  obtain ⟨b,rfl⟩ := K.U.slice_surjective r a
  obtain ⟨c,rfl⟩ := K.j.raw_surjective b
  exact ⟨_,K.glide_slice r c⟩

variable {K} in
theorem glide_natural (u : K ⟶ L) (a) :
    K.glide r (u.outer.raw a) = u.innerPull r (L.glide r a) := by
  rw [glide,AlgHom.comp_apply,QP.slice_raw]
  exact u.float_pull r _

end SNC

end BSD.Plate

/-!
# The smooth direct image on analytic pairs
-/

namespace BSD.Plate

namespace SNC

open BSD.Common CategoryTheory Filter Set Topology
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) (r : R →+* ℂ)
  {L : SNC R} {x : K.X.space.pt r} {y : K.U.space.pt r}

/-- Smooth direct image under interior inclusion. -/
abbrev J := (K.air r).jSh (K.rise r)

abbrev spark := (K.air r).spark (K.rise r)
abbrev jBar := (K.air r).jBar (K.rise r)
abbrev jOpen := (K.air r).jOpen (K.rise r)
abbrev jCup := (K.air r).jCup (K.rise r)

variable {K} in
theorem Hom.square (u : K ⟶ L) :
    (K.air r).JSquare (K.rise r) (L.air r) (L.rise r) (u.roof r) (u.gust r) :=
  ⟨u.gust_smooth r,u.winds r⟩

variable {K} in
abbrev Hom.jPull (u : K ⟶ L) :
    (L.J r).Map (u.roof r) (K.J r) := (u.square r).map

theorem jPull_id : (𝟙 K : K ⟶ K).jPull r = (K.J r).id :=
  Stage.JSquare.map_identity

variable {K} in
theorem jPull_comp {N : SNC R} (u : K ⟶ L) (v : L ⟶ N) :
    (u ≫ v).jPull r = (u.jPull r).comp (v.jPull r) :=
  (u.square r).map_trans (v.square r)

/-- Ordinary smooth sheaf included in J. -/
abbrev jPlain := (K.air r).jPlain (K.rise r) (K.dome r) (K.rise_smooth r)

theorem jPlain_germ {a} (ha : (K.dome r).Good a x) :
    K.jPlain r x ((K.dome r).germ x a) = K.spark r x (K.float r a) :=
  Stage.jPlain_germ _ _ _ _ ha

theorem jPlain_injective : (K.jPlain r).Injective := by
  intro x a b e
  obtain ⟨a,ha,rfl⟩ := (K.dome r).exists_germ a
  obtain ⟨b,hb,rfl⟩ := (K.dome r).exists_germ b
  rw [K.jPlain_germ r ha, K.jPlain_germ r hb,
      Stage.spark_eq (K.above_float r ha) (K.above_float r hb)] at e
  exact ((K.twins_float_iff r ha hb).mp e).germ

variable {K} in
abbrev Hom.roofMap (u : K ⟶ L) :
    (L.dome r).deRham.Map (u.roof r) (K.dome r).deRham :=
  (K.dome r).deRhamPull (L.dome r) (f := u.roof r) (u.roof_smooth r)

variable {K} in
theorem jPlain_natural (u : K ⟶ L) :
    (u.jPull r).comp (L.jPlain r) =
    (K.jPlain r).comp (u.roofMap r) := by
  ext x a
  obtain ⟨a,ha,rfl⟩ := (L.dome r).exists_germ a
  change (L.dome r).Good a (u.roof r x) at ha
  change (u.square r).map x (L.jPlain r (u.roof r x) ((L.dome r).germ _ a)) =
    K.jPlain r x ((K.dome r).deRhamPull (L.dome r).toStage (f := u.roof r) (u.roof_smooth r) x ((L.dome r).germ _ a))
  rw [L.jPlain_germ r ha,(u.square r).on_spark (L.above_float r ha),
      (K.dome r).deRhamPull_germ _ (u.roof_smooth r) ha, K.jPlain_germ r (ha.pull (u.roof_smooth r _))]
  rw [u.float_pull]

end SNC

end BSD.Plate

/-!
# Holomorphic log → smooth direct image
-/

namespace BSD.Plate

namespace SNC

open BSD.Common CategoryTheory Filter Set Topology
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) (r : R →+* ℂ)
  {L : SNC R} {x : K.X.space.pt r} {y : K.U.space.pt r}

/-- Holomorphic logarithmic de Rham sheaf in analytic site. -/
abbrev Lyric : Sheaf (K.X.space.pt r) := K.D.forms (.hol r)

abbrev lyrGerm (x) (a : K.X.Raw) : (K.Lyric r).stalk x := K.D.germ (.hol r) x a

abbrev lyrW (i : ℤ) : (K.Lyric r).Sub := K.D.W (.hol r) i
abbrev lyrCup : (K.Lyric r).Pair (K.Lyric r) (K.Lyric r) := K.D.mul (.hol r)

variable {K} in
abbrev Hom.lyrPull (u : K ⟶ L) : (L.Lyric r).Map (u.roof r) (K.Lyric r) :=
  K.D.formsPull L.D (.hol r) u.outer u.mapsTo

theorem exists_lyrGerm (a : (K.Lyric r).stalk x) :
    ∃ b, K.Reads r b x ∧ K.lyrGerm r x b = a :=
  K.D.exists_germ (.hol r) a

theorem reads_smul {a} (h : K.Reads r a x) (z : ℂ) : K.Reads r (z • a) x :=
  h.smul (.val (v := .hol r) z)

theorem lyrGerm_smul {a} (h : K.Reads r a x) (z : ℂ) :
    K.lyrGerm r x (z • a) = z • K.lyrGerm r x a :=
  h.germ_smul z

open Stage

theorem isMap_sound :
    (K.D.pre (.hol r)).IsMap (.id _) ((K.air r).jPre (K.rise r)) 0 (fun a => K.glide r a.un) :=
  .mk₀ (fun _ _ => K.above_glide r)
    (fun _ _ h => by rw [jPre_null, ← map_zero (K.glide r)]; exact (K.twins_glide r).mpr h)
    (fun a b => map_add _ a.un b.un)
    (fun _ _ => K.glide_part ..)
    (fun _ _ h => (jPre_rel ..).mpr (K.d_glide r h))

/-- Log comparison map on compactification. -/
def sound : (K.Lyric r).Hom (K.J r) := (K.isMap_sound r).map

theorem sound_germ {a} (h : K.Reads r a x) :
    K.sound r x (K.lyrGerm r x a) = K.spark r x (K.glide r a) :=
  (K.isMap_sound r).map_germ _ h.pre_good

theorem sound_linear : (K.sound r).Linear ℂ := by
  intro x z a
  obtain ⟨a,h,rfl⟩ := K.exists_lyrGerm r a
  rw [K.sound_germ r h, ← K.lyrGerm_smul r h z, K.sound_germ r (K.reads_smul r h z), map_smul]
  exact Stage.spark_smul (K.above_glide r h) z

theorem sound_injective : (K.sound r).Injective := by
  intro x a b e
  obtain ⟨a,h,rfl⟩ := K.exists_lyrGerm r a
  obtain ⟨b,k,rfl⟩ := K.exists_lyrGerm r b
  rw [K.sound_germ r h, K.sound_germ r k,
      Stage.spark_eq (K.above_glide r h) (K.above_glide r k)] at e
  exact (h.germ_eq k).mpr ((K.twins_glide r).mp e)

theorem lyrCup_germ {a b} (h : K.Reads r a x) (k : K.Reads r b x) :
    K.lyrCup r x (K.lyrGerm r x a) (K.lyrGerm r x b) = K.lyrGerm r x (a*b) :=
  h.mul_germ k

theorem sound_cup (x a b) :
    K.sound r x (K.lyrCup r x a b) =
      K.jCup r x (K.sound r x a) (K.sound r x b) := by
  obtain ⟨a,h,rfl⟩ := K.exists_lyrGerm r a
  obtain ⟨b,k,rfl⟩ := K.exists_lyrGerm r b
  rw [K.lyrCup_germ r h k, K.sound_germ r (h.mul k), K.sound_germ r h, K.sound_germ r k, map_mul]
  exact (jCup_spark (K.above_glide r h) (K.above_glide r k)).symm

theorem sound_one (x) : K.sound r x (K.lyrGerm r x 1) = K.spark r x 1 := by
  rw [K.sound_germ r .one, map_one]

theorem sound_open_germ {a} (h : K.Reads r a (K.rise r y)) :
    K.jOpen r y (K.sound r (K.rise r y) (K.lyrGerm r (K.rise r y) a)) =
      (K.air r).germ y (K.U.slice r (K.j.raw a)) := by
  rw [K.sound_germ r h, ← K.glide_slice]
  exact jOpen_spark (K.above_glide r h)

variable {K} (u : K ⟶ L)

theorem Hom.reads {a} (h : L.Reads r a (u.roof r x)) :
    K.Reads r (u.outer.raw a) x :=
  (K.D.actsPull _ _ _ u.mapsTo).valid h

theorem Hom.lyrPull_germ {a} (h : L.Reads r a (u.roof r x)) :
    u.lyrPull r x (L.lyrGerm r (u.roof r x) a) = K.lyrGerm r x (u.outer.raw a) :=
  (K.D.actsPull _ _ _ u.mapsTo).germ h

theorem sound_natural :
    (K.sound r).comp (u.lyrPull r) = (u.jPull r).comp (L.sound r) := by
  ext x a
  obtain ⟨a,h,rfl⟩ := L.exists_lyrGerm r a
  change L.Reads r a (u.roof r x) at h
  let b := L.lyrGerm r (u.roof r x) a
  change K.sound r x (u.lyrPull r x b) = u.jPull r x (L.sound r (u.roof r x) b)
  rw [u.lyrPull_germ r h, K.sound_germ r (u.reads r h), L.sound_germ r h, glide_natural]
  exact ((u.square r).on_spark (L.above_glide r h)).symm

end SNC

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
