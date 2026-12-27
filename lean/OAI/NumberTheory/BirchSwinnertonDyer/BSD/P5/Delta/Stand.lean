module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Badge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Seated
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ratio
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Capturing the stationary property

Use the Delta page and its strengthened properties.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory P4 Weft SharedCat
variable {s : Setting} {S T : Venue s.k}

namespace Venue

lemma plus_inc (sp : Sprig s) (hs : S.Outside) (e : sp.n = S.rim) :
    S.house.Inc (S.plus sp).scene := by
  have t : S.toAster ≤ (S.plus sp).toAster := (S.plus_graft sp hs).le
  have eq : S.base.star.root = (S.plus sp).base.star.root := rfl
  have u : S.scene.Inc (S.plus sp).scene :=
    inc_paid t ((P3.Stars.Aster.buys_same eq).mpr le_rfl)
  refine Scene.inc Finset.Subset.rfl ?_
  rw [house,Scene.light_cuts,ite_eq_right (show s.k.o ∉ S.scene.face from hs)]
  intro c m
  rcases List.mem_cons.mp m with rfl|m
  · exact (Scene.drops (S.plus sp).rim_pin).next
      ((S.plus sp).leaf_edge (S.plus_leaf sp hs)) (S.plus_buys sp e)
  exact (Scene.drops m).inc u

lemma split_jump (sp : Sprig s) (hs : S.Outside) (e : sp.n = S.rim) :
    IsSplitEpi (S.jump sp) := by
  let A := S.medal 0
  let B := S.house.lead (S.sub_whole S.root_mem) 0
  let C := (S.plus sp).medal 0
  have ab := S.scene.light_inc s.k.has
  have bc := plus_inc sp hs e
  have := (Scene.light_unit _ A B).1
  have := (bc.hasLift rfl B C).split
  change IsSplitEpi (A.res C)
  rw [← ab.comp bc A B C]
  infer_instance

end Venue

private lemma mapped {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {X Y : C}
    {f : X ⟶ Y} (t : IsSplitEpi f) : IsSplitEpi (F.map f) := inferInstance

lemma Venue.split_leap (sp : Sprig s) (hs : S.Outside) (e : sp.n = S.rim) :
    IsSplitEpi (S.leap sp) :=
  (mapped s.cash (split_jump sp hs e) :)

namespace Setting

lemma drum_rank (S : Venue s.k) :
    len (s.H.obj S.drum) =
      Fintype.card s.Y.obj.ι / s.R.b * S.densityFactor *
        max ((S.rim : ℝ) - (0 : ℤ)) 0 := by
  change len (s.H.obj (s.cash.obj (S.pin 0))) = _
  rw [← rk_id, ← s.H.map_id, ← s.cash.map_id, s.visa.rank]
  exact (s.C.buoy_band_rank s.Y S.coast s.v 0 (0 : ℤ) S.rim :)

lemma drum_ratio (hs : S.Outside) (sp : Sprig s) :
    len (s.H.obj (S.plus sp).drum) =
      sp.w.mass / s.R.b * len (s.H.obj S.drum) := by
  rw [drum_rank,drum_rank,S.plus_ratio sp hs, show (S.plus sp).rim = S.rim by rfl]
  ring

open Filter Topology in
private lemma squeeze {b l r : ℝ} (bp : 0 < b)
    (h : ∀ w < b, r + w / b * l ≤ l) : r ≤ 0 := by
  have a : Tendsto (fun w => r + w / b * l) (𝓝[<] b) (𝓝 (r + b / b * l)) :=
    (show ContinuousAt (fun w => r + w / b * l) b by fun_prop).continuousWithinAt
  rw [div_self bp.ne',one_mul] at a
  have t : r + l ≤ l := le_of_tendsto a (by exact eventually_nhdsWithin_of_forall h)
  exact nonpos_of_add_le_left t

lemma drum_sharp : Badge.Sharp s := by
  intro S hs X f g h
  apply s.H.map_injective
  apply sub_eq_zero.mp
  apply not_ne_iff.mp
  rw [← rk_pos, not_lt]
  apply squeeze (l := len (s.H.obj S.drum)) s.R.b_pos
  intro w wb
  obtain ⟨sp,e,v⟩ := grows S.rim_pos.le wb
  have u : (s.H.map f - s.H.map g) ≫ s.H.map (S.leap sp) = 0 := by
    rw [Preadditive.sub_comp, ← s.H.map_comp, ← s.H.map_comp, h sp e, sub_self]
  have := mapped s.H (S.split_leap sp hs e)
  have q := rk_add_rk_le_rk_comp_add_len (s.H.map f - s.H.map g) (s.H.map (S.leap sp))
  rw [u,rk_zero,zero_add,rk_of_epi (s.H.map (S.leap sp)),drum_ratio hs sp] at q
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right v.le s.R.b_pos.le) (len_nonneg _))).trans q

end Setting

namespace Venue

lemma leap_vista (sp : Sprig s) (hs : S.Outside) (e : sp.n = S.rim) :
    S.vista.Twine (S.plus sp).vista (s.H.map (S.leap sp)) := by
  let T := S.plus sp
  have h := plus_inc sp hs e
  have ht : S.house.face = T.house.face := (S.plus_whole sp).symm
  have law : s.H.map (S.leap sp) ≫ T.door.hom = S.door.hom ≫ S.hall.give T.hall := by
    rw [S.door_hom,T.door_hom,S.invite.give (h.trans T.invite)]
    exact (S.invite.trans h).give T.invite S.coin T.coin T.hall
  apply T.door_twine.of_mono
  rw [law]
  exact S.door_twine.comp ((h.trans T.invite).mask_twine _ _ ht)

lemma vista_paper (sp : Sprig s) (hs : S.Outside) (h : S.Short) (x) :
    s.H.map ((S.plus sp).chime (paper sp S.root x)) =
      (S.plus sp).vista.cut (token s.k S.root x) := by
  let T := S.plus sp
  have short : T.Calm := S.plus_short sp h.at_p
  have g := S.plus_sector sp x
  refine (vista_sector short g).trans (T.vista_supported.congr (T.on_listen g).meas
    (measurable_token s.k S.root x) ?_)
  rintro r ⟨_,m⟩
  exact (short.read m g).trans (plus_read sp hs x m)

end Venue

open Venue

namespace Setting

variable (s)

/-- Drop support. -/
abbrev rig : ShelfRig s where
  seat B := s.report.obj B.seat
  send u := s.report.map (Desk.send u)
  deep := Venue.deep
  cut S σ := s.report.map (s.seating.cut S σ)

def imprint : Page s.rig.ledger :=
  (s.mintPage.map s.report :)

abbrev bannerStamp : Badge s := banner s.imprint

private lemma bin_region {k : Schedule ℝ} (i : ℝ) (x : k.Bin) :
    k.region (Weft.strip k i x) = token k i x := by
  ext r
  rw [Calendar.mem_region]
  constructor
  · exact fun a => a ⟨i,Finset.mem_singleton_self i⟩
  · rintro a ⟨j,m⟩
    obtain rfl := Finset.mem_singleton.mp m
    exact a

lemma reads_banner (S : Venue s.k) (x) :
    s.H.map (s.bannerStamp S x) = S.vista.cut (token s.k S.root x) := by
  rw [← bin_region]
  exact (S.scale_tile (Finset.singleton_subset_iff.mpr (S.sub_whole S.root_mem))
    (Weft.strip s.k S.root x) :)

lemma integral_banner (S : Venue s.k) (x) :
    ∃ f, s.cash.map f = s.bannerStamp S x :=
  (S.stamp.integral (Finset.singleton_subset_iff.mpr (S.sub_whole S.root_mem))
    (Weft.strip s.k S.root x) :)

theorem threaded : Threaded s.mintPage :=
  fun {S T} u => (S.stamp.twine T.stamp (f := s.seating.step u)
    (fun _ h => (Strike.vista u h :)) :)

lemma threaded_imprint : Threaded s.imprint :=
  fun a => (Threaded.map s.threaded s.report a :)

lemma strong_banner : s.bannerStamp.Strong where
  cut {S} hs _ g x := by
    apply s.H.map_injective
    have law : s.H.map (S.chime _) = _ := S.vista_sector hs.at_p g
    rw [s.H.map_comp,s.H.map_comp,s.reads_banner,law]
    exact S.vista.commute (measurable_token _ _ _) (S.on_listen g).meas
  beat u e := (Threaded.fixed s.threaded_imprint u e :)
  plus {S} sp hs e x := by
    apply s.H.map_injective
    rw [s.H.map_comp,s.H.map_comp,s.reads_banner,s.reads_banner]
    exact (leap_vista sp hs e (measurable_token s.k S.root x) :)
  paper_cut sp hs h x := by
    apply s.H.map_injective
    rw [s.reads_banner]
    exact (vista_paper sp hs h x).symm

def steady : Static s :=
  staticOfPage drum_sharp s.imprint s.strong_banner s.threaded_imprint
    ⟨_,s.trial.compass⟩ s.integral_banner

end Setting

theorem fullStatic (s : Setting) : ReadsSteps s ∧ Nonempty (Static s) :=
  ⟨readsSteps _,⟨s.steady⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
