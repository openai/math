module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.ActDecay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ScalarStamp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Slopes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Shine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Beacon.Formal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Emit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Kindling
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Spool

/-!
# Testing on children

For any child, the panel operation remains a Portico (so shrink
and subdivision); and Beacon gives the insertion property.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Raw
open P4 Stars SharedCat Formal

variable {C : Context} (D : Sheet C)

abbrev booth (p : Panel) (c : Child) : Portico p (Curr C) (IP C) where
  obj X := (((desk C).per X).tag p).child c
  map _ h := ((desk C).panel_maps h).child c
  map_id _ := ((desk C).panel_maps _).relates.unique (.id _)
    (by rw [Panel.map_id,(incl C).map_id]) c
  map_zero _ _ := ((desk C).panel_maps _).relates.unique (.zero ..)
    (by rw [Panel.map_zero,(incl C).map_zero]) c
  map_map h k := (((desk C).panel_maps h).relates.comp
    ((desk C).panel_maps k).relates).unique ((desk C).panel_maps _).relates
      (by rw [← Functor.map_comp,Panel.map_map]) c
  isSES w := (desk C).ses p w c

lemma plump {t p} (h : Paths D p t) (M) (c : Child) :
    PlumpTest (h.systemIn M (booth p c)) D.width :=
  fun _ e k n hn =>
    ((D.shines (e.relax h.valid) k M).child (desk C) c p).exact n hn

public lemma testBenchV (n M) (c : Child) :
    Subdivision (D.systemVC n M c) ∧
    AcyclicShrink (D.systemVC n M c) ∧
    PlumpTest (D.systemVC n M c) D.width :=
  ⟨D.subVIn n M (booth _ c), (Paths.node D n).shrinkIn M (booth _ c), plump D (.node D n) M c⟩

public lemma testBenchY (S M) (c : Child) :
    Subdivision (D.systemYC S M c) ∧
    AcyclicShrink (D.systemYC S M c) ∧
    PlumpTest (D.systemYC S M c) D.width :=
  ⟨D.subYIn S M (booth _ c), (Paths.principal D S).shrinkIn M (booth _ c),
    plump D (.principal D S) M c⟩

end BSD.P3.Raw

namespace BSD.P3.Formal

lemma Feeds.by_probe {A : Type*} [Category* A] [Abelian A] {B U V : Ind A}
    (f : B ⟶ U) [Mono f] (x : V ⟶ U)
    (h : ∀ (P : A) (y : Ind.yoneda.obj P ⟶ V), Feeds f (y ≫ x)) :
    Feeds f x :=
  Feeds.of_legs V.presentationIsColimit (fun _ => h _ _)

open Raw P4 Common Wide

variable {C : Context} {X Y : Wide (Place ℚ) (Curr C)}

/-- Integral Tate condition suffices for all label actions.
We only use this at Laurent nodes; the rest follow. -/
lemma laur_maps_of_decay (t : PanelTags X) (u : PanelTags Y) {v}
    (f : (X.band v).L ⟶ (Y.band v).L)
    (h : ∃ r : ℝ, ∀ d, (X.band v).depth d ≤ ((Y.band v).depth (d - r)).pull f) :
    (t.tag (.laur v)).Maps (u.tag (.laur v)) ((incl C).map f) := by
  obtain ⟨r,h⟩ := h
  have e (d) :
      Feeds ((incl C).map ((Y.band v).jetι (d-r)))
        ((incl C).map ((X.band v).jetι d) ≫ (incl C).map f) := by
    rw [← Functor.map_comp]
    refine Feeds.map _ ?_
    have p := Subobject.push_le_iff_le_pull.mpr (h d)
    rw [Band.depth_eq_image, Band.depth_eq_image, ← Subobject.image_comp,
      imageSubobject_mono ((Y.band v).jetι _), Subobject.image_le_iff,
      Subobject.mk_factors_iff] at p
    exact p
  refine FTag.Maps.iff_factors.mpr
    ⟨(u.laur_k v _).mpr (fun d => ?_),Feeds.by_probe _ _ (fun P y => ?_)⟩
  · obtain ⟨d,rfl⟩ : ∃ x, d = x - r := ⟨d+r,(add_sub_cancel_right ..).symm⟩
    exact (e d).trans (((t.laur_k v _).mp (Feeds.refl _) d).post _)
  · obtain ⟨d,m⟩ := (t.laur_b v _).mp (Feeds.pre y (Feeds.refl _))
    rw [← Category.assoc]
    exact (u.laur_b v _).mpr ⟨_,(e d).trans (m.post _)⟩

end BSD.P3.Formal

namespace BSD.P3.Raw
open P4 Common Formal

variable {C : Context} (D : Sheet C) {M N : FAb} {n : Node}

abbrev slate (a : Wheel C n) (M) := (desk C).per (D.wide a.val M)

public lemma tapTest (a : Wheel C n) (M) :
    ∃ t, t ≫ (D.tag a M).ba = (incl C).map (D.tap a M) := by
  let t := slate D a M
  let X := D.wide a.val M
  have s : Feeds (t.tag (.mero ∅)).ba ((incl C).map ((D.seed a.val).app M)) := by
    refine (t.mero_b _ _).mpr (fun v => (t.laur_b v.val _).mpr ⟨0, ?_⟩)
    rw [← Functor.map_comp, ← D.kindling_ι]
    exact ⟨_,((incl C).map_comp ..).symm⟩
  have j := (desk C).jump_maps X n.glob_empty_le
  unfold Sheet.tap Sheet.supply
  erw [NatTrans.comp_app, Functor.map_comp]
  exact Feeds.trans ⟨_,j.ba⟩ (s.post _)

variable (a : Wheel C n) {f : Paint → (M ⟶ N)}

/-- Laurent-label bound. -/
lemma act_decay {v} (a : Wheel C (.laur v)) (hf : (Node.laur v).Label a.val.face f) :
    ∃ r : ℝ, ∀ d, ((D.wide a.val M).band v).depth d ≤
      (((D.wide a.val N).band v).depth (d-r)).pull (D.act a f) := by exact D.depth_act a hf

lemma actL {v} (a : Wheel C (.laur v)) (hf : (Node.laur v).Label a.val.face f) :
    (D.tag a M).Maps (D.tag a N) ((incl C).map (D.act a f)) :=
  laur_maps_of_decay (slate D a M) (slate D a N) (D.act a f) (act_decay D a hf)

lemma follows {v} (hf : n.Label a.val.face f) (e : n ≤ .laur v) :
    (D.tag a M).Maps (D.tag (a.up e) N)
      ((incl C).map (D.act a f) ≫ (incl C).map (Node.jump (D.wide a.val N) e)) := by
  have h := Sheet.act_move (a := a) (b := a.up e) (le_refl D) e le_rfl hf
  rw [move_up] at h
  erw [← Functor.map_comp,h,Functor.map_comp]
  exact ((desk C).jump_maps _ e).comp (actL D (a.up e) (hf.mono e (Finset.Subset.refl _)))

public lemma actTest (hf : n.Label a.val.face f) :
    (D.tag a M).Maps (D.tag a N) ((incl C).map (D.act a f)) := by
  cases n with
  | laur => exact actL D a hf
  | glob S =>
    refine FTag.Maps.iff_factors.mpr ⟨⟨0,(D.k_glob a M).eq_of_src _ _⟩,
      ((slate D a N).mero_b S _).mpr (fun v => ?_)⟩
    have k := follows D a hf (Node.toLaur S v.val)
    rw [Node.jump_laur] at k
    rw [Category.assoc]
    exact ⟨_,k.ba⟩
  | disc p =>
    let v := Place.finite (ratPlace p)
    have := (slate D a N).jet_b v 0
    refine FTag.Maps.iff_factors.mpr ⟨((slate D a N).jet_k v 0 _).mpr ?_,
      Feeds.of_isIso ((slate D a N).tag (.jet v 0)).ba _⟩
    have k := follows D a hf (Node.incl p)
    rw [Node.jump_incl] at k
    rw [Category.assoc]
    exact ⟨_,k.ka⟩

end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
