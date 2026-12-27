module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Spool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Up.UpSat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.FTag.Operations
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Complete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Approx

/-!
# Spool tags on the local pieces of wides
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
open _root_.CategoryTheory CategoryTheory Limits Opposite

namespace BSD.P3.Formal

open Raw P4 Wide SharedCat

variable {C : Context}
variable (X : Band (Curr C))

/-- The Laurent stage system. -/
abbrev tube : Spool ℝᵒᵖ (Curr C) where
  D := X.laurSystem
  total := X.L
  join i := X.jetι i.unop
  mono _ := inferInstanceAs (Mono (X.jetι _))
  w f := X.jetInc_ι (leOfHom f.unop)

abbrev reel := (tube X).push Pro.const

abbrev tagL : FTag ((incl C).obj X.L) := (reel X).tag

abbrev tagJ (d : ℝ) : FTag ((incl C).obj (X.J d)) := (reel X).stalk (op d)

lemma tagL_feeds_k {U} (x : U ⟶ (incl C).obj X.L) :
    Feeds (tagL X).ka x ↔ ∀ d, Feeds ((incl C).map (X.jetι d)) x :=
  ((reel X).feeds_k x).trans ⟨fun h d => h (op d),fun h i => h i.unop⟩

lemma tagL_feeds_b {U} (x : Ind.yoneda.obj U ⟶ (incl C).obj X.L) :
    Feeds (tagL X).ba x ↔ ∃ d, Feeds ((incl C).map (X.jetι d)) x := by
  exact ((reel X).feeds_b x).trans ⟨fun ⟨i,h⟩ => ⟨i.unop,h⟩,fun ⟨d,h⟩ => ⟨op d,h⟩⟩

lemma tagJ_feeds_k (d) {U} (x : U ⟶ (incl C).obj (X.J d)) :
    Feeds (tagJ X d).ka x ↔ Feeds (tagL X).ka (x ≫ (incl C).map (X.jetι d)) :=
  (reel X).feeds_stalk x

lemma tagJ_isIso_b (d) : IsIso (tagJ X d).ba :=
  inferInstanceAs (IsIso (𝟙 _))

lemma inlet_maps (d) :
    (tagJ X d).Maps (tagL X) ((incl C).map (X.jetι d)) :=
  (reel X).inlet_maps _

variable {X} {Y Z : Band (Curr C)} (f : X ⟶ Y)

lemma band_square {d e} (h : f.Allows d e) :
    (incl C).map (X.jetι d) ≫ (incl C).map f.mapL =
    (incl C).map (f.mapJ h) ≫ (incl C).map (Y.jetι e) := by
  rw [← Functor.map_comp, ← Functor.map_comp, f.jetι_mapL h]

lemma band_regulated :
    Spool.Regulated (reel X) (reel Y) ((incl C).map f.mapL) := by
  obtain ⟨g,h⟩ := f.fits
  refine ⟨fun i => ⟨op (g.edge i.unop),_,(band_square f (h i.unop)).symm⟩, fun j => ?_⟩
  obtain ⟨x,r⟩ := g.edge_high j.unop
  exact ⟨op x,_,(band_square f (h.allows r)).symm⟩

lemma tagL_maps : (tagL X).Maps (tagL Y) ((incl C).map f.mapL) :=
  (band_regulated f).maps

lemma tagJ_maps {d e} (h : f.Allows d e) :
    (tagJ X d).Maps (tagJ Y e) ((incl C).map (f.mapJ h)) :=
  Spool.stalk_maps (tagL_maps f) (band_square f h)

/-- Fixed-depth tracks in the strict case. -/
def tubeLine (h : f.Fits 1) : (tube X).D ⟶ (tube Y).D where
  app i := f.mapJ (h.refl i.unop)
  naturality _ _ _ := (Band.Hom.jetInc_mapJ ..).trans (Band.Hom.mapJ_inc ..).symm

def tubeTracks (h : f.Fits 1) :
    Spool.Tracks (reel X) (reel Y) ((incl C).map f.mapL) where
  line := Functor.whiskerRight (tubeLine f h) Pro.const
  square i := band_square f (h.refl i.unop)

variable {f} {g : Y ⟶ Z}

lemma tagL_ses (h : Band.BSES f g) (c) :
    IsSES ((tagL_maps f).child c) ((tagL_maps g).child c) :=
  (tubeTracks f h.left).ses (tagL_maps _) (tubeTracks g h.right) (tagL_maps _)
    (fun i => (h.mapJ i.unop).map Pro.const) c

lemma tagJ_ses (h : Band.BSES f g) (d c) :
    IsSES ((tagJ_maps f (h.left.refl d)).child c) ((tagJ_maps g (h.right.refl d)).child c) :=
  (tubeTracks f h.left).stage_ses (tubeTracks g h.right)
    (fun i => (h.mapJ i.unop).map Pro.const) (op d) (tagJ_maps _ _) (tagJ_maps _ _) c

end BSD.P3.Formal

end

/-!
# Extracting end tags from a short exact sequence

Given SES M → A → Y and tag on A such that
* k goes monically to Y,
* b goes epically to Y,

we get tags on M and Y in a SES, in fact M_k = 0 and Y_b = Y.
For M this defines b by pullback; for Y it defines k as image.
Functorial. Exact for sequences of such rows with exact Y
and exact tagged-A on all children.

Also tools for using this with A a finite sum.
-/

@[expose] public noncomputable section
open _root_.CategoryTheory CategoryTheory Limits
open scoped ZeroObject

namespace BSD.P3.Formal

open SharedCat
variable {D : Type*} [Category* D] [Abelian D] {M A Y : D}

structure Parcel (M A Y : D) where
  diag : M ⟶ A
  quo : A ⟶ Y
  ses : IsSES diag quo
  tag : FTag A
  k_mono : Mono (tag.ka ≫ quo)
  b_epi : Epi (tag.ba ≫ quo)

namespace Parcel
attribute [instance] k_mono b_epi
variable (p : Parcel M A Y)

instance : Mono p.diag := p.ses.mono
instance : Epi p.quo := p.ses.epi

abbrev right : FTag Y := FTag.pair (p.tag.ka ≫ p.quo) (𝟙 Y)

lemma right_ka : p.right.ka = p.tag.ka ≫ p.quo := Category.comp_id _

abbrev bounded := p.tag.ba ≫ p.quo

lemma left_zero : (kernel.ι p.bounded ≫ p.tag.ba) ≫ p.quo = 0 :=
  (Category.assoc ..).trans (kernel.condition p.bounded)

def leg := p.ses.lift _ p.left_zero

lemma leg_diag : p.leg ≫ p.diag = kernel.ι p.bounded ≫ p.tag.ba :=
  p.ses.lift_f ..

instance : Mono p.leg := by
  have : Mono (p.leg ≫ p.diag) := by rw [p.leg_diag]; infer_instance
  exact mono_of_mono _ p.diag

abbrev left := FTag.single p.leg

lemma left_k : IsZero p.left.k := isZero_zero _

lemma feeds_left {U} (x : U ⟶ M) :
    Feeds p.left.ba x ↔ Feeds p.tag.ba (x ≫ p.diag) := by
  refine ⟨fun h => Feeds.trans ⟨_,p.leg_diag.symm⟩ (h.post p.diag),?_⟩
  rintro ⟨g,e⟩
  have z : g ≫ p.bounded = 0 := by
    rw [bounded, ← Category.assoc,e,Category.assoc,p.ses.zero,comp_zero]
  refine ⟨kernel.lift _ _ z,(cancel_mono p.diag).mp ?_⟩
  change (_ ≫ p.leg) ≫ p.diag = _
  rw [Category.assoc,p.leg_diag,kernel.lift_ι_assoc,e]

lemma in_maps : p.left.Maps p.tag p.diag :=
  FTag.Maps.mk 0 (kernel.ι p.bounded) (p.left_k.eq_of_src _ _) p.leg_diag.symm

lemma in_b : p.in_maps.b = kernel.ι p.bounded :=
  (cancel_mono p.tag.ba).mp (p.in_maps.ba.trans p.leg_diag)

lemma out_maps : p.tag.Maps p.right p.quo :=
  FTag.Maps.mk (𝟙 _) p.bounded ((Category.id_comp _).trans p.right_ka) (Category.comp_id _)

lemma out_k : p.out_maps.k = 𝟙 _ :=
  (cancel_mono p.right.ka).mp (p.out_maps.ka.trans ((Category.id_comp _).trans p.right_ka).symm)

lemma out_b : p.out_maps.b = p.bounded :=
  (Category.comp_id _).symm.trans p.out_maps.ba

lemma ses_child (c) : IsSES (p.in_maps.child c) (p.out_maps.child c) := by
  refine p.in_maps.ses p.out_maps ?_ ?_ c
  · rw [p.out_k,p.left_k.eq_of_src p.in_maps.k 0]
    exact (FTag.single p.tag.ka).ses
  · rw [p.in_b,p.out_b]
    exact IsSES.kernel _

variable {M' A' Y' : D} (q : Parcel M' A' Y')
variable {m : M ⟶ M'} {a : A ⟶ A'} {y : Y ⟶ Y'}

lemma left_maps (aha : p.tag.Maps q.tag a) (md : m ≫ q.diag = p.diag ≫ a) :
    p.left.Maps q.left m := by
  refine FTag.Maps.iff_factors.mpr ⟨⟨0,p.left_k.eq_of_src _ _⟩,(q.feeds_left _).mpr ?_⟩
  rw [Category.assoc,md]
  exact ⟨_,(p.in_maps.comp aha).ba⟩

lemma right_maps (aha : p.tag.Maps q.tag a) (aq : a ≫ q.quo = p.quo ≫ y) :
    p.right.Maps q.right y := by
  refine FTag.Maps.iff_factors.mpr ⟨?_, ⟨_,Category.comp_id _⟩⟩
  rw [p.right_ka,Category.assoc, ← aq]
  exact ⟨_,(aha.comp q.out_maps).ka⟩

lemma right_k (aha : p.tag.Maps q.tag a) (yhy : p.right.Maps q.right y)
    (aq : a ≫ q.quo = p.quo ≫ y) :
    yhy.k = aha.k := by
  have s : aha.k ≫ q.out_maps.k = p.out_maps.k ≫ yhy.k :=
    aha.child_sq _ _ _ aq _
  rwa [q.out_k,p.out_k,Category.comp_id,Category.id_comp,eq_comm] at s

lemma right_b (yhy : p.right.Maps q.right y) : yhy.b = y :=
  (Category.comp_id _).symm.trans (yhy.ba.trans (Category.id_comp _))

variable {M'' A'' Y'' : D} (r : Parcel M'' A'' Y'')
variable {m' : M' ⟶ M''} {a' : A' ⟶ A''} {y' : Y' ⟶ Y''}
variable (ha : p.tag.Maps q.tag a) (ha' : q.tag.Maps r.tag a')
variable (aq : a ≫ q.quo = p.quo ≫ y) (aq' : a' ≫ r.quo = q.quo ≫ y')
variable (sa : ∀ c, IsSES (ha.child c) (ha'.child c)) (sy : IsSES y y')
include sa sy

lemma right_ses (c) :
    IsSES ((p.right_maps q ha aq).child c) ((q.right_maps r ha' aq').child c) := by
  refine FTag.Maps.ses _ _ ?_ ?_ c
  · rw [p.right_k _ ha _ aq,q.right_k _ ha' _ aq']
    exact sa _
  · rw [p.right_b,q.right_b]
    exact sy

include aq aq'
lemma left_ses (md : m ≫ q.diag = p.diag ≫ a) (md' : m' ≫ r.diag = q.diag ≫ a') (c) :
    IsSES ((p.left_maps q ha md).child c) ((q.left_maps r ha' md').child c) :=
  IsSES.nine_left (p.ses_child _) (q.ses_child _) (r.ses_child _) (sa _)
    (p.right_ses q r _ _ aq aq' sa sy _)
    (FTag.Maps.child_sq _ _ _ _ md.symm _) (FTag.Maps.child_sq _ _ _ _ aq.symm _)
    (FTag.Maps.child_sq _ _ _ _ md'.symm _) (FTag.Maps.child_sq _ _ _ _ aq'.symm _)

end Parcel

/-- Factor through a parts-wise family. -/
lemma feeds_parts {I : Type*} {V W : I → D} {B U} (P : Parts W A) (Q : Parts V B)
    (f : B ⟶ A) (g : ∀ i, V i ⟶ W i) (w : ∀ i, f ≫ P.π i = Q.π i ≫ g i) (x : U ⟶ A) :
    Feeds f x ↔ ∀ i, Feeds (g i) (x ≫ P.π i) := by
  refine ⟨fun h i => Feeds.trans ⟨_,(w i).symm⟩ (h.post _), ?_⟩
  intro h
  choose m hm using h
  refine ⟨Q.lift m,P.π_ext (fun i => ?_)⟩
  rw [Category.assoc,w,Q.lift_π_assoc,hm]

namespace FTag.HasParts

variable {I : Type*} {t : FTag A} {W : I → D} {s : ∀ i, FTag (W i)}
  {P : Parts W A} {Q : ∀ c, Parts (fun i => (s i).child c) (t.child c)}
variable (H : t.HasParts s P Q)
include H

lemma feeds_b {U} (x : U ⟶ A) :
    Feeds t.ba x ↔ ∀ i, Feeds (s i).ba (x ≫ P.π i) :=
  feeds_parts P (Q .b) _ _ (fun i => (H.π i).ba.symm) _

end FTag.HasParts

omit [Abelian D] in
lemma Feeds.mono {B U} {f : B ⟶ A} (g : A ⟶ Y) {x : U ⟶ A} [Mono x]
    (h : Feeds f x) (m : Mono (f ≫ g)) : Mono (x ≫ g) := by
  obtain ⟨a,rfl⟩ := h
  have := mono_of_mono a f
  rw [Category.assoc]; infer_instance

omit [Abelian D] in
lemma Feeds.epi {B U} {f : B ⟶ A} (g : A ⟶ Y) {x : U ⟶ A}
    (h : Feeds f x) (m : Epi (x ≫ g)) : Epi (f ≫ g) := by
  obtain ⟨a,rfl⟩ := h
  rw [Category.assoc] at m
  exact epi_of_epi a _

namespace Parcel

variable (p : Parcel M A Y)
variable {I : Type*} {W : I → D} {s : ∀ i, FTag (W i)}
  {P : Parts W A} {Q : ∀ c, Parts (fun i => (s i).child c) (p.tag.child c)}
variable (H : p.tag.HasParts s P Q)
variable (l : ∀ i, M ⟶ W i) (r : ∀ i, W i ⟶ Y)
variable (e : ∀ i, p.diag ≫ P.π i = l i)
variable (w : ∀ i, P.ι i ≫ p.quo = r i)
include H

include e in
lemma diag_maps (i) : p.left.Maps (s i) (l i) :=
  (p.in_maps.comp (H.π i).maps).eq (e i)

include w in
lemma quo_maps (i) : (s i).Maps p.right (r i) :=
  ((H.ι i).maps.comp p.out_maps).eq (w i)

include e in
lemma left_parts {U} (x : U ⟶ M) :
    Feeds p.left.ba x ↔ ∀ i, Feeds (s i).ba (x ≫ l i) := by
  rw [p.feeds_left,H.feeds_b]
  simp only [Category.assoc,e]

open Preadditive in
include w in
lemma right_parts [Fintype I] {U} (x : U ⟶ Y) :
    Feeds p.right.ka x ↔
    ∃ g : ∀ i, U ⟶ (s i).k, x = ∑ i, g i ≫ (s i).ka ≫ r i := by
  have formula (i) : (s i).ka ≫ r i = (Q .k).ι i ≫ p.right.ka := by
    rw [← w, ← (H.ι i).ka_assoc, p.right_ka]
  simp only [formula, ← Category.assoc, ← sum_comp]
  refine ⟨?_,fun ⟨g,e⟩ => ⟨_,e.symm⟩⟩
  rintro ⟨y,rfl⟩
  exact ⟨fun i => y ≫ (Q .k).π i,by
    simp only [Category.assoc, ← comp_sum,(Q .k).total (s:=Finset.univ) (by simp),
      Category.comp_id]⟩

lemma ses_row (c) :
    RowSES (fun i => (p.diag_maps H l e i).child c)
      (fun i => (p.quo_maps H r w i).child c) := by
  have a : (Q c).lift (fun i => (p.diag_maps H l e i).child c) = p.in_maps.child c :=
    (Q c).π_ext (fun i => ((Q c).lift_π _ i).trans
      ((p.diag_maps H l e i).relates.unique (p.in_maps.relates.comp (H.π i)) (e i).symm c))
  have b : (Q c).desc (fun i => (p.quo_maps H r w i).child c) = p.out_maps.child c :=
    (Q c).ι_ext (fun i => ((Q c).ι_desc _ i).trans
      ((p.quo_maps H r w i).relates.unique ((H.ι i).comp p.out_maps.relates) (w i).symm c))
  refine RowSES.of (Q c) ?_
  rw [a,b]
  exact p.ses_child c

end Parcel
end BSD.P3.Formal

end

/-!
# Producing a whole desk

We combine the local spool tags into a parcel, and use pullback
descriptions and 3-by-3 for functoriality and exactness.
-/

@[expose] public noncomputable section
open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Formal
namespace Issue

open Raw P4 Wide SharedCat Common

variable {C : Context}
variable (X : Wide (Place ℚ) (Curr C)) (S : Finset Nat.Primes)

abbrev parcels := (adeleParts X S).map (incl C)
abbrev site (v : SPlace ℚ S) := tagL (X.band v.val)

abbrev pack : FTag ((incl C).obj (X.adeles (Splaces ℚ S))) :=
  FTag.product (parcels X S) (site X S)

abbrev lots (c : Child) : Parts (fun v => (site X S v).child c) ((pack X S).child c) := Parts.pi _

lemma packing : (pack X S).HasParts (site X S) (parcels X S) (lots X S) :=
  FTag.hasParts_pi ..

abbrev tails (d : SPlace ℚ S → ℝ) :=
  (incl C).map (X.tailsIn (Splaces ℚ S) d)

lemma tails_test (d : SPlace ℚ S → ℝ) {U} (x : U ⟶ (incl C).obj (X.adeles (Splaces ℚ S))) :
    Feeds (tails X S d) x ↔
      ∀ v : SPlace ℚ S, Feeds ((incl C).map ((X.band v.val).jetι (d v))) (x ≫ (parcels X S).π v) := by
  let Q := (Parts.pi (fun v : SPlace ℚ S => (X.band v.val).J (d v))).map (incl C)
  refine feeds_parts _ Q _ _ (fun v => ?_) x
  exact ((incl C).map_comp ..).symm.trans ((congrArg ((incl C).map ·)
    (X.tailsIn_π _ d v)).trans ((incl C).map_comp ..))

lemma k_tails (d : SPlace ℚ S → ℝ) :
    Feeds (tails X S d) (pack X S).ka := by
  refine (tails_test X S d _).mpr (fun v => ?_)
  rw [← ((packing X S).π v).ka]
  exact (((tagL_feeds_k (X.band v.val) _).mp (Feeds.refl _)) _).pre _

lemma b_tails (d : SPlace ℚ S → ℝ) :
    Feeds (pack X S).ba (tails X S d) := by
  refine ((packing X S).feeds_b _).mpr (fun v => ?_)
  -- domain in Pro
  exact (tagL_feeds_b (X.band v.val) _).mpr
    ⟨d v,(tails_test X S d _).mp (Feeds.refl _) v⟩

abbrev quo := (incl C).map (cokernel.π (X.diag (Splaces ℚ S)))

lemma tails_quo (d) : tails X S d ≫ quo X S = (incl C).map (X.tailsY _ d) :=
  ((incl C).map_comp ..).symm

lemma k_mono : Mono ((pack X S).ka ≫ quo X S) := by
  obtain ⟨d,m⟩ := X.exists_mono_tailsY (Splaces ℚ S)
  refine (k_tails X S d).mono (quo X S) ?_
  rw [tails_quo]
  infer_instance

lemma b_epi : Epi ((pack X S).ba ≫ quo X S) := by
  obtain ⟨⟨a,h,k⟩⟩ : Nonempty (X.OpenPole (Splaces ℚ S)) := inferInstance
  have : Epi (X.tailsY _ (depths _ a)) := (X.tails_high h k).epi_g
  refine (b_tails X S (depths _ a)).epi (quo X S) ?_
  rw [tails_quo]
  infer_instance

abbrev packer : Parcel ((incl C).obj (X.M (Splaces ℚ S)))
    ((incl C).obj (X.adeles (Splaces ℚ S))) ((incl C).obj (X.Y (Splaces ℚ S))) where
  diag := (incl C).map (X.diag _)
  quo := quo X S
  ses := (IsSES.cokernel _).map _
  tag := pack X S
  k_mono := k_mono X S
  b_epi := b_epi X S

lemma diag (v : SPlace ℚ S) :
    (packer X S).diag ≫ (parcels X S).π v = (incl C).map (X.loc _ v.val) :=
  ((incl C).map_comp ..).symm.trans (congrArg ((incl C).map ·) (X.diag_π _ v))

lemma give (v : SPlace ℚ S) :
    (parcels X S).ι v ≫ (packer X S).quo = (incl C).map (component X v) :=
  ((incl C).map_comp ..).symm

abbrev M := (packer X S).left
abbrev Y := (packer X S).right

abbrev tag (p : Panel) : FTag ((incl C).obj (p.obj X)) :=
  match p with
  | .mero T => M X T
  | .laur v => tagL (X.band v)
  | .jet v d => tagJ (X.band v) d
  | .prin T => Y X T

abbrev tags : PanelTags X where
  tag := tag X
  laur_k v := tagL_feeds_k (X.band v)
  laur_b v := tagL_feeds_b (X.band v)
  jet_k v := tagJ_feeds_k (X.band v)
  jet_b v := tagJ_isIso_b (X.band v)
  mero_k T := (packer X T).left_k
  mero_b T := (packer X T).left_parts (packing X T) _ (diag X T)
  prin_b _ := inferInstanceAs (IsIso (𝟙 _))
  prin_k T _ := (packer X T).right_parts (packing X T) _ (give X T)

lemma comp_maps (v : SPlace ℚ S) :
    (site X S v).Maps (Y X S) ((incl C).map (component X v)) :=
  (packer X S).quo_maps (packing X S) _ (give X S) v

lemma from_M {A} (t : FTag A) (f : _ ⟶ A)
    (h : Feeds t.ba ((M X S).ba ≫ f)) : (M X S).Maps t f :=
  FTag.Maps.iff_factors.mpr ⟨⟨0,(packer X S).left_k.eq_of_src _ _⟩, h⟩

lemma locJet_maps {v} (h : v ∉ Splaces ℚ S) :
    (M X S).Maps (tagJ (X.band v) 0) ((incl C).map (X.locJet h)) := by
  have := tagJ_isIso_b (X.band v) 0
  exact from_M _ _ _ _ (Feeds.of_isIso _ _)

lemma loc_maps (v) :
    (M X S).Maps (tagL (X.band v)) ((incl C).map (X.loc _ v)) := by
  by_cases h : v ∈ Splaces ℚ S
  · exact (packer X S).diag_maps (packing X S) _ (diag X S) ⟨v,h⟩
  rw [← X.locJet_ι h, Functor.map_comp]
  exact (locJet_maps X S h).comp (inlet_maps (X.band v) 0)

lemma enlarge_maps {T} (h : Splaces ℚ S ⊆ Splaces ℚ T) :
    (M X S).Maps (M X T) ((incl C).map (X.enlarge h)) := by
  refine from_M _ _ _ _ (((tags X).mero_b T _).mpr (fun v => ?_))
  rw [Category.assoc, ← Functor.map_comp, enlarge_loc]
  exact ⟨_,(loc_maps X S v.val).ba⟩

lemma jump_maps {n n' : Node} (e : n ≤ n') :
    (tag X n.panel).Maps (tag X n'.panel) ((incl C).map (Node.jump X e)) := by
  cases e with
  | enlarge => rw [Node.jump_glob]; exact enlarge_maps ..
  | toLaur => rw [Node.jump_laur]; exact loc_maps ..
  | toDisc => rw [Node.jump_disc]; exact locJet_maps ..
  | incl => rw [Node.jump_incl]; exact inlet_maps ..
  | _ => rw [Node.jump_refl, (incl C).map_id]; exact .id _

lemma principal (c) :
    RowSES (fun v : SPlace ℚ S => (jump_maps X (Node.toLaur S v.val)).child c)
      (fun v => (comp_maps X S v).child c) :=
  (packer X S).ses_row (packing X S) _ _
    (fun v => (diag X S v).trans (congrArg ((incl C).map ·)
      (Node.jump_laur X (Node.toLaur S v.val)).symm))
    (give X S) c

variable {X} {X' X'' : Wide (Place ℚ) (Curr C)}
variable (f : X ⟶ X')

lemma pack_w (v : SPlace ℚ S) :
    (incl C).map (f.mapA _) ≫ (parcels X' S).π v =
    (parcels X S).π v ≫ (incl C).map (f.localMap v.val).mapL :=
  ((incl C).map_comp ..).symm.trans
    ((congrArg ((incl C).map ·) (f.mapA_π _ v)).trans ((incl C).map_comp ..))

lemma pack_maps : (pack X S).Maps (pack X' S) ((incl C).map (f.mapA _)) :=
  (packing X' S).maps_of_π (fun v =>
    (((packing X S).π v).maps.comp (tagL_maps (f.localMap v.val))).eq (pack_w S f v).symm)

lemma pack_child (c) (v : SPlace ℚ S) :
    (pack_maps S f).child c ≫ (lots X' S c).π v =
    (lots X S c).π v ≫ (tagL_maps (f.localMap v.val)).child c :=
  ((pack_maps S f).relates.comp ((packing X' S).π v)).unique
    (((packing X S).π v).comp (tagL_maps (f.localMap v.val)).relates) (pack_w S f v) c

lemma pack_ses (g : X' ⟶ X'') (h : WSES f g) (c) :
    IsSES ((pack_maps S f).child c) ((pack_maps S g).child c) :=
  Parts.isSES_of_π _ _ _ _ _ _ _ (pack_child S f c) (pack_child S g c)
    (fun v => tagL_ses (h.bands v.val) c)

lemma md (h : f.Integral (Splaces ℚ S)) :
    (incl C).map (f.mapM h) ≫ (packer X' S).diag =
    (packer X S).diag ≫ (incl C).map (f.mapA _) :=
  ((incl C).map_comp ..).symm.trans ((congrArg ((incl C).map ·)
    (f.mapM_diag h)).trans ((incl C).map_comp ..))

lemma aq (h : f.Integral (Splaces ℚ S)) :
    (incl C).map (f.mapA _) ≫ (packer X' S).quo =
    (packer X S).quo ≫ (incl C).map (f.mapY h) :=
  ((incl C).map_comp ..).symm.trans ((congrArg ((incl C).map ·)
    (f.π_mapY h).symm).trans ((incl C).map_comp ..))

variable {f}

lemma panel_maps {p : Panel} (h : p.Ready f) :
    (tag X p).Maps (tag X' p) ((incl C).map (p.map f h)) := by
  cases p with
  | mero T => exact Parcel.left_maps _ _ (pack_maps T f) (md T f (fun v hv => h _ _ ⟨hv,rfl⟩))
  | prin T => exact Parcel.right_maps _ _ (pack_maps T f) (aq T f (fun v hv => h _ _ ⟨hv,rfl⟩))
  | laur v => exact tagL_maps (f.localMap v)
  | jet v d => exact tagJ_maps (f.localMap v) (h v d ⟨rfl,rfl⟩)

lemma ses (p : Panel) {g : X' ⟶ X''} (h : WSES f g) (c) :
    IsSES ((panel_maps (p.ready h.left)).child c) ((panel_maps (p.ready h.right)).child c) := by
  cases p with
  | mero T =>
    exact Parcel.left_ses _ _ _ (pack_maps T f) (pack_maps T g) (aq ..) (aq ..)
      (pack_ses T f g h) ((h.mapY _).map _) (md ..) (md ..) c
  | prin T =>
    exact Parcel.right_ses _ _ _ (pack_maps T f) (pack_maps T g) (aq ..) (aq ..)
      (pack_ses T f g h) ((h.mapY _).map _) c
  | laur v => exact tagL_ses (h.bands v) c
  | jet v d => exact tagJ_ses (h.bands v) d c

def make (C : Context) : TagDesk C where
  per := tags
  jump_maps := jump_maps
  comp_maps X {S} := comp_maps X S
  principal := principal
  panel_maps := panel_maps
  ses p _ _ _ _ _ h := ses p h

end Issue
end BSD.P3.Formal

end
end OAI.NumberTheory.BirchSwinnertonDyer
