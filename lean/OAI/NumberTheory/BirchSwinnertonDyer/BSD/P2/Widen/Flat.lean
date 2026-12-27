module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SwitchCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Widen.Double
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Hits

@[expose] public section
noncomputable section

/-!
# Dry: The null subgeometry
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

namespace Widen
open Log

-- uniform hypotheses on widening fields

section Geometry

variable {I P S : Type} [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Nulls S] [Apart S] [SeamSite S]
variable {W : Type} [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]

variable (S) in
/-- Seams with zero packet. -/
abbrev Dry := ↥(nulls S)

variable (S) in
def dryVal : Dry S →+o S where
  toFun x := x.val
  map_zero' := rfl
  map_add' _ _ := rfl
  monotone' _ _ h := h

scoped instance : Apart (Dry S) where
  apart a b := apart a.val b.val
  symm _ _ h := Apart.symm h
  zero_left _ := Apart.zero_left _

scoped instance : Mass (Dry S) W where
  mass := mass.comp (dryVal S)

scoped instance : Nulls (Dry S) := ⟨⊤⟩

scoped instance : SeamFlip (Dry S) where
  rev := {
    toFun := fun a => ⟨rev a.val, SeamSite.rev_mem_nulls a.property⟩
    monotone' := fun _ _ h => rev.monotone' h
    map_zero' := Subtype.ext (map_zero rev)
    map_add' := fun _ _ => Subtype.ext (map_add rev _ _) }
  rev_rev _ := Subtype.ext (SeamFlip.rev_rev _)

lemma dry_mem {S : Type} [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Nulls S] [Apart S]
    [SeamSite S] (x : Dry S) : x ∈ nulls (Dry S) := AddSubgroup.mem_top _

scoped instance : SeamSite (Dry S) where
  rev_mem_nulls _ _ := dry_mem _
  apart_rev s t h := SeamSite.apart_rev (s := s.val) (t := t.val) h
  switch x := ⟨0,.of_null (dry_mem x)⟩

namespace Dry

variable (P S) in
def incline : GeoMap P (Dry S) P S where
  pole := OrderAddMonoidHom.id _
  seam := dryVal S
  scale := OrderAddMonoidHom.id _
  mass_pole _ := rfl
  mass_seam _ := rfl
  rev_seam _ := rfl
  null_seam x _ := x.prop
  apart_seam _ _ h := h

def liftTwist : Twist I P (Dry S) →+o Twist I P S :=
  Twist.mapHom (OrderAddMonoidHom.id _) (dryVal S) (fun _ => rfl)

lemma liftTwist_le_iff {D E : Twist I P (Dry S)} :
    liftTwist D ≤ liftTwist E ↔ D ≤ E := Iff.rfl

lemma liftTwist_null (D : Twist I P (Dry S)) : (liftTwist D).Null :=
  fun i j => (D.seam i j).prop

def ofNull {D : Twist I P S} (d : D.Null) : Twist I P (Dry S) where
  pole := D.pole
  seam := {
    atPair := fun i j => ⟨_, d i j⟩
    diagonal := fun i => Subtype.ext (D.seam.diagonal i)
    symm := fun i j => Subtype.ext (D.seam.symm i j) }

lemma liftTwist_ofNull {D : Twist I P S} (d : D.Null) :
    liftTwist (ofNull d) = D := rfl

lemma range (D : Twist I P S) : (∃ d, liftTwist d = D) ↔ D.Null :=
  ⟨by rintro ⟨d,rfl⟩; exact liftTwist_null d,
    fun h => ⟨_,liftTwist_ofNull h⟩⟩

lemma liftTwist_width (D : Twist I P (Dry S)) :
    (liftTwist D).width = D.width := rfl

lemma null {I P S : Type} [AddCommGroup P] [PartialOrder P] [AddCommGroup S]
    [PartialOrder S] [SeamFlip S] [Nulls S] [Apart S] [SeamSite S]
    (D : Twist I P (Dry S)) : D.Null :=
  fun _ _ => dry_mem _

lemma green {D : Twist I P (Dry S)} (d : 0 ≤ D.width) :
    (liftTwist D).Green := ⟨liftTwist_null D,d⟩

variable [IsOrderedAddMonoid S] [IsOrderedAddMonoid W]

lemma wide_iff {D : Twist I P (Dry S)} : D.WideWith 0 ↔ 0 ≤ D.width :=
  (null D).wide_iff

omit [IsOrderedAddMonoid S] in
@[simp] lemma liftTwist_unary [IsOrderedAddMonoid S] (i : I) (p : P) :
    liftTwist (S := S) (Twist.unary i p) = Twist.unary i p := rfl

omit [IsOrderedAddMonoid S] in
@[simp] lemma liftTwist_pair [IsOrderedAddMonoid S] (i j : I) (s : Dry S) :
    liftTwist (P := P) (Twist.pair i j s) = Twist.pair i j s.val :=
  Twist.map_pair (OrderAddMonoidHom.id _) (dryVal S) (fun _ => rfl) i j s

variable [IsOrderedAddMonoid P]

def seamOut : Cut (Dry S) → Cut S :=
  fun s => ⟨s.val.val,s.property⟩

def seamIn (s : Cut S) (h : s.val ∈ nulls S) : Cut (Dry S) :=
  ⟨⟨_,h⟩,s.property⟩

lemma range_seam {S : Type} [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Nulls S]
    [Apart S] [SeamSite S] [IsOrderedAddMonoid S]
    (s : Cut S) : (∃ x, seamOut x = s) ↔ s.val ∈ nulls S :=
  ⟨by rintro ⟨x,rfl⟩; exact x.val.property,
    fun h => ⟨seamIn s h,rfl⟩⟩

variable (I P S) in
def tmap : TMap (Twist I P (Dry S)) (Twist I P S) :=
  TMap.ofHom liftTwist

abbrev liftCut : Cut (Twist I P (Dry S)) →+o Cut (Twist I P S) :=
  (tmap I P S).cut

omit [IsOrderedAddMonoid S] [IsOrderedAddMonoid P] in
@[simp] lemma tmap_apply [IsOrderedAddMonoid S] [IsOrderedAddMonoid P] (D : Twist I P (Dry S)) :
    tmap I P S D = liftTwist D := rfl

@[simp] lemma coe_liftCut (p : Cut (Twist I P (Dry S))) :
    (liftCut p).val = liftTwist p.val := rfl

@[simp] lemma liftCut_unary (i : I) (p : Cut P) :
    liftCut (S := S) (unaryCut i p) = unaryCut i p := rfl

@[simp] lemma liftCut_pair (i j : I) (s : Cut (Dry S)) :
    liftCut (P := P) (seamCut i j s) = seamCut i j (seamOut s) :=
  Subtype.ext (liftTwist_pair i j _)

lemma range_cut (p : Cut (Twist I P S)) :
    (∃ x, liftCut x = p) ↔ p.val.Null :=
  ⟨by rintro ⟨x,rfl⟩; exact liftTwist_null _,
    fun h => ⟨⟨ofNull h,p.property⟩,rfl⟩⟩

lemma range_list (ps : List (Cut (Twist I P S))) :
    (∃ qs, List.map liftCut qs = ps) ↔ ∀ p ∈ ps, p.val.Null := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.forall_mem_cons, ← ih, ← range_cut]
    simp only [List.map_eq_cons_iff]
    constructor
    · rintro ⟨_,x,xs,rfl,e,E⟩; exact ⟨⟨_,e⟩,_,E⟩
    · rintro ⟨⟨x,rfl⟩,xs,rfl⟩; exact ⟨_,x,xs,rfl,rfl,rfl⟩

instance : (tmap I P S).functor.Full where
  map_surjective f := ⟨homOfLE f.le,Subsingleton.elim _ _⟩

variable {Q T : Type} [AddCommGroup Q] [PartialOrder Q]
variable [AddCommGroup T] [PartialOrder T] [SeamFlip T] [Nulls T] [Apart T] [SeamSite T]
variable {V : Type} [AddCommGroup V] [PartialOrder V] [Mass Q V] [Mass T V]

def res (φ : GeoMap P S Q T) : GeoMap P (Dry S) Q (Dry T) where
  pole := φ.pole
  seam := {
    toFun := fun s => ⟨_,φ.null_seam s.prop⟩
    monotone' := fun _ _ h => φ.seam.monotone' h
    map_zero' := Subtype.ext (map_zero φ.seam)
    map_add' := fun _ _ => Subtype.ext (map_add φ.seam _ _) }
  scale := φ.scale
  mass_pole := φ.mass_pole
  mass_seam _ := φ.mass_seam _
  rev_seam _ := Subtype.ext (φ.rev_seam _)
  null_seam _ _ := dry_mem _
  apart_seam s t h := φ.apart_seam (s := s.val) (t := t.val) h

omit [IsOrderedAddMonoid S] [IsOrderedAddMonoid W] [IsOrderedAddMonoid P] in
lemma liftTwist_res [IsOrderedAddMonoid S] [IsOrderedAddMonoid W] [IsOrderedAddMonoid P]
    {Q T : Type} [AddCommGroup Q] [PartialOrder Q] [AddCommGroup T] [PartialOrder T]
    [SeamFlip T] [Nulls T] [Apart T] [SeamSite T] {V : Type} [AddCommGroup V]
    [PartialOrder V] [Mass Q V] [Mass T V] (φ : GeoMap P S Q T) (D : Twist I P (Dry S)) :
    liftTwist ((res φ).twist D) = φ.twist (liftTwist D) := rfl

end Dry
end Geometry

variable {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
  [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}
variable {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
  [∀ j, Abelian (C j)] [∀ j, Length (C j)]
variable {I ι : Type} [Finite I]
variable {S : Seed L M hr C}

open Dry

namespace Port

variable (w : Port S I ι)

abbrev widths := Ctrl w.u ℝ
abbrev dry := Dry w.seams
abbrev flats := Twist I w.poles w.dry
abbrev slope := Dry.tmap I w.poles w.seams
abbrev fields := WideTwist w.poles w.dry (0 : I → w.widths)

abbrev field {D : w.flats} (d : 0 ≤ D.width) : w.fields :=
  ⟨D, wide_iff.mpr d⟩

def widenFlat : w.fields ⥤ GreenTwist I w.poles w.seams :=
  Monotone.functor (f := fun D => ⟨_, Dry.green (wide_iff.mp D.property)⟩)
    (fun _ _ h => h)

abbrev base := w.widenFlat ⋙ w.green

abbrev res {B : Type*} [Category* B] [HasZeroMorphisms B] (X : ChDiagram w.twists B) :
    ChDiagram w.flats B :=
  w.slope.functor ⋙ X

abbrev bumpAll : GeoMap w.poles w.seams w.bump.poles w.bump.seams :=
  GeoMap.reindex P Seam _ w.bump_lin

abbrev bumpDry := Dry.res w.bumpAll

abbrev evalAll (x : ι) : GeoMap w.poles w.seams P Seam :=
  GeoMap.eval P Seam w.u x

abbrev evalDry (x : ι) := Dry.res (w.evalAll x)

end Port

end Widen
end BSD.P2

/-!
# Flat: High, on flat (all-null) twists
-/

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

namespace Widen
open Log

-- uniform hypotheses on widening fields

section
variable {B : Type*} [Category* B]

lemma mono_transport [Abelian B] {X Y U V : B} {f : X ⟶ Y} {g : U ⟶ V} (u : U ≅ X) (v : V ≅ Y)
    (e : f ≫ v.inv = u.inv ≫ g) (h : Mono f) : Mono g := by
  rw [← u.hom_inv_id_assoc g, ← e]
  infer_instance

lemma iso_transport [Abelian B] {X Y U V : B} {f : X ⟶ Y} {g : U ⟶ V} (u : U ≅ X) (v : V ≅ Y)
    (e : f ≫ v.inv = u.inv ≫ g) (h : IsIso f) : IsIso g := by
  rw [← u.hom_inv_id_assoc g, ← e]
  infer_instance

variable [Abelian B]
variable {X Y Z U V : B} {f : X ⟶ Y}

lemma quo_compare {g : Y ⟶ U} (h : Rect.Ses f g)
    {g' : Y ⟶ V} (t : IsSES f g') :
    ∃ e : U ≅ V, g ≫ e.hom = g' := by
  have := h.epi
  have := t.epi
  obtain ⟨k,hk⟩ := h.desc _ t.zero
  exact ⟨⟨k, t.desc g h.zero,
    by rw [← cancel_epi g,← assoc,hk,t.g_desc,comp_id],
    by rw [← cancel_epi g',t.g_desc_assoc,hk,comp_id]⟩,hk⟩

end
variable {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
  [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}
variable {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
  [∀ j, Abelian (C j)] [∀ j, Length (C j)]
variable {I ι : Type} [Finite I]
variable {S : Seed L M hr C}

variable {w : Port S I ι}
variable {B : Type*} [Category* B] [Abelian B]
variable {F : w.Near ⥤ B} [F.Additive] {X : ChDiagram w.flats B}

attribute [local instance] Abelian.hasFiniteBiproducts
open Dry Port

variable (w F X) in
/-- Flat calculating diagram. -/
structure Flat : Prop where
  cr : Chinese X
  thin {D} : 0 ≤ D.width → Thin X D
  iso : Nonempty ((w.base ⋙ w.Q ⋙ F) ≅ H0wide 0 X)

namespace Flat

variable (h : Flat w F X) {D E : w.flats}

/-- Identification at a high twist. -/
def turn (d : 0 ≤ D.width) :
    (w.Q ⋙ F).obj (w.green.sec (Dry.green d)) ≅ (H0 X).obj D :=
  h.iso.some.app (w.field d)

@[reassoc]
lemma turn_nat {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Mass P ℝ]
    [Apart P] [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I ι : Type} [Finite I] {S : Seed L M hr C}
    {w : Port S I ι} {B : Type*} [Category* B] [Abelian B] {F : w.Near ⥤ B} [F.Additive]
    {X : ChDiagram w.flats B} (h : Flat w F X) {D E : w.flats}
    (l : D ≤ E) (d : 0 ≤ D.width) (e : 0 ≤ E.width) :
    (w.Q ⋙ F).map (w.green.inc (Dry.green d) (Dry.green e) l) ≫
      (h.turn e).hom = (h.turn d).hom ≫ (H0 X).map (homOfLE l) :=
  h.iso.some.hom.naturality (homOfLE (show w.field d ≤ w.field e from l))

include h

lemma mono (d : 0 ≤ D.width) (f : D ⟶ E) : Mono ((H0 X).map f) := by
  have e := d.trans (Twist.width_mono f.le)
  exact mono_transport (h.turn d).symm (h.turn e).symm
    (h.turn_nat f.le d e) inferInstance

lemma small (d : 0 ≤ D.width) (s : w.Small (w.volume D.width)) :
    Blank X D :=
  (h.thin d).blank ((F.map_isZero (w.green_small_zero (Dry.green d) s)).of_iso (h.turn d).symm)

lemma thin_cut (p : Cut w.flats) (k : 0 ≤ (D - p.val).width) :
    Thin (KSlot X [p]) D :=
  (oneLES X p).thin (sub_add_cancel ..) (h.thin k)
    (h.thin (k.trans (Twist.width_mono (backStep D p).le))) _ (h.mono k (backStep D p))

lemma small_cut (p : Cut w.flats) (k : 0 ≤ (D - p.val).width)
    (s : w.Small (w.volume D.width - w.volume (D - p.val).width)) :
    Blank (KSlot X [p]) D := by
  let f := backStep D p
  have d := k.trans (Twist.width_mono f.le)
  apply ((oneLES X p).blank_iff (sub_add_cancel ..) f).mpr
  apply (h.thin k).iso (h.thin d)
  refine iso_transport (h.turn k).symm (h.turn d).symm (h.turn_nat f.le k d) ?_
  have := w.green_small_iso (Dry.green k) (Dry.green d) f.le s
  exact F.map_isIso _

section Slice

open GreenDiagram

variable {i : I} {p : Cut w.poles}
variable (U : w.green.Slice i p (liftTwist D))
variable (V : w.green.Slice i p (liftTwist E))

omit h in
lemma ready {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Mass P ℝ]
    [Apart P] [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I ι : Type} [Finite I] {S : Seed L M hr C}
    {w : Port S I ι} {D : w.flats} {i : I} {p : Cut w.poles}
    (U : w.green.Slice i p (liftTwist D)) : 0 ≤ D.width := U.d.nn

omit h in
lemma left {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Mass P ℝ]
    [Apart P] [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I ι : Type} [Finite I] {S : Seed L M hr C}
    {w : Port S I ι} {D : w.flats} {i : I} {p : Cut w.poles}
    (U : w.green.Slice i p (liftTwist D)) : 0 ≤ (D - (unaryCut i p).val).width := U.dp.nn

lemma exists_view :
    ∃ e : (w.Q ⋙ F).obj U.ob ≅ (H0 (KSlot X [unaryCut i p])).obj D,
      (w.Q ⋙ F).map U.π ≫ e.hom =
        (h.turn (ready U)).hom ≫ ((oneLES X (unaryCut i p)).π 0).app D := by
  let f := backStep D (unaryCut i p)
  have k := left U
  apply quo_compare (U.ses.map _)
  apply ((oneLES X (unaryCut i p)).ses (sub_add_cancel ..)
    (h.thin k) _ (h.mono k f)).of_iso (h.turn k).symm (h.turn (ready U)).symm (Iso.refl _)
  · rw [Iso.symm_hom,Iso.symm_hom,← cancel_mono (h.turn (ready U)).hom]
    symm
    change _ = ((h.turn k).inv ≫ (w.Q ⋙ F).map
      (w.green.inc (Dry.green k) (Dry.green (ready U)) f.le)) ≫ _
    rw [assoc,assoc,h.turn_nat f.le k (ready U),Iso.inv_hom_id, Iso.inv_hom_id_assoc, comp_id]
  · simp

def view : (w.Q ⋙ F).obj U.ob ≅ (H0 (KSlot X [unaryCut i p])).obj D :=
  (h.exists_view U).choose

@[reassoc] lemma π_view :
    (w.Q ⋙ F).map U.π ≫ (h.view U).hom =
      (h.turn (ready U)).hom ≫ ((oneLES X (unaryCut i p)).π 0).app D :=
  (h.exists_view U).choose_spec

lemma view_nat (f : D ⟶ E) :
    (w.Q ⋙ F).map (U.up V f.le) ≫ (h.view V).hom =
      (h.view U).hom ≫ (H0 (KSlot X [unaryCut i p])).map f := by
  erw [← cancel_epi ((w.Q ⋙ F).map U.π), ← assoc _ (h.view U).hom, h.π_view, assoc, ← assoc,
    ← Functor.map_comp, U.π_up, Functor.map_comp, assoc,h.π_view]
  erw [← assoc, h.turn_nat f.le (ready U) (ready V), assoc, ((oneLES X (unaryCut i p)).π 0).naturality f]
  rfl

variable {G H : w.flats} (Y : w.green.Slice i p (liftTwist G))
  (Z : w.green.Slice i p (liftTwist H))

lemma triple {s t : Cut w.flats} (de : D + s.val = E) (dg : D + t.val = G)
    (eh : E + t.val = H)
    (l : D ≤ E) (m : D ≤ G) (n : E ≤ H) (o : G ≤ H)
    (k : Triad (w.Q.map (U.up V l)) (w.Q.map (U.up Y m))
      (w.Q.map (V.up Z n)) (w.Q.map (Y.up Z o))) :
    Blank (KSlot X [s,t,unaryCut i p]) H := by
  have g := k.map F
  have push := g.push.of_iso (h.view U) (h.view V) (h.view Y) (h.view Z)
    (h.view_nat U V (homOfLE l)) (h.view_nat U Y (homOfLE m))
    (h.view_nat V Z (homOfLE n)) (h.view_nat Y Z (homOfLE o))
  have glm := g.left
  have gsm := g.side
  have b := pair_blank de dg eh
    (h.thin_cut _ (left U)) (h.thin_cut _ (left V)) (h.thin_cut _ (left Y)) (h.thin_cut _ (left Z))
    _ _ _ _
    (mono_transport (h.view U).symm (h.view V).symm (h.view_nat U V (homOfLE l))
      (inferInstanceAs (Mono (F.map (w.Q.map (U.up V l))))))
    (mono_transport (h.view Y).symm (h.view Z).symm (h.view_nat Y Z (homOfLE o))
      (inferInstanceAs (Mono (F.map (w.Q.map (Y.up Z o)))))) push
  exact fun a => (Dies.append (ps := [s,t])).mpr (b a)

variable (i p)

omit h in
def makeSlice (k : 0 ≤ (D - (unaryCut i p).val).width) :
    w.green.Slice i p (liftTwist D) :=
  Binary.slice w.binary
    (Dry.green (k.trans (Twist.width_mono (backStep D _).le))) _ _
    (show mass p.val ≤ D.width i from by simpa using k i)

variable {i p}

omit h in
lemma lift_e {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Mass P ℝ]
    [Apart P] [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I ι : Type} [Finite I] {S : Seed L M hr C}
    {w : Port S I ι} {D E : w.flats} {s : Cut w.flats} (e : D + s.val = E) :
    liftTwist D + (liftCut s).val = liftTwist E :=
  (map_add liftTwist D s.val).symm.trans (congrArg _ e)

lemma high_triple {j : I} (ij : i ≠ j) {ε : ι → ℝ} {s t : Cut w.flats}
    (sl : w.Slant i j (liftCut s) (liftCut t))
    (tw : w.HasTwin i j (liftCut s) (liftCut t) ε p)
    (mrg : w.Margin i j ε (mass p.val) H.width)
    (k : 0 ≤ (H - t.val - s.val - (unaryCut i p).val).width) :
    Blank (KSlot X [s,t,unaryCut i p]) H := by
  let E := H - t.val
  let G := H - s.val
  let D := E - s.val
  have de : D + s.val = E := sub_add_cancel ..
  have dg : D + t.val = G := by unfold D E G; abel
  have eh : E + t.val = H := sub_add_cancel ..
  have l : D ≤ E := (backStep E s).le
  have m : D ≤ G := by rw [← dg]; exact le_add_of_nonneg_right t.property
  have n : E ≤ H := (backStep H t).le
  have o : G ≤ H := (backStep H s).le
  let mk {A : w.flats} (a : D ≤ A) :=
    makeSlice i p (k.trans (Twist.width_mono (sub_le_sub_right a _)))
  exact h.triple (mk le_rfl) (mk l) (mk m) (mk (l.trans n)) de dg eh l m n o
    (tw.triad ij sl (mk le_rfl) (mk l) (mk m) (mk (l.trans n)) (by rwa [liftTwist_width]) (lift_e de)
      (lift_e dg) (lift_e eh) l m n o)

end Slice

end Flat
end Widen
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
