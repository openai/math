module

public import OAI.NumberTheory.Langlands.AG.ProjSpace.Lift
public import OAI.NumberTheory.Langlands.AG.ImageCover
public import OAI.NumberTheory.Langlands.AG.UniversallyClosed
public import OAI.NumberTheory.Langlands.AG.ExtensionClosure
public import OAI.NumberTheory.Langlands.AG.HighTwist

/-!
# Projective space inputs

Affine lifts and applications to absolute ampleness.
-/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open QC Space

/-- Inputs for elementary ampleness from projective space theory. -/
class ProjFacts (k : Type) [CommRing k] : Prop where
  representable (X : Space k) (ι : Type) [Finite ι] : Representable (ProjSpace.π X ι)
  separated (X : Space k) (ι : Type) [Finite ι] : Separated (ProjSpace.π X ι)
  coord {X : Space k} (h : IsAffine X) {ι : Type} [Finite ι] (i : ι) :
    IsAffine (ProjSpace.coord X i).away.space

variable {k : Type} [CommRing k] {X Y : Space k} {ι : Type}

namespace ProjSpace

open Langlands

lemma preimage_lift_coord (f : X ⟶ Y) (L : Line X) (s : ι → L.sheaf.Sec)
    (hs : Generates s) (i : ι) :
    ptMap (lift f L s hs) ⁻¹' (coord Y i).nonvanishing = (s i).nonvanishing := by
  rw [← liftIso_hom_coord f L s hs i, Sec.nonvanishing_map_iso,
    Sec.nonvanishing_pull _ (O1 Y ι).isLine.isBundle]

lemma coord_locus [ProjFacts k] [Finite ι] (hy : IsAffine Y) (i : ι) :
    AffineLocus (coord Y i).nonvanishing :=
  ⟨Sec.isOpen_nonvanishing _ (O1 _ _).isLine.isBundle, ProjFacts.coord hy i⟩

lemma away_lift_coord (f : X ⟶ Y) (L : Line X) (s : ι → L.sheaf.Sec)
    (hs : Generates s) (i : ι) :
    IsAffine (s i).away.space ↔ IsAffine (pb (lift f L s hs) (coord Y i).away.ι) := by
  have h : IsAffine (s i).away.space ↔ AffineLocus (s i).nonvanishing :=
    ⟨fun h => ⟨Sec.isOpen_nonvanishing _ L.isLine.isBundle, h⟩, fun h => h.affine⟩
  rw [h, ← AffineLocus.range ((Sec.awayOpenImm (coord Y i)).pb_fst (lift f L s hs)),
    (pb.isPullback _ _).range_ptMap]
  erw [range_ptMap_onSet, preimage_lift_coord]

end ProjSpace

end OAI.NumberTheory.Langlands.AG

/-! ## Affine map from a coordinate cover
-/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.ProjSpace

open Space QC

variable {k : Type} [CommRing k] {X Y : Space k} {ι : Type} [Finite ι]
  [ProjFacts k] [TargetLocal (k := k) Affine] [IsScheme X] {f : X ⟶ Y}
  {L : Line X} {s : ι → L.sheaf.Sec}

lemma affine_lift (hy : IsAffine Y) (f : X ⟶ Y) (hs : Generates s)
    (ha : ∀ i, IsAffine (s i).away.space) : Affine (lift f L s hs) := by
  have := hy.scheme
  have := (ProjFacts.representable Y ι).scheme
  refine TargetLocal.of_open_at Affine (relZariski _) fun p => ?_
  obtain ⟨i, hi⟩ := Generates.exists_nonvanishing (s := coord Y) (fun _ => span_coord) p
  refine ⟨_, _, Sec.awayOpenImm (coord Y i), (range_ptMap_onSet _).ge hi, ?_⟩
  exact ((away_lift_coord _ _ _ _ _).mp (ha i)).affine (ProjFacts.coord hy i) _

set_option backward.isDefEq.respectTransparency.types false in
lemma affine_away_cover (hy : IsAffine Y) (hf : UniversallyClosed f)
    (ha : ∀ p : X.Pt, ∃ i, p ∈ (s i).nonvanishing ∧ IsAffine (s i).away.space)
    (i : ι) : IsAffine (s i).away.space := by
  have hs : Generates s := (Line.generates_iff _).mpr fun p =>
    let ⟨i, hi, _⟩ := ha p; ⟨i, hi⟩
  rw [away_lift_coord f L s hs]
  suffices hl : Affine (lift f L s hs) from (hl.pb_snd _).isAffine (ProjFacts.coord hy i)
  have hu : UniversallyClosed (lift f L s hs) :=
    .of_comp (by rwa [lift_π]) (ProjFacts.separated Y ι)
  have := hy.scheme
  have := (ProjFacts.representable Y ι).scheme
  refine TargetLocal.of_image_closed Affine (fun h => h.affine) (relZariski _)
    hu.isClosed_range fun p => ?_
  obtain ⟨j, hj, haj⟩ := ha p
  refine ⟨_, _, Sec.awayOpenImm (coord Y j), (range_ptMap_onSet _).ge ?_, ?_⟩
  · exact (preimage_lift_coord f L s hs j).ge hj
  · exact ((away_lift_coord _ _ _ _ _).mp haj).affine (ProjFacts.coord hy j) _

end OAI.NumberTheory.Langlands.AG.ProjSpace

/-! ## Absolute ampleness, using projective space
-/

open CategoryTheory Filter

namespace OAI.NumberTheory.Langlands.AG

open Space QC

variable {k : Type} [CommRing k] {X Y : Space k}
  {ξ : Pic X} {L : Line X}
  [ProjFacts k] [TargetLocal (k := k) Affine]

namespace Pic

lemma IsAmple.qcSepScheme (h : ξ.IsAmple) : QcSepScheme X := by
  induction ξ using Pic.inductionOn
  rename_i L
  obtain ⟨n, d, s, hn, hs, ha⟩ := (isAmple_cls.mp h).exists_cover
  have := h.scheme
  have hsep := (ProjSpace.affine_lift IsAffine.pt (toPt X) hs ha).separated
  exact { compact := h.compact, separated := hsep.comp (ProjFacts.separated _ _) }

lemma IsAmple.clearsCuts (h : ξ.IsAmple) : ClearsCuts X :=
  have := h.qcSepScheme
  SectionExtension.clearsCuts (sectionExtension X)

lemma IsAmple.basis (h : ξ.IsAmple) {U : Set X.Pt} {p : X.Pt} (ho : IsOpen U) (hp : p ∈ U) :
    ∃ V, ξ.PCut V ∧ p ∈ V ∧ V ⊆ U ∧ AffineLocus V :=
  ClearsCuts.basis h.clearsCuts h.positive ho hp

lemma IsAmple.avoid (h : ξ.IsAmple) {U S : Set X.Pt} (hs : S.Finite)
    (ho : IsOpen U) (hsub : S ⊆ U) : ∃ V, ξ.PCut V ∧ V ⊆ U ∧ S ⊆ V :=
  PCut.avoid hs fun _ hp =>
    let ⟨V, h1, h2, h3, _⟩ := h.basis ho (hsub hp)
    ⟨V, h1, h3, h2⟩

lemma IsAmple.pull_open (h : ξ.IsAmple) {j : Y ⟶ X} (hj : OpenImm j)
    (hc : CompactSpace Y.Pt) : (ξ.pull j).IsAmple := by
  have := h.scheme
  exact ⟨hj.scheme, hc, ClearsCuts.pull_open h.clearsCuts h.positive hj⟩

lemma IsAmple.perturb (h : ξ.IsAmple) (η : Pic X) :
    ∀ᶠ n : ℤ in atTop, (η + n • ξ).IsAmple :=
  ClearsCuts.perturb h.clearsCuts h η

lemma isAmple_all (h : IsAmple (0 : Pic X)) (η : Pic X) : η.IsAmple := by
  obtain ⟨_, hn⟩ := (h.perturb η).exists
  simpa only [smul_zero, add_zero] using hn

lemma IsAmple.affine_cut (h : ξ.IsAmple) {f : X ⟶ Y} (hf : UniversallyClosed f)
    (hy : IsAffine Y) {U : Set X.Pt} (hu : ξ.Cut U) : AffineLocus U := by
  induction ξ using Pic.inductionOn
  rename_i L
  obtain ⟨n, d, s, hn, hs, ha⟩ := (isAmple_cls.mp h).exists_cover
  have := h.scheme
  have hp := hu.pos hn
  rw [← L.cls_pow, cut_cls] at hp
  obtain ⟨t, rfl⟩ := hp
  refine ⟨hu.isOpen, ?_⟩
  let v : Option (Fin d) → (L.pow n).sheaf.Sec := fun i => i.elim t s
  exact ProjSpace.affine_away_cover (s := v) hy hf
    (fun p => let ⟨i, hi⟩ := hs.exists_nonvanishing p; ⟨some i, hi, ha i⟩) none

lemma IsAmple.affine_pCut (h : ξ.IsAmple) {f : X ⟶ Y} (hf : UniversallyClosed f)
    (hy : IsAffine Y) {U : Set X.Pt} (hu : ξ.PCut U) : AffineLocus U := by
  obtain ⟨_, hn, hc⟩ := hu
  exact ((isAmple_pos_iff hn).mpr h).affine_cut hf hy hc

end Pic
end OAI.NumberTheory.Langlands.AG
