module

public import OAI.NumberTheory.Langlands.AG.InvSystem.BaseChange
public import OAI.NumberTheory.Langlands.AG.InvSystem.AffineLimitDefs
public import OAI.NumberTheory.Langlands.AG.InvSystem.Restrict
import OAI.NumberTheory.Langlands.AG.InvSystem.LocalGlobal

/-! # Topology and patching for affine limits -/

/-! ## Upstream basic scheme facts (interface used in the proof block) -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.InvSystem

open _root_.CategoryTheory Space

/-- Scheme facts used in proving the affine limit theorem. -/
class SchemeTools (k : Type) [CommRing k] : Prop where
  scheme_source {X Y : Space k} {f : X ⟶ Y} (hf : Representable f) (h : IsScheme Y) : IsScheme X
  affine_source {X Y : Space k} {f : X ⟶ Y} (hf : Affine f) (h : IsAffine Y) : IsAffine X
  qcqs_of_affine {X : Space k} (h : IsAffine X) : QcqsScheme X
  qcqs_source {X Y : Space k} {f : X ⟶ Y} (hf : Affine f) (h : QcqsScheme Y) : QcqsScheme X
  qcSep_source {X Y : Space k} {f : X ⟶ Y} (hf : Affine f) (h : QcSepScheme Y) : QcSepScheme X
  affine_basis {X : Space k} [IsScheme X] {U : Set X.Pt} (ho : IsOpen U) (x : X.Pt) (hx : x ∈ U) :
    ∃ V : Set X.Pt, x ∈ V ∧ V ⊆ U ∧ IsOpen V ∧ IsAffine (Cut V)
  qcqs_cut {X : Space k} [QcqsScheme X] {U : Set X.Pt} (ho : IsOpen U) (hc : IsCompact U) :
    QcqsScheme (Cut U)
  compact_inter {X : Space k} [QcqsScheme X] {U V : Set X.Pt}
    (hu : IsOpen U) (huc : IsCompact U) (hv : IsOpen V) (hvc : IsCompact V) :
    IsCompact (U ∩ V)

/-! ## Affineness of the projections -/

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]

variable {L : Space k} {s : InvSystem k ι} {π : (i : ι) → L ⟶ s.obj i}

section
variable [IsDirectedOrder ι]

lemma IsLimit.affine (h : s.IsLimit π) (i : ι)
    (ha : ∀ {j} (a : i ≤ j), Affine (s.map a)) :
    Affine (π i) := by
  intro A Z _ _ f sq
  have h' := h.baseChange f
  have hp := h'.isAffine (fun j => ha j.property (pb.isPullback _ f))
  exact hp.of_iso (IsPullback.isoIsPullback _ _ (pb.isPullback _ _) sq)

lemma IsAffineLimit.affine (h : s.IsAffineLimit π) (i : ι) : Affine (π i) :=
  h.toIsLimit.affine i h.transition

end

/-! ## Affine limits after base change -/

open SchemeTools
variable {X : Space k}

lemma baseChange_pb {i : ι} (f : X ⟶ s.obj i) {j l : Set.Ici i} (a : j ≤ l) :
    IsPullback (pb.fst (s.map l.property) f) ((s.baseChange f).map a)
      (s.map a) (pb.fst (s.map j.property) f) := by
  refine .of_bot ?_ ?_ (pb.isPullback _ _)
  · erw [s.map_trans]
    exact pb.isPullback _ _
  · rfl

namespace IsAffineLimit

variable [IsDirectedOrder ι]

lemma tail (h : s.IsAffineLimit π) (i : ι) :
    (s.tail i).IsAffineLimit (fun j => π j.val) where
  toIsLimit := h.toIsLimit.tail i
  stage j := h.stage j
  transition a := h.transition a

variable [SchemeTools k]

lemma qcqs [Nonempty ι] (h : s.IsAffineLimit π) : QcqsScheme L :=
  qcqs_source (h.affine _) (h.stage Classical.ofNonempty)

lemma qcSep (h : s.IsAffineLimit π) (i : ι) (hi : QcSepScheme (s.obj i)) : QcSepScheme L :=
  qcSep_source (h.affine i) hi

lemma baseChange (h : s.IsAffineLimit π) {i : ι} (f : X ⟶ s.obj i) (hx : QcqsScheme X) :
    (s.baseChange f).IsAffineLimit (h.baseChangeProj f) where
  toIsLimit := h.toIsLimit.baseChange f
  stage j := qcqs_source (Relative.pb_snd (h.transition j.property) f) hx
  transition a := Relative.base (h.transition a) (baseChange_pb f a)

lemma restrict (h : s.IsAffineLimit π) {i : ι} {U : Set (s.obj i).Pt}
    (hu : QcqsScheme (Cut U)) :
    (s.restrict U).IsAffineLimit (h.restrictProj U) where
  toIsLimit := h.toIsLimit.restrict U
  stage j := qcqs_source (Relative.base (h.transition j.property) (Cut.pb_pre _ _)) hu
  transition a := Relative.base (h.transition a) (restrict_pb U a)

omit [IsDirectedOrder ι] in
lemma affine_restrict (h : s.IsAffineLimit π) {i : ι} {U : Set (s.obj i).Pt}
    (hu : IsAffine (Cut U)) (j : Set.Ici i) :
    IsAffine ((s.restrict U).obj j) :=
  affine_source (Relative.base (h.transition j.property) (Cut.pb_pre _ _)) hu

end IsAffineLimit

/-- A quasi-compact open subset. -/
structure QOpen (U : Set X.Pt) : Prop where
  op : IsOpen U
  compact : IsCompact U

namespace QOpen

variable {U V : Set X.Pt}

lemma empty : QOpen (∅ : Set X.Pt) := ⟨isOpen_empty, isCompact_empty⟩

lemma union (hu : QOpen U) (hv : QOpen V) : QOpen (U ∪ V) :=
  ⟨hu.op.union hv.op, hu.compact.union hv.compact⟩

lemma of_qcqs (ho : IsOpen U) (hq : QcqsScheme (Cut U)) : QOpen U :=
  ⟨ho, (Cut.compactSpace_iff ho).mp hq.compact⟩

variable [SchemeTools k]

lemma of_affine (ho : IsOpen U) (ha : IsAffine (Cut U)) : QOpen U :=
  of_qcqs ho (qcqs_of_affine ha)

lemma cut (hu : QOpen U) (hx : QcqsScheme X) : QcqsScheme (Cut U) :=
  qcqs_cut hu.op hu.compact

lemma pre (hu : QOpen U) (hx : QcqsScheme X) {Y : Space k} {f : Y ⟶ X} (hf : Affine f) :
    QOpen (ptMap f ⁻¹' U) :=
  of_qcqs (hu.op.preimage (continuous_ptMap _))
    (qcqs_source (Relative.base hf (Cut.pb_pre _ _)) (hu.cut hx))

lemma inter (hu : QOpen U) (hv : QOpen V) (hx : QcqsScheme X) : QOpen (U ∩ V) :=
  ⟨hu.op.inter hv.op, compact_inter hu.op hu.compact hv.op hv.compact⟩

end QOpen

/-! ## Topology of the affine limit -/

namespace IsAffineLimit

open SchemeTools

variable [SchemeTools k] [IsDirectedOrder ι]

set_option backward.isDefEq.respectTransparency.types false in
private lemma detectOn (h : s.IsAffineLimit π) (i : ι) {U V : Set (s.obj i).Pt}
    (ho : IsOpen U) (ha : IsAffine (Cut V)) (hu : ∀ x, ptMap (π i) x ∈ U) :
    ∃ j : Set.Ici i, ∀ x, ptMap (s.map j.property) x ∈ V → ptMap (s.map j.property) x ∈ U := by
  have hd := (h.toIsLimit.restrict V).detectOpen_affine (h.affine_restrict ha)
  let p (j : Set.Ici i) : (s.restrict V).obj j ⟶ s.obj i :=
    Cut.ι _ ≫ s.map j.property
  let b : Set.Ici i := ⟨i, le_rfl⟩
  have ep : h.restrictProj V b ≫ p b = Cut.ι _ ≫ π i := by
    change _ ≫ _ ≫ _ = _
    rw [← Category.assoc, IsLimit.restrictProj, Cut.map_ι, Category.assoc, h.comm]
  obtain ⟨j, a, hj⟩ := hd b _ (ho.preimage (continuous_ptMap (p b))) (fun x => by
    rw [Set.mem_preimage, ← ptMap_comp, ep, ptMap_comp]
    apply hu)
  have eq : (s.restrict V).map a ≫ p b = Cut.ι _ ≫ s.map j.property := by
    change _ ≫ _ ≫ _ = _
    rw [← Category.assoc, ← (restrict_pb V a).w, Category.assoc, s.map_trans]
  refine ⟨j, fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ : x ∈ Set.range (ptMap (Cut.ι (ptMap (s.map j.property) ⁻¹' V))) := by
    rw [Cut.range_ι]
    exact hx
  rw [← ptMap_comp, ← eq, ptMap_comp]
  exact hj y

lemma detectOpen (h : s.IsAffineLimit π) : s.DetectOpen π := by
  intro i U ho hu
  have := h.stage i
  let S (j : Set.Ici i) : Set (s.obj i).Pt :=
    {x | x ∈ Set.range (ptMap (s.map j.property)) → x ∈ U}
  have cov : Set.univ ⊆ ⋃ j, interior (S j) := by
    intro x hx
    obtain ⟨V, hxv, _, hv, ha⟩ := affine_basis isOpen_univ x hx
    obtain ⟨j, hj⟩ := h.detectOn i ho ha hu
    have sub : V ⊆ S j := by
      rintro y hy ⟨z, rfl⟩
      exact hj z hy
    exact Set.mem_iUnion.mpr ⟨j, interior_maximal sub hv hxv⟩
  have mono : Monotone (fun j => interior (S j)) := by
    intro j l a
    apply interior_mono
    rintro x hx ⟨y, rfl⟩
    exact hx ⟨ptMap (s.map a) y, by erw [← ptMap_comp, s.map_trans]⟩
  obtain ⟨j, hj⟩ := isCompact_univ.elim_directed_cover _
    (fun _ => isOpen_interior) cov mono.directed_le
  exact ⟨j, j.property, fun x =>
    (show _ ∈ S j from interior_subset (hj (Set.mem_univ _))) ⟨x, rfl⟩⟩

lemma basis (h : s.IsAffineLimit π) (i : ι) {W : Set L.Pt}
    (ho : IsOpen W) (x : L.Pt) (hx : x ∈ W) :
    ∃ (j : ι) (_ : i ≤ j) (U : Set (s.obj j).Pt), IsOpen U ∧ IsAffine (Cut U) ∧
      ptMap (π j) x ∈ U ∧ ptMap (π j) ⁻¹' U ⊆ W := by
  have := h.stage i
  obtain ⟨V, hxv, _, hv, ha⟩ := affine_basis isOpen_univ (ptMap (π i) x) (Set.mem_univ _)
  let g := Cut.ι (ptMap (π i) ⁻¹' V)
  obtain ⟨x, rfl⟩ : x ∈ Set.range (ptMap g) := by rw [Cut.range_ι]; exact hxv
  obtain ⟨j, U, hu, hxu, hs⟩ := (h.toIsLimit.restrict V).openBasis_affine (h.affine_restrict ha)
    _ (ho.preimage (continuous_ptMap g)) x hx
  let Vj := ptMap (s.map j.property) ⁻¹' V
  let f : (s.restrict V).obj j ⟶ s.obj j := Cut.ι Vj
  have hf : OpenImm f := Cut.openImm_ι (hv.preimage (continuous_ptMap _))
  have comm (y) : ptMap f (ptMap (h.restrictProj V j) y) = ptMap (π j) (ptMap g y) := by
    rw [← ptMap_comp, ← ptMap_comp]
    rfl
  have := h.stage j.val
  obtain ⟨U', hxu', sub, hu', ha'⟩ := affine_basis (hf.pt.isOpenMap U hu)
    (ptMap (π j) (ptMap g x)) ⟨_, hxu, comm x⟩
  refine ⟨j, j.property, U', hu', ha', hxu', fun y hy => ?_⟩
  obtain ⟨z, hz, ez⟩ := sub hy
  obtain ⟨y, rfl⟩ : y ∈ Set.range (ptMap g) := by
    rw [Cut.range_ι, h.restrictProj_eq V j, Set.mem_preimage, ← ez]
    exact Cut.mem Vj z
  have e := hf.pt.injective (ez.trans (comm y).symm)
  exact hs (show ptMap _ y ∈ U from e ▸ hz)

lemma openBasis [Nonempty ι] (h : s.IsAffineLimit π) : s.OpenBasis π := by
  intro W ho x hx
  obtain ⟨j, _, U, hu, _, hxu, hs⟩ := h.basis Classical.ofNonempty ho x hx
  exact ⟨j, U, hu, hxu, hs⟩

end IsAffineLimit

/-! ## Patching over quasi-compact opens -/

lemma IsAffineLimit.patch [SchemeTools k] [Nonempty ι] [IsDirectedOrder ι]
    (h : s.IsAffineLimit π) (P : (i : ι) → Set (s.obj i).Pt → Prop)
    (empty : ∀ i, P i ∅)
    (pull : ∀ {i j U} (a : i ≤ j), P i U → P j (ptMap (s.map a) ⁻¹' U))
    (union : ∀ {i U V}, QOpen U → QOpen V → P i U → P i V →
      ∃ (j : ι) (a : i ≤ j), P j (ptMap (s.map a) ⁻¹' (U ∪ V)))
    (cover : ∀ x : L.Pt, ∃ i U, QOpen U ∧ ptMap (π i) x ∈ U ∧
      ∃ (j : ι) (a : i ≤ j), P j (ptMap (s.map a) ⁻¹' U)) :
    ∃ i, P i Set.univ := by
  have := h.qcqs
  have lift {i j} {U : Set (s.obj i).Pt} (a : i ≤ j) (hu : QOpen U) :
      QOpen (ptMap (s.map a) ⁻¹' U) :=
    hu.pre (h.stage i) (h.transition a)
  obtain ⟨i, _, hi⟩ := local_global h.toIsLimit h.detectOpen
    (fun i U => QOpen U ∧ P i U) (fun hu => hu.1.op)
    ⟨Classical.ofNonempty, _, .empty, empty _⟩
    (fun a hu => ⟨lift a hu.1, pull a hu.2⟩)
    (fun hu hv => by
      obtain ⟨j, a, hj⟩ := union hu.1 hv.1 hu.2 hv.2
      exact ⟨j, a, lift a (hu.1.union hv.1), hj⟩)
    (fun x => by
      obtain ⟨i, U, hu, hx, j, a, hj⟩ := cover x
      refine ⟨j, _, ⟨lift a hu, hj⟩, ?_⟩
      rw [Set.mem_preimage, ← ptMap_comp, h.comm]
      exact hx)
  exact ⟨i, hi⟩

lemma IsLimit.pre_pre (h : s.IsLimit π) {i j : ι} (a : i ≤ j) (U : Set (s.obj i).Pt)
    (sub : ptMap (π j) ⁻¹' (ptMap (s.map a) ⁻¹' U) ⊆ ptMap (π i) ⁻¹' U :=
      (h.restrictProj_eq U ⟨j, a⟩).symm.subset) :
    Cut.pre (π j) _ ≫ Cut.pre (s.map a) U =
      Cut.inc sub ≫ Cut.pre (π i) U := by
  apply (cancel_mono (Cut.ι U)).mp
  simp only [Category.assoc, Cut.pre_ι]
  rw [← Category.assoc, Cut.pre_ι, Category.assoc, h.comm]
  rfl

end OAI.NumberTheory.Langlands.AG.InvSystem
