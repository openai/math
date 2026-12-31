module

public import OAI.NumberTheory.Langlands.AG.MorphismsFpqc
public import OAI.NumberTheory.Langlands.AG.Affine

/-! # Quasi-compact morphisms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}

variable {ι : Type} {T : ι → Space k} {f : X ⟶ Y} {A : CommAlgCat.{0} k}

lemma IsQuasiCompact.of_cover [Finite ι] (a : ∀ i, T i ⟶ X)
    (h : ∀ i, IsQuasiCompact (T i))
    (cover : ∀ p, ∃ i, p ∈ Set.range (ptMap (a i))) :
    IsQuasiCompact X := by
  choose J fin A x hx using h
  refine ⟨Σ i, J i, inferInstance, fun ij => A ij.1 ij.2, fun ⟨i, j⟩ => (a i).app (x i j), ?_⟩
  intro p
  obtain ⟨i, q, rfl⟩ := cover p
  obtain ⟨j, r, rfl⟩ := hx i q
  exact ⟨⟨i, j⟩, r, rfl⟩

lemma IsQuasiCompact.compact (h : IsQuasiCompact X) : CompactSpace X.Pt := by
  obtain ⟨ι, _, A, x, cover⟩ := h
  constructor
  rw [← Set.eq_univ_of_forall (s := ⋃ i, Set.range (point (x i)))
    (fun p => Set.mem_iUnion.mpr (cover p))]
  exact isCompact_iUnion (fun _ => isCompact_range (continuous_point _))

lemma IsQuasiCompact.of_compact {κ : Type*} {U : κ → Space k}
    [CompactSpace X.Pt] (a : ∀ i, U i ⟶ X)
    (ho : ∀ i, IsOpen (Set.range (ptMap (a i))))
    (h : ∀ i, IsQuasiCompact (U i))
    (cover : ∀ p, ∃ i, p ∈ Set.range (ptMap (a i))) : IsQuasiCompact X := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ ho
    (fun p _ => Set.mem_iUnion.mpr (cover p))
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥s
  apply of_cover (fun i => a (e.symm i)) (fun _ => h _)
  intro p
  obtain ⟨i, hi, hp⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ p))
  obtain ⟨j, hj⟩ := e.symm.surjective ⟨i, hi⟩
  exact ⟨j, by rw [hj]; exact hp⟩

lemma IsAffine.isQuasiCompact (h : IsAffine X) : IsQuasiCompact X := by
  obtain ⟨A, ⟨e⟩⟩ := h
  refine ⟨Unit, inferInstance, _, fun _ => e.hom.app (𝟙 A), fun p => ⟨(), ?_⟩⟩
  rw [← range_ptMap_ofPoint, ofPoint_app_id]
  exact ⟨ptMap e.inv p, by simp⟩

lemma isQuasiCompact (X : Space k) [IsScheme X] [CompactSpace X.Pt] : IsQuasiCompact X :=
  .of_compact (fun c : Chart X => c.ι) (fun c => c.isChart.isOpen)
    (fun _ => (IsAffine.spec _).isQuasiCompact) Chart.joint.pt

lemma isQuasiCompact_iff (X : Space k) [IsScheme X] :
    IsQuasiCompact X ↔ CompactSpace X.Pt :=
  ⟨IsQuasiCompact.compact, fun _ => isQuasiCompact X⟩

lemma IsQuasiCompact.of_base_cover [Finite ι] (f : X ⟶ Y) (a : ∀ i, T i ⟶ Y)
    (h : ∀ i, IsQuasiCompact (pb f (a i)))
    (cover : ∀ p, ∃ i, p ∈ Set.range (ptMap (a i))) : IsQuasiCompact X := by
  refine of_cover (fun i => pb.fst f (a i)) h ?_
  intro p
  obtain ⟨i, hi⟩ := cover (ptMap f p)
  exact ⟨i, by rw [(pb.isPullback ..).range_ptMap]; exact hi⟩

lemma IsQuasiCompact.of_base (f : X ⟶ Y) (hy : IsQuasiCompact Y)
    (h : ∀ {A} (y : Spec A ⟶ Y), IsQuasiCompact (pb f y)) :
    IsQuasiCompact X := by
  obtain ⟨ι, _, A, y, cover⟩ := hy
  apply of_base_cover f (fun i => ofPoint (y i)) (fun _ => h _)
  simpa only [range_ptMap_ofPoint]

instance : BaseStable (k := k) QuasiCompact where
  base h sq := Relative.base h sq

lemma QuasiCompact.base {f : X ⟶ Z} (h : QuasiCompact f)
    {g : Y ⟶ Z} {a : W ⟶ X} {b : W ⟶ Y}
    (sq : IsPullback a b f g) : QuasiCompact b :=
  BaseStable.base (P := QuasiCompact) h sq

lemma QuasiCompact.pb_snd {f : X ⟶ Z} (h : QuasiCompact f) (g : Y ⟶ Z) :
    QuasiCompact (pb.snd f g) :=
  h.base (pb.isPullback f g)

lemma QuasiCompact.pb_fst {f : X ⟶ Z} (h : QuasiCompact f) (g : Y ⟶ Z) :
    QuasiCompact (pb.fst g f) :=
  h.base (pb.isPullback g f).flip

lemma QuasiCompact.isQuasiCompact (h : QuasiCompact f)
    (hy : IsQuasiCompact Y) : IsQuasiCompact X :=
  .of_base f hy (fun y => h.test y)

lemma Affine.quasiCompact (h : Affine f) : QuasiCompact f :=
  fun _ _ _ _ _ sq => (h sq).isQuasiCompact

lemma QuasiCompact.comp {g : Y ⟶ Z} (h : QuasiCompact f)
    (k : QuasiCompact g) : QuasiCompact (f ≫ g) := by
  intro A T i b j sq
  exact (h.base (sq.of_bot' (pb.isPullback g j))).isQuasiCompact (k.test j)

instance : CompStable (k := k) QuasiCompact where
  id _ := (Affine.of_isIso _).quasiCompact
  comp := QuasiCompact.comp

lemma quasiCompact_affine (f : X ⟶ Y) (hy : IsAffine Y) :
    QuasiCompact f ↔ IsQuasiCompact X := by
  refine ⟨fun h => h.isQuasiCompact hy.isQuasiCompact, ?_⟩
  intro h A T i b j sq
  exact (((IsAffine.spec _).affine hy j).base sq.flip).quasiCompact.isQuasiCompact h

lemma quasiCompact_toPt (X : Space k) :
    QuasiCompact (toPt X) ↔ IsQuasiCompact X :=
  quasiCompact_affine _ .pt

lemma QcSepScheme.quasiCompact (X : Space k) [QcSepScheme X] :
    QuasiCompact (toPt X) :=
  (quasiCompact_toPt _).mpr (isQuasiCompact X)

lemma QuasiCompact.of_local (h : HoldsFpqc QuasiCompact f) : QuasiCompact f := by
  intro A T i g j sq
  obtain ⟨c, hc⟩ := (h.test sq).exists_cover
  exact IsQuasiCompact.of_base_cover g (fun l => Spec.map (c.f l))
    (fun l => Relative.here (hc l)) c.joint.pt

instance : FpqcLocal (k := k) QuasiCompact where
  mk_local _ := QuasiCompact.of_local

instance : TargetLocal (k := k) QuasiCompact where
  mk_local _ h := QuasiCompact.of_local (fun _ y => (h y).fpqc)

end OAI.NumberTheory.Langlands.AG
