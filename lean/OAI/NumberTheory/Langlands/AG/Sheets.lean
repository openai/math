module

public import OAI.NumberTheory.Langlands.AG.MiniEtaleBase
public import OAI.NumberTheory.Langlands.AG.DimAPI
import OAI.NumberTheory.Langlands.AG.EtaleVClosed
import OAI.NumberTheory.Langlands.AG.QcqsMap
import OAI.NumberTheory.Langlands.AG.UnramDiag
import OAI.NumberTheory.Langlands.AG.OpenPartition.SplitEtale
import OAI.NumberTheory.Langlands.AG.SpacePatch
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Generic splitting for charted étale maps

Finite sections become a partition after shrinking about a generic point.
-/

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space TopologicalSpace Set IsLocalRing
noncomputable section

variable {k : Type} [Field k] {X Y Z : Space k}

namespace Sheets

open Langlands


lemma fieldPoint (x : X.Pt) :
    ∃ (K : CommAlgCat.{0} k) (_ : IsLocalRing K), VClosed K ∧
      Subsingleton (PrimeSpectrum K) ∧ ∃ v : X K, point v (closedPoint K) = x := by
  induction x using Pt.inductionField with | point K v =>
  let g := CommAlgCat.ofHom (IsScalarTower.toAlgHom k K (AlgebraicClosure K))
  refine ⟨_, inferInstance, VClosed.field (AlgebraicClosure K), inferInstance,
    X.map g v, ?_⟩
  rw [point_map, Subsingleton.elim (primeMap g _) ⊥]

lemma into {s : X ⟶ Y} (h : OpenImm s) {p : Y ⟶ X} (e : s ≫ p = 𝟙 _)
    {A : CommAlgCat k} [IsLocalRing A] {y : Y A}
    (hit : point y (closedPoint A) ∈ range (ptMap s)) : s.app (p.app y) = y := by
  obtain ⟨x, rfl⟩ := h.exists_lift_localRing _ hit
  rw [← comp_app s, e, id_app]

variable [ChartDimAPI k] {K : CommAlgCat.{0} k} [IsLocalRing K]

lemma open_sec {s : X ⟶ Y} {p : Y ⟶ X}
    (h : Etale p) (e : s ≫ p = 𝟙 _) : OpenImm s := by
  have := mono_of_mono_fac e
  exact Locally.etale_openImm (ChartedAPI.etale_of_comp (e.symm ▸ ChartedAPI.etale_isIso _) h)

lemma overField [CompactSpace X.Pt] [Subsingleton (PrimeSpectrum K)]
    {p : X ⟶ Spec K} (h : Etale p) (hk : VClosed K) :
    {x : X K | p.app x = 𝟙 K}.Finite := by
  have hz : Subsingleton (Spec K).Pt := ⟨fun _ _ => (ptSpec K).injective (Subsingleton.elim ..)⟩
  let I := {x : X K // p.app x = 𝟙 K}
  let s (i : I) := ofPoint i.val
  have e (i) : s i ≫ p = 𝟙 _ := by
    rw [ofPoint_comp, i.property]
    exact ofPoint_app_id (𝟙 _)
  have cover : univ ⊆ ⋃ i, range (ptMap (s i)) := by
    intro t _
    obtain ⟨x, hx, hxt⟩ := h.lift_vClosed hk (𝟙 K) t (Subsingleton.elim ..)
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, _, (ptMap_ofPoint x ((ptSpec K).symm (closedPoint K))).trans
      (by rwa [Homeomorph.apply_symm_apply])⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _
    (fun i => (open_sec h (e i)).isOpen) cover
  refine (t.finite_toSet.image (fun i => i.val)).subset ?_
  intro x hx
  obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp (ht (mem_univ (point x (closedPoint K))))
  have hh := into (open_sec h (e i)) (e i) hi'
  rw [show p.app x = _ from hx] at hh
  exact ⟨i, hi, (ofPoint_id _).symm.trans hh⟩

lemma finite_chart [Subsingleton (PrimeSpectrum K)] (hk : VClosed K)
    {p : X ⟶ Y} (h : PQPChart p) (hy : PerfectQP Y) (y : Y K) :
    {x : X K | p.app x = y}.Finite := by
  have := h.domain.qcSepScheme
  have := hy.qcSepScheme
  have := (IsAffine.spec K).qcqs
  let sq := pb.isPullback p (ofPoint y)
  refine ((overField (ChartedAPI.etale_base h.etale sq) hk).image
    ((pb.fst p (ofPoint y)).app)).subset ?_
  intro x hx
  obtain ⟨z, hz₁, hz₂⟩ := sq.exists_app x _ ((show p.app x = y from hx).trans (ofPoint_id _).symm)
  exact ⟨z, hz₂, hz₁⟩

omit [ChartDimAPI k] in
lemma atlas_app (hk : VClosed K) {u : X ⟶ Y} (h : PQPChart u)
    (hs : Function.Surjective (ptMap u)) : Function.Surjective (u.app : X K → Y K) := by
  intro y
  obtain ⟨t, ht⟩ := hs (point y (closedPoint K))
  obtain ⟨x, hx, _⟩ := h.etale.lift_vClosed hk y t ht
  exact ⟨x, hx⟩

lemma finite [Subsingleton (PrimeSpectrum K)] (hk : VClosed K)
    {p : X ⟶ Y} (h : MiniEtale p) (hx : Charted X) (hy : PerfectQP Y) (y : Y K) :
    {x : X K | p.app x = y}.Finite := by
  obtain ⟨_, u, hu, hs⟩ := hx.atlas
  refine ((finite_chart hk (h hu) hy y).image u.app).subset ?_
  intro x hx
  obtain ⟨z, rfl⟩ := atlas_app hk hu hs x
  exact ⟨z, hx, rfl⟩

lemma chart (hk : VClosed K)
    {p : X ⟶ Y} (h : MiniEtale p) (hx : Charted X) (hy : PerfectQP Y) (y : Y K)
    {s : Set (X K)} (hs : s.Finite) (hsy : ∀ x ∈ s, p.app x = y) :
    ∃ (Z : Space k) (a : Z ⟶ Y) (z : Z K), PQPChart a ∧ a.app z = y ∧
      ∀ x ∈ s, ∃ f : Z ⟶ X, f ≫ p = a ∧ f.app z = x := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨_, _, y, hy.chart, rfl, fun _ => False.elim⟩
  | @insert x s _ _ ih =>
    obtain ⟨Z, a, z, ha, hz, he⟩ := ih (fun t ht => hsy t (.inr ht))
    obtain ⟨U, u, hu, hsu⟩ := hx.atlas
    obtain ⟨v, rfl⟩ := atlas_app hk hu hsu x
    let sq := pb.isPullback (u ≫ p) a
    obtain ⟨b, hb, hb'⟩ := sq.exists_app v z ((hsy _ (.inl rfl)).trans hz.symm)
    refine ⟨_, pb.snd _ _ ≫ a, b, ((h hu).base (ha.domain.rep hy.charted a) sq.flip).comp ha.etale, by rwa [comp_app, hb'], ?_⟩
    rintro t (rfl|ht)
    · exact ⟨_ ≫ u, by rw [Category.assoc, sq.w], by rw [comp_app, hb]⟩
    obtain ⟨f, hf, hf'⟩ := he t ht
    exact ⟨_ ≫ f, by rw [Category.assoc, hf], by rw [comp_app, hb', hf']⟩

lemma spectral (hx : Charted X) : SpectralSpace X.Pt := by
  have := hx.quasiSober
  have := hx.t0
  have := hx.noetherian
  constructor

lemma shrink {I : Type*} (p : X ⟶ Y) (hx : Charted X) (hy : Charted Y)
    {s : I → Set X.Pt} (ho : ∀ i, IsOpen (s i))
    {y : Y.Pt} (ym : IsMin y)
    (he : ∀ x, ptMap p x = y → ∃! i, x ∈ s i) :
    ∃ v, IsOpen v ∧ y ∈ v ∧ ∀ x, ptMap p x ∈ v → ∃! i, x ∈ s i := by
  have := spectral hx
  have := spectral hy
  have := hx.noetherian
  let u := (⋃ i, s i)ᶜ
  let t := ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), s i ∩ s j
  have hu : PatchClosed u := .of_closed (isOpen_iUnion ho).isClosed_compl
  have ht : PatchClosed t := .of_basic (isOpen_iUnion fun _ =>
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => (ho _).inter (ho _))
    (NoetherianSpace.isCompact _)
  have h := (hu.union ht).image (continuous_ptMap p) (fun _ _ _ => NoetherianSpace.isCompact _)
  refine ⟨(closure (ptMap p '' (u ∪ t)))ᶜ, isClosed_closure.isOpen_compl, fun h' => ?_, fun x hx' => ?_⟩
  · obtain ⟨_, ⟨x, hx', rfl⟩, hx⟩ := h.exists_specializes h'
    have : ptMap p x = y := (hx.antisymm (ym hx)).eq
    obtain ⟨i, hi, hi'⟩ := he x this
    rcases hx' with h|h
    · exact h (mem_iUnion.mpr ⟨i, hi⟩)
    simp only [t, mem_iUnion, mem_inter_iff] at h
    obtain ⟨a, b, n, ha, hb⟩ := h
    exact n ((hi' a ha).trans (hi' b hb).symm)
  · have hn : x ∉ u ∪ t := fun h => hx' (subset_closure ⟨x, h, rfl⟩)
    obtain ⟨hu, ht⟩ := not_or.mp hn
    obtain ⟨i, hi⟩ := mem_iUnion.mp (not_not.mp hu)
    refine ⟨i, hi, fun j hj => by_contra fun n => ht ?_⟩
    simp only [t, mem_iUnion, mem_inter_iff]
    exact ⟨j, i, n, hj, hi⟩

lemma partition {I : Type*} [Finite I] {p : X ⟶ Y} (hx : Charted X) (hy : PerfectQP Y)
    (s : I → (Y ⟶ X)) (e : ∀ i, s i ≫ p = 𝟙 _) (o : ∀ i, OpenImm (s i))
    {y : Y.Pt} (ym : IsMin y)
    (he : ∀ x, ptMap p x = y → ∃! i, x ∈ range (ptMap (s i))) :
    ∃ (A : CommAlgCat k) (a : Spec A ⟶ Y), PQPChart a ∧ y ∈ range (ptMap a) ∧
      FiniteMap (pb.snd p a) ∧ Etale (pb.snd p a) := by
  obtain ⟨_, hv, hyv, hv'⟩ := shrink p hx hy.charted (fun i => (o i).isOpen) ym he
  have := hy.qcSepScheme
  obtain ⟨A, u, hu, hyu, hsub⟩ := IsScheme.exists_chart_subset hv hyv
  rw [← range_ptMap_ofPoint] at hyu hsub
  let a := ofPoint u
  have ha : OpenImm a := hu
  refine ⟨A, a, ⟨hy.openImm ha, ha.etale⟩, hyu, ?_⟩
  let t i : Spec A ⟶ pb p a := pb.lift (a ≫ s i) (𝟙 _) (by simp [e])
  let sq := pb.isPullback p a
  have sq' (i) : IsPullback a (t i) (s i) (pb.fst p a) :=
    .of_bot (by rw [e, show t i ≫ _ = 𝟙 _ from rfl]; exact .of_id_snd) rfl sq
  have := (hx.openImm (ha.base sq.flip)).fpqcSheaf
  have cov (x : (pb p a).Pt) : ∃! i, x ∈ range (ptMap (t i)) := by
    simp_rw [fun i => (sq' i).flip.range_ptMap]
    refine hv' _ (hsub ⟨ptMap (pb.snd ..) x, ?_⟩)
    rw [← ptMap_comp, ← sq.w, ptMap_comp]
  have part : OpenPartition t := {
    openImm i := (o i).base (sq' i)
    cover x := (cov x).exists
    uniq := fun h => (cov _).unique ⟨_, h⟩ ⟨_, rfl⟩ }
  exact part.sheeted _ (fun _ => rfl)

omit [ChartDimAPI k] in
lemma lift {p : X ⟶ Y} (h : MiniEtale p) (hx : Charted X)
    (hk : VClosed K) {y : Y K} (x : X.Pt) (hx' : ptMap p x = point y (closedPoint K)) :
    ∃ z : X K, p.app z = y ∧ point z (closedPoint K) = x := by
  obtain ⟨_, u, hu, hs⟩ := hx.atlas
  obtain ⟨t, rfl⟩ := hs x
  obtain ⟨z, hz, hz'⟩ := (h hu).etale.lift_vClosed hk y t (by rwa [ptMap_comp])
  exact ⟨u.app z, hz, by rw [← ptMap_point, hz']⟩

variable [MiniEtaleAPI k]

public lemma generic {p : X ⟶ Y} (h : MiniEtale p) (hx : Charted X) (hy : PerfectQP Y)
    {y : Y.Pt} (ym : IsMin y) :
    ∃ (A : CommAlgCat k) (a : Spec A ⟶ Y), PQPChart a ∧ y ∈ range (ptMap a) ∧
      ∃ (W : Space k) (f : W ⟶ X) (q : W ⟶ Spec A),
        IsPullback f q p a ∧ FiniteMap q ∧ Etale q := by
  obtain ⟨K, _, hk, hs, v, hv⟩ := fieldPoint y
  let I := {x : X K // p.app x = v}
  have fin := finite hk h hx hy v
  have : Finite I := fin
  obtain ⟨Z, a, z, ha, hz, he⟩ := chart hk h hx hy v fin (fun _ h => h)
  choose s e e' using fun i : I => he _ i.property
  let sq := pb.isPullback p a
  let q := pb.snd p a
  have hpb := hx.pullback ha.charted hy.charted sq
  have hq := h.base hx hy.charted ha.charted sq
  let t i : Z ⟶ pb p a := pb.lift (s i) (𝟙 _) (by simp [e])
  have sec i : t i ≫ q = 𝟙 _ := rfl
  have o i : OpenImm (t i) := by
    have := mono_of_mono_fac (sec i)
    have m : MiniEtale (t i) := .of_comp
      (by rw [sec]; exact .of_etale (ChartedAPI.etale_isIso _)) hq hpb
    exact Locally.etale_openImm (m.etale ha.domain)
  have ep : ptMap a (point z (closedPoint K)) = y := by rwa [ptMap_point, hz]
  have zm := (ha.charted.min_etale hy.charted ha.etale _).mp (ep.symm ▸ ym)
  have hit : ∀ x, ptMap q x = point z (closedPoint K) → ∃! i, x ∈ range (ptMap (t i)) := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := lift hq hpb hk x hx
    let i : I := ⟨u.val.1, u.property.trans (by rw [show u.val.2 = _ from hu, hz])⟩
    refine ⟨i, ⟨point z (closedPoint K), ?_⟩, fun j hj => Subtype.ext ?_⟩
    · rw [ptMap_point, show (t i).app z = u from Subtype.ext (Prod.ext (e' i) hu.symm)]
    · have H := into (o j) (sec j) hj
      rw [hu] at H
      exact (e' j).symm.trans (congrArg (·.val.1) H)
  obtain ⟨A, b, hb, ⟨w, hw⟩, hf⟩ := partition hpb ha.domain t sec o zm hit
  exact ⟨A, b ≫ a, hb.comp ha.etale, ⟨w, by rw [ptMap_comp, hw, ep]⟩,
      _, _, _, (pb.isPullback q b).paste_horiz sq, hf⟩

end Sheets
end
end OAI.NumberTheory.Langlands.AG
