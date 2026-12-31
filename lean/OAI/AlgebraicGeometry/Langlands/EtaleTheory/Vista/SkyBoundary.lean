module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Vista.Sky
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CoverCompact
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Vista.SkyLift
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.MorphismsRed

/-! # Spreading split boundary across affine limits -/

open CategoryTheory Filter

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Vista

open NumberTheory.Langlands
open AG Space
open scoped InvSystem

lemma bad_locus {V : Space ℤ} [NoetherianScheme V]
    {s t : Set V.Pt} (hs : IsClosed s) (ht : IsClosed t) :
    ∃ (B : Space ℤ) (f : B ⟶ V), FiniteType f ∧ Set.range (ptMap f) = s \ t := by
  let b := (V.red s).ι
  have hb : FiniteType b := (closedImm_red hs).finiteMap.finiteType
  have := hb.noetherian
  have ho := openImm_onSet (ht.isOpen_compl.preimage (continuous_ptMap b))
  refine ⟨_,_,(open_ft ho).comp hb, ?_⟩
  rw [show ptMap (_ ≫ b) = ptMap b ∘ _ from funext (ptMap_comp _ b), Set.range_comp,
    range_ptMap_onSet, Set.image_preimage_eq_range_inter, show Set.range (ptMap b) = s from range_red _]
  rfl

variable {ι : Type} [Preorder ι] [IsDirectedOrder ι] {X Y Z : Vista ι}
variable [AffineLimitLaw]

lemma detect_closed (hx : Good X) {i : ι} {s t : Set (X.obj i).Pt}
    (hs : IsClosed s) (ht : IsClosed t)
    (h : ptMap (X.map le_top) ⁻¹' s ⊆ ptMap (X.map le_top) ⁻¹' t) :
    ∀ᶠ j : ι in atTop, ∀ e : (i : WithTop ι) ≤ j,
      ptMap (X.map e) ⁻¹' s ⊆ ptMap (X.map e) ⁻¹' t := by
  have := hx.noeth i
  obtain ⟨B,f,hf,r⟩ := bad_locus hs ht
  let p := X.platform i
  obtain ⟨A,a,b,sq⟩ := p.pull hf
  have bad (j) : Set.range (ptMap (a.f j)) = ptMap (p.f j) ⁻¹' (s \ t) := by
    rw [(sq j).flip.range_ptMap, r]
  have hempty (x : (A.obj ⊤).Pt) : False := by
    have hm := (bad ⊤).le ⟨x, rfl⟩
    exact hm.2 (h hm.1)
  obtain ⟨j,_,e⟩ := (a.good (hx.cut i)).lim.law.detectOpen ⊥ ∅ isOpen_empty hempty
  filter_upwards [eventually_ge_atTop j.val] with k ek
  intro ik x hxs
  by_contra hxt
  let l : Set.Ici i := ⟨k,j.2.trans ek⟩
  obtain ⟨y,_⟩ := (bad l).ge (show x ∈ _ from ⟨hxs,hxt⟩)
  exact e (ptMap (A.map (WithTop.coe_le_coe.mpr (show j ≤ l from ek))) y)

def parts {n : ℕ} {i : ι} (s : Set (X.obj i).Pt) (t : Fin n → Set (X.obj i).Pt)
    {j : WithTop ι} (e : (i : WithTop ι) ≤ j) : Prop :=
  ptMap (X.map e) ⁻¹' s = ptMap (X.map e) ⁻¹' (⋃ k, t k) ∧
  ∀ k l, k ≠ l → ptMap (X.map e) ⁻¹' (t k ∩ t l) ⊆ ∅

lemma detect_parts (hx : Good X) {n : ℕ} {i : ι} {s : Set (X.obj i).Pt}
    {t : Fin n → Set (X.obj i).Pt}
    (hs : IsClosed s) (ht : ∀ k, IsClosed (t k)) (h : parts s t le_top) :
    ∀ᶠ j : ι in atTop, ∀ e : (i : WithTop ι) ≤ j, parts s t e := by
  have u : ∀ᶠ j : ι in atTop, ∀ k l, k ≠ l → ∀ e : (i : WithTop ι) ≤ j,
      ptMap (X.map e) ⁻¹' (t k ∩ t l) ⊆ ∅ :=
    eventually_all.mpr fun k => eventually_all.mpr fun l => eventually_all.mpr fun ne =>
      detect_closed hx ((ht k).inter (ht l)) isClosed_empty (h.2 k l ne)
  have hc := isClosed_iUnion_of_finite ht
  filter_upwards [u, detect_closed hx hs hc h.1.le, detect_closed hx hc hs h.1.ge]
    with j d hj hj'
  exact fun e => ⟨le_antisymm (hj e) (hj' e), fun k l ne => d k l ne e⟩

omit [AffineLimitLaw] [IsDirectedOrder ι] in
lemma parts_iff {n : ℕ} (f : Cart Y X) {i : ι} {t : Fin n → Set (X.obj i).Pt}
    {j : WithTop ι} (e : (i : WithTop ι) ≤ j) {v : Fin n → Set (X.obj j).Pt}
    (hv : ∀ k, ptMap (X.map e) ⁻¹' (t k) = v k) :
    parts (Set.range (ptMap (f.f i)))ᶜ t e ↔
      (Set.range (ptMap (f.f j)))ᶜ = (⋃ k, v k) ∧ Pairwise (fun k l => Disjoint (v k) (v l)) := by
  unfold parts
  rw [Set.preimage_compl, ← (f.sq e).flip.range_ptMap]
  simp only [Set.preimage_iUnion, Set.preimage_inter, hv, Pairwise, Set.disjoint_iff]

public lemma Cart.boundary [OrderBot ι] (r : Cart X Z) (f : Cart Y X) (hz : Good Z)
    (hs : ∀ i, Separated (r.f i)) (ho : ∀ i, OpenImm (f.f i))
    (b : SplitBoundary (r.f ⊤) (f.f ⊤)) :
    ∀ᶠ j : ι in atTop, Nonempty (SplitBoundary (r.f j) (f.f j)) := by
  let d : Cart Z Z := ⟨fun _ => 𝟙 _, fun _ => .of_id_snd, fun _ => .of_isIso _⟩
  obtain ⟨i,hi⟩ := (eventually_all.mpr fun k => lift_limit d r hz (b.over k)).exists
  choose s a c using hi
  have cl (k) : ClosedImm (s k) :=
    .of_comp (by rw [a]; exact ClosedImm.of_isIso (𝟙 _)) (hs i)
  have mp : parts (Set.range (ptMap (f.f i)))ᶜ (fun k => Set.range (ptMap (s k))) le_top :=
    (parts_iff f _ (fun k => (c k).flip.range_ptMap.symm)).mpr ⟨b.complement,b.disjoint⟩
  filter_upwards [eventually_ge_atTop i, detect_parts (r.good hz)
    (ho i).pt.isOpen_range.isClosed_compl (fun k => (cl k).pt.isClosed_range) mp] with j e h
  choose s' a' c' using fun k => promote d r (WithTop.coe_le_coe.mpr e) (a k)
  obtain ⟨w,hdis⟩ := (parts_iff f _ (fun k => (c' k).flip.range_ptMap.symm)).mp (h _)
  exact ⟨_, s', a', hdis, w⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Vista
