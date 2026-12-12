import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
Partial homeomorphisms satisfying the cocycle condition glue a family of spaces along open subsets.
Smooth transition maps induce a smooth atlas on the quotient.
-/

/-! ## Patching by open partial homeomorphisms -/

namespace OAI.Geometry.AtlasGluing

noncomputable section
open _root_.Topology TopologicalSpace Function Set Filter OpenPartialHomeomorph
open scoped _root_.Topology
variable {ι : Type*} {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]

structure TransitionData (Y : ι → Type*) [∀ i, TopologicalSpace (Y i)] where
  transition : ∀ i j, OpenPartialHomeomorph (Y i) (Y j)
  transition_self : ∀ i, transition i i = .refl _
  transition_symm : ∀ i j, (transition i j).symm = transition j i

  cocycle : ∀ {i j k x}, x ∈ (transition i j).source → (transition i j) x ∈ (transition j k).source →
    x ∈ (transition i k).source ∧ transition i k x = transition j k (transition i j x)

namespace TransitionData
variable (P : TransitionData Y)

def setoid : Setoid (Σ i, Y i) where
  r x y := x.2 ∈ (P.transition x.1 y.1).source ∧ P.transition x.1 y.1 x.2 = y.2
  iseqv :=
    { refl := by rintro ⟨i,x⟩; dsimp only; rw [P.transition_self]; simp
      symm := by
        rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h, e⟩; dsimp only at h e ⊢; rw [← P.transition_symm, ← e]
        exact ⟨(P.transition i j).mapsTo h, (P.transition i j).left_inv h⟩
      trans := by
        rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ ⟨h, e⟩ ⟨h', e'⟩; dsimp only at h e h' e' ⊢
        have hh := P.cocycle h (show P.transition i j x ∈ (P.transition j k).source by rw [e]; exact h')
        exact ⟨hh.1, by rw [hh.2,e,e']⟩ }

def Space := Quotient P.setoid

instance : TopologicalSpace P.Space := inferInstanceAs (TopologicalSpace (Quotient P.setoid))

def proj : (Σ i, Y i) → P.Space := Quotient.mk _

def patch (i : ι) (x : Y i) : P.Space := P.proj ⟨i, x⟩

theorem isQuotientMap : IsQuotientMap P.proj := @isQuotientMap_quotient_mk' _ _ _

@[continuity, fun_prop] theorem continuous_proj : Continuous P.proj := P.isQuotientMap.continuous

@[continuity, fun_prop] theorem continuous_patch (i) : Continuous (P.patch i) :=
  P.continuous_proj.comp continuous_sigmaMk

theorem covers (x : P.Space) : ∃ i, x ∈ range (P.patch i) := by
  obtain ⟨⟨i, y⟩, rfl⟩ := P.isQuotientMap.surjective x
  exact ⟨i, y, rfl⟩

theorem patch_eq {i j : ι} {x : Y i} {y : Y j} : P.patch i x = P.patch j y ↔
    x ∈ (P.transition i j).source ∧ P.transition i j x = y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem patch_injective (i : ι) : Function.Injective (P.patch i) := by
  intro x y h; simpa [P.transition_self] using (P.patch_eq.mp h).2

@[simp] theorem patch_mem {i j : ι} {x : Y i} : P.patch i x ∈ range (P.patch j) ↔
    x ∈ (P.transition i j).source :=
  ⟨fun ⟨_, h⟩ => (P.patch_eq.mp h.symm).1, fun h => ⟨_, (P.patch_eq.mpr ⟨h, rfl⟩).symm⟩⟩

theorem patch_transition {i j x} (hx : x ∈ (P.transition i j).source) :
    P.patch i x = P.patch j (P.transition i j x) := P.patch_eq.mpr ⟨hx, rfl⟩

lemma isOpenMap_patch (i) : IsOpenMap (P.patch i) := by
  intro A ha
  rw [← P.isQuotientMap.isOpen_preimage, isOpen_sigma_iff]
  intro j
  have e : Sigma.mk j ⁻¹' (P.proj ⁻¹' P.patch i '' A) =
      (P.transition j i).source ∩ (P.transition j i) ⁻¹' A := by
    ext x; change (∃ y ∈ A, P.patch i y = P.patch j x) ↔ _
    constructor
    · rintro ⟨y, hy, e⟩; exact ⟨(P.patch_eq.mp e.symm).1, show P.transition j i x ∈ A from (P.patch_eq.mp e.symm).2.symm ▸ hy⟩
    · rintro ⟨hs, ht⟩; exact ⟨_, ht, (P.patch_transition hs).symm⟩
  rw [e]; exact ContinuousOn.isOpen_inter_preimage (P.transition j i).continuousOn (P.transition _ _).open_source ha

lemma isOpenEmbedding_patch (i) : IsOpenEmbedding (P.patch i) :=
  .of_continuous_injective_isOpenMap (P.continuous_patch _) (P.patch_injective _)
    (P.isOpenMap_patch _)

lemma isOpenMap_proj : IsOpenMap P.proj := by
  intro U hu
  have e : P.proj '' U = ⋃ i, P.patch i '' (Sigma.mk i ⁻¹' U) := by
    ext x; constructor
    · rintro ⟨⟨i, y⟩, h, rfl⟩; exact mem_iUnion.mpr ⟨i, y, h, rfl⟩
    · intro hx; obtain ⟨i, y, h, rfl⟩ := mem_iUnion.mp hx; exact ⟨⟨i, y⟩, h, rfl⟩
  rw [e]; exact isOpen_iUnion (fun i => P.isOpenMap_patch i _ (hu.preimage continuous_sigmaMk))

instance [Countable ι] [∀ i, SecondCountableTopology (Y i)] : SecondCountableTopology P.Space :=
  _root_.Topology.IsOpenQuotientMap.secondCountableTopology ⟨P.isQuotientMap.surjective,
      P.isQuotientMap.continuous, P.isOpenMap_proj⟩

def Separated : Prop := ∀ i j, IsClosed {z : Y i × Y j | P.patch i z.1 = P.patch j z.2}

lemma hausdorff (h : P.Separated) : T2Space P.Space := by

  constructor; intro p q e
  obtain ⟨i, x, rfl⟩ := P.covers p; obtain ⟨j, y, rfl⟩ := P.covers q
  let A := {z : Y i × Y j | P.patch i z.1 ≠ P.patch j z.2}
  have hm : A ∈ 𝓝 (x, y) := (IsOpen.mem_nhds (h i j).isOpen_compl e)
  rw [nhds_prod_eq] at hm
  obtain ⟨s, hs, t, ht, r⟩ := Filter.mem_prod_iff.mp hm
  obtain ⟨s', si, so, hx⟩ := mem_nhds_iff.mp hs; obtain ⟨t', ti, ho, hy⟩ := mem_nhds_iff.mp ht
  refine ⟨P.patch i '' s', P.patch j '' t', P.isOpenMap_patch i _ so, P.isOpenMap_patch j _ ho,
    mem_image_of_mem _ hx, mem_image_of_mem _ hy, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e'⟩; exact r (show (a, b) ∈ s ×ˢ t from ⟨si ha, ti hb⟩) e'.symm

variable [∀ i, Nonempty (Y i)]
/-- Patch as a coordinate on the glued space. -/
def patchHomeomorph (i) := (P.isOpenEmbedding_patch i).toOpenPartialHomeomorph (P.patch i)

@[simp] lemma patchHomeomorph_apply (i x) : P.patchHomeomorph i x = P.patch i x := rfl

@[simp] lemma patchHomeomorph_source (i) : (P.patchHomeomorph i).source = univ := rfl

@[simp] lemma patchHomeomorph_target (i) : (P.patchHomeomorph i).target = range (P.patch i) := by
  simp [patchHomeomorph]

@[simp] lemma patchHomeomorph_symm_patch (i x) : (P.patchHomeomorph i).symm (P.patch i x) = x :=
  (P.patchHomeomorph i).left_inv (by simp)

lemma patchHomeomorph_symm_transition {i j x} (hx : x ∈ (P.transition i j).source) :
    (P.patchHomeomorph j).symm (P.patch i x) = P.transition i j x := by rw [P.patch_transition hx,P.patchHomeomorph_symm_patch]

lemma overlap_eq_source (i j) :
    ((P.patchHomeomorph i).trans (P.patchHomeomorph j).symm).source =
      (P.transition i j).source := by
  ext x; simp only [trans_source, mem_inter_iff, patchHomeomorph_source, mem_univ, true_and, mem_preimage, patchHomeomorph_apply, symm_source, patchHomeomorph_target, patch_mem]

end TransitionData
end

end OAI.Geometry.AtlasGluing

/-! ## Gluing smooth atlases -/

namespace OAI.Geometry.AtlasGluing

noncomputable section
open _root_.Topology TopologicalSpace Function Set Filter OpenPartialHomeomorph
open scoped Manifold ContDiff _root_.Topology
variable {ι : Type*} {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]
variable (P : TransitionData Y) [∀ i, Nonempty (Y i)]
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
variable (I : ModelWithCorners ℝ E H) {n : WithTop ℕ∞}
variable [∀ i, ChartedSpace H (Y i)]

namespace TransitionData
section

variable (H) in
def gluedAtlas := {e : OpenPartialHomeomorph P.Space H | ∃ i, ∃ f ∈ atlas H (Y i),
  e = (P.patchHomeomorph i).symm.trans f}

variable (H) in
lemma chart_exists (x : P.Space) : ∃ e ∈ P.gluedAtlas H, x ∈ e.source := by
  obtain ⟨i, y, rfl⟩ := P.covers x
  refine ⟨_, ⟨i, chartAt H y, chart_mem_atlas .., rfl⟩, ?_⟩
  constructor
  · change P.patch i y ∈ (P.patchHomeomorph i).target; rw [P.patchHomeomorph_target]; exact ⟨_, rfl⟩
  · change (P.patchHomeomorph i).symm (P.patch i y) ∈ (chartAt H y).source; simp

instance chartedSpace : ChartedSpace H P.Space where
  atlas := P.gluedAtlas H
  chartAt x := (P.chart_exists H x).choose
  mem_chart_source x := (P.chart_exists H x).choose_spec.2
  chart_mem_atlas x := (P.chart_exists H x).choose_spec.1

end

variable (n) in
/-- Patch transitions smooth. -/
def Smooth : Prop := ∀ i j, ContMDiffOn I I n (P.transition i j) (P.transition i j).source

variable {I P}

lemma Smooth.manifold [∀ i, IsManifold I n (Y i)] (h : P.Smooth I n) : IsManifold I n P.Space := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i, c, hc, rfl⟩ ⟨j, d, hd, rfl⟩
  let f := (P.patchHomeomorph i).trans (P.patchHomeomorph j).symm
  have eq : ((P.patchHomeomorph i).symm.trans c).symm.trans ((P.patchHomeomorph j).symm.trans d) =
      c.symm.trans (f.trans d) := by
    simp only [trans_symm_eq_symm_trans_symm, symm_symm, f, trans_assoc]
  rw [eq, ← contMDiffOn_iff_contDiffOn]
  have A : ContMDiffOn I I n f f.source :=
    ((h i j).mono (P.overlap_eq_source i j).le).congr
      fun _ w => P.patchHomeomorph_symm_transition ((P.overlap_eq_source i j).le w)
  have B := contMDiffOn_symm_of_mem_maximalAtlas (I := I) (n := n)
    (StructureGroupoid.subset_maximalAtlas _ hc)
  have C := contMDiffOn_of_mem_maximalAtlas (I := I) (n := n)
    (StructureGroupoid.subset_maximalAtlas _ hd)
  let F := c.symm.trans (f.trans d)
  have D : ContMDiffOn I I n F F.source := (C.comp' A).comp' B

  apply I.contMDiff.comp_contMDiffOn ?_
  exact D.comp (I.contMDiffOn_symm.mono inter_subset_right) inter_subset_left

end TransitionData
end

end OAI.Geometry.AtlasGluing

namespace OAI.Geometry.AtlasGluing

noncomputable section

open Set _root_.Topology TopologicalSpace Function
open scoped Manifold Function
universe u
variable {ι : Type*} {X : Type u} {Y : ι → Type u}
variable [TopologicalSpace X] [∀ i, TopologicalSpace (Y i)]

structure DisjointAttachments (X : Type u) (Y : ι → Type u) [TopologicalSpace X]
    [∀ i, TopologicalSpace (Y i)] where
  attachment : ∀ i, OpenPartialHomeomorph X (Y i)
  disjoint_sources : Pairwise (Disjoint on (fun i => (attachment i).source))

namespace DisjointAttachments
variable (R : DisjointAttachments X Y)
variable [DecidableEq ι] [Nonempty X] [∀ i, Nonempty (Y i)]

def Family (X : Type u) (Y : ι → Type u) : Option ι → Type u
  | none => X
  | some i => Y i

instance familyTopology : ∀ i, TopologicalSpace (Family X Y i)
  | none => inferInstanceAs (TopologicalSpace X)
  | some i => inferInstanceAs (TopologicalSpace (Y i))

instance familyNonempty (i) : Nonempty (Family X Y i) := by
  cases i
  exacts [inferInstanceAs (Nonempty X), inferInstanceAs (Nonempty (Y _))]

instance [T2Space X] [∀ i, T2Space (Y i)] : ∀ i, T2Space (Family X Y i)
  | none => inferInstanceAs (T2Space X)
  | some i => inferInstanceAs (T2Space (Y i))

instance [SecondCountableTopology X] [∀ i, SecondCountableTopology (Y i)] :
    ∀ i, SecondCountableTopology (Family X Y i)
  | none => inferInstanceAs (SecondCountableTopology X)
  | some i => inferInstanceAs (SecondCountableTopology (Y i))

private def emptyTransition (Z T : Type*) [TopologicalSpace Z] [TopologicalSpace T] [Nonempty Z]
    [Nonempty T] :
    OpenPartialHomeomorph Z T where
  toFun _ := Classical.arbitrary _
  invFun _ := Classical.arbitrary _
  source := ∅
  target := ∅
  map_source' := by simp
  map_target' := by simp
  left_inv' := by simp
  right_inv' := by simp
  continuousOn_toFun := continuousOn_empty _
  continuousOn_invFun := continuousOn_empty _
  open_source := isOpen_empty
  open_target := isOpen_empty

private def transition : ∀ i j, OpenPartialHomeomorph (Family X Y i) (Family X Y j)
  | none,none => .refl _
  | none,some i => R.attachment i
  | some i, none => (R.attachment i).symm
  | some i, some j => if h : i = j then h ▸ OpenPartialHomeomorph.refl (Family X Y (.some i))
    else emptyTransition (Family X Y (.some i)) (Family X Y (.some j))

private lemma transition_self (i) : R.transition i i = .refl _ := by cases i <;> simp [transition]

private lemma transition_symm (i j) : (R.transition i j).symm = R.transition j i := by
  rcases i with _ | i <;> rcases j with _ | j
  · rfl
  · rfl
  · rfl
  by_cases e : i = j
  · subst j; rw [transition_self]; rfl
  · rw [transition, transition, dite_eq_right e, dite_eq_right (Ne.symm e)]; rfl

private lemma transition_comp {i j k} (x : Family X Y i) (hx : x ∈ (R.transition i j).source)
    (ht : R.transition i j x ∈ (R.transition j k).source) :
    x ∈ (R.transition i k).source ∧ R.transition i k x = R.transition j k (R.transition i j x) := by
  by_cases e : i = j; · subst j; simp only [transition_self, OpenPartialHomeomorph.refl_apply] at *; tauto
  by_cases f : j = k; · subst k; simp only [transition_self, OpenPartialHomeomorph.refl_apply] at *; tauto
  by_cases h : k = i
  · subst k; constructor
    · simp [transition_self]
    rw [← R.transition_symm i j, (R.transition i j).left_inv hx, transition_self]; rfl
  rcases i with _|i <;> rcases j with _|j <;> rcases k with _|k <;> (
    try simp_all only [not_true_eq_false])
  · have hh : j ≠ k := fun y => f (congrArg some y)
    simp [transition, hh, emptyTransition] at ht
  · have hh : i ≠ k := fun y => h (congrArg some y.symm)
    change x ∈ (R.attachment i).target at hx
    change (R.attachment i).symm x ∈ (R.attachment k).source at ht
    exact (Set.disjoint_left.mp (R.disjoint_sources hh) ((R.attachment i).mapsTo_symm hx) ht).elim
  all_goals
    have hh : i ≠ j := fun y => e (congrArg some y)
    simp [transition, hh, emptyTransition] at hx

def transitionData : TransitionData (Family X Y) where
  transition := R.transition
  transition_self := R.transition_self
  transition_symm := R.transition_symm
  cocycle {_ _ _ x} := R.transition_comp x

abbrev Space := R.transitionData.Space

def baseMap (x : X) : R.Space := R.transitionData.patch none x

def pieceMap (i : ι) (x : Y i) : R.Space := R.transitionData.patch (some i) x

lemma isOpenEmbedding_baseMap : IsOpenEmbedding R.baseMap :=
  R.transitionData.isOpenEmbedding_patch none

lemma isOpenEmbedding_pieceMap (i) : IsOpenEmbedding (R.pieceMap i) :=
  R.transitionData.isOpenEmbedding_patch (some i)

@[simp] lemma baseMap_eq_pieceMap {i x y} : R.baseMap x = R.pieceMap i y ↔
    x ∈ (R.attachment i).source ∧ R.attachment i x = y := R.transitionData.patch_eq

@[simp] lemma pieceMap_eq_baseMap {i x y} : R.pieceMap i y = R.baseMap x ↔
    y ∈ (R.attachment i).target ∧ (R.attachment i).symm y = x := R.transitionData.patch_eq

lemma covered (x : R.Space) : (x ∈ range R.baseMap) ∨ ∃ i, x ∈ range (R.pieceMap i) := by
  obtain ⟨_|i,h⟩ := R.transitionData.covers x
  exacts [Or.inl h, Or.inr ⟨i, h⟩]

lemma hausdorff [T2Space X] [∀ i, T2Space (Y i)] (h : ∀ i,
    IsClosed {z : X × Y i | z.1 ∈ (R.attachment i).source ∧ R.attachment i z.1 = z.2}) :
    T2Space R.Space := by
  have hr i : IsClosed {z : X × Y i | R.baseMap z.1 = R.pieceMap i z.2} := by simpa only [baseMap_eq_pieceMap] using h i
  apply TransitionData.hausdorff
  intro i j
  by_cases e : i = j
  · subst j
    simp only [(R.transitionData.patch_injective i).eq_iff]
    exact isClosed_eq continuous_fst continuous_snd
  cases i with
  | none => cases j; exact False.elim (e rfl); exact hr _
  | some i =>
    cases j with
    | none =>
      rw [show {z : Family X Y (.some i) × Family X Y none | _} =
          Prod.swap ⁻¹' {z : Family X Y none × Family X Y (.some i) |
            R.baseMap z.1 = R.pieceMap i z.2} from ?_]
      · apply IsClosed.preimage continuous_swap; exact hr _
      ext ⟨x, y⟩
      exact eq_comm
    | some j =>
      suffices eq : {z : Family X Y (.some i) × Family X Y (.some j) |
          R.transitionData.patch (.some i) z.1 = R.transitionData.patch (.some j) z.2} = ∅ by rw [eq]; exact isClosed_empty
      ext ⟨x, y⟩
      simp [TransitionData.patch_eq, transitionData, transition, show i ≠ j from fun w => e
          (congrArg some w), emptyTransition]

open scoped ContDiff
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
variable (I : ModelWithCorners ℝ E H) {n : WithTop ℕ∞}
variable [ChartedSpace H X] [∀ i, ChartedSpace H (Y i)]

instance charted_space : ∀ i, ChartedSpace H (Family X Y i)
  | none => inferInstanceAs (ChartedSpace H X)
  | some i => inferInstanceAs (ChartedSpace H (Y i))

instance is_manifold [IsManifold I n X] [∀ i, IsManifold I n (Y i)] :
    ∀ i, IsManifold I n (Family X Y i)
  | none => inferInstanceAs (IsManifold I n X)
  | some i => inferInstanceAs (IsManifold I n (Y i))

lemma smooth (h : ∀ i, ContMDiffOn I I n (R.attachment i) (R.attachment i).source ∧
    ContMDiffOn I I n (R.attachment i).symm (R.attachment i).target) : R.transitionData.Smooth I n := by
  rintro (_|i) (_|j)
  · exact contMDiffOn_id
  · exact (h _).1
  · exact (h _).2
  · by_cases e : i = j
    · subst j; rw [R.transitionData.transition_self]; exact contMDiffOn_id
    · simp only [transitionData, transition, e, ↓reduceDIte]; intro x hx; exact hx.elim

end DisjointAttachments

end

end OAI.Geometry.AtlasGluing
