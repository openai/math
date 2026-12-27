module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Cup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Zero
public import Mathlib.Topology.GDelta.MetrizableSpace

@[expose] public noncomputable section

/-!
# Extension by zero

Cutoff via arbitrary 0-cochains gives extension by zero across open embeddings
in normal spaces, if supports are closed downstairs. Thus excision at cochain
level, and with T4, covariant pushforward on compact supports.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

open Function Set Topology Filter

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
  {R R' : Type} [CommRing R] [CommRing R']
  {f : X → Y} {g : Y → Z}

/-! ## Cutting -/

/-- Integer indicator cochain. -/
def selector (s : Set X) : Co X ℤ :=
  co₀ (s.indicator fun _ => 1)

@[simp] theorem deg_selector (s : Set X) : (Co X ℤ).Deg 0 (selector s) := deg_co₀ _

theorem selector_add_compl (s : Set X) : selector s + selector sᶜ = one X ℤ := by
  apply atPt_ext ((deg_selector _).add (deg_selector _)) (deg_one ..)
  intro x; by_cases hx : x ∈ s <;> simp [selector, hx]

theorem supp_selector (s : Set X) : supp (selector s) ⊆ closure s := by
  apply supp_subset_iff.mpr; intro x hx; apply zeroNear_co₀.mpr
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
  exact indicator_of_notMem (mt (@subset_closure _ _ s y) hy) _

theorem pull_selector (hf : Continuous f) (s : Set Y) :
    pull hf ℤ (selector s) = selector (f ⁻¹' s) := by
  rw [selector,pull_co₀,selector]
  apply congrArg; funext x; exact (indicator_comp_right f).symm

/-- Cut by a set (cup with selector). -/
def cut (s : Set X) : Co X M →+ Co X M :=
  cupWith X .smul (selector s)

theorem supp_cut (s : Set X) (a : Co X M) :
    supp (cut s a) ⊆ closure s ∩ supp a :=
  (supp_cupWith _ _ _).trans (inter_subset_inter (supp_selector _) subset_rfl)

theorem cut_add_compl (s : Set X) (a : Co X M) :
    cut s a + cut sᶜ a = a := by
  rw [cut,cut,← AddMonoidHom.add_apply,← map_add,selector_add_compl,one,cupWith_cnst_left,coeff_scale,one_smul]

theorem cut_eq_self {s : Set X} {a : Co X M} (h : supp a ⊆ interior s) :
    cut s a = a := by
  have e : cut sᶜ a = 0 := supp_eq_empty.mp (eq_empty_of_subset_empty
    ((supp_cut ..).trans (by rw [closure_compl]; exact fun _ hk => (hk.1 (h hk.2)).elim)))
  simpa [e] using cut_add_compl s a

theorem pull_cut (hf : Continuous f) (s : Set Y) (a : Co Y M) :
    pull hf M (cut s a) = cut (f ⁻¹' s) (pull hf M a) := by
  rw [cut,pull_cupWith,pull_selector]; rfl

/-! ## Open extension -/

theorem supp_pull_image (hf : IsOpenEmbedding f) {b : Co Y M} (h : supp b ⊆ range f) :
    f '' supp (pull hf.continuous M b) = supp b := by
  rw [supp_pull_eq hf, image_preimage_eq_of_subset h]

/-- Extension by zero. -/
theorem exists_extend [NormalSpace Y] (hf : IsOpenEmbedding f)
    (a : Co X M) (h : IsClosed (f '' supp a)) :
    ∃ b, pull hf.continuous M b = a ∧ supp b = f '' supp a := by
  obtain ⟨s,hs,hsub,hcl⟩ :=
    normal_exists_closure_subset h hf.isOpen_range (image_subset_range _ _)
  obtain ⟨b,hb⟩ := pull_surjective hf.continuous M hf.injective a
  have e : pull hf.continuous M (cut s b) = a := by
    rw [pull_cut,hb]
    apply cut_eq_self
    rw [(hs.preimage hf.continuous).interior_eq]; exact image_subset_iff.mp hsub
  refine ⟨_, e, ?_⟩
  rw [← e,supp_pull_image hf ((supp_cut ..).trans (inter_subset_left.trans hcl))]

variable {s : Set X} {t : Set Y}

theorem exists_extend_in [NormalSpace Y] (hf : IsOpenEmbedding f)
    (ht : IsClosed t) (htf : t ⊆ range f) (a : Co X M) (ha : supp a ⊆ f ⁻¹' t) :
    ∃ b, pull hf.continuous M b = a ∧ supp b ⊆ t := by
  obtain ⟨w,hw,ew⟩ := hf.isInducing.isClosed_iff.mp (isClosed_supp a)
  have hc : IsClosed (f '' supp a) := by
    have ew' : f ⁻¹' (w ∩ t) = supp a := by rw [preimage_inter,ew,inter_eq_self_of_subset_left ha]
    rw [← ew',image_preimage_eq_of_subset (inter_subset_right.trans htf)]
    exact hw.inter ht
  obtain ⟨b,hb,h⟩ := exists_extend hf a hc
  exact ⟨b,hb,h.trans_subset (image_subset_iff.mpr ha)⟩

/-- Excision at cochain level. -/
theorem kPullIn_bijective [NormalSpace Y] (hf : IsOpenEmbedding f)
    (ht : IsClosed t) (htf : t ⊆ range f) (he : f ⁻¹' t = s)
    (M : Type) [AddCommGroup M] :
    Bijective (kPullIn hf.continuous he.subset M) := by
  subst s
  constructor
  · intro a b hab
    exact Subtype.ext (pull_ext_supp hf ((supp_in a).trans htf) ((supp_in b).trans htf)
      (congrArg Subtype.val hab))
  · intro a
    obtain ⟨b,hb,h⟩ := exists_extend_in hf ht htf a.1 (supp_in a)
    exact ⟨⟨b,mem_KSub_in.mpr h⟩,Subtype.ext hb⟩

theorem kPullIn_qi [NormalSpace Y] (hf : IsOpenEmbedding f)
    (ht : IsClosed t) (htf : t ⊆ range f) (he : f ⁻¹' t = s)
    (M : Type) [AddCommGroup M] :
    (kPullIn hf.continuous he.subset M).QI :=
  DG.Hom.qi_of_bijective _ (kPullIn_bijective hf ht htf he M)

/-- Flabbiness with closed supports. -/
theorem kPullIn_surjective [CompletelyNormalSpace Y] (hf : IsOpenEmbedding f)
    (ht : IsClosed t) (he : f ⁻¹' t = s)
    (M : Type) [AddCommGroup M] :
    Surjective (kPullIn hf.continuous he.subset M) := by
  subst s
  intro a
  let W := range f ∪ tᶜ
  have hj := (hf.isOpen_range.union ht.isOpen_compl).isOpenEmbedding_subtypeVal
  let g (x) : W := ⟨f x, .inl (mem_range_self _)⟩
  have hg := hj.of_comp g hf
  have h : (Subtype.val : W → Y) ⁻¹' t ⊆ range g := by
    rintro ⟨y,hy⟩ hyt
    obtain ⟨x,rfl⟩ := hy.resolve_right (fun n => n hyt)
    exact ⟨x,rfl⟩
  obtain ⟨b,hb,hs⟩ := exists_extend_in hg (ht.preimage hj.continuous) h a.1 (supp_in a)
  obtain ⟨c,rfl⟩ := pull_surjective hj.continuous M hj.injective b
  rw [pull_pull] at hb
  refine ⟨⟨c,mem_KSub_in.mpr ?_⟩,Subtype.ext hb⟩
  rw [supp_pull_eq hj] at hs
  intro y hy
  by_contra hn
  exact hn (@hs ⟨y,.inr hn⟩ hy)

/-! ## Compact pushforward -/

/-- Restrict cochains on Y, both compact and supported in the range of f, back to X. -/
def compactBack (hf : IsOpenEmbedding f) (M : Type) [AddCommGroup M] :
    (KCo (cocompact Y ⊔ outside (range f)) M).Hom (CoCompact X M) :=
  (pull hf.continuous M).restrict _ _ (by
    intro b hb
    rw [KSub_sup] at hb
    rw [mem_KSub_compact,hf.isInducing.isCompact_iff,
      supp_pull_image hf (mem_KSub_in.mp hb.2)]
    exact mem_KSub_compact.mp hb.1)

theorem compactBack_bijective [T4Space Y] (hf : IsOpenEmbedding f)
    (M : Type) [AddCommGroup M] : Bijective (compactBack hf M) := by
  have hs (b : KCo (cocompact Y ⊔ outside (range f)) M) : supp b.1 ⊆ range f :=
    supp_in (kIncl le_sup_right M b)
  constructor
  · intro b c he
    exact Subtype.ext (pull_ext_supp hf (hs b) (hs c) (congrArg Subtype.val he))
  · intro a
    have hc := (supp_compact a).image hf.continuous
    obtain ⟨b,hb,hs⟩ := exists_extend hf a.1 hc.isClosed
    refine ⟨⟨b,?_⟩,Subtype.ext hb⟩
    rw [KSub_sup]
    exact ⟨mem_KSub_compact.mpr (hs ▸ hc),mem_KSub_in.mpr (hs.trans_subset (image_subset_range ..))⟩

open Classical in
def compactOut (hf : IsOpenEmbedding f) (M : Type) [AddCommGroup M] :
    (CoCompact X M).Hom (KCo (cocompact Y ⊔ outside (range f)) M) :=
  if h : Bijective (compactBack hf M) then (compactBack hf M).inverse₀ h else 0

theorem compactOut_linear (hf : IsOpenEmbedding f) (M R : Type) [AddCommGroup M]
    [CommRing R] [Module R M] : (compactOut hf M).Linear R := by
  unfold compactOut
  split
  · have h : (compactBack hf M).Linear R := (pull_linear _ _ _).restrict _ _ _
    exact h.inverse _
  · intro; simp

/-- Extension by zero of compact cochains across an open embedding, when Y is T4. -/
def compactPush (hf : IsOpenEmbedding f) (M : Type) [AddCommGroup M] :
    (CoCompact X M).Hom (CoCompact Y M) :=
  (kIncl le_sup_left M).comp (compactOut hf M)

abbrev bCompactPush (hf : IsOpenEmbedding f) (M : Type) [AddCommGroup M] :
    (CompactBetti X M).Hom (CompactBetti Y M) :=
  (compactPush hf M).H

/-- Extension as `compactPush`, targeting cochains supported in the range. -/
def compactInside (hf : IsOpenEmbedding f) (M : Type) [AddCommGroup M] :
    (CoCompact X M).Hom (CoIn (range f) M) :=
  (kIncl le_sup_right M).comp (compactOut hf M)

theorem compactPush_linear (hf : IsOpenEmbedding f) (M R : Type) [AddCommGroup M]
    [CommRing R] [Module R M] : (compactPush hf M).Linear R :=
  (kIncl_linear _ _ R).comp (compactOut_linear hf M R)

theorem bCompactPush_linear (hf : IsOpenEmbedding f) (M R : Type) [AddCommGroup M]
    [CommRing R] [Module R M] : (bCompactPush hf M).Linear R :=
  (compactPush_linear hf M R).H

theorem compactInside_linear (hf : IsOpenEmbedding f) (M R : Type) [AddCommGroup M]
    [CommRing R] [Module R M] : (compactInside hf M).Linear R :=
  (kIncl_linear _ _ R).comp (compactOut_linear hf M R)

@[simp] theorem coe_compactInside (hf : IsOpenEmbedding f) (a : CoCompact X M) :
    (compactInside hf M a : Co Y M) = compactPush hf M a := rfl

theorem kι_compactInside_H (hf : IsOpenEmbedding f) (a : CompactBetti X M) :
    (kι _ M).H ((compactInside hf M).H a) =
      (kι _ M).H (bCompactPush hf M a) := by
  apply DG.Hom.H_comm; intro; rfl

theorem supp_compactPush_subset (hf : IsOpenEmbedding f) (a : CoCompact X M) :
    supp (compactPush hf M a : Co Y M) ⊆ range f :=
  supp_in (compactInside hf M a)

variable [T4Space Y]

@[simp] theorem pull_compactPush (hf : IsOpenEmbedding f) (a : CoCompact X M) :
    pull hf.continuous M (compactPush hf M a) = a := by
  have e : compactBack hf M (compactOut hf M a) = a := by
    rw [compactOut,_root_.dite_eq_left (compactBack_bijective hf M),DG.Hom.apply_inverse₀]
  exact congrArg Subtype.val e

@[simp] theorem supp_compactPush (hf : IsOpenEmbedding f) (a : CoCompact X M) :
    supp (compactPush hf M a : Co Y M) = f '' supp (a : Co X M) := by
  simpa using (supp_pull_image hf (supp_compactPush_subset hf a)).symm

theorem compactPush_eq (hf : IsOpenEmbedding f) {a : CoCompact X M} {b : Co Y M}
    (hs : supp b ⊆ range f) (hp : pull hf.continuous M b = a) :
    (compactPush hf M a : Co Y M) = b :=
  pull_ext_supp hf (supp_compactPush_subset ..) hs (by simp [hp])

theorem compactPush_injective (hf : IsOpenEmbedding f) (M : Type) [AddCommGroup M] :
    Injective (compactPush hf M) := by
  intro a b e; ext; rw [← pull_compactPush hf a,e,pull_compactPush]

theorem compactInside_injective (hf : IsOpenEmbedding f) (M : Type) [AddCommGroup M] :
    Injective (compactInside hf M) :=
  fun _ _ e => compactPush_injective hf M (Subtype.ext (by simpa using congrArg Subtype.val e))

theorem range_compactPush (hf : IsOpenEmbedding f) (b : CoCompact Y M) :
    b ∈ range (compactPush hf M) ↔ supp (b : Co Y M) ⊆ range f := by
  constructor
  · rintro ⟨a,rfl⟩; exact supp_compactPush_subset ..
  · intro hs
    have hc : pull hf.continuous M b ∈ KSub (cocompact X) M := by
      rw [mem_KSub_compact,hf.isInducing.isCompact_iff,supp_pull_image hf hs]
      exact supp_compact b
    exact ⟨⟨_,hc⟩,Subtype.ext (compactPush_eq hf hs rfl)⟩

theorem compactInside_bijective [CompactSpace Y] (hf : IsOpenEmbedding f)
    (M : Type) [AddCommGroup M] : Bijective (compactInside hf M) := by
  refine ⟨compactInside_injective hf M, fun b => ?_⟩
  obtain ⟨a,e⟩ := (range_compactPush hf (compactFull Y M b)).mpr (supp_in b)
  exact ⟨a,Subtype.ext (by simpa using congrArg Subtype.val e)⟩

theorem compactInside_qi [CompactSpace Y] (hf : IsOpenEmbedding f)
    (M : Type) [AddCommGroup M] : (compactInside hf M).QI :=
  DG.Hom.qi_of_bijective _ (compactInside_bijective hf M)

/-! ## Functoriality -/

@[simp] theorem compactPush_id (M : Type) [AddCommGroup M] :
    compactPush (IsOpenEmbedding.id (X := Y)) M = (CoCompact Y M).id := by
  ext; exact compactPush_eq .id (by simp) (by simp)

@[simp] theorem bCompactPush_id (M : Type) [AddCommGroup M] :
    bCompactPush (IsOpenEmbedding.id (X := Y)) M = (CompactBetti Y M).id := by
  simp [bCompactPush]

theorem compactPush_compactPush [T4Space Z] (hg : IsOpenEmbedding g)
    (hf : IsOpenEmbedding f) (a : CoCompact X M) :
    compactPush hg M (compactPush hf M a) = compactPush (hg.comp hf) M a := by
  symm; ext; apply compactPush_eq
  · rw [supp_compactPush,supp_compactPush,image_image]; exact image_subset_range ..
  · rw [← pull_pull hf.continuous hg.continuous,pull_compactPush,pull_compactPush]

theorem bCompactPush_bCompactPush [T4Space Z] (hg : IsOpenEmbedding g)
    (hf : IsOpenEmbedding f) (a : CompactBetti X M) :
    bCompactPush hg M (bCompactPush hf M a) = bCompactPush (hg.comp hf) M a := by
  induction a using DG.H_induction; simp [compactPush_compactPush]

omit [T4Space Y] in
theorem compactPush_congr {f' : X → Y} (hf : IsOpenEmbedding f) (hf' : IsOpenEmbedding f')
    (M : Type) [AddCommGroup M] (h : ∀ x, f x = f' x) :
    compactPush hf M = compactPush hf' M := by cases funext h; rfl

omit [T4Space Y] in
theorem bCompactPush_congr {f' : X → Y} (hf : IsOpenEmbedding f) (hf' : IsOpenEmbedding f')
    (M : Type) [AddCommGroup M] (h : ∀ x, f x = f' x) :
    bCompactPush hf M = bCompactPush hf' M := by cases funext h; rfl

theorem compactPush_kCoeff (hf : IsOpenEmbedding f) (u : M →+ N) (a : CoCompact X M) :
    compactPush hf N (kCoeff _ u a) = kCoeff _ u (compactPush hf M a) := by
  ext; rw [coe_kCoeff]
  exact compactPush_eq hf ((supp_coeff ..).trans (supp_compactPush_subset ..))
    (by rw [pull_coeff,pull_compactPush,coe_kCoeff])

theorem bCompactPush_kCoeff (hf : IsOpenEmbedding f) (u : M →+ N) (a : CompactBetti X M) :
    bCompactPush hf N ((kCoeff _ u).H a) = (kCoeff _ u).H (bCompactPush hf M a) :=
  DG.Hom.H_comm (compactPush_kCoeff hf u) a

theorem compactInside_kCoeff (hf : IsOpenEmbedding f) (u : M →+ N) (a : CoCompact X M) :
    compactInside hf N (kCoeff _ u a) = kCoeff _ u (compactInside hf M a) := by
  ext; rw [coe_compactInside,compactPush_kCoeff]; rfl

theorem compactInside_kCoeff_H (hf : IsOpenEmbedding f) (u : M →+ N) (a : CompactBetti X M) :
    (compactInside hf N).H ((kCoeff _ u).H a) = (kCoeff _ u).H ((compactInside hf M).H a) :=
  DG.Hom.H_comm (compactInside_kCoeff hf u) a

theorem bPull_bCompactPush (hf : IsOpenEmbedding f) (a : CompactBetti X M) :
    bPull hf.continuous M ((kι _ M).H (bCompactPush hf M a)) = (kι _ M).H a := by
  induction a using DG.H_induction; simp

theorem bPull_compactInside (hf : IsOpenEmbedding f) (a : CompactBetti X M) :
    bPull hf.continuous M ((kι _ M).H ((compactInside hf M).H a)) = (kι _ M).H a := by
  rw [kι_compactInside_H,bPull_bCompactPush]

theorem compactPush_bijective (hf : IsOpenEmbedding f) (hs : Surjective f)
    (M : Type) [AddCommGroup M] : Bijective (compactPush hf M) :=
  ⟨compactPush_injective hf M, fun b => (range_compactPush hf b).mpr (fun x _ => hs x)⟩

theorem bCompactPush_bijective (hf : IsOpenEmbedding f) (hs : Surjective f)
    (M : Type) [AddCommGroup M] : Bijective (bCompactPush hf M) :=
  DG.Hom.qi_of_bijective _ (compactPush_bijective hf hs M)

/-- Excision for supports, then compact pushforward. -/
theorem bCompactPush_excise (hf : IsOpenEmbedding f)
    (ht : IsCompact t) (h : t ⊆ range f)
    (hs : IsCompact s) (hst : f ⁻¹' t ⊆ s) (b : BettiIn t M) :
    bCompactPush hf M ((kCompact hs M).H ((kPullIn hf.continuous hst M).H b)) =
      (kCompact ht M).H b := by
  induction b using DG.H_induction with
  | _ b hb =>
    simp; apply DG.cl_congr; ext
    exact compactPush_eq hf ((supp_in b).trans h) rfl

theorem compactInside_excise (hf : IsOpenEmbedding f)
    (h : t ⊆ range f)
    (hs : IsCompact s) (hst : f ⁻¹' t ⊆ s) (b : BettiIn t M) :
    (compactInside hf M).H ((kCompact hs M).H ((kPullIn hf.continuous hst M).H b)) =
      (kSubset h M).H b := by
  induction b using DG.H_induction with
  | _ b hb =>
    simp; apply DG.cl_congr; ext; rw [coe_compactInside]
    exact compactPush_eq hf ((supp_in b).trans h) rfl

section
variable {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y'] [T4Space Y']
  {f' : X' → Y'} {g : X' → X} {v : Y' → Y}
  (hf : IsOpenEmbedding f) (hf' : IsOpenEmbedding f')
  (hg : Continuous g) (hv : Continuous v)
  (sq : ∀ x, v (f' x) = f (g x)) (h : v ⁻¹' range f ⊆ range f')
  (ht : Tendsto g (cocompact X') (cocompact X))
include sq h

theorem kPull_compactInside (a : CoCompact X M) :
    kPullIn hv h M (compactInside hf M a) = compactInside hf' M (kPull hg ht M a) := by
  symm; ext; rw [coe_compactInside]
  apply compactPush_eq hf' (supp_in _)
  rw [coe_kPull,coe_compactInside, pull_pull,
    pull_congr (hv.comp hf'.continuous) (hf.continuous.comp hg) _ sq,
    ← pull_pull hg hf.continuous, pull_compactPush]
  rfl

theorem kPull_compactInside_H (a : CompactBetti X M) :
    (kPullIn hv h M).H ((compactInside hf M).H a) =
      (compactInside hf' M).H ((kPull hg ht M).H a) :=
  DG.Hom.H_comm (kPull_compactInside hf hf' hg hv sq h ht) a

theorem kPull_compactPush (ht' : Tendsto v (cocompact Y') (cocompact Y)) (a : CoCompact X M) :
    kPull hv ht' M (compactPush hf M a) = compactPush hf' M (kPull hg ht M a) := by
  have e := congrArg Subtype.val (kPull_compactInside hf hf' hg hv sq h ht a)
  exact Subtype.ext e

theorem kPull_bCompactPush (ht' : Tendsto v (cocompact Y') (cocompact Y))
    (a : CompactBetti X M) :
    (kPull hv ht' M).H (bCompactPush hf M a) = bCompactPush hf' M ((kPull hg ht M).H a) :=
  DG.Hom.H_comm (kPull_compactPush hf hf' hg hv sq h ht ht') a

end

/-! ## Projection formula -/

theorem compactInside_kRightWith (hf : IsOpenEmbedding f) (p : M →+ N →+ L)
    (a : CoCompact X M) (b : Co Y N) :
    compactInside hf L (kRightWith _ p a (pull hf.continuous N b)) =
      kRightWith _ p (compactInside hf M a) b := by
  ext; rw [coe_compactInside]
  apply compactPush_eq hf (supp_in _)
  rw [coe_kRightWith,coe_compactInside,pull_cupWith,pull_compactPush]; rfl

theorem compactInside_kRightWith_H (hf : IsOpenEmbedding f) (p : M →+ N →+ L)
    (a : CompactBetti X M) (b : Betti Y N) :
    (compactInside hf L).H ((kRightWith _ p).H a (bPull hf.continuous N b)) =
      (kRightWith _ p).H ((compactInside hf M).H a) b := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp [compactInside_kRightWith]

theorem compactPush_kRightWith (hf : IsOpenEmbedding f) (p : M →+ N →+ L)
    (a : CoCompact X M) (b : Co Y N) :
    compactPush hf L (kRightWith _ p a (pull hf.continuous N b)) =
      kRightWith _ p (compactPush hf M a) b := by
  have e := congrArg Subtype.val (compactInside_kRightWith hf p a b)
  exact Subtype.ext e

theorem bCompactPush_kRightWith (hf : IsOpenEmbedding f) (p : M →+ N →+ L)
    (a : CompactBetti X M) (b : Betti Y N) :
    bCompactPush hf L ((kRightWith _ p).H a (bPull hf.continuous N b)) =
      (kRightWith _ p).H (bCompactPush hf M a) b := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp [compactPush_kRightWith]

theorem compactInside_kLeftWith (hf : IsOpenEmbedding f) (p : M →+ N →+ L)
    (a : Co Y M) (b : CoCompact X N) :
    compactInside hf L (kLeftWith _ p (pull hf.continuous M a) b) =
      kLeftWith _ p a (compactInside hf N b) := by
  ext; rw [coe_compactInside]
  apply compactPush_eq hf (supp_in _)
  rw [coe_kLeftWith,coe_compactInside,pull_cupWith,pull_compactPush]; rfl

theorem compactInside_kLeftWith_H (hf : IsOpenEmbedding f) (p : M →+ N →+ L)
    (a : Betti Y M) (b : CompactBetti X N) :
    (compactInside hf L).H ((kLeftWith _ p).H (bPull hf.continuous M a) b) =
      (kLeftWith _ p).H a ((compactInside hf N).H b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp [compactInside_kLeftWith]

theorem compactPush_kLeftWith (hf : IsOpenEmbedding f) (p : M →+ N →+ L)
    (a : Co Y M) (b : CoCompact X N) :
    compactPush hf L (kLeftWith _ p (pull hf.continuous M a) b) =
      kLeftWith _ p a (compactPush hf N b) := by
  have e := congrArg Subtype.val (compactInside_kLeftWith hf p a b)
  exact Subtype.ext e

theorem bCompactPush_kLeftWith (hf : IsOpenEmbedding f) (p : M →+ N →+ L)
    (a : Betti Y M) (b : CompactBetti X N) :
    bCompactPush hf L ((kLeftWith _ p).H (bPull hf.continuous M a) b) =
      (kLeftWith _ p).H a (bCompactPush hf N b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp [compactPush_kLeftWith]

variable {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y'] [T4Space Y']
  [T4Space (Y × Y')] {g : X' → Y'}
  (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)

theorem compactPush_outerWith (p : M →+ N →+ L)
    (a : CoCompact X M) (b : CoCompact X' N) :
    compactPush (hf.prodMap hg) L (compactOuterWith _ _ p a b) =
      compactOuterWith _ _ p (compactPush hf M a) (compactPush hg N b) := by
  ext; apply compactPush_eq
  · rw [coe_kOuterWith,range_prodMap]
    exact (supp_outerWith ..).trans (prod_mono (supp_compactPush_subset ..)
      (supp_compactPush_subset ..))
  · rw [coe_kOuterWith, pull_prod_outerWith hf.continuous hg.continuous,
      pull_compactPush,pull_compactPush,coe_kOuterWith]

theorem bCompactPush_outerWith (p : M →+ N →+ L)
    (a : CompactBetti X M) (b : CompactBetti X' N) :
    bCompactPush (hf.prodMap hg) L ((compactOuterWith _ _ p).H a b) =
      (compactOuterWith _ _ p).H (bCompactPush hf M a) (bCompactPush hg N b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp [compactPush_outerWith hf hg]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
