module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.IsFiniteCover.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Cup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Dry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Extend
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Proper pull and transfer on compact supports

Especially projection formulas with ordinary cohomology.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Sing _root_.Topology Topology Filter

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {p : X → Y}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R : Type} [CommRing R]

namespace Sing

theorem proper_tends (h : IsProperMap p) : Tendsto p (cocompact X) (cocompact Y) :=
  hasBasis_cocompact.tendsto_right_iff.mpr fun _ hk =>
    (h.isCompact_preimage hk).compl_mem_cocompact

abbrev kProper (h : IsProperMap p) (M : Type) [AddCommGroup M] :
    (CoCompact Y M).Hom (CoCompact X M) :=
  kPull h.continuous (proper_tends h) M

end Sing
namespace IsFiniteCover
variable (hp : IsFiniteCover p)
include hp

theorem supp_transfer (a : Co X M) :
    supp (hp.transfer M a) ⊆ p '' supp a := by
  refine supp_subset_iff.mpr fun y hy =>
    hp.zeroNear_transfer fun x e => notMem_supp.mp ?_
  exact fun hx => hy ⟨x,hx,e⟩

def compactTransfer (M : Type) [AddCommGroup M] :
    (CoCompact X M).Hom (CoCompact Y M) :=
  (hp.transfer M).restrict _ _ fun a ha => mem_KSub_compact.mpr
      (((mem_KSub_compact.mp ha).image hp.continuous).of_isClosed_subset
      (isClosed_supp _) (hp.supp_transfer a))

theorem coe_compactTransfer (a : CoCompact X M) :
    (hp.compactTransfer M a : Co Y M) = hp.transfer M a := by rfl

theorem compactTransfer_kRightWith_H (proper : IsProperMap p)
    (m : M →+ N →+ L) (a : CompactBetti Y M) (b : Betti X N) :
    (hp.compactTransfer L).H
      ((kRightWith (cocompact X) m).H ((kProper proper M).H a) b) =
    (kRightWith (cocompact Y) m).H a (hp.bTransfer N b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp
  apply DG.cl_congr
  exact Subtype.ext (hp.transfer_cupWith_right ..)

/-- Pull then transfer for constant degree cover. -/
theorem transfer_pull {d : ℕ} (hd : ∀ y, (p ⁻¹' {y}).ncard = d) (a : Co Y M) :
    hp.transfer M (Sing.pull hp.continuous M a) = d • a := by
  rw [← sub_eq_zero, ← forall_zeroNear]
  intro y
  obtain ⟨U, hy, hu, s, hs, bij⟩ := hp.splits y
  let := (hp.finite y).fintype
  rw [zeroNear_iff]
  refine ⟨U, hu.mem_nhds hy, ?_⟩
  rw [map_sub, sub_eq_zero]
  unfold res
  rw [hp.pull_transfer_split _ hs bij, map_nsmul]
  rw [← hd y, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pull_pull, pull_congr (hp.continuous.comp (hs i)) continuous_subtype_val _ (fun z => (bij z).mapsTo (Set.mem_univ i))]

omit hp in
private theorem nsmul_cl {A : DG} (d : ℕ) {x y : A} (hx : A.Cycle x) (hy : A.Cycle y)
    (w : y = d • x) : A.cl y hy = d • A.cl x hx := by
  subst y
  induction d with
  | zero =>
    simp
  | succ d ih =>
    conv_rhs => rw [succ_nsmul, ← ih (by simp [DG.Cycle, (show A.d x = 0 from hx)]), ← DG.cl_add]
    apply DG.cl_congr; rw [succ_nsmul]

theorem bTransfer_bPull {d : ℕ} (hd : ∀ y, (p ⁻¹' {y}).ncard = d) (a : Betti Y M) :
    hp.bTransfer M (bPull hp.continuous M a) = d • a := by
  induction a using DG.H_induction
  simp
  exact nsmul_cl d _ _ (hp.transfer_pull hd _)

theorem compactTransfer_kProper_H (proper : IsProperMap p)
    {d : ℕ} (hd : ∀ y, (p ⁻¹' {y}).ncard = d) (a : CompactBetti Y M) :
    (hp.compactTransfer M).H ((kProper proper M).H a) = d • a := by
  induction a using DG.H_induction
  simp
  exact nsmul_cl d _ _ (Subtype.ext (hp.transfer_pull hd _))

/-- On a single sheet. -/
theorem pull_transfer_sheet {i : Z → X} (oi : IsOpenEmbedding i)
    (inj : Function.Injective (p ∘ i)) {a : Co X M}
    (ha : supp a ⊆ Set.range i) :
    Sing.pull (hp.continuous.comp oi.continuous) M (hp.transfer M a) =
    Sing.pull oi.continuous M a := by
  rw [← sub_eq_zero, ← forall_zeroNear]
  intro z
  let y := p (i z)
  obtain ⟨U, hy, hu, s, hs, bij⟩ := hp.splits y
  let := (hp.finite y).fintype
  obtain ⟨k, -, ek⟩ := (bij ⟨y,hy⟩).surjOn (show i z ∈ p ⁻¹' {y} from rfl)
  let D := s k ⁻¹' Set.range i
  have hD : IsOpen D := oi.isOpen_range.preimage (hs k)
  have yD : (⟨y,hy⟩ : U) ∈ D := ⟨z, ek.symm⟩
  let V := (p ∘ i) ⁻¹' (Subtype.val '' D)
  have vo : IsOpen V :=
    (hu.isOpenMap_subtype_val _ hD).preimage (hp.continuous.comp oi.continuous)
  have zv : z ∈ V := ⟨_, yD, rfl⟩
  rw [zeroNear_iff]
  refine ⟨V, vo.mem_nhds zv, ?_⟩
  unfold res
  rw [map_sub, sub_eq_zero, pull_pull, pull_pull]
  let j : V → U := fun v =>
    ⟨(p ∘ i) v, by obtain ⟨u, _, e⟩ := v.property; rw [← e]; exact u.prop⟩
  have cj : Continuous j :=
    ((hp.continuous.comp oi.continuous).comp continuous_subtype_val).subtype_mk _
  have mem (v : V) : j v ∈ D := by
    obtain ⟨u, h, e⟩ := v.property
    exact (show u = j v from Subtype.ext e) ▸ h
  have unique (v : V) (l) (inr : s l (j v) ∈ Set.range i) :
      s l (j v) = i v := by
    obtain ⟨w, hw⟩ := inr
    rw [← hw]
    apply congrArg i
    apply inj
    rw [Function.comp_apply, hw]
    exact (bij (j v)).mapsTo (Set.mem_univ _)
  rw [hp.pull_transfer_split ((hp.continuous.comp oi.continuous).comp continuous_subtype_val)
    (fun l => (hs l).comp cj) (fun v => bij (j v))]
  rw [Finset.sum_eq_single k]
  · rw [pull_congr ((hs k).comp cj) (oi.continuous.comp continuous_subtype_val) _
      (fun v => unique v _ (mem v))]
  · intro l _ ne
    refine pull_zero_of_support _ fun v hv => ne ?_
    exact (bij (j v)).injOn (Set.mem_univ _) (Set.mem_univ _)
      ((unique v l (ha hv)).trans (unique v k (mem v)).symm)
  · simp

theorem ncard_fiber_eventually (y : Y) :
    ∀ᶠ z in 𝓝 y, (p ⁻¹' {z}).ncard = (p ⁻¹' {y}).ncard := by
  obtain ⟨U, hy, hu, s, -, bij⟩ := hp.splits y
  filter_upwards [hu.mem_nhds hy] with z hz
  simpa [Set.ncard_univ, Nat.card_coe_set_eq] using (bij ⟨z,hz⟩).ncard_eq.symm

theorem ncard_fiber_eq [PreconnectedSpace Y] (y z : Y) :
    (p ⁻¹' {y}).ncard = (p ⁻¹' {z}).ncard := by
  let d : Y → ℕ := fun t => (p ⁻¹' {t}).ncard
  have cd : Continuous d := continuous_iff_continuousAt.mpr fun t =>
    continuousAt_const.congr ((hp.ncard_fiber_eventually t).mono fun _ h => h.symm)
  exact (isPreconnected_range cd).subsingleton (Set.mem_range_self y) (Set.mem_range_self z)

/-- Extension from a sheet. -/
theorem compactTransfer_sheet [T4Space X] [T4Space Y]
    {i : Z → X} (oi : IsOpenEmbedding i) (oj : IsOpenEmbedding (p ∘ i))
    (a : CoCompact Z M) :
    hp.compactTransfer M (compactPush oi M a) = compactPush oj M a := by
  symm; ext
  rw [coe_compactTransfer]
  apply compactPush_eq
  · refine (hp.supp_transfer _).trans ?_
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,rfl⟩ := supp_compactPush_subset oi a hx
    exact ⟨z,rfl⟩
  · rw [hp.pull_transfer_sheet oi oj.injective (supp_compactPush_subset oi a),
      pull_compactPush]

theorem compactTransfer_sheet_H [T4Space X] [T4Space Y]
    {i : Z → X} (oi : IsOpenEmbedding i) (oj : IsOpenEmbedding (p ∘ i))
    (a : CompactBetti Z M) :
    (hp.compactTransfer M).H (bCompactPush oi M a) = bCompactPush oj M a := by
  induction a using DG.H_induction
  simp
  exact DG.cl_congr (hp.compactTransfer_sheet oi oj _)

end IsFiniteCover

namespace Sing

/-- Outer variants agree when second factor compact. -/
theorem kRight_fst_snd_H [CompactSpace Y] (a : CompactBetti X R) (b : Betti Y R) :
    (kRight (cocompact (X × Y)) R).H
      ((kProper isProperMap_fst_of_compactSpace R).H a)
      (bPull continuous_snd R b) =
    (compactOuter X Y R).H a ((compactFull Y R).H b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp
  rfl

variable {V U : Type} [TopologicalSpace V] [TopologicalSpace U]
  {i : V → X} {j : U → Y} {r : V → U}

theorem kProper_push [T4Space X] [T4Space Y]
    (oi : IsOpenEmbedding i) (oj : IsOpenEmbedding j)
    (hp : IsProperMap p) (hr : IsProperMap r)
    (sq : ∀ v, p (i v) = j (r v)) (sat : p ⁻¹' Set.range j ⊆ Set.range i)
    (a : CompactBetti U M) :
    (kProper hp M).H (bCompactPush oj M a) =
      bCompactPush oi M ((kProper hr M).H a) :=
  kPull_bCompactPush oj oi _ _ sq sat _ _ a

/-- Extension by zero and compact pull away from a point. -/
theorem sip_push [T4Space X] [T4Space Y] [OpenLC Y] {e : Y}
    (sq : TopPB i r p j) (oj : IsOpenEmbedding j)
    (miss : e ∉ Set.range j) (ht : Tendsto p (cocompact X) (𝓝 e))
    (hr : IsProperMap r)
    {a : CompactBetti U M} (da : (CompactBetti U M).Deg 1 a) :
    sip sq.continuous_right ht M ((kι _ M).H (bCompactPush oj M a)) =
      bCompactPush (sq.isOpenEmbedding_fst oj) M ((kProper hr M).H a) := by
  obtain ⟨a,c,d,rfl⟩ := da.exists_cl
  let b := compactPush oj M a
  let y : KCo (𝓝 e) M := ⟨b, mem_KSub_nhds.mpr
    (notMem_supp.mp (fun h => miss (supp_compactPush_subset oj a h)))⟩
  have cy : (KCo (𝓝 e) M).Cycle y := Subtype.ext (by
    have eq := congrArg Subtype.val
      (((compactPush oj M).cycle c).eq)
    exact eq)
  have dy : (KCo (𝓝 e) M).Deg 1 y := Subtype.ext (by
    have eq := congrArg Subtype.val
      (((compactPush oj M).deg₀ d).eq)
    exact eq)
  have eq : (kι _ M).H (bCompactPush oj M (DG.cl _ a c)) =
      (kι _ M).H (DG.cl _ y cy) := by
    simp only [bCompactPush,DG.Hom.H_cl]; rfl
  rw [eq, sip_kι, (dy.cl cy).eq]
  simp only [bCompactPush,DG.Hom.H_cl]
  apply DG.cl_congr
  exact Subtype.ext (by
    have eq := congrArg Subtype.val
      (kPull_compactInside oj (sq.isOpenEmbedding_fst oj) sq.continuous_snd sq.continuous_right
        sq.w sq.range_fst.ge (proper_tends hr) a)
    exact eq)

end Sing
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
