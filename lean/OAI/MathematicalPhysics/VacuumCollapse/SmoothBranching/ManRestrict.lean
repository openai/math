module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac

/-!
# Open submanifolds and gluing

* `CdWithinAt.restrict`, `.codRestrict` etc. Note that without ambient regularity
  some converses can fail: restriction loses some of the preferred charts.
* `Glue`: construct a manifold by gluing open subsets of manifolds.
  Assumes topology given; no global regularity needed on the pieces.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open Set Filter TopologicalSpace
open scoped ContDiff Topology

variable {m n : ℕ}

/-- An atlas of manifolds for gluing. -/
structure Glue (U : Type) [TopologicalSpace U] (k : ℕ∞ω) {ι : Type*} (M : ι → Mfd n) where
  e : ∀ i, OpenPartialHomeomorph (M i) U
  cover : ∀ x : U, ∃ i, x ∈ (e i).target
  one_le : 1 ≤ k
  compat : ∀ i j, CdOn (M i) (M j) k ((e j).symm ∘ e i)
    ((e i).source ∩ (e i) ⁻¹' (e j).target)

namespace Glue

variable {U : Type} [TopologicalSpace U] {k : ℕ∞ω} {ι : Type*} {M : ι → Mfd n}
variable (G : Glue U k M)

def idx (p : U) := (G.cover p).choose

def center (p : U) : M (G.idx p) := (G.e (G.idx p)).symm p

def chart (p : U) :=
  (G.e (G.idx p)).symm.trans ((M (G.idx p)).chart (G.center p))

lemma compatAt (i j : ι) {x : M i} (hi : x ∈ (G.e i).source)
    (hj : G.e i x ∈ (G.e j).target) :
    CdAt (M i) (M j) k ((G.e j).symm ∘ G.e i) x :=
  (G.compat i j).cdAt <|
    ((G.e i).trans (G.e j).symm).open_source.mem_nhds ⟨hi, hj⟩

lemma transition (p q : U) {y : V n} (hp : y ∈ (G.chart p).target)
    (hq : (G.chart p).symm y ∈ (G.chart q).source) :
    ContDiffAt ℝ k (G.chart q ∘ (G.chart p).symm) y := by
  let a := (M (G.idx p)).chart (G.center p)
  have h := (G.compatAt (G.idx p) (G.idx q) hp.2 hq.1).contDiffAt
    (a.map_target hp.1) hq.2
  rwa [a.right_inv hp.1] at h

/-- Create a manifold with carrier/topology unchanged. -/
abbrev mfd [T2Space U] [SecondCountableTopology U] : Mfd n where
  carrier := U
  chart := G.chart
  mem p := ⟨(G.cover p).choose_spec, (M (G.idx p)).mem (G.center p)⟩
  compat p q _ h := ((G.transition p q h.1 h.2).of_le G.one_le).contDiffWithinAt

variable [T2Space U] [SecondCountableTopology U]

lemma reg : Reg G.mfd k := by
  intro x
  refine ⟨continuousWithinAt_id, fun p q hp hq => ?_⟩
  refine (G.transition p q ((G.chart p).map_source hp) ?_).contDiffWithinAt
  rwa [(G.chart p).left_inv hp]

lemma cdAt (i : ι) {x : M i} (hx : x ∈ (G.e i).source) :
    CdAt (M i) G.mfd k (G.e i) x := by
  refine ⟨((G.e i).continuousAt hx).continuousWithinAt, fun p q hp hq => ?_⟩
  exact ((G.compatAt i (G.idx q) hx hq.1).contDiffAt hp hq.2).contDiffWithinAt

lemma cdOn (i : ι) : CdOn (M i) G.mfd k (G.e i) (G.e i).source :=
  fun _ hx => (G.cdAt i hx).cdWithinAt

lemma cdAt_symm (i : ι) {x : U} (hx : x ∈ (G.e i).target) :
    CdAt G.mfd (M i) k (G.e i).symm x := by
  refine ⟨((G.e i).continuousAt_symm hx).continuousWithinAt, fun p q hp hq => ?_⟩
  let a := G.e (G.idx p)
  have hx' : a (a.symm x) ∈ (G.e i).target := (a.right_inv hp.1).symm ▸ hx
  have hq' : (G.e i).symm (a (a.symm x)) ∈ ((M i).chart q).source := by
    rw [a.right_inv hp.1]; exact hq
  exact ((G.compatAt (G.idx p) i (a.map_target hp.1) hx').contDiffAt hp.2 hq').contDiffWithinAt

lemma cdOn_symm (i : ι) : CdOn G.mfd (M i) k (G.e i).symm (G.e i).target :=
  fun _ hx => (G.cdAt_symm i hx).cdWithinAt

end Glue

/-! ## Open submanifolds -/

variable {M : Mfd m} {N : Mfd n} {k : ℕ∞ω} {s : Set M} (hs : IsOpen s)

lemma restrict_chart_apply (p x : s) :
    (M.restrict hs).chart p x = M.chart p.val x.val := rfl

lemma restrict_chart_source (p : s) :
    ((M.restrict hs).chart p).source = Subtype.val ⁻¹' (M.chart p.val).source :=
  (M.chart p.val).subtypeRestr_source _

lemma restrict_chart_symm_apply (p : s) {y : V m} (hy : y ∈ ((M.restrict hs).chart p).target) :
    (((M.restrict hs).chart p).symm y).val = (M.chart p.val).symm y :=
  (M.chart p.val).subtypeRestr_symm_apply _ hy

lemma restrict_chart_symm_eventually {p x : s} (hx : x ∈ ((M.restrict hs).chart p).source) :
    Subtype.val ∘ ((M.restrict hs).chart p).symm =ᶠ[𝓝 (M.chart p.val x.val)]
      (M.chart p.val).symm := by
  let e := (M.restrict hs).chart p
  filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with y hy
  exact restrict_chart_symm_apply hs p hy

include hs in
private lemma cwa {t : Set M} {x : s} {f : M → N} :
    ContinuousWithinAt (f ∘ Subtype.val) (Subtype.val ⁻¹' t) x ↔
      ContinuousWithinAt f t x.val := by
  unfold ContinuousWithinAt nhdsWithin Tendsto
  rw [← map_map, map_inf_principal_preimage,
    hs.isOpenMap_subtype_val.map_nhds_eq continuous_subtype_val.continuousAt]
  rfl

section
variable {t : Set M} {x : s} {f : M → N}

lemma CdWithinAt.restrict (h : CdWithinAt M N k f t x.val) :
    CdWithinAt (M.restrict hs) N k (f ∘ Subtype.val) (Subtype.val ⁻¹' t) x := by
  refine ⟨(cwa hs).mpr h.1, fun p q hp hq => ?_⟩
  have eq := restrict_chart_symm_eventually hs hp
  have eq' := eq.fun_comp (N.chart q ∘ f)
  exact ((h.2 p.val q hp.2 hq).congr_set (eq.preimage t).symm).congr_of_eventuallyEq
    (eq'.filter_mono nhdsWithin_le_nhds) eq'.eq_of_nhds

lemma CdAt.restrict (h : CdAt M N k f x.val) :
    CdAt (M.restrict hs) N k (f ∘ Subtype.val) x :=
  CdWithinAt.restrict hs (t := univ) h

lemma CdOn.restrict (h : CdOn M N k f t) :
    CdOn (M.restrict hs) N k (f ∘ Subtype.val) (Subtype.val ⁻¹' t) :=
  fun _ hx => (h _ hx).restrict hs

lemma Cd.restrict (h : Cd M N k f) :
    Cd (M.restrict hs) N k (f ∘ Subtype.val) :=
  fun _ => (h _).restrict hs

lemma CdOn.cd_restrict (h : CdOn M N k f s) :
    Cd (M.restrict hs) N k (f ∘ Subtype.val) :=
  fun x => (h.cdAt (hs.mem_nhds x.property)).restrict hs

lemma cdAt_val (h : CdAt M M k id x.val) : CdAt (M.restrict hs) M k Subtype.val x :=
  h.restrict hs

lemma cd_val (h : Reg M k) : Cd (M.restrict hs) M k Subtype.val :=
  fun _ => cdAt_val hs (h _)
end

section
variable {t : Set N} {y : N} {g : N → s}

lemma CdWithinAt.codRestrict (h : CdWithinAt N M k (Subtype.val ∘ g) t y) :
    CdWithinAt N (M.restrict hs) k g t y :=
  ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr h.1,
    fun p q hp hq => h.2 p q.val hp hq.2⟩

lemma CdAt.codRestrict (h : CdAt N M k (Subtype.val ∘ g) y) :
    CdAt N (M.restrict hs) k g y :=
  CdWithinAt.codRestrict hs h

lemma CdOn.codRestrict (h : CdOn N M k (Subtype.val ∘ g) t) :
    CdOn N (M.restrict hs) k g t :=
  fun _ hy => (h _ hy).codRestrict hs

lemma Cd.codRestrict (h : Cd N M k (Subtype.val ∘ g)) :
    Cd N (M.restrict hs) k g :=
  fun _ => (h _).codRestrict hs

lemma cdWithinAt_codRestrict_iff (h : CdAt M M k id (g y).val) :
    CdWithinAt N (M.restrict hs) k g t y ↔ CdWithinAt N M k (Subtype.val ∘ g) t y :=
  ⟨fun hg => (cdAt_val hs h).comp_cdWithinAt y hg, fun hg => hg.codRestrict hs⟩

lemma cdAt_codRestrict_iff (h : CdAt M M k id (g y).val) :
    CdAt N (M.restrict hs) k g y ↔ CdAt N M k (Subtype.val ∘ g) y :=
  cdWithinAt_codRestrict_iff hs h

lemma Reg.restrict (h : Reg M k) : Reg (M.restrict hs) k :=
  Cd.codRestrict hs (N := M.restrict hs) (g := _root_.id) (cd_val hs h)
end

/-- Subtype inclusion as open partial homeomorphism. -/
def Mfd.valOpen (M : Mfd m) {s : Set M} (hs : IsOpen s) (hne : s.Nonempty) :
    OpenPartialHomeomorph s M :=
  (⟨s, hs⟩ : Opens M).openPartialHomeomorphSubtypeCoe hne.to_subtype

lemma valOpen_apply (hne : s.Nonempty) (x : s) : M.valOpen hs hne x = x.val := rfl

lemma valOpen_source (hne : s.Nonempty) : (M.valOpen hs hne).source = univ := rfl

lemma valOpen_target (hne : s.Nonempty) : (M.valOpen hs hne).target = s :=
  (⟨s, hs⟩ : Opens M).openPartialHomeomorphSubtypeCoe_target _

lemma valOpen_symm_val (hne : s.Nonempty) (x : s) : (M.valOpen hs hne).symm x.val = x :=
  (M.valOpen hs hne).left_inv trivial

lemma val_valOpen_symm (hne : s.Nonempty) {x : M} (hx : x ∈ s) :
    ((M.valOpen hs hne).symm x).val = x :=
  congrArg Subtype.val (valOpen_symm_val hs hne ⟨x, hx⟩)

lemma cdAt_valOpen_symm (hne : s.Nonempty) {x : M} (hx : x ∈ s) (h : CdAt M M k id x) :
    CdAt M (M.restrict hs) k (M.valOpen hs hne).symm x := by
  apply CdAt.codRestrict
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hs.mem_nhds hx] with z hz using val_valOpen_symm hs hne hz

variable {t : Set M} {x : s} {f : M → N}

lemma cdWithinAt_restrict_iff (h : CdAt M M k id x.val) :
    CdWithinAt (M.restrict hs) N k (f ∘ Subtype.val) (Subtype.val ⁻¹' t) x ↔
      CdWithinAt M N k f t x.val := by
  refine ⟨fun hr => ?_, fun hf => hf.restrict hs⟩
  have hn : s.Nonempty := ⟨_, x.property⟩
  rw [← valOpen_symm_val hs hn x] at hr
  have hm : MapsTo (M.valOpen hs hn).symm (t ∩ s) (Subtype.val ⁻¹' t) := by
    intro y hy
    simpa only [mem_preimage, val_valOpen_symm hs hn hy.2] using hy.1
  have hs' : s ∈ 𝓝[t] x.val := mem_nhdsWithin_of_mem_nhds (hs.mem_nhds x.property)
  have H := (hr.comp x.val (cdAt_valOpen_symm hs hn x.property h).cdWithinAt hm)
    |>.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hs')
  exact H.congr_of_eventuallyEq
    (mem_of_superset hs' (fun _ hy => congrArg f (val_valOpen_symm hs hn hy).symm))
    (congrArg f (val_valOpen_symm hs hn x.property).symm)

lemma cdAt_restrict_iff (h : CdAt M M k id x.val) :
    CdAt (M.restrict hs) N k (f ∘ Subtype.val) x ↔ CdAt M N k f x.val :=
  cdWithinAt_restrict_iff hs (t := univ) h

lemma cd_restrict_iff (h : CdOn M M k id s) :
    Cd (M.restrict hs) N k (f ∘ Subtype.val) ↔ CdOn M N k f s := by
  refine ⟨fun hr y hy => ?_, fun hf => hf.cd_restrict hs⟩
  have h' := cdAt_restrict_iff hs (x := ⟨y, hy⟩) (f := f) (h.cdAt (hs.mem_nhds hy))
  exact (h'.mp (hr _)).cdWithinAt

lemma hasJacWithinAt_restrict_iff {A : Mat n m} :
    HasJacWithinAt (M.restrict hs) N (f ∘ Subtype.val) A (Subtype.val ⁻¹' t) x ↔
      HasJacWithinAt M N f A t x.val := by
  have eq := restrict_chart_symm_eventually hs ((M.restrict hs).mem x)
  have eq' := eq.fun_comp (N.chart (f x.val) ∘ f)
  exact and_congr (cwa hs) <|
    ((eq'.filter_mono nhdsWithin_le_nhds).hasFDerivWithinAt_iff eq'.eq_of_nhds).trans
      (hasFDerivWithinAt_congr_set (eq.preimage t))

lemma hasJacAt_restrict_iff {A : Mat n m} :
    HasJacAt (M.restrict hs) N (f ∘ Subtype.val) A x ↔ HasJacAt M N f A x.val :=
  hasJacWithinAt_restrict_iff hs (t := univ)

lemma uniqueJacWithinAt_restrict_iff :
    UniqueJacWithinAt (M.restrict hs) (Subtype.val ⁻¹' t) x ↔ UniqueJacWithinAt M t x.val :=
  uniqueDiffWithinAt_congr (nhdsWithin_eq_iff_eventuallyEqSet.mpr
    ((restrict_chart_symm_eventually hs ((M.restrict hs).mem x)).preimage t))

lemma jacWithin_restrict :
    jacWithin (M.restrict hs) N (f ∘ Subtype.val) (Subtype.val ⁻¹' t) x =
      jacWithin M N f t x.val := by
  have eq := restrict_chart_symm_eventually hs ((M.restrict hs).mem x)
  have eq' := eq.fun_comp (N.chart (f x.val) ∘ f)
  unfold jacWithin
  exact congrArg (matCL n m).symm <|
    ((eq'.filter_mono nhdsWithin_le_nhds).fderivWithin_eq eq'.eq_of_nhds).trans
      (fderivWithin_congr_set (eq.preimage t))

lemma jac_restrict : jac (M.restrict hs) N (f ∘ Subtype.val) x = jac M N f x.val := by
  have eq := restrict_chart_symm_eventually hs ((M.restrict hs).mem x)
  exact congrArg (matCL n m).symm (eq.fun_comp (N.chart (f x.val) ∘ f)).fderiv_eq

variable {g : N → s} {u : Set N} {y : N}

lemma hasJacWithinAt_codRestrict_iff {A : Mat m n} :
    HasJacWithinAt N (M.restrict hs) g A u y ↔ HasJacWithinAt N M (Subtype.val ∘ g) A u y :=
  and_congr Topology.IsInducing.subtypeVal.continuousWithinAt_iff Iff.rfl

lemma hasJacAt_codRestrict_iff {A : Mat m n} :
    HasJacAt N (M.restrict hs) g A y ↔ HasJacAt N M (Subtype.val ∘ g) A y :=
  hasJacWithinAt_codRestrict_iff hs

lemma jacWithin_codRestrict :
    jacWithin N (M.restrict hs) g u y = jacWithin N M (Subtype.val ∘ g) u y := rfl

lemma jac_codRestrict : jac N (M.restrict hs) g y = jac N M (Subtype.val ∘ g) y := rfl

lemma hasJacAt_val : HasJacAt (M.restrict hs) M Subtype.val 1 x :=
  (hasJacAt_restrict_iff hs (f := id)).mpr hasJacAt_id

lemma jac_val : jac (M.restrict hs) M Subtype.val x = 1 :=
  (hasJacAt_val hs).jac

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
