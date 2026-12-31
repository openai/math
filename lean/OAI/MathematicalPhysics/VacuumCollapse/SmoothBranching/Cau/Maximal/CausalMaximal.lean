module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalMaximalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalGeo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.LocalUnq
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManProd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The maximal development: overlap and high-curvature criterion

Proof of the identification criterion (`MaximalAPI`) used for both the
ordinary and the creased cases. Compare the exhaustion argument
(Ii3.3).
We also prove uniqueness (`DevAPI`). This file does much of the work
in the Choquet-Bruhat–Geroch theorem itself.

* Extending isometries by local geometric uniqueness for the vacuum equations
* Constructing the maximal overlap between developments with a matching marking
* Closed graph theorem for this overlap
* Spacelike initial data as the marking; coverage of observer launches as a
  test for the maximal overlap including an entire development
* High-curvature criterion

The namespace `Cau.Maximal` is for internal use in these proofs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Maximal

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open Lor _root_.Set _root_.Filter Topology
open scoped _root_.ContDiff Topology

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

/-!
## Extending an isometry across a point

Suppose `f` is a local isometry on an open domain which locally contains
the causal past of each of its points. A smooth (or high-Cⁿ) extension
at a boundary point is not a priori isometric beyond the boundary.
Nonetheless, if a spacelike patch touches from the inside, the induced
data match on the patch. Thus we get a genuine isometry extending `f` locally
from the PDE theorem of geometric uniqueness. This will serve in lieu of
solving a wave gauge PDE with precise domain of dependence, in the closed
graph step of the maximal development argument.
-/

section Patch
open scoped Matrix.Norms.Elementwise

/-- Local variant of CdAt.eventually: use regularity only in the regions
under consideration. -/
public lemma cd_near {m n : ℕ} {M : Mfd m} {N : Mfd n} {k : ℕ∞ω} {f : M → N} {x}
    (h : CdAt M N k f x)
    (hM : ∀ᶠ y in 𝓝 x, CdAt M M k id y)
    (hN : ∀ᶠ y in 𝓝 (f x), CdAt N N k id y)
    (hk : k ≠ ∞) :
    ∀ᶠ y in 𝓝 x, CdAt M N k f y := by
  let e := M.chart x
  let d := N.chart (f x)
  let F := d ∘ f ∘ e.symm
  have hx : x ∈ e.source := M.mem x
  have hd : ∀ᶠ y in 𝓝 x, f y ∈ d.source :=
    h.continuousAt.eventually (d.open_source.eventually_mem (N.mem (f x)))
  have hF : ContDiffAt ℝ k F (e x) := h.contDiffAt hx (N.mem (f x))
  filter_upwards [hM, h.continuousAt.eventually hN,
    e.open_source.eventually_mem hx, hd.eventually_nhds,
    (e.continuousAt hx).eventually (hF.eventually hk)] with y m n hy fy c
  have c' : CdAt M (flat _) k (d ∘ f) y := by
    refine ((cdAt_flat_iff.mpr c).comp y (cdAt_chart m hy)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.eventually_mem hy] with z hz
    change d (f z) = d (f (e.symm (e z)))
    rw [e.left_inv hz]
  exact ((cdAt_chart_symm n fy.self_of_nhds).comp y c').congr_of_eventuallyEq
    (fy.mono fun _ hz => (d.left_inv hz).symm)

variable {M N : Mfd 4} {g : Lor M} {h : Lor N} {U D E : Set M} {W : Set N}
  {f G : M → N} {σ : V 3 → M}

lemma eventually_cd (hg : g.Regular 40 U)
    {x} (hc : CdAt (flat 3) M 30 σ x) (hm : σ x ∈ U) :
    ∀ᶠ y in 𝓝 x, CdAt (flat 3) M 30 σ y :=
  cd_near hc (.of_forall reg_flat)
    ((hg.isOpen.eventually_mem hm).mono fun _ hy => (hg.regAt hy).of_le (by decide))
    (by decide)

lemma eventually_spacelike [SurfaceAPI] (hg : g.Regular 40 U)
    {x} (hc : CdAt (flat 3) M 30 σ x) (hm : σ x ∈ U)
    (hp : (g.first (flat 3) σ x).PosDef) :
    ∀ᶠ y in 𝓝 x, (g.first (flat 3) σ y).PosDef := by
  have h := (hg.of_le (k' := 0) (by decide)).contDiffAt_first (hc.of_le (by decide)) hm
  apply h.continuousAt.tendsto.eventually_posDef hp
  exact (hc.continuousAt.eventually (hg.isOpen.eventually_mem hm)).mono
    fun _ hy => (hg.good _ hy).isSymm.pull _

/-- Data at a marking point that determine the 1-jet of a local isometry. -/
@[expose] public def Determines {X : Type} [TopologicalSpace X] (g : Lor M)
    (σ : X → M) (x : X) : Prop :=
  ∀ {N : Mfd 4} {h : Lor N} {W : Set N} {D E : Set M} {f G : M → N},
    h.Regular 2 W → g.LocalIso h 2 D W f → g.LocalIso h 2 E W G →
    σ x ∈ D → σ x ∈ E → f ∘ σ =ᶠ[𝓝 x] G ∘ σ →
    jac M N f (σ x) = jac M N G (σ x)

public lemma determines_slice [SurfaceAPI] {x}
    (hc : CdAt (flat 3) M 1 σ x) (hp : (g.first (flat 3) σ x).PosDef) :
    Determines g σ x :=
  fun hh hf hG hd he =>
    hf.jac_eq_of_slice hG (hh.good _ (hf.mapsTo hd)) hc hd he hp

/-- Two local isometries agreeing on a determining germ agree throughout
any connected set in the common domain containing that point. -/
public theorem agree [GeoAPI]
    {X : Type} [TopologicalSpace X] {σ : X → M}
    (hg : g.Regular 2 U) (hh : h.Regular 2 W)
    (hf : g.LocalIso h 2 D W f) (hG : g.LocalIso h 2 E W G)
    {x} (ha : Determines g σ x)
    (he : f ∘ σ =ᶠ[𝓝 x] G ∘ σ)
    {S} (hconn : IsPreconnected S)
    (hu : S ⊆ U) (hd : S ⊆ D) (he' : S ⊆ E) (hx : σ x ∈ S) :
    EqOn f G S := by
  have hj := ha hh hf hG (hd hx) (he' hx) he
  let Q := U ∩ D ∩ E
  have ho : IsOpen Q := (hg.isOpen.inter hf.isOpen).inter hG.isOpen
  have hq : S ⊆ Q := subset_inter (subset_inter hu hd) he'
  intro y hy
  exact (((hf.restrict ho (fun _ h => h.1.2)).of_le (by decide)).rigid
    ((hG.restrict ho inter_subset_right).of_le (by decide))
    (hg.mono ho (fun _ h => h.1.1)) hh hq hconn hx he.self_of_nhds hj hy).self_of_nhds

lemma puncture (x : V 3) : ∃ᶠ y in 𝓝 x, y ≠ x := by
  have h : ∀ᶠ y in 𝓝[≠] x, y ≠ x := self_mem_nhdsWithin
  exact h.frequently.filter_mono nhdsWithin_le_nhds

/-- Geometric uniqueness. It suffices to match data on a punctured
neighborhood in the parameter domain. -/
public theorem local_iso [PDE.LocalUnq] [SurfaceAPI]
    (hg : g.Vacuum 40 U) (hh : h.Vacuum 40 W)
    {τ : V 3 → N} {x}
    (hc : CdAt (flat 3) M 30 σ x) (hc' : CdAt (flat 3) N 30 τ x)
    (hx : σ x ∈ U) (hx' : τ x ∈ W) (hp : (g.first (flat 3) σ x).PosDef)
    (he : ∀ᶠ y in 𝓝 x, y ≠ x →
      g.first (flat 3) σ y = h.first (flat 3) τ y ∧
      g.dataK (flat 3) σ y = h.dataK (flat 3) τ y) :
    ∃ E G, σ x ∈ E ∧ E ⊆ U ∧ g.IsoEmb h 40 E W G ∧ G ∘ σ =ᶠ[𝓝 x] τ := by
  have rg : g.Regular 40 U := hg.toRegular
  have rh : h.Regular 40 W := hh.toRegular
  have punct : ∃ᶠ y in 𝓝 x, y ≠ x := puncture _
  have h1 : g.first (flat 3) σ x = h.first (flat 3) τ x :=
    tendsto_nhds_unique_of_frequently_eq
      ((rg.of_le (k' := 0) (by decide)).contDiffAt_first
        (hc.of_le (by decide)) hx).continuousAt
      ((rh.of_le (k' := 0) (by decide)).contDiffAt_first
        (hc'.of_le (by decide)) hx').continuousAt
      ((punct.and_eventually he).mono fun _ h => (h.2 h.1).1)
  have hp' : (h.first (flat 3) τ x).PosDef := h1 ▸ hp
  have h2 : g.dataK (flat 3) σ x = h.dataK (flat 3) τ x :=
    tendsto_nhds_unique_of_frequently_eq
      ((rg.of_le (by decide)).contDiffAt_dataK (k := 0)
        (hc.of_le (by decide)) hx hp).continuousAt
      ((rh.of_le (by decide)).contDiffAt_dataK (k := 0)
        (hc'.of_le (by decide)) hx' hp').continuousAt
      ((punct.and_eventually he).mono fun _ h => (h.2 h.1).2)
  have hall := (eventually_cd rg hc hx).and (eventually_cd rh hc' hx') |>.and
    ((hc.continuousAt.eventually (rg.isOpen.eventually_mem hx)).and
      (hc'.continuousAt.eventually (rh.isOpen.eventually_mem hx'))) |>.and
    ((eventually_spacelike rg hc hx hp).and he)
  obtain ⟨S, hs, ho, hxS⟩ := mem_nhds_iff.mp hall
  apply PDE.LocalUnq.exists_isoEmb (by decide) (by decide) hg hh ho
    (fun y hy => (hs hy).1.1.1.cdWithinAt) (fun y hy => (hs hy).1.1.2.cdWithinAt)
    (fun _ hy => (hs hy).1.2.1) (fun _ hy => (hs hy).1.2.2)
    (fun _ hy => (hs hy).2.1) _ _ hxS
  · intro y hy
    rcases eq_or_ne y x with rfl | hne
    · exact h1
    exact ((hs hy).2.2 hne).1
  · intro y hy
    rcases eq_or_ne y x with rfl | hne
    · exact h2
    exact ((hs hy).2.2 hne).2

/-- A causal relation can be witnessed inside a preconnected set between the endpoints,
and persists after restricting to any region containing that set. -/
public theorem tether {M : Mfd 4} {g : Lor M} {U : Set M} {x y : M} (h : g.Causal U x y) :
    ∃ s : Set M, IsPreconnected s ∧ g.Causal s x y ∧
      ∀ z ∈ s, g.Causal U x z ∧ g.Causal U z y := by
  obtain ⟨p, hp, mp, rfl, rfl⟩ := h
  refine ⟨p '' Icc 0 1, isPreconnected_Icc.image p hp.continuousOn,
    ⟨p, hp, mapsTo_image _ _, rfl, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have l := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
  have r := Icc_subset_Icc ht.1 (le_refl (1 : ℝ))
  exact ⟨(hp.mono l).causal ht.1 (mp.mono_left l), (hp.mono r).causal ht.2 (mp.mono_left r)⟩

/-- A past set is locally connected at the boundary, on the inside. -/
lemma linked [PathTheory] (hg : g.GoodOn U) (ho : IsOpen U)
    (past : ∀ x y, g.Causal U x y → y ∈ D → x ∈ D)
    {x} (hx : x ∈ U) :
    ∃ S ⊆ U ∩ D, IsPreconnected S ∧ ∀ᶠ y in 𝓝 x, y ∈ D → y ∈ S := by
  obtain ⟨a, ha⟩ := (hg.frequent_chron (ho.mem_nhds hx)).2.exists
  let S := {y ∈ D | g.Causal U a y}
  refine ⟨S, fun _ h => ⟨h.2.right_mem, h.1⟩, ?_, ?_⟩
  · apply isPreconnected_of_forall a
    rintro y ⟨hy, h⟩
    obtain ⟨s, hs, h, sub⟩ := tether h
    exact ⟨s, fun z hz => ⟨past _ _ (sub z hz).2 hy, (sub z hz).1⟩, h.left_mem, h.right_mem, hs⟩
  · filter_upwards [ha.eventually_right hg ho] with y hay hy
    exact ⟨hy, hay.causal hg⟩

/-- Suppose an isometry `f` on `D` has some smooth extension `F` at
a point touched from inside by a spacelike patch. Then it has
a local isometric extension there.

`R` is a local neighborhood within which the domain is a past set. -/
public theorem extend [PDE.LocalUnq] [GeoAPI] [SurfaceAPI] [PathTheory]
    (hg : g.Vacuum 40 U) (hh : h.Vacuum 40 W)
    (hf : g.LocalIso h 40 D W f)
    {R : Set M} (ho : IsOpen R) (hR : R ⊆ U)
    (past : ∀ x y, g.Causal R x y → y ∈ D → x ∈ D)
    {s} (hs : s ∈ R)
    (hc : CdAt (flat 3) M 30 σ 0) (h0 : σ 0 = s)
    (hp : (g.first (flat 3) σ 0).PosDef)
    (hin : ∀ᶠ y in 𝓝 (0 : V 3), y ≠ 0 → σ y ∈ D)
    {F : M → N} (hF : CdAt M N 30 F s) (hFs : F s ∈ W)
    (he : ∀ᶠ y in 𝓝 s, y ∈ D → f y = F y) :
    ∃ E G, s ∈ E ∧ E ⊆ U ∧ g.LocalIso h 40 E W G ∧
      ∀ᶠ y in 𝓝 s, y ∈ D → f y = G y := by
  subst s
  have cd := eventually_cd hg.toRegular hc (hR hs)
  have pos := eventually_spacelike hg.toRegular hc (hR hs) hp
  let τ := F ∘ σ
  have eq : ∀ᶠ y in 𝓝 (0 : V 3), σ y ∈ D → f ∘ σ =ᶠ[𝓝 y] τ := by
    filter_upwards [cd, hc.continuousAt.eventually he.eventually_nhds] with y cy ey hy
    exact cy.continuousAt.eventually ((ey.and (hf.isOpen.eventually_mem hy)).mono
      (fun _ h => h.1 h.2))
  have patch : ∀ᶠ y in 𝓝 (0 : V 3), y ≠ 0 →
      g.first (flat 3) σ y = h.first (flat 3) τ y ∧
      g.dataK (flat 3) σ y = h.dataK (flat 3) τ y := by
    filter_upwards [cd, pos, eq, hin] with y cy py ey hy hne
    have h1 := hf.first_comp (cy.of_le (by decide)) (hy hne)
    have h2 := (hf.of_le (by decide)).dataK_comp (hh.toRegular.of_le (by decide))
      (cy.of_le (by decide)) (hy hne) py
    rw [← h1, ← h2]
    exact ⟨Lor.first_congr .rfl (ey (hy hne)), Lor.dataK_congr .rfl (ey (hy hne))⟩
  obtain ⟨E, G, hE, hEU, hG, hGσ⟩ :=
    local_iso hg hh hc (hF.comp _ hc) (hR hs) hFs hp patch
  refine ⟨E, G, hE, hEU, hG.toLocalIso, ?_⟩

  -- Reattach G to f. The two agree on a subpatch; they thus agree
  -- on any connected set through the subpatch and in both domains.
  obtain ⟨S, sub, conn, near⟩ :=
    linked (hg.toGoodOn.mono (inter_subset_left.trans hR)) (ho.inter hG.isOpen)
      (fun x y h => past x y (h.mono inter_subset_left)) ⟨hs, hE⟩
  have glue : EqOn f G S := by
    suffices ∀ᶠ y in 𝓝 (0 : V 3), y ≠ 0 → EqOn f G S from
      ((puncture 0).and_eventually this).exists.elim fun _ h => h.2 h.1
    filter_upwards [cd, pos, eq, hGσ.eventually_nhds, hin, hc.continuousAt.eventually near]
      with y cy py ey Gy hy sy hne
    change G ∘ σ =ᶠ[𝓝 y] τ at Gy
    exact agree (hg.toRegular.of_le (by decide)) (hh.toRegular.of_le (by decide))
      (hf.of_le (by decide)) (hG.toLocalIso.of_le (by decide))
      (determines_slice (cy.of_le (by decide)) py)
      ((ey (hy hne)).trans Gy.symm) conn (fun _ h => hR (sub h).1.1)
      (fun _ h => (sub h).2) (fun _ h => (sub h).1.2) (sy (hy hne))
  exact near.mono fun _ h hy => glue (h hy)

/-! ### Companion uniqueness results (DevAPI) -/

variable {τ : V 3 → N}

lemma unique [GeoAPI] [SurfaceAPI]
    {k : ℕ∞ω} (hg : g.DevAt k U σ) (hk : 2 ≤ k) (hh : h.Regular k W)
    (hf : g.LocalIso h k U W f) (hG : g.LocalIso h k U W G)
    (he : f ∘ σ = G ∘ σ) :
    EqOn f G U := by
  exact agree (hg.toRegular.of_le hk) (hh.of_le hk) (hf.of_le hk) (hG.of_le hk)
    (determines_slice ((cdOn_univ.mp hg.cd 0).of_le (le_trans (by decide) hk)) (hg.spacelike 0))
    (Eventually.of_forall (congrFun he)) hg.connected.isPreconnected
    subset_rfl subset_rfl subset_rfl (hg.mem 0)

lemma terminal [CurvatureAPI]
    (hg : g.MG U σ) (hh : h.Dev W τ) (he : h.data τ = g.data σ) :
    ∃ f : N → M, h.IsoEmb g ∞ W U f ∧ f ∘ τ = σ := by
  obtain ⟨f, hf, e⟩ := hg.terminal40 (hh.of_le (by decide)) he
  have h1 : h.IsoEmb g 1 W U f := hf.of_le (by decide)
  exact ⟨f, h1.upgrade (by decide) hh.toRegular hg.toRegular, e⟩

public theorem devAPI [CurvatureAPI] [GeoAPI] [SurfaceAPI] : DevAPI where
  terminal hg _ _ _ _ hh := terminal hg hh
  unique := unique
  equiv hg hh he := by
    obtain ⟨f, hf, ef⟩ := terminal hh hg.toDev he
    obtain ⟨g, hg', eg⟩ := terminal hg hh.toDev he.symm
    exact ⟨f, g, hf, hg', ef, eg,
      unique hg.toDev (by decide) hg.toRegular (hg'.comp hf).toLocalIso
        hg.isoEmb_id.toLocalIso (by rw [Function.comp_assoc, ef, eg]; rfl),
      unique hh.toDev (by decide) hh.toRegular (hf.comp hg').toLocalIso
        hh.isoEmb_id.toLocalIso (by rw [Function.comp_assoc, eg, ef]; rfl)⟩
  of_embeds hg hh he f hf ef := by
    refine ⟨hh, ?_⟩
    intro _ _ _ _ k e
    obtain ⟨g, hi, ei⟩ := hg.terminal40 k (e.trans he.symm)
    exact ⟨_, (hf.of_le (by decide)).comp hi, by rw [Function.comp_assoc, ei, ef]⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cau.Maximal.devAPI

end Patch

/-!
## Maximal-overlap relation

Use classical (C⁴⁰) competing developments throughout.
A shadow consists of the causal intervals between the marked surface
and an event; for events to the future we also call this the beam.
A local isometry witnessing overlap up to an event is required to
include this entire shadow and respect the marking.
Such identifications are compatible by rigidity: any two witnesses
for the same event agree on its shadow. Here it is important that
shadows are connected and reach the surface.
Since shadows are upper semicontinuous, the local isometry is a
witness for all nearby events as well; thus we get an open domain
of overlap and a local isometry on that domain. The resulting
identifications compose, and they relate the Cauchy surfaces across
all common labels (for like data, by local geometric uniqueness).
Later the closed-graph argument will also give symmetry.

Compare [V, §A6]. This internal layer is shared between the proof of
Choquet-Bruhat–Geroch and the recognition criterion via high curvature.
-/

@[expose] public section Overlap

-- Through these internal lemmas we abstract over common library contracts.

set_option linter.unusedSectionVars false

lemma Determines.reverse {X : Type} [TopologicalSpace X]
    {M : Mfd 4} {g : Lor M} {σ : X → M} {x}
    (h : Determines g σ x) : Determines g.reverse σ x := by
  intro N g' _ _ _ _ _ hh hf hG
  exact h hh.reverse (by simpa only [reverse_reverse] using hf.reverse)
    (by simpa only [reverse_reverse] using hG.reverse)

variable {ι : Type} [TopologicalSpace ι]

/-- A competing development or more generally a spacetime with a marking.
All models being compared use a common space ι of potential labels.
Each actually uses some subset of the labels. We keep a marking germ
at each used label; this also allows e.g. a marking by an entire
open collar of a Cauchy set, with only that set providing the labels. -/
structure Model (ι : Type) [TopologicalSpace ι] where
  M : Mfd 4
  g : Lor M
  U : Set M
  vac : g.Vacuum 40 U
  σ : ι → M
  labels : Set ι
  cont : ∀ a ∈ labels, ContinuousAt σ a
  markEmb : IsEmbedding (labels.domRestrict σ)
  determines : ∀ a ∈ labels, Determines g σ a
  cauchy : g.Cauchy U (σ '' labels)

namespace Model

variable (A : Model ι)

abbrev surface : Set A.M :=
  A.σ '' A.labels

lemma on_surface {a} (ha : a ∈ A.labels) : A.σ a ∈ A.surface :=
  mem_image_of_mem _ ha

lemma mem {a} (ha : a ∈ A.labels) : A.σ a ∈ A.U :=
  A.cauchy.subset (A.on_surface ha)

abbrev after : Set A.M :=
  A.g.future A.U A.surface

abbrev later : Set A.M :=
  A.g.chronFuture A.U A.surface

/-- Future shadow. -/
def beam (x : A.M) : Set A.M :=
  {y ∈ A.after | A.g.Causal A.U y x}

/-- Both sides: essentially the causal intervals between surface and event. -/
def shadow (x : A.M) : Set A.M :=
  A.beam x ∪ {y ∈ A.g.past A.U A.surface | A.g.Causal A.U x y}

/-! ### Shadow calculus -/

lemma regular : A.g.Regular 40 A.U := A.vac.toRegular

lemma reg2 : A.g.Regular 2 A.U := A.regular.of_le (by decide)

lemma good : A.g.GoodOn A.U := A.vac.toGoodOn

lemma open_U : IsOpen A.U := A.vac.isOpen

variable [PathTheory] [LimitAPI] {x y : A.M}

lemma gh : A.g.GH A.U :=
  A.cauchy.gh A.good A.open_U

lemma after_sub : A.after ⊆ A.U :=
  future_subset

lemma later_sub : A.later ⊆ A.U :=
  chronFuture_subset

lemma after_surface : A.surface ⊆ A.after :=
  subset_future A.cauchy.subset

lemma open_later : IsOpen A.later :=
  A.good.isOpen_chronFuture A.open_U

lemma after_of_later : A.later ⊆ A.after :=
  A.good.chronFuture_subset_future

lemma not_surface_of_later (hx : x ∈ A.later) : x ∉ A.surface :=
  fun h => A.cauchy.acausal.not_mem_chronFuture A.good
    (subset_past A.cauchy.subset h) hx

lemma surface_or_later (hx : x ∈ A.after) : x ∈ A.surface ∨ x ∈ A.later :=
  (A.cauchy.future_eq_union A.good A.open_U).subset hx

lemma upper_bound_nhd (hx : x ∈ A.U) :
    ∃ y ∈ A.U, ∀ᶠ x' in 𝓝 x, A.g.Causal A.U x' y := by
  obtain ⟨y, h⟩ := (A.good.frequent_chron (A.open_U.mem_nhds hx)).1.exists
  exact ⟨y, h.right_mem, (h.eventually_left A.good A.open_U).mono fun _ k => k.causal A.good⟩

lemma beam_compact (hx : x ∈ A.U) : IsCompact (A.beam x) := by
  have e : A.beam x = A.g.past A.U {x} ∩ A.after :=
    Set.ext fun _ => and_comm.trans (and_congr mem_past_singleton.symm Iff.rfl)
  rw [e]
  exact A.cauchy.isCompact_past_inter_future A.good A.open_U
    isCompact_singleton (singleton_subset_iff.mpr hx)

abbrev rev : Model ι where
  M := A.M
  g := A.g.reverse
  U := A.U
  vac := A.vac.reverse
  σ := A.σ
  labels := A.labels
  cont := A.cont
  markEmb := A.markEmb
  determines a ha := Determines.reverse (A.determines a ha)
  cauchy := A.cauchy.reverse

lemma after_rev : A.rev.after = A.g.past A.U A.surface :=
  reverse_future

lemma split (hx : x ∈ A.U) : x ∈ A.after ∨ x ∈ A.rev.after := by
  rw [A.after_rev]
  exact (A.cauchy.past_or_future A.good A.open_U hx).symm

lemma shadow_union (x : A.M) : A.shadow x = A.beam x ∪ A.rev.beam x :=
  Set.ext fun _ => or_congr Iff.rfl
    (and_congr (by rw [A.after_rev]) reverse_Causal.symm)

lemma shadow_rev (x : A.M) : A.rev.shadow x = A.shadow x := by
  have hp : A.rev.g.past A.rev.U A.rev.surface = A.after := reverse_past
  rw [A.shadow_union, union_comm]
  exact Set.ext fun _ => or_congr Iff.rfl (and_congr (by rw [hp]) reverse_Causal)

lemma beam_self (hx : x ∈ A.after) : x ∈ A.beam x :=
  ⟨hx, .refl (A.after_sub hx)⟩

lemma beam_mono (h : A.g.Causal A.U x y) : A.beam x ⊆ A.beam y :=
  fun _ hz => ⟨hz.1, hz.2.trans h⟩

lemma beam_shadow : A.beam x ⊆ A.shadow x :=
  subset_union_left

lemma shadow_sub : A.shadow x ⊆ A.U := by
  rintro z (hz | hz)
  · exact hz.2.left_mem
  · exact hz.2.right_mem

lemma shadow_self (hx : x ∈ A.U) : x ∈ A.shadow x := by
  rw [A.shadow_union]
  exact (A.split hx).imp (A.beam_self) (A.rev.beam_self)

lemma shadow_after (hx : x ∈ A.after) : A.shadow x = A.beam x := by
  refine Subset.antisymm ?_ A.beam_shadow
  rintro y (hy | ⟨⟨z, hz, hyz⟩, hxy⟩)
  · exact hy
  · have xs : x ∈ A.surface :=
      A.cauchy.acausal.mem_of_future_of_past hx ⟨z, hz, hxy.trans hyz⟩
    rw [← A.cauchy.acausal xs hz hxy hyz]
    exact A.beam_self hx

lemma shadow_surface (hx : x ∈ A.surface) : A.shadow x = {x} := by
  have ha := A.after_surface hx
  rw [A.shadow_after ha]
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr (A.beam_self ha))
  rintro y ⟨⟨z, hz, hzy⟩, hyx⟩
  exact (A.cauchy.acausal hz hx hzy hyx).symm.trans
    (A.cauchy.acausal.eq hz hx (hzy.trans hyx))

lemma shadow_mono_beam (hy : y ∈ A.beam x) : A.shadow y ⊆ A.shadow x := by
  rw [A.shadow_after hy.1]
  exact (A.beam_mono hy.2).trans A.beam_shadow

lemma shadow_mono (hy : y ∈ A.shadow x) : A.shadow y ⊆ A.shadow x := by
  rw [A.shadow_union] at hy
  rcases hy with hy | hy
  · exact A.shadow_mono_beam hy
  · rw [← A.shadow_rev x, ← A.shadow_rev y]
    exact A.rev.shadow_mono_beam hy

lemma shadow_hits_surface (hx : x ∈ A.U) : ∃ a ∈ A.labels, A.σ a ∈ A.shadow x := by
  rcases (A.cauchy.past_or_future A.good A.open_U hx).symm with
    ⟨_, ⟨a, ha, rfl⟩, h⟩ | ⟨_, ⟨a, ha, rfl⟩, h⟩
  · exact ⟨a, ha, Or.inl ⟨A.after_surface (A.on_surface ha), h⟩⟩
  · exact ⟨a, ha, Or.inr ⟨⟨_, A.on_surface ha, .refl (A.mem ha)⟩, h⟩⟩

lemma beam_tether (hy : y ∈ A.beam x) :
    ∃ s ⊆ A.beam x, IsPreconnected s ∧ A.g.Causal s y x := by
  obtain ⟨s, hs, h, sub⟩ := tether hy.2
  exact ⟨s, fun _ hz => ⟨(sub _ hz).1.mem_future hy.1, (sub _ hz).2⟩, hs, h⟩

lemma beam_causal (hy : y ∈ A.beam x) : A.g.Causal (A.beam x) y x := by
  obtain ⟨_, sub, _, h⟩ := A.beam_tether hy
  exact h.mono sub

lemma beam_preconn : IsPreconnected (A.beam x) := by
  apply isPreconnected_of_forall x
  intro y hy
  obtain ⟨s, sub, hs, h⟩ := A.beam_tether hy
  exact ⟨s, sub, h.right_mem, h.left_mem, hs⟩

lemma shadow_preconn (hx : x ∈ A.U) : IsPreconnected (A.shadow x) := by
  rcases A.split hx with h | h
  · rw [A.shadow_after h]
    exact A.beam_preconn
  · rw [← A.shadow_rev, A.rev.shadow_after h]
    exact A.rev.beam_preconn

lemma beam_upper (hx : x ∈ A.U) {D : Set A.M}
    (ho : IsOpen D) (hd : A.beam x ⊆ D) :
    ∀ᶠ x' in 𝓝 x, A.beam x' ⊆ D := by
  obtain ⟨q, hq, hb⟩ := A.upper_bound_nhd hx
  have ev : ∀ᶠ x' in 𝓝 x, ∀ y ∈ A.beam q \ D, ¬ A.g.Causal A.U y x' := by
    have hc := (A.beam_compact hq).diff ho
    apply hc.eventually_forall_of_forall_eventually
    rintro y ⟨⟨hy, _⟩, hn⟩
    exact (continuous_swap.tendsto (x, y)).eventually
      (A.gh.eventually_not_causal (A.after_sub hy) hx fun h => hn (hd ⟨hy, h⟩))
  filter_upwards [hb, ev] with x' hle hn
  intro y hy
  by_contra h
  exact hn y ⟨A.beam_mono hle hy, h⟩ hy.2

/-- Upper semicontinuity of shadows, a consequence of the Cauchy property. -/
lemma shadow_upper (hx : x ∈ A.U) {D : Set A.M}
    (ho : IsOpen D) (hd : A.shadow x ⊆ D) :
    ∀ᶠ x' in 𝓝 x, A.shadow x' ⊆ D := by
  rw [A.shadow_union, union_subset_iff] at hd
  filter_upwards [A.beam_upper hx ho hd.1, A.rev.beam_upper hx ho hd.2] with x' h h'
  rw [A.shadow_union]
  exact union_subset h h'

/-! ### Witnesses and their patching and compatibility -/

variable (B : Model ι)

/-- A local isometry on an open set, agreeing with the marking wherever
its domain meets the marked surface. -/
structure Overlap (D : Set A.M) (f : A.M → B.M) : Prop
    extends A.g.LocalIso B.g 40 D B.U f where
  sub : D ⊆ A.U
  marking : ∀ a ∈ A.labels, A.σ a ∈ D → a ∈ B.labels ∧ f ∘ A.σ =ᶠ[𝓝 a] B.σ

/-- Maximal-overlap relation. Ask for an identification around the
entire shadow, not just a local isometry between the two events. -/
def Mate (x : A.M) (y : B.M) :=
  x ∈ A.U ∧ ∃ D f, A.Overlap B D f ∧ A.shadow x ⊆ D ∧ f x = y

def dom : Set A.M :=
  {x | ∃ y, A.Mate B x y}

open Classical in
def send (x : A.M) : B.M :=
  if h : x ∈ A.dom B then h.choose else B.vac.connected.nonempty.choose

variable [GeoAPI]

lemma overlap_id : A.Overlap A A.U id :=
  ⟨A.regular.isoEmb_id.toLocalIso, subset_rfl, fun _ ha _ => ⟨ha, .refl _ _⟩⟩

lemma dom_sub : A.dom B ⊆ A.U := by
  rintro x ⟨_, hx, _⟩
  exact hx

variable {A B} {D : Set A.M} {f : A.M → B.M} {z : B.M}

lemma rev_overlap : A.rev.Overlap B.rev D f ↔ A.Overlap B D f := by
  constructor
  · intro h
    have i := h.toLocalIso.reverse
    have ea : A.rev.g.reverse = A.g := A.g.reverse_reverse
    have eb : B.rev.g.reverse = B.g := B.g.reverse_reverse
    rw [ea, eb] at i
    exact ⟨i, h.sub, h.marking⟩
  · exact fun h => ⟨h.toLocalIso.reverse, h.sub, h.marking⟩

lemma Overlap.agree (h : A.Overlap B D f) {a} (ha : a ∈ A.labels) (hd : A.σ a ∈ D) :
    f (A.σ a) = B.σ a :=
  (h.marking a ha hd).2.eq_of_nhds

lemma Overlap.patch (ho : IsOpen D)
    (h : ∀ x ∈ D, ∃ E g, x ∈ E ∧ A.Overlap B E g ∧ f =ᶠ[𝓝 x] g) :
    A.Overlap B D f := by
  refine ⟨localIso_of_locally ho ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨E, g, hx, ov, he⟩ := h x hx
    obtain ⟨V, hv, vo, vx⟩ := mem_nhds_iff.mp he
    exact ⟨E ∩ V, ⟨hx, vx⟩,
      (ov.toLocalIso.restrict (ov.isOpen.inter vo) inter_subset_left).congr
        (fun _ h => hv h.2)⟩
  · intro x hx
    obtain ⟨_, _, hx, ov, _⟩ := h x hx
    exact ov.sub hx
  · intro a ha hd
    obtain ⟨_, _, hd, ov, he⟩ := h _ hd
    obtain ⟨hb, eq⟩ := ov.marking a ha hd
    exact ⟨hb, (he.comp_tendsto (A.cont a ha)).trans eq⟩

lemma Overlap.compose {C : Model ι} {E g}
    (h : A.Overlap B D f) (k : B.Overlap C E g) :
    A.Overlap C (D ∩ f ⁻¹' E) (g ∘ f) := by
  have o := h.continuousOn.isOpen_inter_preimage h.isOpen k.isOpen
  refine ⟨k.toLocalIso.comp (h.toLocalIso.mono o inter_subset_left (fun _ hx => hx.2)),
    inter_subset_left.trans h.sub, ?_⟩
  rintro a ha ⟨hd, he⟩
  change f (A.σ a) ∈ E at he
  obtain ⟨hb, eq⟩ := h.marking a ha hd
  obtain ⟨hc, eq'⟩ := k.marking a hb (h.agree ha hd ▸ he)
  exact ⟨hc, (eq.fun_comp g).trans eq'⟩

lemma Overlap.rigid {E g} (h : A.Overlap B D f) (k : A.Overlap B E g)
    (hx : x ∈ A.U) (hd : A.shadow x ⊆ D) (he : A.shadow x ⊆ E) :
    f x = g x := by
  obtain ⟨a, ha, hy⟩ := A.shadow_hits_surface hx
  exact Maximal.agree A.reg2 B.reg2 (h.toLocalIso.of_le (by decide))
    (k.toLocalIso.of_le (by decide)) (A.determines a ha)
    ((h.marking a ha (hd hy)).2.trans (k.marking a ha (he hy)).2.symm)
    (A.shadow_preconn hx) A.shadow_sub hd he hy (A.shadow_self hx)

/-! ### Maximal overlap -/

lemma Mate.in_dom (h : A.Mate B x z) : x ∈ A.dom B :=
  ⟨_, h⟩

lemma Mate.right_mem (h : A.Mate B x z) : z ∈ B.U := by
  obtain ⟨hx, _, _, hov, hs, rfl⟩ := h
  exact hov.mapsTo (hs (A.shadow_self hx))

lemma Mate.unique {w : B.M} (h : A.Mate B x z) (k : A.Mate B x w) : z = w := by
  obtain ⟨hx, _, _, hf, hs, rfl⟩ := h
  obtain ⟨_, _, _, hg, ht, rfl⟩ := k
  exact hf.rigid hg hx hs ht

lemma mate_send (hx : x ∈ A.dom B) : A.Mate B x (A.send B x) := by
  rw [send, dite_eq_left hx]
  exact hx.choose_spec

lemma Mate.value (h : A.Mate B x z) : A.send B x = z :=
  (mate_send h.in_dom).unique h

lemma Overlap.mate (h : A.Overlap B D f) (hx : x ∈ A.U) (hs : A.shadow x ⊆ D) :
    A.Mate B x (f x) :=
  ⟨hx, D, f, h, hs, rfl⟩

lemma Overlap.near (h : A.Overlap B D f) (hx : x ∈ A.U) (hs : A.shadow x ⊆ D) :
    ∀ᶠ y in 𝓝 x, A.Mate B y (f y) := by
  filter_upwards [A.open_U.mem_nhds hx, A.shadow_upper hx h.isOpen hs] with y hy hsub
  exact h.mate hy hsub

lemma dom_open (A B : Model ι) : IsOpen (A.dom B) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨_, hx, _, _, h, hs, _⟩
  exact (h.near hx hs).mono fun _ hy => hy.in_dom

/-- The largest overlap whose domain contains all shadows of its points. -/
lemma overlap (A B : Model ι) : A.Overlap B (A.dom B) (A.send B) := by
  apply Overlap.patch (A.dom_open B)
  rintro x ⟨_, hx, D, f, h, hs, _⟩
  exact ⟨D, f, hs (A.shadow_self hx), h, (h.near hx hs).mono fun _ hy => hy.value⟩

lemma dom_shadow (hx : x ∈ A.dom B) : A.shadow x ⊆ A.dom B := by
  obtain ⟨_, _, _, _, h, hs, _⟩ := hx
  intro y hy
  exact (h.mate (A.shadow_sub hy) ((A.shadow_mono hy).trans hs)).in_dom

lemma dom_beam (hx : x ∈ A.dom B) : A.beam x ⊆ A.dom B :=
  A.beam_shadow.trans (dom_shadow hx)

lemma mate_refl (A : Model ι) (x : A.M) (hx : x ∈ A.U) : A.Mate A x x :=
  A.overlap_id.mate hx A.shadow_sub

lemma Mate.eq_of_self (h : A.Mate A x y) : y = x :=
  h.unique (A.mate_refl x h.1)

lemma rev_mate : A.rev.Mate B.rev x z ↔ A.Mate B x z := by
  constructor
  · rintro ⟨hx, D, f, h, hs, e⟩
    rw [A.shadow_rev] at hs
    exact ⟨hx, D, f, rev_overlap.mp h, hs, e⟩
  · rintro ⟨hx, D, f, h, hs, e⟩
    rw [← A.shadow_rev] at hs
    exact ⟨hx, D, f, rev_overlap.mpr h, hs, e⟩

lemma rev_dom (A B : Model ι) : A.rev.dom B.rev = A.dom B :=
  Set.ext fun _ => exists_congr fun _ => rev_mate

lemma Mate.after (h : A.Mate B x z) (ha : x ∈ A.after) : z ∈ B.after := by
  obtain ⟨_, ⟨a, ha, rfl⟩, hax⟩ := ha
  have hy : A.σ a ∈ A.beam x := ⟨A.after_surface (A.on_surface ha), hax⟩
  have sub := dom_beam h.in_dom
  have ht := (A.overlap B).map_causal ((A.beam_causal hy).mono sub)
  rw [(A.overlap B).agree ha (sub hy), h.value] at ht
  exact ⟨_, B.on_surface ((A.overlap B).marking a ha (sub hy)).1, ht⟩

lemma Mate.maps_beam (h : A.Mate B x z) (hy : y ∈ A.beam x) {w : B.M}
    (k : A.Mate B y w) : w ∈ B.beam z := by
  refine ⟨k.after hy.1, ?_⟩
  rw [← h.value, ← k.value]
  exact (A.overlap B).map_causal ((A.beam_causal hy).mono (dom_beam h.in_dom))

lemma Mate.maps_shadow (h : A.Mate B x z) : MapsTo (A.send B) (A.shadow x) (B.shadow z) := by
  intro y hy
  have k := mate_send (dom_shadow h.in_dom hy)
  rw [A.shadow_union] at hy
  rw [B.shadow_union]
  rcases hy with hy | hy
  · exact Or.inl (h.maps_beam hy k)
  · exact Or.inr ((rev_mate.mpr h).maps_beam hy (rev_mate.mpr k))

lemma Mate.trans {C : Model ι} {w : C.M} (h : A.Mate B x z) (k : B.Mate C z w) :
    A.Mate C x w := by
  refine ⟨h.1, _, _, (A.overlap B).compose (B.overlap C), ?_, ?_⟩
  · exact fun _ hy => ⟨dom_shadow h.in_dom hy, dom_shadow k.in_dom (h.maps_shadow hy)⟩
  · rw [Function.comp_apply, h.value, k.value]

/-- Markings locally match. This is the only common-data hypothesis. -/
def Match (A B : Model ι) : Prop :=
  (∀ a ∈ A.labels, a ∈ B.labels → A.σ a ∈ A.dom B) ∧
  (∀ a ∈ B.labels, a ∈ A.labels → B.σ a ∈ B.dom A)

lemma Match.symm (h : A.Match B) : B.Match A := And.symm h

lemma Match.rev (h : A.Match B) : A.rev.Match B.rev := by
  unfold Match
  rw [A.rev_dom, B.rev_dom]
  exact h

lemma Match.agree (h : A.Match B) {a} (ha : a ∈ A.labels) (hb : a ∈ B.labels) :
    A.send B (A.σ a) = B.σ a :=
  (A.overlap B).agree ha (h.1 a ha hb)

lemma Match.mate (h : A.Match B) {a} (ha : a ∈ A.labels) (hb : a ∈ B.labels) :
    A.Mate B (A.σ a) (B.σ a) := by
  rw [← h.agree ha hb]
  exact mate_send (h.1 a ha hb)

lemma Overlap.surface (h : A.Overlap B D f) {a} (ha : a ∈ A.labels) (hd : A.σ a ∈ D) :
    A.σ a ∈ A.dom B := by
  refine (h.mate (A.mem ha) ?_).in_dom
  rw [A.shadow_surface (A.on_surface ha)]
  exact singleton_subset_iff.mpr hd

lemma match_self (A : Model ι) : A.Match A := by
  have h a (ha : a ∈ A.labels) (_ : a ∈ A.labels) := (A.mate_refl _ (A.mem ha)).in_dom
  exact ⟨h, h⟩

end Model

namespace Model

variable (A : Model ι) [PathTheory] [LimitAPI] [GeoAPI]

/-! ### Footprints

We need to control which labels are matched along the boundary of
the overlap, since a model can be over only part of a data set.
The footprint on the surface is lower semicontinuous, and locally
confined to a compact set of labels.
-/

variable {x : A.M}

lemma label_near {a} (ha : a ∈ A.labels) {O} (ho : O ∈ 𝓝 a) :
    ∃ W : Set A.M, IsOpen W ∧ A.σ a ∈ W ∧
      ∀ b ∈ A.labels, A.σ b ∈ W → b ∈ O := by
  have h : (Subtype.val : A.labels → ι) ⁻¹' O ∈ 𝓝 ⟨a, ha⟩ :=
    continuous_subtype_val.continuousAt ho
  rw [A.markEmb.nhds_eq_comap] at h
  obtain ⟨T, ht, sub⟩ := mem_comap.mp h
  obtain ⟨W, hw, ow, aw⟩ := mem_nhds_iff.mp ht
  exact ⟨W, ow, aw, fun b hb bw => @sub ⟨b, hb⟩ (hw bw)⟩

private def foot (x : A.M) : Set ι :=
  {a ∈ A.labels | A.σ a ∈ A.shadow x}

private lemma foot_bound (hx : x ∈ A.U) :
    ∃ K ⊆ A.labels, IsCompact K ∧ ∀ᶠ y in 𝓝 x, A.foot y ⊆ K := by
  obtain ⟨S, hc, hs, hu⟩ := exists_compact_subset A.open_U hx
  let T := A.g.past A.U S ∪ A.g.future A.U S
  have ct : IsCompact ((A.labels.domRestrict A.σ) ⁻¹' T) := by
    rw [A.markEmb.isCompact_iff, image_preimage_eq_inter_range, range_domRestrict]
    unfold T
    rw [union_inter_distrib_right]
    exact (A.cauchy.isCompact_past_inter A.good A.open_U hc hu).union
      (A.cauchy.isCompact_future_inter A.good A.open_U hc hu)
  refine ⟨_, ?_, ct.image continuous_subtype_val, ?_⟩
  · rintro _ ⟨b, _, rfl⟩
    exact b.2
  · filter_upwards [mem_interior_iff_mem_nhds.mp hs] with y hy a ha
    refine ⟨⟨a, ha.1⟩, ?_, rfl⟩
    rcases ha.2 with h | h
    · exact Or.inl ⟨y, hy, h.2⟩
    · exact Or.inr ⟨y, hy, h.2⟩

private lemma foot_surface {a} (ha : a ∈ A.labels) {O} (ho : O ∈ 𝓝 a) :
    ∀ᶠ y in 𝓝 (A.σ a), (A.foot y ∩ O).Nonempty := by
  obtain ⟨W, ow, aw, sub⟩ := A.label_near ha ho
  have hs : A.shadow (A.σ a) ⊆ W := by
    rw [A.shadow_surface (A.on_surface ha)]
    exact singleton_subset_iff.mpr aw
  have hx := A.mem ha
  filter_upwards [A.open_U.mem_nhds hx, A.shadow_upper hx ow hs] with y hy hw
  obtain ⟨b, hb, h⟩ := A.shadow_hits_surface hy
  exact ⟨b, ⟨hb, h⟩, sub b hb (hw h)⟩

private lemma foot_lower [PushAPI] {a} (ha : a ∈ A.labels)
    (h : A.g.Causal A.U (A.σ a) x) {O} (ho : O ∈ 𝓝 a) :
    ∀ᶠ y in 𝓝 x, (A.foot y ∩ O).Nonempty := by
  rcases eq_or_ne x (A.σ a) with rfl | hne
  · exact A.foot_surface ha ho

  -- Slightly along a causal curve connecting a to x we
  -- are strictly after the surface; now perturb timelike.
  obtain ⟨W, sub, ow, aw⟩ := mem_nhds_iff.mp (A.foot_surface ha ho)
  obtain ⟨s, conn, path, between⟩ := tether h
  have later z (hz : z ∈ s) (ne : z ≠ A.σ a) : z ∈ A.later :=
    (A.surface_or_later ⟨_, A.on_surface ha, (between z hz).1⟩).resolve_left
      (fun hh => ne (A.cauchy.acausal.eq (A.on_surface ha) hh (between z hz).1).symm)
  have cover : s ⊆ W ∪ A.later := by
    intro z hz
    rcases eq_or_ne z (A.σ a) with rfl | hn
    · exact Or.inl aw
    exact Or.inr (later z hz hn)
  obtain ⟨z, hz, zw⟩ := conn _ _ ow A.open_later cover ⟨_, path.left_mem, aw⟩
    ⟨_, path.right_mem, later _ path.right_mem hne⟩
  obtain ⟨w, hw, ww, wl⟩ :=
    ((A.good.frequent_chron (A.open_U.mem_nhds (A.later_sub zw.2))).2.and_eventually
      ((ow.inter A.open_later).eventually_mem zw)).exists

  -- Thus near the label a we have a label in w's footprint,
  -- hence also in the footprint of every nearby y.
  obtain ⟨b, ⟨hb, hb'⟩, bo⟩ := sub ww
  rw [A.shadow_after (A.after_of_later wl)] at hb'
  have wx := (A.regular.of_le (by decide)).pushUp.left hw (between z hz).2
  filter_upwards [wx.eventually_right A.good A.open_U] with y wy
  exact ⟨b, ⟨hb, A.beam_shadow (A.beam_mono (wy.causal A.good) hb')⟩, bo⟩

variable {A} {B : Model ι}

private lemma Mate.foot {y} (h : A.Mate B x y) :
    A.foot x ⊆ B.foot y := by
  rintro a ⟨ha, hx⟩
  have hd := dom_shadow h.in_dom hx
  refine ⟨((A.overlap B).marking a ha hd).1, ?_⟩
  rw [← (A.overlap B).agree ha hd]
  exact h.maps_shadow hx

/-- If a pair is a limit of mates, the surface footprint on the first side
can only include labels present on the second side. -/
private lemma surface_cover [PushAPI] [T2Space ι] (hd : A.Match B) {p : A.M} {q : B.M}
    (hq : q ∈ B.U)
    (h : ∃ᶠ x : A.M × B.M in 𝓝 (p, q), A.Mate B x.1 x.2) :
    A.surface ∩ A.beam p ⊆ A.dom B := by
  obtain ⟨K, sub, hc, bound⟩ := B.foot_bound hq
  rintro _ ⟨⟨a, ha, rfl⟩, hap⟩
  apply hd.1 a ha
  apply sub
  by_contra hn
  have ev : ∀ᶠ x : A.M × B.M in 𝓝 (p, q),
      (A.foot x.1 ∩ Kᶜ).Nonempty ∧ B.foot x.2 ⊆ K :=
    (continuous_fst.continuousAt.eventually (p := fun x => (A.foot x ∩ Kᶜ).Nonempty)
      (A.foot_lower ha hap.2 (hc.isClosed.isOpen_compl.mem_nhds hn))).and
      (continuous_snd.continuousAt.eventually (p := fun y => B.foot y ⊆ K) bound)
  obtain ⟨x, hx, ⟨b, hb, hbk⟩, sub⟩ := (h.and_eventually ev).exists
  exact hbk (sub (hx.foot hb))

end Model

end Overlap

/-!
## Closed graph of the maximal overlap

Compare [V, §A6.5]. Given two classical developments of the same data,
their maximal overlap has closed graph; then the overlap is symmetric.
These facts will permit Hausdorff gluing. In fact we prove them
also for markings with partial label sets, which will be useful
for the case of developing a restriction of Cauchy data.

Suppose a pair is a limit of mates but itself unmatched (say, on
the future side). By going to an earliest omission, we have a
`FirstMiss`: overlap up to some point x (not including x itself)
while staying in a compact set on the other side. (That x cannot
already be on the marked surface follows from footprint control
above.) We rule this out:

* Timelike exponential continuation yields a C³⁰ extension
  of the overlap across x; we don't yet know it's isometric beyond.
* Adjust x slightly to get a C³⁰ spacelike support from inside
  the overlap, still at a `FirstMiss`.
* Apply local geometric uniqueness on that support, enlarging
  the overlap (`Maximal.extend`), contradiction.

In contrast to a domain-of-dependence PDE argument we use here only
local uniqueness of spacetime germs from spacelike data.
-/

section Closed
open scoped _root_.Matrix

/-! ### Making a strict support -/

variable {m n : ℕ} {k : ℕ∞ω}

lemma exists_cdAt_zero_jac {M : Mfd m} {x : M}
    (hx : CdAt M M k id x) (hk : 1 ≤ k) (A : Mat n m) :
    ∃ f : M → V n, CdAt M (flat n) k f x ∧ f x = 0 ∧ jac M (flat n) f x = A := by
  let e := M.chart x
  let L := matCL n m A
  let g (y : V m) := L y - L (e x)
  have hg : CdAt (flat m) (flat n) k g (e x) :=
    cdAt_flat_iff.mpr (L.contDiff.contDiffAt.sub contDiffAt_const)
  have dg : HasFDerivAt g L (e x) := L.hasFDerivAt.sub_const _
  have he := cdAt_chart hx (M.mem x)
  refine ⟨g ∘ e, hg.comp x he, sub_self _, ?_⟩
  rw [jac_comp _ (hg.of_le hk) (he.of_le hk), jac_chart, Matrix.mul_one,
    jac_flat, dg.fderiv]
  exact (matCL n m).symm_apply_apply A

/-- Piece of graph over a level function. If (A, d') is invertible,
use (f, d) as coordinates, f realizing the missing differentials A. -/
lemma submersion_graph {M : Mfd (m + n)} {N : Mfd n} {d : M → N} {x : M}
    (hd : CdAt M N k d x) (hk : 1 ≤ k) (hx : CdAt M M k id x)
    {A : Mat m (m + n)} (hA : (vstack A (jac M N d x)).det ≠ 0)
    {b : V m → N} (hb : CdAt (flat m) N k b 0) (hb0 : b 0 = d x) :
    ∃ g : V m → M, CdAt (flat m) M k g 0 ∧ g 0 = x ∧ d ∘ g =ᶠ[𝓝 0] b ∧
      A * jac (flat m) M g 0 = 1 := by
  obtain ⟨f, hf, hf0, rfl⟩ := exists_cdAt_zero_jac hx hk A
  rw [← jac_prodMk (hf.of_le hk) (hd.of_le hk)] at hA
  obtain ⟨e, he, eq, hinv⟩ := (hf.prodMk hd).local_inverse' hk hA
  have heval (z : M) : (f z, d z) = e z := congrFun eq z
  let s (z : V m) := (z, b z)
  have hs : CdAt (flat m) ((flat m) ×ᵐ N) k s 0 :=
    (reg_flat 0).prodMk hb
  have hs0 : s 0 = e x := (Prod.ext hf0.symm hb0).trans (heval x)
  let g := e.symm ∘ s
  have hg0 : g 0 = x := by rw [show g 0 = e.symm (s 0) from rfl, hs0, e.left_inv he]
  rw [heval, ← hs0] at hinv
  have hg : CdAt (flat m) M k g 0 := hinv.comp (M := flat m) (N := flat m ×ᵐ N) (f := s) 0 hs
  have mem : s 0 ∈ e.target := hs0.symm ▸ e.map_source he
  have both : ∀ᶠ z in 𝓝 (0 : V m), (f (g z), d (g z)) = s z := by
    filter_upwards [hs.continuousAt (e.open_target.mem_nhds mem)] with z hz
    exact (heval _).trans (e.right_inv hz)
  have hi : f ∘ g =ᶠ[𝓝 0] id := both.mono fun _ h => congrArg Prod.fst h
  refine ⟨g, hg, hg0, both.mono (fun _ h => congrArg Prod.snd h), ?_⟩
  have hf' : CdAt M (flat m) 1 f (g 0) := hg0.symm ▸ hf.of_le hk
  simpa only [hg0] using jac_left_inv (hg.of_le hk) hf' hi

/-- Completing a nonzero row p to a nonsingular matrix.
Take all coordinate rows except one where p has a nonzero component. -/
lemma complement {p : Mat 1 (m+1)} (hp : p 0 ≠ 0) :
    ∃ A : Mat m (m+1), (vstack A p).det ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
  let A := (1 : Mat (m+1) (m+1)).submatrix i.succAbove id
  refine ⟨A, fun h => ?_⟩
  obtain ⟨v, hv, eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [vstack_mulVec, EmbeddingLike.map_eq_zero_iff] at eq
  have tail (k : Fin m) : v (i.succAbove k) = 0 := by
    have : (A *ᵥ v) k = 0 := congrFun (congrArg Prod.fst eq) k
    change ((1 : Mat (m+1) (m+1)) *ᵥ v) (i.succAbove k) = 0 at this
    rwa [Matrix.one_mulVec] at this
  have dot : ∑ j, p 0 j * v j = 0 := congrFun (congrArg Prod.snd eq) 0
  rw [Fin.sum_univ_succAbove _ i] at dot
  simp only [tail, mul_zero, Finset.sum_const_zero, add_zero] at dot
  have zero := (mul_eq_zero.mp dot).resolve_left hi
  apply hv
  exact funext (Fin.succAboveCases i zero tail)

/-- At a point where a function is temporal, one can run a spacelike
patch strictly under the level, touching it just at that point. -/
lemma dipped {M : Mfd 4} {g : Lor M} {d : M → ℝ} {x : M}
    (hk : 1 ≤ k) (hg : (g.cone x).Good) (hx : CdAt M M k id x)
    (hd : CdAt M line k d x)
    (ht : (g.cone x).temporal (jac M line d x 0)) :
    ∃ f : V 3 → M, CdAt (flat 3) M k f 0 ∧ f 0 = x ∧
      (g.first (flat 3) f 0).PosDef ∧ ∀ᶠ y in 𝓝 (0 : V 3), y ≠ 0 → d (f y) < d x := by
  let b (y : V 3) := d x - ∑ i, (y i)^2
  have hb : CdAt (flat 3) line k b 0 := by
    apply (cdAt_iff_contDiffAt (flat 3) line).mpr
    exact (contDiff_const.sub (ContDiff.sum fun i _ => (contDiff_apply ..).pow 2)).contDiffAt
  have hb0 : b 0 = d x := by simp [b]
  have hi (y) (hy : y ≠ 0) : b y < d x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact sub_lt_self _ (Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩)
  obtain ⟨A, hA⟩ := complement (hg.temporal_ne_zero ht)
  obtain ⟨f, hf, hf0, hfb, hj⟩ := submersion_graph hd hk hx hA hb hb0
  have lt : ∀ᶠ y in 𝓝 (0 : V 3), y ≠ 0 → d (f y) < d x :=
    hfb.mono fun y h hy => lt_of_eq_of_lt h (hi y hy)
  have hmax : IsLocalMax (d ∘ f) 0 := by
    filter_upwards [lt] with y hi'
    rcases eq_or_ne y 0 with rfl | hy
    · exact le_rfl
    · change d (f y) ≤ d (f 0)
      rw [hf0]
      exact le_of_lt (hi' hy)
  let J := jac (flat 3) M f 0
  have ker : jac M line d x * J = 0 := by
    have hd' : CdAt M line 1 d (f 0) := hf0.symm ▸ hd.of_le hk
    rw [← hf0, ← jac_comp _ hd' (hf.of_le hk), jac_eq_fderiv,
      hmax.fderiv_eq_zero, map_zero]
  refine ⟨f, hf, hf0, ?_, lt⟩
  change (pull (g.cone (f 0)).g J).PosDef
  rw [hf0, posDef_iff_bil]
  refine ⟨hg.isSymm.pull _, ?_⟩
  intro v hv
  rw [bil_pull]
  apply hg.temporal_spacelikeKer ht
  · change (jac M line d x *ᵥ (J *ᵥ v)) 0 = 0
    rw [Matrix.mulVec_mulVec, ker, Matrix.zero_mulVec]
    rfl
  · intro eq
    apply hv
    rw [← Matrix.one_mulVec v, ← hj, ← Matrix.mulVec_mulVec, eq, Matrix.mulVec_zero]

namespace Model

variable {ι : Type} [TopologicalSpace ι]

/-- First omitted point in causal order, on the future side. -/
public structure FirstMiss (A : Model ι) (D : Set A.M) (x : A.M) : Prop where
  later : x ∈ A.later
  miss : x ∉ D
  minimal : ∀ y ∈ A.beam x, y ≠ x → y ∈ D

theorem minimal_ofCompact {X : Type*} [TopologicalSpace X] [T2Space X]
    {s : Set X} (hne : s.Nonempty)
    {r : X → X → Prop} (hc : ∀ y ∈ s, IsCompact {x ∈ s | r x y})
    (hr : ∀ x ∈ s, r x x) (ht : ∀ {x y z}, r x y → r y z → r x z) :
    ∃ x ∈ s, ∀ y ∈ s, r y x → r x y := by
  have : Nonempty s := hne.to_subtype
  suffices ∃ x : s, ∀ y : s, r y x → r x y by
    obtain ⟨x, hx⟩ := this
    exact ⟨x, x.2, fun y hy => hx ⟨y, hy⟩⟩
  refine exists_maximal_of_nonempty_chains_bounded ?_ (fun h k => ht k h)
  intro c hchain hn
  have : Nonempty c := hn.to_subtype
  let t (y : c) := {x ∈ s | r x y.1}
  have hc' (y : c) : IsCompact (t y) := hc _ y.1.2
  have mono {y z : c} (h : r y.1 z.1) : t y ⊆ t z :=
    fun _ ha => ⟨ha.1, ht ha.2 h⟩
  have hd : Directed (· ⊇ ·) t := by
    intro y z
    obtain rfl | hne := eq_or_ne y z
    · exact ⟨y, Subset.rfl, Subset.rfl⟩
    rcases hchain y.2 z.2 (hne ∘ Subtype.ext) with h | h
    · exact ⟨z, mono h, Subset.rfl⟩
    · exact ⟨y, Subset.rfl, mono h⟩
  have ht' (y : c) : (t y).Nonempty := ⟨_, y.1.2, hr _ y.1.2⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t hd ht' hc' (fun y => (hc' y).isClosed)
  rw [mem_iInter] at hx
  exact ⟨⟨x, (hx (Classical.arbitrary c)).1⟩, fun y hy => (hx ⟨y, hy⟩).2⟩

variable [PathTheory] [LimitAPI] {A : Model ι} {D : Set A.M} {x : A.M}

public lemma exists_firstMiss (ho : IsOpen D) {p : A.M}
    (hd : A.surface ∩ A.beam p ⊆ D)
    (hp : p ∈ A.after) (hn : p ∉ D) :
    ∃ r ∈ A.beam p, A.FirstMiss D r := by
  let S := A.beam p \ D
  have ne : S.Nonempty := ⟨p, A.beam_self hp, hn⟩
  have hc (y) (hy : y ∈ S) : IsCompact {x ∈ S | A.g.Causal A.U x y} := by
    have : {x ∈ S | A.g.Causal A.U x y} = A.beam y \ D :=
      Set.ext fun _ => ⟨fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩,
        fun h => ⟨⟨A.beam_mono hy.1.2 h.1, h.2⟩, h.1.2⟩⟩
    rw [this]
    exact (A.beam_compact hy.1.2.left_mem).diff ho
  obtain ⟨r, ⟨hr, hrn⟩, hrmin⟩ := minimal_ofCompact ne hc
    (fun _ h => .refl h.1.2.left_mem) fun h => h.trans
  refine ⟨r, hr, ?_, hrn, ?_⟩
  · exact (A.surface_or_later hr.1).resolve_left (fun h => hrn (hd ⟨h, hr⟩))
  · intro y hy hyne
    by_contra hyN
    exact hyne (A.gh.strong.antisymm hy.2 (hrmin y ⟨A.beam_mono hr.2 hy, hyN⟩ hy.2))

variable [GeoAPI]

/-- Perturb a minimal omission x slightly, to get an omission z still
minimal and further admitting strict spacelike support from inside D.

Take q slightly later than x. Thanks to compactness, any omission
in q's beam must be near x. Thus each is causally before q already
in a fixed normal neighborhood, and we can take z maximizing a
smooth squared separation to q. The separation-level hypersurface
through z gives the desired support; for strictness we dip it a bit
to the past except at z.
-/
lemma FirstMiss.support [NormalAPI] (hx : A.FirstMiss D x) (ho : IsOpen D)
    {S : Set A.M} (hs : S ∈ 𝓝 x) :
    ∃ z ∈ S, A.FirstMiss D z ∧
      ∃ f : V 3 → A.M, CdAt (flat 3) A.M 30 f 0 ∧ f 0 = z ∧
        (A.g.first (flat 3) f 0).PosDef ∧ ∀ᶠ y in 𝓝 (0 : V 3), y ≠ 0 → f y ∈ D := by
  have hxu := A.later_sub hx.later
  obtain ⟨W, hn, xw, sub⟩ :=
    A.reg2.exists_normal hxu (inter_mem hs (A.open_later.mem_nhds hx.later))
  have wu : W ⊆ A.U := sub.trans inter_subset_left
  have wl : W ⊆ A.later := fun _ h => (sub h).2.2
  obtain ⟨T, ht, convex⟩ := A.gh.strong hxu W (hn.isOpen.mem_nhds xw)
  have restrict {a b} (ha : a ∈ T) (hb : b ∈ T) (h : A.g.Causal A.U a b) :
      A.g.Causal W a b :=
    h.restrict (convex ha hb)

  -- Take q slightly later. Its entire beam outside D stays nearby.
  have near : A.beam x ⊆ D ∪ interior T := by
    intro y hy
    rcases eq_or_ne y x with rfl | hne
    · exact Or.inr (mem_interior_iff_mem_nhds.mpr ht)
    exact Or.inl (hx.minimal y hy hne)
  obtain ⟨q, ⟨hq, bound⟩, qt⟩ :=
    ((hn.toGoodOn.frequent_chron (hn.isOpen.mem_nhds xw)).1.and_eventually
      (A.beam_upper hxu (ho.union isOpen_interior) near)).and_eventually
      (show ∀ᶠ y in 𝓝 x, y ∈ T from ht) |>.exists
  let K := A.beam q \ D
  have qw := hq.right_mem
  have cx := hq.causal hn.toGoodOn
  have xk : x ∈ K := ⟨⟨A.after_of_later hx.later, cx.mono wu⟩, hx.miss⟩
  have kt : K ⊆ T :=
    fun _ h => interior_subset ((bound h.1).resolve_left h.2)
  have kc {y} (hy : y ∈ K) := restrict (kt hy) qt hy.1.2

  -- Maximize timelike squared separation within K.
  let d y := A.g.world W y q
  have cd : ContinuousOn d K :=
    fun y hy => (hn.world_cdAt (kc hy).left_mem qw).continuousAt.continuousWithinAt
  obtain ⟨z, zk, hm⟩ :=
    ((A.beam_compact (wu qw)).diff ho).exists_isMinOn ⟨x, xk⟩ cd
  have zw := (kc zk).left_mem
  have cz : A.g.Chron W z q :=
    (hn.world_neg_iff (kc zk)).mp
      (lt_of_le_of_lt (hm xk) ((hn.world_neg_iff cx).mpr hq))
  refine ⟨z, (sub zw).2.1, ⟨wl zw, zk.2, ?_⟩, ?_⟩
  · intro y hy hne
    by_contra miss
    have yk : y ∈ K := ⟨A.beam_mono zk.1.2 hy, miss⟩
    exact (hn.world_strict (restrict (kt yk) (kt zk) hy.2) cz hne).not_ge (hm yk)

  -- Locally, separation cannot be increased except inside D.
  have inside : ∀ᶠ y in 𝓝 z, d y < d z → y ∈ D := by
    filter_upwards [cz.eventually_left hn.toGoodOn hn.isOpen] with y hy h
    by_contra miss
    exact h.not_ge (hm ⟨⟨A.after_of_later (wl hy.left_mem),
      (hy.causal hn.toGoodOn).mono wu⟩, miss⟩)
  have rw := A.regular.mono hn.isOpen wu
  have hd : CdAt A.M line 30 d z :=
    hn.world_smooth (rw.of_le (by decide)) (by decide) (by decide) zw qw
  obtain ⟨f, hf, e, pos, hf'⟩ := dipped (by decide) (rw.good _ zw)
    ((rw.regAt zw).of_le (by decide)) hd (hn.world_temporal cz).pos
  refine ⟨f, hf, e, pos, ?_⟩
  have t : Tendsto f (𝓝 0) (𝓝 z) := e ▸ hf.continuousAt
  exact ((t.eventually inside).and hf').mono fun _ h hne => h.1 (h.2 hne)

/-! ### Exponential continuation -/

variable {B : Model ι}

/-- The maximal identification sends a geodesic segment to the corresponding
geodesic segment. For segments going away from the marked surface, only the
last point has to be known in the domain. -/
public lemma transfer {p : Tangent A.M} {t : ℝ} (hp : A.g.IsCausal p)
    (ht : A.g.Lives A.U p t)
    (start : (0 ≤ t ∧ p.base ∈ A.after) ∨
      (t ≤ 0 ∧ p.base ∈ A.g.past A.U A.surface))
    (last : A.g.pos A.U p t ∈ A.dom B) :
    A.send B (A.g.pos A.U p t) =
      B.g.pos B.U (tangentMap A.M B.M (A.send B) p) t := by
  have sub : A.g.Lives (A.dom B) p t := by
    apply ht.restrict A.reg2
    intro s hs
    have l := ht.of_mem hs
    apply dom_shadow last
    rcases start with ⟨t0,h⟩ | ⟨t0,h⟩
    · rw [uIcc_of_le t0] at hs
      exact Or.inl ⟨(l.causal A.reg2 hp hs.1).mem_future h,
        A.reg2.causal_pos hp l ht hs.2⟩
    · rw [uIcc_of_ge t0] at hs
      exact Or.inr ⟨(l.causal_past A.reg2 hp hs.2).mem_past h,
        A.reg2.causal_pos hp ht l hs.1⟩
  rw [sub.pos_mono A.reg2 (A.dom_sub B)]
  exact ((A.overlap B).toLocalIso.of_le (by decide)).map_pos
    (A.reg2.mono (A.dom_open B) (A.dom_sub B)) B.reg2 sub

variable [NormalAPI]

/-- Suppose x is a minimal omission by the overlap. If strictly earlier
points on the future side map into a compact set, then the overlap map
has a C³⁰ extension around x.

Write x as the endpoint of a very short timelike geodesic from a.
Earlier points on that geodesic stay in the domain. Thus the geodesic
in the other model stays in a compact set. By non-imprisonment
it continues through the endpoint. Transfer via exp_a now defines
a local extension. This agrees with the overlap wherever defined
near x, by geodesic uniqueness.
-/
lemma FirstMiss.expansion (hx : A.FirstMiss (A.dom B) x) {K : Set B.M}
    (hc : IsCompact K) (hs : K ⊆ B.U)
    (h : ∀ y ∈ A.later, A.g.Chron A.U y x → A.send B y ∈ K) :
    ∃ F, CdAt A.M B.M 30 F x ∧ F x ∈ B.U ∧
      ∀ᶠ y in 𝓝 x, y ∈ A.dom B → A.send B y = F y := by
  have xu := A.later_sub hx.later
  obtain ⟨W, hn, xw, sub⟩ := A.reg2.exists_normal xu (A.open_later.mem_nhds hx.later)
  have wu := sub.trans inter_subset_left
  have wl := sub.trans inter_subset_right
  obtain ⟨a, ha⟩ := (hn.toGoodOn.frequent_chron (hn.isOpen.mem_nhds xw)).2.exists
  have aw := ha.left_mem
  let v y := A.g.log W a y
  let T := tangentMap A.M B.M (A.send B)

  -- Each radial timelike vector evolves to its endpoint at unit time.
  have causal {y} (hy : A.g.Chron W a y) : A.g.IsCausal (v y) :=
    (hn.causal_iff aw hy.right_mem).mp (hy.causal hn.toGoodOn)
  have start y : (v y).base ∈ A.after := by
    rw [show (v y).base = a from log_base ..]
    exact A.after_of_later (wl aw)
  have last {y} (hy : y ∈ W) : A.g.pos A.U (v y) 1 = y :=
    ((hn.lives_log aw hy).pos_mono A.reg2 wu).trans (hn.exp_log aw hy)

  -- Earlier points on the segment to x are in the overlap.
  have inside {y} (hy : y ∈ A.later) (k : A.g.Chron A.U y x) :
      y ∈ A.dom B := by
    apply hx.minimal y ⟨A.after_of_later hy, k.causal A.good⟩
    rintro rfl
    obtain ⟨z, hne, i, j⟩ := k.exists_right_ne A.good
    exact hne (A.gh.strong.antisymm (j.causal A.good) (i.causal A.good))
  have base : (v x).base ∈ A.dom B := by
    rw [show (v x).base = a from log_base ..]
    exact inside (wl aw) (ha.mono wu)

  -- Hence the mapped geodesic too continues through unit time.
  have ov := A.overlap B
  have lives : B.g.Lives B.U (T (v x)) 1 := by
    have cb : B.g.IsCausal (T (v x)) :=
      (ov.toLocalIso.causal_iff base).mpr (causal ha)
    apply B.gh.strong.lives_of_compact B.reg2 (ov.mapsTo base) cb hc hs zero_le_one
    intro t ht t1 _
    have one := hn.lives_log aw xw
    have wt := one.of_mem (mem_uIcc.mpr (.inl ⟨ht.le, t1.le⟩))
    have tl : A.g.pos A.U (v x) t ∈ A.later :=
      (wt.pos_mono A.reg2 wu).symm ▸ wl wt.pos_mem
    have tx := A.reg2.chron_pos ((hn.chron_iff aw xw).mp ha) (wt.mono wu) (one.mono wu) t1
    rw [last xw] at tx
    exact (transfer (causal ha) (wt.mono wu) (.inl ⟨ht.le, start x⟩) (inside tl tx)) ▸
      h _ tl tx

  refine ⟨B.g.exp B.U ∘ T ∘ v, ?_, lives.pos_mem, ?_⟩
  · have cv : CdAt A.M (A.M.TM A.regular.reg₂) 30 v x :=
      (hn.cdAt_log_of_regular ((A.regular.mono hn.isOpen wu).of_le (by decide))
        (by decide) (by decide) aw xw).comp x
          (cdAt_const.prodMk ((A.regular.regAt xu).of_le (by decide)))
    have ct : CdAt (A.M.TM A.regular.reg₂) (B.M.TM B.regular.reg₂) 30 T (v x) :=
      ((ov.cdAt base).of_le (by decide)).tangentMap _ _
    exact (lives.cdAt_exp (B.regular.of_le (by decide)) (by decide) (by decide)).comp x
      (ct.comp x cv)
  · filter_upwards [ha.eventually_right hn.toGoodOn hn.isOpen] with y hy hd
    have e := transfer (causal hy) ((hn.lives_log aw hy.right_mem).mono wu)
      (.inl ⟨zero_le_one, start y⟩) (B := B)
    rw [last hy.right_mem] at e
    exact e hd

variable [SurfaceAPI] [PDE.LocalUnq]

lemma no_trap (hx : A.FirstMiss (A.dom B) x) {K : Set B.M}
    (hc : IsCompact K) (hs : K ⊆ B.U)
    (h : ∀ y ∈ A.later, A.g.Chron A.U y x → A.send B y ∈ K) :
    False := by
  obtain ⟨F, cF, fx, eq⟩ := hx.expansion hc hs h
  have xu := A.later_sub hx.later
  have cn := cd_near cF
    ((A.open_U.eventually_mem xu).mono fun _ hu => (A.regular.regAt hu).of_le (by decide))
    ((B.open_U.eventually_mem fx).mono fun _ hu => (B.regular.regAt hu).of_le (by decide))
    (by decide)
  have near := cn.and ((cF.continuousAt.eventually (B.open_U.eventually_mem fx)).and
    eq.eventually_nhds)
  obtain ⟨s, ⟨cs, fs, es⟩, miss, σ, cσ, σ0, pos, touch⟩ :=
    hx.support (A.dom_open B) near

  have ov := A.overlap B
  have past : ∀ y z, A.g.Causal A.later y z → z ∈ A.dom B → y ∈ A.dom B :=
    fun _ _ k hk => dom_beam hk ⟨A.after_of_later k.left_mem, k.mono A.later_sub⟩
  obtain ⟨E, G, se, eu, hi, agree⟩ :=
    Maximal.extend A.vac B.vac ov.toLocalIso
      A.open_later A.later_sub past miss.later
      cσ σ0 pos touch cs fs es

  -- Patch to a larger overlap.
  obtain ⟨T, sub, ho, st⟩ := mem_nhds_iff.mp (agree.and
    ((hi.isOpen.inter A.open_later).eventually_mem ⟨se, miss.later⟩))
  have te : T ⊆ E := fun _ ht => (sub ht).2.1
  have tg : A.Overlap B T G :=
    ⟨hi.restrict ho te, te.trans eu, fun _ ha ht =>
      (A.not_surface_of_later (sub ht).2.2 (A.on_surface ha)).elim⟩
  classical
  let H := (A.dom B).piecewise (A.send B) G
  have hh : A.Overlap B (A.dom B ∪ T) H := by
    apply Overlap.patch ((A.dom_open B).union ho)
    rintro y (hy | hy)
    · refine ⟨_, _, hy, ov, ?_⟩
      filter_upwards [(A.dom_open B).eventually_mem hy] with z hz
      exact ite_eq_left hz
    · refine ⟨_, _, hy, tg, ?_⟩
      filter_upwards [ho.eventually_mem hy] with z hz
      by_cases i : z ∈ A.dom B
      · exact (ite_eq_left i).trans ((sub hz).1 i)
      exact ite_eq_right i

  apply miss.miss
  apply (hh.mate (A.later_sub miss.later) _).in_dom
  rw [A.shadow_after (A.after_of_later miss.later)]
  intro y hy
  rcases eq_or_ne y s with rfl | hne
  · exact Or.inr st
  exact Or.inl (miss.minimal y hy hne)

/-! ### Closed graph -/

variable [PushAPI] [T2Space ι]

/-- A pair approximable by overlap points cannot be omitted (future case). -/
lemma dom_of_limit_after (hd : A.Match B) {p : A.M} {q : B.M}
    (hp : p ∈ A.after) (hq : q ∈ B.U)
    (h : ∃ᶠ x : A.M × B.M in 𝓝 (p, q), A.Mate B x.1 x.2) :
    p ∈ A.dom B := by
  by_contra hn
  obtain ⟨r, hr, miss⟩ := exists_firstMiss (A.dom_open B)
    (surface_cover hd hq h) hp hn
  obtain ⟨s, hs, upper⟩ := B.upper_bound_nhd hq
  refine no_trap miss (B.beam_compact hs) (fun _ hk => hk.2.left_mem) ?_
  intro y hy hyr
  have yp := (A.regular.of_le (by decide)).pushUp.left hyr hr.2
  have ev : ∀ᶠ x : A.M × B.M in 𝓝 (p, q),
      A.g.Causal A.U y x.1 ∧ B.g.Causal B.U x.2 s :=
    (continuous_fst.continuousAt.eventually
      ((yp.eventually_right A.good A.open_U).mono fun _ k => k.causal A.good)).and
      (continuous_snd.continuousAt.eventually (p := fun z => B.g.Causal B.U z s) upper)
  obtain ⟨x, hx, hyx, hxs⟩ := (h.and_eventually ev).exists
  have hy' : y ∈ A.beam x.1 := ⟨A.after_of_later hy, hyx⟩
  exact B.beam_mono hxs (hx.maps_beam hy' (mate_send (dom_beam hx.in_dom hy')))

/-- Closed graph in U × V, compare [V, §A6.5]. -/
public lemma mate_of_limit (hd : A.Match B) {p : A.M} {q : B.M}
    (hp : p ∈ A.U) (hq : q ∈ B.U)
    (h : ∃ᶠ x : A.M × B.M in 𝓝 (p, q), A.Mate B x.1 x.2) :
    A.Mate B p q := by
  have pm : p ∈ A.dom B := by
    rcases A.split hp with hp'|hp'
    · exact dom_of_limit_after hd hp' hq h
    · rw [← A.rev_dom]
      exact dom_of_limit_after hd.rev hp' hq (h.mono fun _ => rev_mate.mpr)
  have te : Tendsto (fun x : A.M × B.M => A.send B x.1) (𝓝 (p, q)) (𝓝 (A.send B p)) :=
    ((A.overlap B).continuousAt pm).tendsto.comp continuous_fst.continuousAt
  have eq : A.send B p = q :=
    tendsto_nhds_unique_of_frequently_eq te continuous_snd.continuousAt
      (h.mono fun _ hx => hx.value)
  rw [← eq]
  exact mate_send pm

/-- The maximal overlap relation is symmetric. Indeed, "transfer there
then back" is identity wherever defined by transitivity and uniqueness.
Its open domain is (by closed graph) relatively closed in the forward
domain; now use connectedness to the surface. -/
public lemma Mate.symm {z : B.M} (h : A.Mate B x z) (hd : A.Match B) : B.Mate A z x := by
  let S := A.dom B ∩ (A.send B ⁻¹' B.dom A)
  have so : IsOpen S :=
    (A.overlap B).continuousOn.isOpen_inter_preimage (A.dom_open B) (B.dom_open A)
  have back {y} (hy : y ∈ S) : B.Mate A (A.send B y) y := by
    obtain ⟨w, hw⟩ := hy.2
    have := ((mate_send hy.1).trans hw).eq_of_self
    exact this ▸ hw
  suffices A.shadow x ⊆ S by
    rw [← h.value]
    exact back (this (A.shadow_self h.1))
  apply (A.shadow_preconn h.1).subset_of_closure_inter_subset so
  · obtain ⟨a, ha, hs⟩ := A.shadow_hits_surface h.1
    have d := dom_shadow h.in_dom hs
    have hb := ((A.overlap B).marking a ha d).1
    refine ⟨_, hs, d, ?_⟩
    change A.send B (A.σ a) ∈ B.dom A
    rw [hd.agree ha hb]
    exact hd.2 a hb ha
  · rintro y ⟨hc, hy⟩
    have k := mate_send (dom_shadow h.in_dom hy)
    refine ⟨k.in_dom, (mate_of_limit hd.symm k.right_mem k.1 ?_).in_dom⟩
    have te : Tendsto (fun z => (A.send B z, z)) (𝓝 y) (𝓝 (A.send B y, y)) :=
      ((A.overlap B).continuousAt k.in_dom).prodMk_nhds tendsto_id
    exact te.frequently ((mem_closure_iff_frequently.mp hc).mono fun _ hw => back hw)

public lemma embedding (hd : A.Match B) :
    A.g.IsoEmb B.g 40 (A.dom B) B.U (A.send B) := by
  refine ⟨(A.overlap B).toLocalIso, ?_⟩
  intro x hx y hy eq
  have h := (mate_send hx).symm hd
  rw [eq] at h
  exact h.unique ((mate_send hy).symm hd)

end Model

end Closed

/-!
## Coverage of launches and maximality

Here we specialize to the marking that presents spacelike Cauchy data.
Two developments with the same data have a maximal overlap relating
all marked points, by local geometric uniqueness. Also observer
launches agree in this overlap over the whole intersection of their
life intervals (by the closed graph theorem).

Consequently we get a criterion for one development to embed into another:
for a dense set of observers, the latter has at least as long a life
interval. Indeed this ensures the overlap domain is dense; if that domain
omitted even one event on the future side then a neighborhood of a
later event would also be omitted.

We first use this for the high-curvature argument in both cases (see
`MaximalAPI`); later we will also use it for existence of MG.
-/

@[expose] public section Launch

-- Through these internal lemmas we abstract over common library contracts.

set_option linter.unusedSectionVars false

namespace Model

variable {A B : Model (V 3)}

structure Valid (A : Model (V 3)) : Prop where
  dev : A.g.DevAt 40 A.U A.σ
  full : A.labels = univ

lemma Valid.label (ha : A.Valid) (a) : a ∈ A.labels := by rw [ha.full]; trivial

lemma Valid.surface (ha : A.Valid) : A.surface = range A.σ := by
  rw [Model.surface, ha.full, image_univ]

def data (A : Model (V 3)) : Data :=
  A.g.data A.σ

variable [SurfaceAPI]

def ofDev {M : Mfd 4} {g : Lor M} {U : Set M} {σ : V 3 → M}
    (h : g.DevAt 40 U σ) : Model (V 3) where
  M := M
  g := g
  U := U
  vac := h.toVacuum
  σ := σ
  labels := univ
  cont a _ := h.embedding.continuous.continuousAt
  markEmb := h.embedding.comp IsEmbedding.subtypeVal
  determines a _ := determines_slice ((cdOn_univ.mp h.cd a).of_le (by decide)) (h.spacelike a)
  cauchy := by rw [image_univ]; exact h.cauchy

lemma valid_ofDev {M : Mfd 4} {g : Lor M} {U : Set M} {σ : V 3 → M}
    (h : g.DevAt 40 U σ) : (ofDev h).Valid :=
  ⟨h, rfl⟩

structure Slice (A : Model (V 3)) : Prop where
  isOpen : IsOpen A.labels
  cd : ∀ a ∈ A.labels, CdAt (flat 3) A.M 30 A.σ a
  pos : ∀ a ∈ A.labels, (A.g.first (flat 3) A.σ a).PosDef

lemma Valid.slice (ha : A.Valid) : A.Slice where
  isOpen := by rw [ha.full]; exact isOpen_univ
  cd a _ := (cdOn_univ.mp ha.dev.cd a).of_le (by decide)
  pos a _ := ha.dev.spacelike a

variable [PathTheory] [LimitAPI] [GeoAPI] [PDE.LocalUnq]

private lemma slice_dom (ha : A.Slice) (hb : B.Slice)
    (e : EqOn A.data B.data (A.labels ∩ B.labels))
    {a} (ha' : a ∈ A.labels) (hb' : a ∈ B.labels) :
    A.σ a ∈ A.dom B := by
  have ev := (ha.isOpen.inter hb.isOpen).eventually_mem ⟨ha', hb'⟩
  obtain ⟨E, f, hx, sub, hf, eq⟩ := local_iso A.vac B.vac
    (ha.cd a ha') (hb.cd a hb') (A.mem ha') (B.mem hb') (ha.pos a ha')
    (ev.mono fun _ h _ => Prod.ext_iff.mp (e h))

  -- Shrink the domain to ensure we agree everywhere it meets the surface.
  have h : {b ∈ B.labels | f ∘ A.σ =ᶠ[𝓝 b] B.σ} ∈ 𝓝 a :=
    (hb.isOpen.eventually_mem hb').and eq.eventually_nhds
  obtain ⟨W, ow, aw, mark⟩ := A.label_near ha' h
  have k : A.Overlap B (E ∩ W) f :=
    ⟨hf.toLocalIso.restrict (hf.isOpen.inter ow) inter_subset_left,
      inter_subset_left.trans sub, fun b hb hd => mark b hb hd.2⟩
  exact k.surface ha' ⟨hx, aw⟩

lemma match_slice (ha : A.Slice) (hb : B.Slice)
    (e : EqOn A.data B.data (A.labels ∩ B.labels)) :
    A.Match B :=
  ⟨fun _ => slice_dom ha hb e, fun _ => slice_dom hb ha (by rw [inter_comm]; exact e.symm)⟩

lemma match_data (ha : A.Valid) (hb : B.Valid) (e : A.data = B.data) : A.Match B :=
  match_slice ha.slice hb.slice fun b _ => congrFun e b

abbrev launch (A : Model (V 3)) := A.g.launch A.σ

abbrev lives (A : Model (V 3)) (l : Initial) := A.g.Lives A.U (A.launch l)

abbrev pos (A : Model (V 3)) (l : Initial) := A.g.pos A.U (A.launch l)

variable [ObserverAPI]

lemma Valid.initial (ha : A.Valid) : A.g.InitialSlice A.σ :=
  ha.dev.initialSlice_of_le (by decide)

lemma Valid.causal (ha : A.Valid) (l : Initial) : A.g.IsCausal (A.launch l) :=
  (A.good.good _ (ha.dev.mem l.1)).causal_of_time
    (ha.initial.launch_unit A.reg2 ha.dev.cauchy.subset l).1

variable {l : Initial} {t : ℝ}

private lemma pos_mate (ha : A.Valid) (hb : B.Valid) (h : A.Match B)
    (ht : A.lives l t) (hd : A.pos l t ∈ A.dom B) :
    A.Mate B (A.pos l t) (B.pos l t) := by
  have tv : tangentMap A.M B.M (A.send B) (A.launch l) = B.launch l :=
    ha.initial.map_launch
      (A.reg2.mono (A.dom_open B) (A.dom_sub B)) B.reg2
      ((A.overlap B).toLocalIso.of_le (by decide)) (h.1 _ (ha.label _) (hb.label _))
      (.of_forall fun _ => h.agree (ha.label _) (hb.label _))
  have e : A.send B (A.pos l t) = B.pos l t := by
    unfold pos
    rw [← tv]
    apply transfer (ha.causal l) ht _ hd
    have hx : (A.launch l).base ∈ A.surface := A.on_surface (ha.label _)
    rcases le_total 0 t with h | h
    · exact Or.inl ⟨h, A.after_surface hx⟩
    · exact Or.inr ⟨h, subset_past A.cauchy.subset hx⟩
  rw [← e]
  exact mate_send hd

variable [NormalAPI] [PushAPI]

/-- While both observers live they stay in the domain of identification. -/
private lemma pos_dom (ha : A.Valid) (hb : B.Valid) (h : A.Match B)
    (ht : A.lives l t) (ht' : B.lives l t) :
    A.pos l t ∈ A.dom B := by
  let S := {s | A.lives l s ∧ A.pos l s ∈ A.dom B}
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    rintro s ⟨hs, hd⟩
    exact (hs.eventually_time A.reg2).and
      ((hs.continuousAt_path A.reg2).eventually ((A.dom_open B).eventually_mem hd))
  suffices uIcc 0 t ⊆ S from (this right_mem_uIcc).2
  apply isPreconnected_uIcc.subset_of_closure_inter_subset ho
  · refine ⟨0, left_mem_uIcc, ht.zero, ?_⟩
    rw [pos, pos_zero]
    exact h.1 _ (ha.label _) (hb.label _)
  · rintro s ⟨cs, st⟩
    have hs := ht.of_mem st
    have hs' := ht'.of_mem st
    refine ⟨hs, (mate_of_limit h hs.pos_mem hs'.pos_mem ?_).in_dom⟩
    have k := (hs.continuousAt_path A.reg2).prodMk_nhds (hs'.continuousAt_path B.reg2)
    exact k.frequently ((mem_closure_iff_frequently.mp cs).mono
      fun _ hm => pos_mate ha hb h hm.1 hm.2)

private lemma after_of_dom_dense {A B : Model (V 3)} (hd : A.U ⊆ closure (A.dom B)) :
    A.after ⊆ A.dom B := by
  intro x hx
  obtain ⟨y, hy⟩ := (A.good.frequent_chron (A.open_U.mem_nhds (A.after_sub hx))).1.exists
  obtain ⟨z, hz, h⟩ := ((mem_closure_iff_frequently.mp (hd hy.right_mem)).and_eventually
    (hy.eventually_right A.good A.open_U)).exists
  exact dom_beam hz ⟨hx, h.causal A.good⟩

/-- Sufficient coverage of observer launches implies an embedding.
We also allow endpoints already known to be identified. -/
lemma embed (ha : A.Valid) (hb : B.Valid) (e : A.data = B.data)
    {L : Set Initial} (hl : Dense L)
    (life : ∀ l ∈ L, ∀ t, A.lives l t →
      B.lives l t ∨ A.pos l t ∈ A.dom B) :
    ∃ f, A.g.IsoEmb B.g 40 A.U B.U f ∧ f ∘ A.σ = B.σ := by
  have h := match_data ha hb e
  have hd : A.U ⊆ closure (A.dom B) := by
    intro x hx
    apply mem_closure_iff.mpr
    intro O ho hx'
    obtain ⟨l, hl, t, ht, hy, _⟩ := ha.initial.see A.reg2 ha.dev.cauchy hl hx (ho.mem_nhds hx')
    exact ⟨_, hy, (life l hl t ht).elim (pos_dom ha hb h ht) id⟩
  refine ⟨_, (embedding h).restrict A.open_U ?_,
    funext fun a => h.agree (ha.label a) (hb.label a)⟩
  intro x hx
  rcases A.split hx with h | h
  · exact after_of_dom_dense hd h
  · rw [← A.rev_dom] at hd ⊢
    exact after_of_dom_dense hd h

/-- The compact-diamond contradiction of the manuscript. All that
matters is the peaks are unbounded and can signal to the observer. -/
private lemma lives_of_signals [KAPI]
    (ha : A.Valid) (hb : B.Valid) (e : A.data = B.data)
    (peak : ∀ C : ℝ, ∃ s ≥ 0, B.lives l s ∧
      ∃ x ∈ B.g.future B.U (range B.σ),
        B.g.Causal B.U x (B.pos l s) ∧ C < |B.g.kretsch x|)
    (ht : A.lives l t) (t0 : 0 ≤ t) :
    B.lives l t := by
  have hc := A.beam_compact ht.pos_mem
  obtain ⟨C, bound⟩ := hc.bddAbove_image (f := fun x => |A.g.kretsch x|)
    (fun x hx => (A.reg2.kretsch_continuousAt hx.2.left_mem).abs.continuousWithinAt)
  obtain ⟨s, s0, hs, x, xa, hx, k⟩ := peak C
  rcases le_total t s with ts | st
  · exact hs.of_mem (mem_uIcc.mpr (.inl ⟨t0,ts⟩))

  -- This case is impossible: x would be copied into the beam.
  have hs' := ht.of_mem (mem_uIcc.mpr (.inl ⟨s0, st⟩))
  have h := match_data hb ha e.symm
  have d := pos_dom hb ha h hs hs'
  rw [← hb.surface] at xa
  have xd := dom_beam d ⟨xa, hx⟩
  have beam := (pos_mate hb ha h hs d).maps_beam ⟨xa, hx⟩ (mate_send xd)
  have causal := A.reg2.causal_pos (ha.causal l) hs' ht st
  have kv := ((B.overlap A).toLocalIso.of_le (by decide)).kretsch_iso A.reg2 xd
  rw [← kv] at k
  exact (k.not_ge (bound (mem_image_of_mem _ (A.beam_mono causal beam)))).elim

private lemma pos_past (ha : A.Valid) (hb : B.Valid)
    {W : Set A.M} (past : A.g.past A.U (range A.σ) ⊆ W)
    (sub : W ⊆ A.U)
    {f : A.M → B.M} (hi : A.g.LocalIso B.g 40 W B.U f) (e : f ∘ A.σ = B.σ)
    (ht : A.lives l t) (t0 : t ≤ 0) :
    A.pos l t ∈ A.dom B := by
  have ov : A.Overlap B W f :=
    ⟨hi, sub, fun a _ _ => ⟨hb.label a, .of_forall (congrFun e)⟩⟩
  rw [← ha.surface, ← A.after_rev] at past
  have h : A.pos l t ∈ A.rev.after := by
    rw [A.after_rev]
    exact ⟨_, A.on_surface (ha.label _), ht.causal_past A.reg2 (ha.causal l) t0⟩
  refine (ov.mate ht.pos_mem ?_).in_dom
  rw [← A.shadow_rev, A.rev.shadow_after h]
  exact fun _ hy => past hy.1

theorem maximalAPI [CurvatureAPI] [KAPI] : MaximalAPI where
  mg := by
    intro M g U σ dev past dense
    obtain ⟨N, h, V, τ, W, f, mg, e, covers, sub, hi, mark⟩ := past
    let da := mg.of_le (show (40 : ℕ∞ω) ≤ ∞ by decide)
    let db := dev.of_le (show (40 : ℕ∞ω) ≤ ∞ by decide)
    let A := ofDev da
    let B := ofDev db
    have ha : A.Valid := valid_ofDev da
    have hb : B.Valid := valid_ofDev db
    have hi' := hi.upgrade (by decide)
      (da.toRegular.mono hi.isOpen sub) db.toRegular
    obtain ⟨F, hF, mF⟩ : ∃ F, h.IsoEmb g 40 V U F ∧ F ∘ τ = σ :=
      embed ha hb e dense (by
        intro l peak t ht
        rcases le_total 0 t with t0 | t0
        · exact Or.inl (lives_of_signals ha hb e peak ht t0)
        exact Or.inr (pos_past ha hb covers sub hi' mark ht t0))

    -- The universal property thus transfers to M.
    refine ⟨dev, ?_⟩
    intro _ _ _ _ d ed
    obtain ⟨φ, ip, mp⟩ := mg.terminal40 d (ed.trans e.symm)
    exact ⟨_, hF.comp ip, by rw [Function.comp_assoc, mp, mF]⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cau.Maximal.Model.maximalAPI

end Model

end Launch

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Maximal
