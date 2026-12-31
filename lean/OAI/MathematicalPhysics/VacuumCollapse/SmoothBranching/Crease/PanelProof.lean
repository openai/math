module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.GraphBox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import Mathlib.Tactic.ScopedNS
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManNull
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Smooth null panels (Ik2.1)

* A past boundary is locally a Lipschitz graph.
* At a differentiable point of the graph, the conormal is causal.
  In the presence of a causal generator it is null and no crease is possible.
* Under `Param` (crease case), the graph is smooth on an open set of full measure:
  over differentiability points the compact parameterization is one-to-one;
  use Rademacher, Sard, compactness and the smooth inverse function theorem.
* We also give the result for everywhere immersed patches (used in Theorem A).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff NNReal Topology Matrix
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

/-! ## Smoothness on a full-measure open set -/

theorem sard {n : ℕ} {S : Mfd n} {D : Set S} {p : S → V n}
    (hp : ∀ x ∈ D, CdAt S (flat n) 1 p x)
    (hd : ∀ x ∈ D, (jac S (flat n) p x).det = 0) : HNull n (p '' D) := by
  refine HNull.image_local fun a _ ↦ ?_
  let e := S.chart a
  let P := p ∘ e.symm
  let U := e.target ∩ e.symm ⁻¹' D
  have hs : D ∩ e.source ⊆ e.symm '' U :=
    fun x hx ↦ ⟨_, ⟨e.map_source hx.2, by rw [mem_preimage, e.left_inv hx.2]; exact hx.1⟩,
      e.left_inv hx.2⟩
  refine ⟨_, mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (e.open_source.mem_nhds (S.mem a)))) hs, ?_⟩
  rw [← image_comp, HNull.pi_iff]
  have he := S.isChart a
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := fderiv ℝ P) _ ?_ ?_
  · intro x hx
    have hc := (hp _ hx.2).comp x (he.symm_cdAt hx.1)
    exact ((cdAt_flat_iff.mp hc).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  · intro x hx
    refine (LinearMap.det_toMatrix' (fderiv ℝ P x).toLinearMap).symm.trans ?_
    change (jac (flat n) (flat n) (p ∘ e.symm) x).det = 0
    rw [jac_comp _ (hp _ hx.2) (he.symm_cdAt hx.1), Matrix.det_mul, hd _ hx.2, zero_mul]

/-- Sard and Rademacher argument for a Lipschitz height parameterized by smooth patches.
Over points of differentiability the parameter must be unique. -/
theorem smooth_height_ae {n : ℕ} {S : Mfd n}
    {Ω : Set (V n)} {u : V n → ℝ} {D : Set S} {p : S → V n} {q : S → ℝ} {K : ℝ≥0}
    (hΩ : IsOpen Ω) (hu : LipschitzOnWith K u Ω) (hD : IsCompact D)
    (hp : ∀ x ∈ D, CdAt S (flat n) ∞ p x)
    (hq : ∀ x ∈ D, CdAt S line ∞ q x)
    (cover : Ω ⊆ p '' D)
    (eq : ∀ x ∈ D, q x = u (p x))
    (uniq : ∀ x ∈ D, ∀ z ∈ D, p z = p x → p x ∈ Ω → DifferentiableAt ℝ u (p x) → z = x) :
    HNull n {y ∈ Ω | ¬ ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ u z} := by
  let t := {x ∈ D | p x ∈ Ω ∧ DifferentiableAt ℝ u (p x) ∧
    ¬ ∀ᶠ z in 𝓝 (p x), ContDiffAt ℝ ∞ u z}
  suffices HNull n (p '' t) by
    rw [HNull.pi_iff] at this ⊢
    have hbad : ∀ᵐ y ∂volume, y ∉ p '' t := compl_mem_ae_iff.mpr this
    rw [← compl_mem_ae_iff]
    filter_upwards [hbad, hu.ae_differentiableWithinAt_of_mem] with y hy hd
    rintro ⟨hyΩ, hyn⟩
    obtain ⟨x, hx, rfl⟩ := cover hyΩ
    exact hy ⟨x, ⟨hx, hyΩ, (hd hyΩ).differentiableAt (hΩ.mem_nhds hyΩ), hyn⟩, rfl⟩
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by decide
  refine sard (fun x hx ↦ (hp _ hx.1).of_le h1) ?_
  rintro x ⟨hx, hΩx, hdx, hbad⟩
  by_contra hd
  apply hbad
  -- At a regular point, the projection is a local diffeomorphism
  -- and the compact parameter set is a neighborhood.
  have hD' : D ∈ 𝓝 x := by
    obtain ⟨e, he, rfl, -⟩ := (hp _ hx).local_inverse' h1 hd
    have hc : IsClosed (e '' (D \ e.source)) :=
      ((hD.diff e.open_source).image_of_continuousOn fun z hz ↦
        (hp z hz.1).continuousAt.continuousWithinAt).isClosed
    have hn : e x ∉ e '' (D \ e.source) := by
      rintro ⟨z, hz, hz'⟩
      exact hz.2 ((uniq x hx z hz.1 hz' hΩx hdx).symm ▸ he)
    filter_upwards [e.open_source.mem_nhds he, e.continuousAt he (hΩ.mem_nhds hΩx),
      e.continuousAt he (hc.isOpen_compl.mem_nhds hn)] with z hz hzΩ hn
    obtain ⟨w, hw, hw'⟩ := cover hzΩ
    have hws : w ∈ e.source := by_contra fun h ↦ hn ⟨w, ⟨hw, h⟩, hw'⟩
    exact e.injOn hws hz hw' ▸ hw
  rw [← (hp _ hx).map_nhds_eq h1 hd, eventually_map]
  filter_upwards [hD', eventually_mem_nhds_iff.mpr hD', (hp _ hx).eventually_det_ne h1 hd]
    with z hz hz' hdz
  refine (cdAt_iff_contDiffAt (flat n) line).mp ((hp z hz).cdAt_of_comp_right h1 hdz ?_)
  refine (hq z hz).congr_of_eventuallyEq ?_
  filter_upwards [hz'] with w hw
  exact (eq w hw).symm

/-! ## Box around a boundary point -/

/-- In a cone chart around a boundary point, write that boundary as a Lipschitz graph. -/
theorem lipschitz_height {E X : Type*} [MetricSpace E] [TopologicalSpace X]
    {M : Set X} {D : Set (ℝ × E)} {f : ℝ × E → X} {t₀ : ℝ} {x₀ : E} {K : ℝ≥0}
    (hM : IsOpen M) (h₀ : f (t₀, x₀) ∈ frontier M)
    (hD : D ∈ 𝓝 (t₀, x₀)) (hc : ContinuousOn f D)
    (cone : ∀ {a b : ℝ × E}, a ∈ D → b ∈ D → K * dist b.2 a.2 < b.1 - a.1 →
      f b ∈ closure M → f a ∈ M) :
    ∃ (I : Set ℝ) (Ω : Set E) (u : E → ℝ),
      IsOpen I ∧ IsOpen Ω ∧ t₀ ∈ I ∧ x₀ ∈ Ω ∧ I ×ˢ Ω ⊆ D ∧ MapsTo u Ω I ∧
      LipschitzOnWith K u Ω ∧ ∀ x ∈ Ω, ∀ t ∈ I,
        (f (t, x) ∈ M ↔ t < u x) ∧ (f (t, x) ∈ frontier M ↔ t = u x) := by
  obtain ⟨J, hJ, B, hB, hsub⟩ := mem_nhds_prod_iff.mp hD
  obtain ⟨l, r, ht₀, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hJ
  let I := Ioo l r
  have mem {x t} (hx : x ∈ B) (ht : t ∈ I) : (t, x) ∈ D := hsub ⟨hI ht, hx⟩
  rw [hM.frontier_eq] at h₀ ⊢
  -- Every nearby vertical segment crosses the boundary.
  have cross : ∀ᶠ x in 𝓝 x₀, ∃ t ∈ I, f (t, x) ∈ closure M \ M := by
    obtain ⟨a, ha, ha'⟩ := exists_between ht₀.1
    obtain ⟨b, hb', hb⟩ := exists_between ht₀.2
    have near : ∀ᶠ x in 𝓝 x₀, K * dist x x₀ < min (t₀ - a) (b - t₀) :=
      ((isOpen_lt (continuous_const.mul (continuous_id'.dist continuous_const))
          continuous_const).mem_nhds (show K * dist x₀ x₀ < _ by simpa using And.intro ha' hb'))
    replace ha : a ∈ I := ⟨ha, ha'.trans ht₀.2⟩
    replace hb : b ∈ I := ⟨ht₀.1.trans hb', hb⟩
    filter_upwards [near, hB] with x hx hxB
    have hx₀ := mem_of_mem_nhds hD
    have haM := cone (mem hxB ha) hx₀ (by rw [dist_comm]; exact hx.trans_le (min_le_left _ _)) h₀.1
    have hbM := cone hx₀ (mem hxB hb) (hx.trans_le (min_le_right _ _))
    have hline : ContinuousOn (fun t ↦ f (t, x)) I :=
      hc.comp (continuousOn_id.prodMk continuousOn_const) (fun _ ↦ mem hxB)
    obtain ⟨_, ⟨t, ht, rfl⟩, htM⟩ := isPreconnected_closed_iff.mp
      (isPreconnected_Ioo.image _ hline) _ _ isClosed_closure hM.isClosed_compl
      (fun y _ ↦ (em (y ∈ M)).imp_left (fun h ↦ subset_closure h))
      ⟨_, ⟨a, ha, rfl⟩, subset_closure haM⟩
      ⟨_, ⟨b, hb, rfl⟩, fun h ↦ h₀.2 (hbM (subset_closure h))⟩
    exact ⟨t, ht, htM⟩
  -- The crossing height has the claimed properties.
  obtain ⟨Ω, hs, ho, hx₀⟩ := mem_nhds_iff.mp (inter_mem hB cross)
  choose! u hu hu' using show ∀ x ∈ Ω, ∃ t ∈ I, f (t, x) ∈ closure M \ M from
    fun _ hx ↦ (hs hx).2
  have graph {x} (hx : x ∈ Ω) := mem (hs hx).1 (hu x hx)
  refine ⟨I, Ω, u, isOpen_Ioo, ho, ht₀, hx₀, fun _ h ↦ mem (hs h.2).1 h.1, fun x ↦ hu x, ?_, ?_⟩
  · have bound {x y} (hx : x ∈ Ω) (hy : y ∈ Ω) : u x - u y ≤ K * dist x y :=
      le_of_not_gt fun h ↦ (hu' _ hy).2 (cone (graph hy) (graph hx) h (hu' _ hx).1)
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨bound hx hy, by rw [dist_comm]; exact bound hy hx⟩
  · intro x hx t ht
    have htx := mem (hs hx).1 ht
    have low (h : t < u x) := cone htx (graph hx) (by simpa using h) (hu' _ hx).1
    have hi (h : f (t, x) ∈ closure M) : t ≤ u x :=
      le_of_not_gt fun hn ↦ (hu' _ hx).2 (cone (graph hx) htx (by simpa using hn) h)
    exact ⟨⟨fun h ↦ (hi (subset_closure h)).lt_of_ne (fun he ↦ (hu' _ hx).2 (he ▸ h)), low⟩,
      fun h ↦ (hi h.1).antisymm (le_of_not_gt fun hl ↦ h.2 (low hl)),
      fun he ↦ he.symm ▸ hu' _ hx⟩

variable {N : Mfd 4} {g : Lor N} {P M H : Set N}
variable {x y : N}

/-- A vertical choice of splitting in preferred coordinates. -/
theorem exists_vertical {v : V 4} (hv : v ≠ 0) :
    ∃ L : (ℝ × V 3) ≃L[ℝ] V 4, L (1, 0) = v := by
  let e : (ℝ × V 3) ≃L[ℝ] V 4 := linChart (line ×ᵐ flat 3)
  let w := e (1, 0)
  have hw : w ≠ 0 := by simp [w]
  let A := LinearEquiv.toSpanNonzeroSingleton ℝ _ w hw
  let B := LinearEquiv.toSpanNonzeroSingleton ℝ _ v hv
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (A.symm.trans B)
  refine ⟨e.trans g.toContinuousLinearEquiv, ?_⟩
  change g w = v
  have h := hg (A 1)
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at h
  change (1 : ℝ) • v = g ((1 : ℝ) • w) at h
  simpa only [one_smul] using h.symm

theorem past [Lor.PathTheory] {k} (hg : g.Regular k P) (hp : g.PastSet P M)
    (h : g.Chron P x y) (hy : y ∈ closure M) : x ∈ M := by
  obtain ⟨z, h', hz⟩ := mem_closure_iff_nhds.mp hy {z | g.Chron P x z}
    (h.eventually_right hg.toGoodOn hg.isOpen)
  exact hp (Lor.Chron.causal h' hg.toGoodOn) hz

theorem cone_K {D : Set (ℝ × V 3)} (hD : D ∈ 𝓝 (1, 0)) :
    ∃ K : ℝ≥0, ∀ {a b : ℝ × V 3}, K * dist b.2 a.2 < b.1 - a.1 →
      ∃ c : ℝ, 0 < c ∧ c • (b - a) ∈ D := by
  have h : ContinuousAt (fun x : V 3 ↦ ((1 : ℝ), x)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (h hD)
  refine ⟨⟨r⁻¹, by positivity⟩, ?_⟩
  intro a b hab
  change r⁻¹ * dist b.2 a.2 < _ at hab
  have ht : 0 < b.1 - a.1 := lt_of_le_of_lt (by positivity) hab
  refine ⟨_, inv_pos.mpr ht, ?_⟩
  change ((b.1 - a.1)⁻¹ * (b.1 - a.1), (b.1 - a.1)⁻¹ • (b.2 - a.2)) ∈ D
  rw [inv_mul_cancel₀ ht.ne']
  apply hs
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_lt_iff₀ ht, mul_comm, ← dist_eq_norm]
  exact (inv_mul_lt_iff₀ hr).mp hab

local notation "Model" => line ×ᵐ flat 3

public theorem exists_box [Lor.PathTheory] (hg : g.Regular ∞ P)
    (ho : IsOpen M) (hp : g.PastSet P M) (hx : x ∈ P ∩ frontier M) :
    ∃ B : GraphBox P M, x ∈ B.e.source := by
  obtain ⟨v, hv⟩ := (hg.good _ hx.1).exists_time
  obtain ⟨L, rfl⟩ := exists_vertical ((hg.good _ hx.1).ne_zero hv)
  obtain ⟨U, hU, A, hA, chron⟩ :=
    hg.toGoodOn.chron_displacement' (hg.isOpen.mem_nhds hx.1) hv
  obtain ⟨K, hK⟩ := cone_K (L.continuous.continuousAt hA)
  -- The cone property holds near x in the split coordinates.
  let e := (N.chart x).trans L.symm.toHomeomorph.toOpenPartialHomeomorph
  let D := e.target ∩ e.symm ⁻¹' (U ∩ P)
  have hxs : x ∈ e.source := ⟨N.mem _, trivial⟩
  have hxt := e.map_source hxs
  have hD : D ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds hxt) (e.continuousAt_symm hxt
      (by rw [e.left_inv hxs]; exact inter_mem hU (hg.isOpen.mem_nhds hx.1)))
  have inv {a} (ha : a ∈ e.target) : N.chart x (e.symm a) = L a :=
    (N.chart x).right_inv ha.2
  obtain ⟨I, Ω, u, hI, hΩ, h₁, h₂, sub, hu, lip, sep⟩ :=
    lipschitz_height (f := e.symm) (K := K) (t₀ := (e x).1) (x₀ := (e x).2)
      ho (by rw [Prod.mk.eta, e.left_inv hxs]; exact hx.2) hD
      (e.continuousOn_symm.mono inter_subset_left) (by
        intro a b ha hb hab
        obtain ⟨c, hc, hd⟩ := hK hab
        apply past hg hp (chron _ ha.2.1 _ hb.2.1 _ hc ?_)
        rw [inv ha.1, inv hb.1, ← map_sub, ← map_smul]
        exact hd)
  -- Restrict to the box.
  let d := (e.symm.restrOpen _ (hI.prod hΩ)).symm
  have subP : d.source ⊆ P := by
    intro y hy
    have h : e.symm (e y) ∈ P := (sub hy.2).2.2
    rwa [e.left_inv hy.1] at h
  refine ⟨⟨d, subP, ?_, ?_, Ω, u, K, hΩ, lip, fun hy ↦ hy.2.2, ?_, ?_⟩,
    hxs, h₁, h₂⟩
  · intro y hy
    have h : CdAt N N ∞ id y := hg.reg.cdAt (hg.isOpen.mem_nhds (subP hy))
    exact ((cdAt_iff_contDiffAt (flat 4) Model).mpr L.symm.contDiff.contDiffAt).comp y
      (cdAt_chart h hy.1.1)
  · intro b hb
    have h : CdAt Model (flat 4) 1 L b :=
      (cdAt_iff_contDiffAt Model (flat 4)).mpr L.contDiff.contDiffAt
    exact CdAt.comp (M := Model) (N := flat 4) (f := L) b ((N.isChart x).symm_cdAt hb.1.2) h
  · intro a ha; exact ⟨(sub ⟨hu ha, ha⟩).1, hu ha, ha⟩
  · intro y hy
    have h := sep (e y).2 hy.2.2 (e y).1 hy.2.1
    rwa [Prod.mk.eta, e.left_inv hy.1] at h

namespace GraphBox

variable (B : GraphBox P M) {a : V 3}

abbrev X (y : N) : V 3 := (B.e y).2

theorem cdX (hy : y ∈ B.e.source) : CdAt N (flat 3) ∞ B.X y := (B.cd hy).snd

def S (a : V 3) : N := B.e.symm (B.u a, a)

theorem mem (ha : a ∈ B.Ω) : B.S a ∈ B.e.source :=
  B.e.map_target (B.graph ha)

theorem coord (ha : a ∈ B.Ω) : B.e (B.S a) = (B.u a, a) :=
  B.e.right_inv (B.graph ha)

theorem XS (ha : a ∈ B.Ω) : B.X (B.S a) = a :=
  congrArg Prod.snd (B.coord ha)

theorem mem_H (ha : a ∈ B.Ω) : B.S a ∈ P ∩ frontier M :=
  ⟨B.sub (B.mem ha), (B.sep (B.mem ha)).2.mpr (by rw [B.coord ha])⟩

theorem SX (hy : y ∈ B.e.source) (hyM : y ∈ frontier M) : B.S (B.X y) = y := by
  unfold S X
  rw [← (B.sep hy).2.mp hyM, Prod.mk.eta, B.e.left_inv hy]

theorem continuousOn : ContinuousOn B.S B.Ω :=
  B.e.continuousOn_symm.comp (B.lip.continuousOn.prodMk continuousOn_id) (fun _ ↦ B.graph)

theorem null {t : Set (V 3)} (ht : t ⊆ B.Ω) (h : HNull 3 t) : N.Null 3 (B.S '' t) := by
  let g := fun a ↦ (B.u a, a)
  have hg : (Model).Null 3 (g '' t) := by
    refine Mfd.Null.of_chart (p := 0) (by rw [LinearCharts.source_eq]; exact subset_univ _) ?_
    rw [linChart_eq, HNull.image_cle_iff]
    exact h.image_lip ((B.lip.prodMk LipschitzWith.id.lipschitzOnWith).mono ht)
  change N.Null 3 ((B.e.symm ∘ g) '' t)
  rw [image_comp]
  refine hg.image (k := 1) ?_ (by decide)
  rintro _ ⟨a, ha, rfl⟩
  exact (B.cd_symm (B.graph (ht ha))).cdWithinAt

/-! ## Defining function and conormal -/

def height (z : ℝ × V 3) : ℝ := z.1 - B.u z.2

def f : N → ℝ := B.height ∘ B.e

theorem negative (hy : y ∈ B.e.source) : y ∈ M ↔ B.f y < 0 :=
  (B.sep hy).1.trans sub_neg.symm

theorem zero (hy : y ∈ B.e.source) : y ∈ frontier M ↔ B.f y = 0 :=
  (B.sep hy).2.trans sub_eq_zero.symm

theorem smooth (hy : y ∈ B.e.source) (hd : ContDiffAt ℝ ∞ B.u (B.X y)) :
    CdAt N line ∞ B.f y := by
  refine CdAt.comp (P := line) (g := B.height) y ?_ (B.cd hy)
  rw [cdAt_iff_contDiffAt]
  unfold X at hd
  exact contDiffAt_fst.sub (hd.comp _ contDiffAt_snd)

theorem df (hy : y ∈ B.e.source) (hd : DifferentiableAt ℝ B.u (B.X y)) :
    HasJacAt N line B.f (jac N line B.f y) y := by
  have h : HasJacAt Model line B.height (jac Model line B.height (B.e y)) (B.e y) := by
    rw [hasJacAt_iff_hasFDerivAt, jac_eq_fderiv, ContinuousLinearEquiv.apply_symm_apply]
    unfold X at hd
    have dh : DifferentiableAt ℝ B.height (B.e y) :=
      differentiableAt_fst.sub (hd.comp _ differentiableAt_snd)
    exact dh.hasFDerivAt
  have hh := h.comp y ((B.cd hy).hasJacAt (by decide))
  exact hh.jac.symm ▸ hh

abbrev p (y : N) : V 4 := jac N line B.f y 0

theorem along {t : ℝ} {v : V 4} {c : ℝ → N}
    (hy : y ∈ B.e.source) (hd : DifferentiableAt ℝ B.u (B.X y))
    (he : c t = y) (hv : HasVelAt N c v t) :
    HasDerivAt (B.f ∘ c) (B.p y ⬝ᵥ v) t := by
  subst y
  exact hasVelAt_line_iff.mp ((B.df hy hd).comp_hasVelAt t hv)

/-- The conormal is nonzero since vertically the derivative is 1. -/
theorem ne_zero (hy : y ∈ B.e.source) (hd : DifferentiableAt ℝ B.u (B.X y)) :
    B.p y ≠ 0 := by
  let t := (B.e y).1
  let c := fun s : ℝ ↦ (s, B.X y)
  have ht : c t ∈ B.e.target := B.e.map_source hy
  have hc : CdAt line Model 1 c t :=
    (cdAt_iff_contDiffAt line Model).mpr (contDiffAt_id.prodMk contDiffAt_const)
  have h := B.along hy hd (c := B.e.symm ∘ c) (B.e.left_inv hy)
    (((B.cd_symm ht).comp t hc).hasVelAt le_rfl)
  intro h0
  rw [h0, zero_dotProduct] at h
  apply zero_ne_one (h.unique ?_)
  refine ((hasDerivAt_id' t).sub_const (B.u (B.X y))).congr_of_eventuallyEq ?_
  filter_upwards [hc.continuousAt (B.e.open_target.mem_nhds ht)] with s hs
  exact congrArg B.height (B.e.right_inv hs)

end GraphBox

section
variable [Lor.PathTheory]

theorem after {k} (hg : g.Regular k P) (ho : IsOpen M) (hp : g.PastSet P M)
    {c : ℝ → N} {v : V 4} (hy : c 0 ∈ P ∩ frontier M)
    (hc : HasVelAt N c v 0) (hv : g.time (c 0) v) :
    ∀ᶠ t in 𝓝[>] 0, c t ∉ closure M := by
  have hu := hg.isOpen.mem_nhds hy.1
  have hm := (ho.frontier_eq ▸ hy.2 : c 0 ∈ closure M \ M).2
  filter_upwards [hg.toGoodOn.eventually_chron_of_hasVel
    (hasVelAt_const (y := c 0)) hc rfl hu (by simpa using hv)] with t ht
  exact fun hn ↦ hm (past hg hp ht hn)

/-- A nonzero causal velocity through y, along a (possibly one-sided) boundary arc. -/
def Direction (g : Lor N) (M : Set N) (y : N) (v : V 4) : Prop :=
  v ≠ 0 ∧ g.causal y v ∧ ∃ (c : ℝ → N) (I : Set ℝ) (t : ℝ),
    c t = y ∧ UniqueDiffWithinAt ℝ I t ∧ HasVelWithinAt N c v I t ∧
      ∀ᶠ s in 𝓝[I] t, c s ∈ frontier M

/-- The conormal belongs to the dual cone: test on curves leaving to the timelike future. -/
theorem GraphBox.normal (B : GraphBox P M)
    (hg : g.Regular ∞ P) (ho : IsOpen M) (hp : g.PastSet P M)
    (hy : y ∈ B.e.source) (hd : DifferentiableAt ℝ B.u (B.X y))
    (hyM : y ∈ frontier M) :
    ∃ k, k ≠ 0 ∧ g.causal y k ∧ B.p y = -(g.mat y *ᵥ k) ∧
      ∀ v, Direction g M y v → bil (g.mat y) k v = 0 := by
  have G := hg.good _ (B.sub hy)
  have h : (g.cone y).mono (B.p y) := by
    rw [G.mono_iff_forall_time]
    intro v hv
    obtain ⟨c, rfl, hc⟩ := exists_hasVelAt (M := N) 0 y v
    apply ge_of_tendsto (B.along hy hd rfl hc).tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin, after hg ho hp ⟨B.sub hy, hyM⟩ hc hv,
      hc.continuousAt.continuousWithinAt (B.e.open_source.mem_nhds hy)]
      with t ht hn hct
    rw [zero_add, Function.comp_apply, Function.comp_apply, (B.zero hy).mp hyM, sub_zero]
    refine mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) (le_of_not_gt fun hn' ↦ ?_)
    exact hn (subset_closure ((B.negative hct).mpr hn'))
  refine ⟨_, neg_ne_zero.mpr (G.raise_ne_zero (B.ne_zero hy hd)), G.mono_iff.mp h, ?_, ?_⟩
  · rw [Matrix.mulVec_neg, neg_neg, mulVec_inv_mulVec₀ G.det_ne]
  -- Every one-sided tangent direction is in the kernel.
  rintro v ⟨-, -, c, I, t, rfl, hI, hv, hc⟩
  rw [bil_neg_left, G.bil_raise_left, neg_eq_zero]
  have hc' := hasVelWithinAt_line_iff.mp ((B.df hy hd).comp_hasVelWithinAt t hv)
  refine hI.eq_deriv I hc' ((hasDerivWithinAt_const _ _ 0).congr_of_eventuallyEq ?_
    ((B.zero hy).mp hyM))
  filter_upwards [hc, hv.continuousWithinAt (B.e.open_source.mem_nhds hy)] with s hs hs'
  exact (B.zero hs').mp hs

/-- A panel wherever the box height is smooth; a boundary causal velocity guarantees
a null, rather than just causal, conormal. -/
theorem panels (hg : g.Regular ∞ P) (ho : IsOpen M) (hp : g.PastSet P M)
    (sub : H ⊆ frontier M)
    (dir : ∀ y ∈ H, ∃ v, Direction g M y v)
    (box : ∀ y ∈ H, ∃ B : GraphBox P M, y ∈ B.e.source ∧
      ∀ᶠ a in 𝓝 (B.X y), B.S a ∈ H ∧ ContDiffAt ℝ ∞ B.u a) :
    g.Panels M H := by
  intro y hy
  obtain ⟨B, h, hn⟩ := box y hy
  obtain ⟨U, hs, hU, hyU⟩ := mem_nhds_iff.mp
    (inter_mem (B.e.open_source.mem_nhds h) ((B.cdX h).continuousAt hn))
  refine ⟨B.f, U, hU, hyU, fun _ hz ↦ (B.smooth (hs hz).1 (hs hz).2.2).cdWithinAt, ?_⟩
  intro x hxU
  obtain ⟨hx, hxS, hd⟩ := hs hxU
  have iffH : x ∈ H ↔ B.f x = 0 :=
    (Iff.intro (fun h ↦ sub h) (fun h ↦ B.SX hx h ▸ hxS)).trans (B.zero hx)
  refine ⟨B.negative hx, iffH, fun h ↦ ?_⟩
  obtain ⟨v, hv⟩ := dir x (iffH.mpr h)
  obtain ⟨k, hk, hc, eq, ortho⟩ :=
    B.normal hg ho hp hx (hd.differentiableAt (by decide)) ((B.zero hx).mpr h)
  have G := hg.good _ (B.sub hx)
  exact ⟨k, hk, hc, G.bil_zero hc fun ht ↦
    (G.bil_time_causal ht hv.2.1 hv.1).ne (ortho v hv), eq⟩

end

/-! ## Panels from patches -/

theorem comp_zero {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] {u : E → F} {Ω : Set E} {K}
    (hu : LipschitzOnWith K u Ω) {c : ℝ → E} (hc : HasDerivAt c 0 0)
    (h : Ω ∈ 𝓝 (c 0)) : HasDerivAt (u ∘ c) 0 0 := by
  have he := hc.continuousAt h
  simp only [hasDerivAt_iff_isLittleO, smul_zero, sub_zero] at hc ⊢
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.isBigO_iff.mpr ⟨K, ?_⟩) hc
  filter_upwards [he] with t ht
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact hu.dist_le_mul _ ht _ (mem_of_mem_nhds h)

theorem GraphBox.stationary (B : GraphBox P M) {c : ℝ → V 3} (hc : HasDerivAt c 0 0)
    (h : c 0 ∈ B.Ω) : HasVelAt N (B.S ∘ c) 0 0 := by
  let z a := (B.u a, a)
  have hv : HasVelAt Model (z ∘ c) 0 0 := by
    rw [hasVelAt_iff_hasDerivAt, map_zero]
    exact comp_zero (B.lip.prodMk LipschitzWith.id.lipschitzOnWith) hc (B.openΩ.mem_nhds h)
  have hj := (B.cd_symm (show (z ∘ c) 0 ∈ _ from B.graph h)).hasJacAt le_rfl
  have h := hj.comp_hasVelAt 0 hv
  rw [Matrix.mulVec_zero] at h
  exact h

theorem panels_of_patches [Lor.PathTheory]
    (hg : g.Regular ∞ P) (ho : IsOpen M) (hp : g.PastSet P M)
    (sub : H ⊆ P ∩ frontier M)
    (patch : ∀ y ∈ H, ∃ (S : Mfd 3) (F : S → N) (x : S),
      CdAt S N ∞ F x ∧ F x = y ∧ (∀ᶠ z in 𝓝 x, F z ∈ H) ∧
      Function.Injective (jac S N F x).mulVec ∧
      ∃ v ≠ 0, g.causal y (jac S N F x *ᵥ v)) :
    g.Panels M H := by
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by decide
  refine panels hg ho hp (sub.trans inter_subset_right) ?_ ?_
  · intro y hy
    obtain ⟨S, F, x, hF, rfl, hn, inj, v, hv, h⟩ := patch y hy
    obtain ⟨c, rfl, hc⟩ := exists_hasVelAt (M := S) 0 x v
    refine ⟨_, mulVec_ne_zero inj hv, h, F ∘ c, univ, 0, rfl, uniqueDiffWithinAt_univ,
      ((hF.hasJacAt h1).comp_hasVelAt 0 hc).hasVelWithinAt, ?_⟩
    exact ((hc.continuousAt.eventually hn).mono (fun _ h ↦ (sub h).2)).filter_mono
      nhdsWithin_le_nhds
  intro y hy
  obtain ⟨B, hyB⟩ := exists_box hg ho hp (sub hy)
  refine ⟨B, hyB, ?_⟩
  suffices ∀ y ∈ H, y ∈ B.e.source → ContDiffAt ℝ ∞ B.u (B.X y) ∧
      ∀ᶠ a in 𝓝 (B.X y), B.S a ∈ H by
    filter_upwards [(this y hy hyB).2, B.openΩ.mem_nhds (B.proj hyB)] with a haH ha
    exact ⟨haH, B.XS ha ▸ (this _ haH (B.mem ha)).1⟩
  intro z hz hzB
  obtain ⟨S, F, x, hF, rfl, hn, inj, -⟩ := patch z hz
  have h := hn.and (hF.continuousAt (B.e.open_source.mem_nhds hzB))
  let p := B.X ∘ F
  have hd : CdAt S (flat 3) ∞ p x := (B.cdX hzB).comp x hF
  have he : F =ᶠ[𝓝 x] B.S ∘ p :=
    h.mono (fun _ hw ↦ (B.SX hw.2 (sub hw.1).2).symm)
  -- The derivative of the projected patch has full rank by Lipschitz graph property.
  have det : (jac S (flat 3) p x).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    obtain ⟨c, rfl, hc⟩ := exists_hasVelAt (M := S) 0 x v
    have hp := (hd.hasJacAt h1).comp_hasVelAt 0 hc
    rw [hv', hasVelAt_flat_iff] at hp
    exact (mulVec_ne_zero inj hv) (((hF.hasJacAt h1).comp_hasVelAt 0 hc).unique
      ((B.stationary hp (B.proj hzB)).congr_of_eventuallyEq (hc.continuousAt.eventually he)))
  -- Thus, by the smooth inverse function theorem:
  constructor
  · have cu : CdAt S line ∞ (B.u ∘ p) x :=
      ((B.cd hzB).fst.comp x hF).congr_of_eventuallyEq (h.mono
        (fun _ hw ↦ ((B.sep hw.2).2.mp (sub hw.1).2).symm))
    exact (cdAt_iff_contDiffAt (flat 3) line).mp (hd.cdAt_of_comp_right h1 det cu)
  · change ∀ᶠ a in 𝓝 (p x), _
    rw [← hd.map_nhds_eq h1 det, eventually_map]
    filter_upwards [he, hn] with _ hw hwH
    rwa [hw] at hwH

/-- The range of the differential is positive semidefinite by achronality. -/
theorem orthogonal [Lor.PathTheory] {k}
    (hg : g.Regular k P) (ho : IsOpen M) (hp : g.PastSet P M)
    {m} {S : Mfd m} {F : S → N} {a : S} {v : V m}
    (hF : CdAt S N 1 F a) (hn : ∀ᶠ z in 𝓝 a, F z ∈ P ∩ frontier M)
    (hv : g.causal (F a) (jac S N F a *ᵥ v)) (w : V m) :
    bil (g.mat (F a)) (jac S N F a *ᵥ v) (jac S N F a *ᵥ w) = 0 := by
  have nt (z : V m) : ¬ g.time (F a) (jac S N F a *ᵥ z) := by
    intro ht
    obtain ⟨c, rfl, hc⟩ := exists_hasVelAt (M := S) 0 a z
    have h := after hg ho hp hn.self_of_nhds ((hF.hasJacAt le_rfl).comp_hasVelAt 0 hc) ht
    obtain ⟨t, ht, ht'⟩ := (h.and (hc.continuousAt.continuousWithinAt hn)).exists
    exact ht (frontier_subset_closure ht'.2)
  let A := jac S N F a
  let b := bil (g.mat (F a))
  have G := hg.good _ hn.self_of_nhds.1
  have pos (z : V m) : 0 ≤ b (A *ᵥ z) (A *ᵥ z) := by
    by_contra! h
    exact nt (-z) (by rw [Matrix.mulVec_neg]; exact (G.time_or_neg h).resolve_left (nt z))
  suffices ∀ (r s : ℝ), (∀ t, 0 ≤ 2 * (t * r) + s) → r = 0 by
    apply this _ (b (A *ᵥ w) (A *ᵥ w))
    intro t
    have h := pos (t • v + w)
    unfold b at h
    rwa [Matrix.mulVec_add, Matrix.mulVec_smul, bil_add_self G.isSymm,
      bil_smul_left, bil_smul_right, bil_smul_left, G.bil_zero hv (nt v),
      mul_zero, mul_zero, zero_add] at h
  intro r s h
  by_contra hr
  specialize h (((-1 - s) / 2) / r)
  rw [div_mul_cancel₀ _ hr] at h
  linarith only [h]

/-! ## Panels from the compact parameterization -/

theorem direction {v : V 4} (sub : H ⊆ frontier M)
    (h : g.Incoming H y v) : Direction g M y v := by
  obtain ⟨c, t, ht, hc, he, hcH⟩ := h.seg
  have ht' : t ∈ Icc 0 t := right_mem_Icc.mpr ht.le
  have hv := hc.hasVelWithinAt ht'
  rw [he] at hv
  refine ⟨h.ne, h.causal, fun s ↦ (c s).base, Icc 0 t, t, congrArg Tangent.base he,
    uniqueDiffOn_Icc ht _ ht', hv, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact sub (hcH s hs)

variable [Lor.PathTheory]

theorem of_param (hg : g.Regular ∞ P) (ho : IsOpen M) (hp : g.PastSet P M)
    (hH : H = P ∩ frontier M) (h : Param g P H) :
    ∃ U ⊆ H, g.Panels M U ∧ N.Null 3 (H \ U) := by
  subst H
  let H := P ∩ frontier M
  let U := {y ∈ H | ∃ B : GraphBox P M, y ∈ B.e.source ∧
    ∀ᶠ a in 𝓝 (B.X y), ContDiffAt ℝ ∞ B.u a}
  refine ⟨U, fun _ hy ↦ hy.1, panels hg ho hp (fun _ hy ↦ hy.1.2) ?_ ?_, ?_⟩
  · exact fun _ hy ↦ (h.incoming _ hy.1).imp (fun _ ↦ direction inter_subset_right)
  · rintro y ⟨-, B, hy, hd⟩
    refine ⟨B, hy, ?_⟩
    filter_upwards [B.openΩ.mem_nhds (B.proj hy), eventually_eventually_nhds.mpr hd]
      with a ha hd
    exact ⟨⟨B.mem_H ha, B, B.mem ha, by rwa [B.XS ha]⟩, hd.self_of_nhds⟩
  -- Local nullity: apply the compact parameterization to a smaller graph patch.
  refine Mfd.Null.of_local fun y hy ↦ ?_
  obtain ⟨B, hyB⟩ := exists_box hg ho hp hy.1
  obtain ⟨C, hc, hn, hs⟩ := exists_compact_subset B.openΩ (B.proj hyB)
  let bad := {a ∈ interior C | ¬ ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ B.u z}
  suffices HNull 3 bad by
    refine ⟨B.S '' bad, ?_, B.null (fun _ ha ↦ hs (interior_subset ha.1)) this⟩
    have hn' := (B.cdX hyB).continuousAt (isOpen_interior.mem_nhds hn)
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨_, inter_mem (B.e.open_source.mem_nhds hyB) hn', ?_⟩
    rintro x ⟨⟨hx, hX⟩, hxH, hxU⟩
    exact ⟨_, ⟨hX, fun hd ↦ hxU ⟨hxH, B, hx, hd⟩⟩, B.SX hx hxH.2⟩
  obtain ⟨D, F, hF⟩ := h.exists_param (B.S '' C)
    (hc.image_of_continuousOn (B.continuousOn.mono hs))
    (image_subset_iff.mpr (fun _ ha ↦ B.mem_H (hs ha)))
  have mem {z} (hz : z ∈ D) : F z ∈ B.e.source ∧ F z ∈ frontier M := by
    have hz' := mem_image_of_mem F hz
    rw [hF.image] at hz'
    obtain ⟨a, ha, he⟩ := hz'
    rw [← he]
    exact ⟨B.mem (hs ha), (B.mem_H (hs ha)).2⟩
  refine smooth_height_ae (S := flat 2 ×ᵐ line)
    (p := B.X ∘ F) (q := fun z ↦ (B.e (F z)).1) isOpen_interior
    (B.lip.mono (interior_subset.trans hs)) hF.compact
    (fun _ hz ↦ (B.cdX (mem hz).1).comp _ (hF.smooth _ hz))
    (fun _ hz ↦ ((B.cd (mem hz).1).comp _ (hF.smooth _ hz)).fst)
    ?_ (fun _ hz ↦ (B.sep (mem hz).1).2.mp (mem hz).2) ?_
  · rw [image_comp, hF.image]
    intro a ha
    exact ⟨_, ⟨a, interior_subset ha, rfl⟩, B.XS (hs (interior_subset ha))⟩
  -- Uniqueness over differentiability points: distinct parameters would
  -- force two incoming directions, both on the null ray of the normal.
  intro x hx z hz he _ hd
  have he' : F x = F z := by
    rw [← B.SX (mem hx).1 (mem hx).2, ← B.SX (mem hz).1 (mem hz).2]
    exact congrArg B.S he.symm
  by_contra hne
  obtain ⟨v, w, hv, hw, hne⟩ := hF.crease x hx z hz he' (Ne.symm hne)
  obtain ⟨k, hk, hc, -, ortho⟩ := B.normal hg ho hp (mem hx).1 hd (mem hx).2
  have ray {v} (hv : g.Incoming H (F x) v) : SameRay ℝ k v :=
    let hdir := direction inter_subset_right hv
    (hg.good _ (B.sub (mem hx).1)).sameRay hc hdir.2.1 (ortho _ hdir)
  exact hne ((ray hv).symm.trans (ray hw) (fun h ↦ (hk h).elim))

public theorem makePanelAPI : PanelAPI :=
  ⟨of_param, panels_of_patches, orthogonal⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Crease.makePanelAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease
