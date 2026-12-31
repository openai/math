module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorEinstein
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Local isometries: vacuum, regularity and uniqueness

* Vacuum carries back along local isometries and descends to their image;
  also scaling. Both Ricci-flat and general cosmological constant.
* A C² metric local isometry between C^k pseudo-Riemannian metrics is
  automatically C^(k+1) (k finite or ∞). This applies e.g. when testing
  non-embeddability of one smooth spacetime into another.
  Induct using the Christoffel transformation law in charts: the
  second derivatives are expressed in the first jet and the Christoffel
  symbols.
* A C² local isometry between C² metrics is determined on a connected
  set by its one-jet at any point. Propagate equality on normal
  neighborhoods using the exponential map.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

sb_fix_matrix

namespace Lor

variable {Λ : ℝ}

theorem einstein_flat {k : ℕ∞ω} {a : Lor (flat 4)} {S : Set (V 4)} :
    a.Einstein Λ k S ↔ a.Regular k S ∧ ∀ x ∈ S, Coord.ricci a.mat x = Λ • a.mat x := by
  simp only [← Mfd.ricci_flat]
  exact ⟨fun h => ⟨h.toRegular, h.ricci⟩, fun h => ⟨h.1, h.2⟩⟩

theorem ricciFlat_flat {k : ℕ∞ω} {a : Lor (flat 4)} {S : Set (V 4)} :
    a.RicciFlat k S ↔ a.Regular k S ∧ ∀ x ∈ S, Coord.ricci a.mat x = 0 := by
  rw [← einstein_zero, einstein_flat]
  simp only [zero_smul]

variable {M N : Mfd 4} {g g' : Lor M} {h : Lor N} {k : ℕ∞ω}
  {U : Set M} {W : Set N} {x : M} {f : M → N}

/-! ## Locality -/

theorem Einstein.congr_mat (hg : g.Einstein Λ k U) (hg' : g'.GoodOn U)
    (h : EqOn g'.mat g.mat U) : g'.Einstein Λ k U where
  toRegular := hg.toRegular.congr_mat hg' h
  ricci x hx := by
    rw [M.ricci_congr (h.eventuallyEq_of_mem (hg.isOpen.mem_nhds hx)), hg.ricci x hx, h hx]

theorem RicciFlat.congr_mat (hg : g.RicciFlat k U) (hg' : g'.GoodOn U)
    (h : EqOn g'.mat g.mat U) : g'.RicciFlat k U :=
  (hg.einstein.congr_mat hg' h).ricciFlat

theorem Vacuum.congr_mat (hg : g.Vacuum k U) (hg' : g'.GoodOn U)
    (h : EqOn g'.mat g.mat U) : g'.Vacuum k U :=
  ⟨hg.toRicciFlat.congr_mat hg' h, hg.connected⟩

theorem Einstein.congr (hg : g.Einstein Λ k U) (h : EqOn g'.cone g.cone U) :
    g'.Einstein Λ k U :=
  hg.congr_mat (hg.toGoodOn.congr h) fun _ hx => congrArg Cone.g (h hx)

theorem RicciFlat.congr (hg : g.RicciFlat k U) (h : EqOn g'.cone g.cone U) :
    g'.RicciFlat k U :=
  hg.congr_mat (hg.toGoodOn.congr h) fun _ hx => congrArg Cone.g (h hx)

theorem Vacuum.congr (hg : g.Vacuum k U) (h : EqOn g'.cone g.cone U) :
    g'.Vacuum k U :=
  ⟨hg.toRicciFlat.congr h, hg.connected⟩

/-! ## Reversal and scaling -/

theorem Einstein.reverse (hg : g.Einstein Λ k U) : g.reverse.Einstein Λ k U :=
  ⟨hg.toRegular.reverse, hg.ricci⟩

theorem RicciFlat.reverse (hg : g.RicciFlat k U) : g.reverse.RicciFlat k U :=
  ⟨hg.toRegular.reverse, hg.ricci⟩

theorem Vacuum.reverse (hg : g.Vacuum k U) : g.reverse.Vacuum k U :=
  ⟨hg.toRicciFlat.reverse, hg.connected⟩

theorem Einstein.scale (hg : g.Einstein Λ k U) {r : ℝ} (hr : 0 < r) :
    (g.scale r).Einstein (Λ / r) k U where
  toRegular := hg.toRegular.scale hr
  ricci x hx := by
    rw [Lor.scale_mat, M.ricci_smul hr.ne', hg.ricci x hx, Pi.smul_apply,
      smul_smul, div_mul_cancel₀ _ hr.ne']

theorem RicciFlat.scale (hg : g.RicciFlat k U) {r : ℝ} (hr : 0 < r) :
    (g.scale r).RicciFlat k U := by
  rw [← einstein_zero]
  simpa only [zero_div] using hg.einstein.scale hr

theorem Vacuum.scale (hg : g.Vacuum k U) {r : ℝ} (hr : 0 < r) :
    (g.scale r).Vacuum k U :=
  ⟨hg.toRicciFlat.scale hr, hg.connected⟩

/-! ## Vacuum along a local isometry -/

variable [CurvatureAPI]

theorem LocalIso.riemann (hf : g.LocalIso h 2 U W f)
    (hh : h.Regular 2 W) (hx : x ∈ U) :
    M.riemann g.mat x = pull4 (N.riemann h.mat (f x)) (jac M N f x) := by
  rw [← M.riemann_congr (hf.eventuallyEq_mat hx)]
  exact (hh.isMetricAt (hf.mapsTo hx)).riemann_pullback (hf.cdAt hx) (hf.det _ hx)

theorem LocalIso.ricci (hf : g.LocalIso h 2 U W f)
    (hh : h.Regular 2 W) (hx : x ∈ U) :
    M.ricci g.mat x = pull (N.ricci h.mat (f x)) (jac M N f x) := by
  rw [← M.ricci_congr (hf.eventuallyEq_mat hx)]
  exact (hh.isMetricAt (hf.mapsTo hx)).ricci_pullback (hf.cdAt hx) (hf.det _ hx)

theorem LocalIso.einstein (hf : g.LocalIso h k U W f)
    (hk : 2 ≤ k) (hh : h.Einstein Λ k W) (hr : Reg M 2) :
    g.Einstein Λ k U where
  toRegular := hf.regular hh.toRegular hr
  ricci x hx := by
    rw [(hf.of_le hk).ricci (hh.of_le hk).toRegular hx,
      hh.ricci _ (hf.mapsTo hx), smul_pull, hf.mat hx]

theorem LocalIso.ricciFlat (hf : g.LocalIso h k U W f)
    (hk : 2 ≤ k) (hh : h.RicciFlat k W) (hr : Reg M 2) :
    g.RicciFlat k U :=
  (hf.einstein hk hh.einstein hr).ricciFlat

theorem LocalIso.vacuum (hf : g.LocalIso h k U W f)
    (hk : 2 ≤ k) (hh : h.RicciFlat k W) (hr : Reg M 2) (hc : IsConnected U) :
    g.Vacuum k U :=
  ⟨hf.ricciFlat hk hh hr, hc⟩

theorem LocalIso.einstein_image (hf : g.LocalIso h k U W f)
    (hk : 2 ≤ k) (hg : g.Einstein Λ k U) (hr : Reg N 2) :
    h.Einstein Λ k (f '' U) := by
  apply einstein_of_locally hr hf.isOpen_image
  intro y hy
  obtain ⟨S, hy, _, s, hs, _⟩ := hf.exists_section hy
  exact ⟨S, hy, hs.einstein hk hg hr⟩

theorem LocalIso.ricciFlat_image (hf : g.LocalIso h k U W f)
    (hk : 2 ≤ k) (hg : g.RicciFlat k U) (hr : Reg N 2) :
    h.RicciFlat k (f '' U) :=
  (hf.einstein_image hk hg.einstein hr).ricciFlat

theorem LocalIso.vacuum_image (hf : g.LocalIso h k U W f)
    (hk : 2 ≤ k) (hg : g.Vacuum k U) (hr : Reg N 2) :
    h.Vacuum k (f '' U) :=
  ⟨hf.ricciFlat_image hk hg.toRicciFlat hr, hg.connected.image _ hf.continuousOn⟩

/-! ## Pullback and charts -/

theorem Einstein.pullback (hh : h.Einstein Λ k W) (hk : 2 ≤ k)
    (hr : Reg M 2) (ho : IsOpen U)
    (hm : MapsTo f U W) (hc : CdOn M N (k + 1) f U)
    (hd : ∀ x ∈ U, (jac M N f x).det ≠ 0) :
    (h.pullback M f).Einstein Λ k U :=
  (localIso_pullback ho hm hc hd).einstein hk hh hr

theorem RicciFlat.pullback (hh : h.RicciFlat k W) (hk : 2 ≤ k)
    (hr : Reg M 2) (ho : IsOpen U)
    (hm : MapsTo f U W) (hc : CdOn M N (k + 1) f U)
    (hd : ∀ x ∈ U, (jac M N f x).det ≠ 0) :
    (h.pullback M f).RicciFlat k U :=
  (localIso_pullback ho hm hc hd).ricciFlat hk hh hr

variable {e : OpenPartialHomeomorph M (V 4)}

theorem Einstein.inChart (hg : g.Einstein Λ k U) (hk : 2 ≤ k)
    (he : IsChart M (k + 1) e) (hs : e.source ⊆ U) :
    (g.inChart e).Einstein Λ k e.target :=
  ((g.isoEmb_chart_symm he).maps (e.symm.mapsTo.mono_right hs)).einstein hk hg reg_flat

theorem RicciFlat.inChart (hg : g.RicciFlat k U) (hk : 2 ≤ k)
    (he : IsChart M (k + 1) e) (hs : e.source ⊆ U) :
    (g.inChart e).RicciFlat k e.target :=
  (hg.einstein.inChart hk he hs).ricciFlat

theorem Einstein.inChartOn (hg : g.Einstein Λ k U) (hk : 2 ≤ k)
    (he : IsChart M (k + 1) e) :
    (g.inChart e).Einstein Λ k (e.target ∩ e.symm ⁻¹' U) :=
  ((g.isoEmb_chart_symm he).mono (e.symm.isOpen_inter_preimage hg.isOpen)
    inter_subset_left (fun _ hz => hz.2)).einstein hk hg reg_flat

theorem RicciFlat.inChartOn (hg : g.RicciFlat k U) (hk : 2 ≤ k)
    (he : IsChart M (k + 1) e) :
    (g.inChart e).RicciFlat k (e.target ∩ e.symm ⁻¹' U) :=
  (hg.einstein.inChartOn hk he).ricciFlat

end Lor

/-! ## Upgrade -/

namespace Coord
open SmoothBranching.Extensions

variable {n : ℕ} {f : V n → V n} {S : Set (V n)} {k : ℕ∞ω}

private theorem succ_iff (ho : IsOpen S) (hf : ContDiffOn ℝ 2 f S) (hk : k ≠ ω) :
    ContDiffOn ℝ (k + 1) f S ↔ ContDiffOn ℝ k (jacmat f) S := by
  have hJ : jacmat f = (matCL n n).symm ∘ fderiv ℝ f := by
    rw [jacmat_eq_jac]; rfl
  rw [contDiffOn_succ_iff_fderiv_of_isOpen ho, hJ,
    (matCL n n).symm.comp_contDiffOn_iff]
  exact ⟨And.right ∘ And.right,
    fun h => ⟨hf.differentiableOn (by decide), fun hω => (hk hω).elim, h⟩⟩

variable [CurvatureAPI] {g h : V n → Mat n n}

private theorem step (hk : k ≠ ω) (ho : IsOpen S)
    (hg : ∀ x ∈ S, IsMetricAt (k + 1) g x)
    (hh : ∀ x ∈ S, IsMetricAt (k + 1) h (f x))
    (hf : ContDiffOn ℝ 2 f S) (he : EqOn (pullback f h) g S)
    (hc : ContDiffOn ℝ (k + 1) f S) :
    ContDiffOn ℝ (k + 1 + 1) f S := by
  -- Bootstrap using the formula for dJ, the derivative of the Jacobian matrix.
  have hJ₁ : ContDiffOn ℝ 1 (jacmat f) S :=
    (succ_iff ho hf (by decide)).mp hf
  have hJ := (succ_iff ho hf hk).mp hc
  rw [succ_iff ho hf (by simpa using hk), contDiffOn_succ_iff_fderiv_of_isOpen ho]
  refine ⟨hJ₁.differentiableOn one_ne_zero, fun hω => (hk hω).elim,
    contDiffOn_clm_apply.mpr fun v => (matCL n n).comp_contDiffOn_iff.mp
      (contDiffOn_clm_apply.mpr fun w => ?_)⟩
  change ContDiffOn ℝ k (fun x => (fderiv ℝ (jacmat f) x v) *ᵥ w) S
  have rhs : ContDiffOn ℝ k (fun x => jacmat f x *ᵥ christApply g x v w -
      christApply h (f x) (jacmat f x *ᵥ v) (jacmat f x *ᵥ w)) S := by
    rw [ho.contDiffOn_iff]
    intro x hx
    have J := hJ.contDiffAt (ho.mem_nhds hx)
    have F := (hc.contDiffAt (ho.mem_nhds hx)).of_le (show k ≤ k + 1 from le_self_add)
    exact (J.matrix_mulVec ((hg x hx).christApply_contDiffAt le_rfl contDiffAt_id
      contDiffAt_const contDiffAt_const)).sub
        ((hh x hx).christApply_contDiffAt le_rfl F (J.matrix_mulVec contDiffAt_const)
          (J.matrix_mulVec contDiffAt_const))
  refine rhs.congr fun x hx => ?_
  have hd := (hg x hx).det_ne
  rw [← he hx] at hd
  have hpb := ((hh x hx).of_le le_add_self).christApply_pullback
    (hf.contDiffAt (ho.mem_nhds hx)) (pull_det_ne_iff.mp hd).2 v w
  rw [christApply_congr (he.eventuallyEq_of_mem (ho.mem_nhds hx))] at hpb
  exact eq_sub_of_add_eq' hpb.symm

theorem upgrade (hk : k ≠ ω) (ho : IsOpen S)
    (hg : ∀ x ∈ S, IsMetricAt k g x)
    (hh : ∀ x ∈ S, IsMetricAt k h (f x))
    (hf : ContDiffOn ℝ 2 f S) (he : EqOn (pullback f h) g S) :
    ContDiffOn ℝ (k + 1) f S := by
  have ind (m : ℕ) (hm : m ≤ k) : ContDiffOn ℝ (m + 1) f S := by
    induction m with
    | zero => exact hf.of_le (by decide)
    | succ m ih =>
      rw [Nat.cast_succ] at hm ⊢
      exact step (by simp) ho (fun x hx => (hg x hx).of_le hm)
        (fun x hx => (hh x hx).of_le hm) hf he (ih (le_self_add.trans hm))
  cases k using WithTop.recTopCoe with
  | top => exact (hk rfl).elim
  | coe k =>
    cases k using ENat.recTopCoe with
    | coe m => exact ind m le_rfl
    | top =>
      exact contDiffOn_infty.mpr fun m =>
        (ind m (WithTop.coe_le_coe.mpr le_top)).of_le le_self_add

end Coord

namespace Mfd

variable {n : ℕ} {M N : Mfd n} {g : M → Mat n n} {h : N → Mat n n}
  {f : M → N} {U : Set M} {k : ℕ∞ω}

theorem upgrade [CurvatureAPI] (hk : k ≠ ω) (ho : IsOpen U)
    (hg : ∀ x ∈ U, M.IsMetricAt k g x)
    (hh : ∀ x ∈ U, N.IsMetricAt k h (f x))
    (hf : CdOn M N 2 f U)
    (he : EqOn (M.pullback N f h) g U) :
    CdOn M N (k + 1) f U := by
  intro x hx
  unfold CdWithinAt
  refine ⟨hf.continuousOn x hx, fun p q hp hq => ?_⟩
  let S := M.chart p '' ((M.chart p).source ∩ (U ∩ f ⁻¹' (N.chart q).source))
  have hs : IsOpen S :=
    (M.chart p).isOpen_image_of_subset_source
      ((M.chart p).open_source.inter
        (hf.continuousOn.isOpen_inter_preimage ho (N.chart q).open_source)) inter_subset_left
  suffices ContDiffOn ℝ (k + 1) (inCharts M N f p q) S from
    (this.contDiffAt (hs.mem_nhds ⟨x, ⟨hp, hx, hq⟩, rfl⟩)).contDiffWithinAt
  apply Coord.upgrade (g := M.inChart g (M.chart p)) (h := N.inChart h (N.chart q)) hk hs
  · rintro _ ⟨y, ⟨hy, hyU, _⟩, rfl⟩
    exact (hg y hyU).chart hy
  · rintro _ ⟨y, ⟨hy, hyU, hy'⟩, rfl⟩
    simp only [inCharts, Function.comp_apply, (M.chart p).left_inv hy]
    exact (hh y hyU).chart hy'
  · rintro _ ⟨y, ⟨hy, hyU, hy'⟩, rfl⟩
    exact ((hf.cdAt (ho.mem_nhds hyU)).contDiffAt hy hy').contDiffWithinAt
  · rintro _ ⟨y, ⟨hy, hyU, hy'⟩, rfl⟩
    rw [← (inChart_pullback ((hf.cdAt (ho.mem_nhds hyU)).of_le (by decide)) hy hy' h).eq_of_nhds]
    unfold inChart pullback
    rw [(M.chart p).left_inv hy, ← he hyU]
    rfl

end Mfd

namespace Lor

variable [CurvatureAPI] {M N : Mfd 4} {g : Lor M} {h : Lor N}
  {U : Set M} {W : Set N} {f : M → N} {k : ℕ∞ω}

theorem LocalIso.upgrade (hf : g.LocalIso h 1 U W f) (hk : k ≠ ω)
    (hg : g.Regular k U) (hh : h.Regular k W) :
    g.LocalIso h k U W f :=
  { hf with
    cd := Mfd.upgrade hk hf.isOpen (fun _ hx => hg.isMetricAt hx)
      (fun _ hx => hh.isMetricAt (hf.mapsTo hx)) hf.cd (fun _ hx => hf.mat hx) }

theorem IsoEmb.upgrade (hf : g.IsoEmb h 1 U W f) (hk : k ≠ ω)
    (hg : g.Regular k U) (hh : h.Regular k W) :
    g.IsoEmb h k U W f :=
  ⟨hf.toLocalIso.upgrade hk hg hh, hf.injOn⟩

end Lor

/-! ## Rigidity -/

namespace Lor

variable [GeoAPI] {M N : Mfd 4} {g : Lor M} {h : Lor N}
  {U S : Set M} {W : Set N} {f a : M → N} {x y : M}

/-- Two local isometries with the same one-jet at x agree as germs all along
any connected set in their common domain containing x. -/
theorem LocalIso.rigid (hf : g.LocalIso h 1 U W f) (ha : g.LocalIso h 1 U W a)
    (hg : g.Regular 2 U) (hh : h.Regular 2 W)
    (hs : S ⊆ U) (hc : IsPreconnected S)
    (hx : x ∈ S) (he : f x = a x) (hj : jac M N f x = jac M N a x)
    (hy : y ∈ S) :
    f =ᶠ[𝓝 y] a := by
  let P (z w : M) := f z = a z → jac M N f z = jac M N a z → f =ᶠ[𝓝 w] a
  refine hc.induction₂' P ?_ ?_ hx hy he hj
  · intro z hz
    obtain ⟨T, hn, hzT, hsub⟩ := hg.exists_normal (hs hz) univ_mem
    have hsub' := hsub.trans inter_subset_left
    have hlocal {p q} (hp : p ∈ T) (hq : q ∈ T) : P p q := by
      intro he hj
      filter_upwards [hn.isOpen.mem_nhds hq] with r hr
      have hl := hn.lives_log hp hr
      have ht : tangentMap M N f (g.log T p r) = tangentMap M N a (g.log T p r) := by
        unfold tangentMap
        rw [log_base, he, hj]
      rw [← hn.exp_log hp hr, (hf.restrict hn.isOpen hsub').map_exp hn.toRegular hh hl,
        (ha.restrict hn.isOpen hsub').map_exp hn.toRegular hh hl, ht]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hn.isOpen.mem_nhds hzT)] with w hw
    exact ⟨hlocal hzT hw, hlocal hw hzT⟩
  · intro p q r _ _ _ hpq hqr he hj
    have h := hpq he hj
    exact hqr h.eq_of_nhds (jac_congr h)

theorem LocalIso.eqOn (hf : g.LocalIso h 1 U W f) (ha : g.LocalIso h 1 U W a)
    (hg : g.Regular 2 U) (hh : h.Regular 2 W) (hc : IsPreconnected U)
    (hx : x ∈ U) (he : f x = a x) (hj : jac M N f x = jac M N a x) :
    EqOn f a U :=
  fun _ hy => (hf.rigid ha hg hh Subset.rfl hc hx he hj hy).eq_of_nhds

end Lor

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
