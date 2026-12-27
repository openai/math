module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.PolarPure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.System
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Hol
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Frames
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Polarization criterion over the universal cover
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Filter Topology Matrix

variable {ι : Type} [Fintype ι]
  {X : Type} [TopologicalSpace X]

/-- Polarized variation over a universal cover, criterion by
horizontal extensions through every vector of every step. -/
structure Varies (π : X → ℂ) (B : Matrix ι ι ℂ)
    (F : X → ℤ → Submodule ℂ (ι → ℂ)) : Prop where
  continuous : Continuous π
  pure (x) : PurePol B (F x)
  extend (x p v) (hv : v ∈ F x p) :
    ∃ f : ℂ → ι → ℂ, f (π x) = v ∧ AnalyticAt ℂ f (π x) ∧
      (∀ᶠ y in 𝓝 x, f (π y) ∈ F y p) ∧ deriv f (π x) ∈ F x (p-1)

namespace Varies

open PurePol

variable [DecidableEq ι] {π : X → ℂ} {B : Matrix ι ι ℂ}
  {F : X → ℤ → Submodule ℂ (ι → ℂ)} {w : ι → ℤ} {g : Matrix ι ι ℂ}

theorem matrix (h : Varies π B F) {x : X} (hg : Signed B (F x) w g) :
    ∃ a : ℂ → Matrix ι ι ℂ,
      (∀ i, AnalyticAt ℂ (fun z ↦ (a z).col i) (π x)) ∧
      (∀ᶠ y in 𝓝 x, IsUnit (a (π y)) ∧ ∀ i, (a (π y)).col i ∈ F y (w i)) ∧
      (∀ i, deriv (fun z ↦ (a z).col i) (π x) ∈ F x (w i - 1)) := by
  choose f hfg hf he hd using fun i ↦ h.extend _ _ _ (hg.col i)
  let a : ℂ → Matrix ι ι ℂ := fun z ↦ of fun j i ↦ f i z j
  refine ⟨a, hf, Eventually.and ?_ (eventually_all.mpr he), hd⟩
  have hc : ContinuousAt a (π x) := by
    change ContinuousAt (fun z j i ↦ f i z j) (π x)
    exact continuousAt_pi.mpr fun j ↦ continuousAt_pi.mpr fun i ↦
      continuousAt_pi.mp (hf i).continuousAt j
  have hd : ContinuousAt (fun y ↦ (a (π y)).det) x :=
    continuous_id.matrix_det.continuousAt.comp (hc.comp h.continuous.continuousAt)
  simp_rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  refine hd.eventually_ne ?_
  have e : a (π x) = g := Matrix.ext fun j i ↦ congrFun (hfg i) j
  simpa [isUnit_iff_isUnit_det, ← e] using hg.unit

theorem uniform [ConnectedSpace X] (h : Varies π B F) :
    ∃ w, ∀ x, ∃ g, Signed B (F x) w g := by
  let z : X := Classical.ofNonempty
  obtain ⟨w, hw⟩ := (h.pure z).signed
  have : IsLocallyConstant (fun x ↦ ∃ g, Signed B (F x) w g) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨_, _, hg⟩ := (h.pure x).signed
    obtain ⟨_, _, he, _⟩ := h.matrix hg
    filter_upwards [he] with y hy
    exact propext ((h.pure x).signed_iff_of (h.pure y) hg hy.1 hy.2 w).symm
  exact ⟨w, fun x ↦ this.apply_eq_of_preconnectedSpace z x ▸ hw⟩

end Varies

open VHS

namespace PurePol
variable [DecidableEq ι] {B : Matrix ι ι ℂ}
  {F : Fil ι} {w : ι → ℤ} {g : Matrix ι ι ℂ}

theorem frames (h : PurePol B F) (hg : Signed B F w g) : Frames w F g := by
  refine ⟨hg.unit, funext fun p ↦ le_antisymm ?_ ?_⟩
  · intro x hx
    rw [(frames_colFil w hg.unit).mem_iff]
    exact h.coeff_zero hg _ fun y hy ↦ by
      rw [mat_mulVec_inv hg.unit]
      exact h.orth _ hy hx
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    exact h.anti hi (hg.col i)

theorem opposed (h : PurePol B F) (hg : Signed B F w g) : Opposed w B F := by
  refine ⟨g, ⟨h.frames hg, hg.gram⟩, fun i ↦ ?_⟩
  rw [mem_colPure hg.unit]
  intro j hj
  let v := g⁻¹ *ᵥ star (g.col i)
  have : (gᴴ *ᵥ B *ᵥ g *ᵥ v) j = 0 := by
    rw [show v = _ from rfl, mat_mulVec_inv hg.unit]
    exact h.vanish (hg.col j) (hg.bar j) (hg.bar i)
      (by rw [star_star, neg_neg]; exact hg.col i) hj
  rw [mulVec_mulVec, mulVec_mulVec, hg.gram, mulVec_diagonal] at this
  exact (mul_eq_zero.mp this).resolve_left (zpow_ne_zero _ (by simp))

end PurePol

namespace Varies
open BSD.Common.TruncPath

variable {U : Set ℂ} {a : U} {B : Matrix ι ι ℂ} {F : Univ a → Fil ι}

/-- Globalize over the universal cover. -/
private theorem criterionAux [DecidableEq ι]
    (h : Varies (fun x : Univ a ↦ (x.proj : ℂ)) B F) :
    ∃ w, (∀ x, Opposed w B (F x)) ∧
      ∀ {f : ℂ → Univ a} {z : ℂ}, PlotAt f z →
        ∃ g : ℂ → Matrix ι ι ℂ,
          (∀ i, AnalyticAt ℂ (fun t ↦ (g t).col i) z) ∧
          (∀ᶠ t in 𝓝 z, Frames w (F (f t)) (g t)) ∧
          (∀ i, deriv (fun t ↦ (g t).col i) z ∈ F (f z) (w i - 1)) := by
  obtain ⟨w, hw⟩ := h.uniform
  choose G hG using hw
  refine ⟨w, fun x ↦ (h.pure x).opposed (hG x), ?_⟩
  intro f z hf
  obtain ⟨m, hm, he, hd⟩ := h.matrix (hG (f z))
  let π := fun t ↦ ((f t).proj : ℂ)
  have hπ : AnalyticAt ℂ π z := hf.analytic
  change ∀ i, AnalyticAt ℂ (fun t ↦ (m t).col i) (π z) at hm
  refine ⟨m ∘ π, fun i ↦ (hm i).comp hπ, ?_, fun i ↦ ?_⟩
  · filter_upwards [hf.continuous.self_of_nhds.eventually he] with t ht
    exact ((h.pure _).frames (hG _)).change ht.1 ht.2
  · have hcol : AnalyticAt ℂ (fun t ↦ (m t).col i) (π z) := hm i
    change deriv ((fun t ↦ (m t).col i) ∘ π) z ∈ _
    rw [(hcol.differentiableAt.hasDerivAt.scomp _ hπ.differentiableAt.hasDerivAt).deriv]
    exact Submodule.smul_mem _ _ (hd i)

open Path.Homotopic.Quotient

/-- Criterion by local Gauss-Manin. The input hypothesis only deals
with parallel families of paths on open subsets. -/
theorem of_gm (hU : IsOpen U) (hpure : ∀ x, PurePol B (F x))
    (hgm : ∀ (D : Set ℂ), IsOpen D →
      ∀ (i : C(D,U)), (∀ z, (i z : ℂ) = z) →
      ∀ (q : ∀ z, Arc a (i z)),
      (∀ z w (s : Arc z w), (q z).trans (s.map i) = q w) →
      ∀ z p v, v ∈ F ⟨i z, q z⟩ p →
      ∃ f : ℂ → ι → ℂ, f z = v ∧ AnalyticAt ℂ f (z : ℂ) ∧
        (∀ᶠ w : D in 𝓝 z, f w ∈ F ⟨i w, q w⟩ p) ∧
        deriv f (z : ℂ) ∈ F ⟨i z, q z⟩ (p-1)) :
    Varies (fun x : Univ a ↦ (x.proj : ℂ)) B F where
  continuous := continuous_subtype_val.comp Univ.continuous_proj
  pure := hpure
  extend x p v hv := by
    obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.mp hU _ x.proj.property
    let D := Metric.ball (x.proj : ℂ) r
    let z : D := ⟨x.proj, Metric.mem_ball_self hr⟩
    have hopen : IsOpen D := Metric.isOpen_ball
    let i : C(D,U) :=
      ⟨fun w ↦ ⟨w, hr' w.property⟩, continuous_subtype_val.subtype_mk _⟩
    have : ContractibleSpace D := (convex_ball _ _).contractibleSpace ⟨z, z.property⟩
    let t (w) : Arc z w := .mk (PathConnectedSpace.somePath _ _)
    let q (w) : Arc a (i w) := x.q.trans ((t w).map i)
    have hq (u w) (s : Arc u w) : (q u).trans (s.map i) = q w := by
      unfold q
      rw [trans_assoc, ← map_trans, Subsingleton.elim ((t u).trans s) (t w)]
    have he : (⟨i z, q z⟩ : Univ a) = x := by
      have h : q z = x.q := by
        unfold q
        rw [Subsingleton.elim (t z) (.refl _)]
        exact trans_refl _
      exact congrArg (Univ.mk x.proj) h
    obtain ⟨f, hf, ha, hevent, hd⟩ := hgm D hopen i (fun _ ↦ rfl) q hq z p v (he.symm ▸ hv)
    rw [he] at hd
    refine ⟨f, hf, ha, ?_, hd⟩
    let W : Set U := Subtype.val ⁻¹' D
    have hW : IsOpen W := hopen.preimage continuous_subtype_val
    rw [show 𝓝 z = comap Subtype.val (𝓝 (z : ℂ)) from nhds_subtype_eq_comap] at hevent
    obtain ⟨N, hN, hsub⟩ := hevent
    have hc := (continuous_subtype_val.comp (Univ.continuous_proj (a := a))).continuousAt (x := x)
    filter_upwards [(x.open_sheet hW).mem_nhds (x.mem_sheet z.property), hc hN] with y hy hy'
    obtain ⟨s, hs, hsy⟩ := hy
    let w : D := ⟨y.proj, show y.proj ∈ W by simpa using hs 1⟩
    let s' : Path z w := ⟨
      ⟨fun u ↦ ⟨s u, hs u⟩, by fun_prop⟩,
      Subtype.ext (congrArg (Subtype.val : U → ℂ) s.source),
      Subtype.ext (congrArg (Subtype.val : U → ℂ) s.target)⟩
    have hw : q w = y.q := by
      unfold q
      rw [Subsingleton.elim (t w) (.mk s')]
      exact hsy
    have hyf : f w ∈ F ⟨i w, q w⟩ p := hsub (a := w) hy'
    rw [show (⟨i w, q w⟩ : Univ a) = y from congrArg (Univ.mk y.proj) hw] at hyf
    exact hyf

/-- The GM-extension and pure-polarization hypotheses imply all the
analytic variation requirements of `System`. -/
theorem criterion [DecidableEq ι]
    (h : Varies (fun x : Univ a ↦ (x.proj : ℂ)) B F) :
    ∃ w, (∀ x, Opposed w B (F x)) ∧
      ∀ {f : ℂ → Univ a} {z : ℂ}, PlotAt f z →
        HolFilAt w (F ∘ f) z ∧ HorizAt (F ∘ f) z := by
  obtain ⟨w, hw, hr⟩ := h.criterionAux
  refine ⟨w, hw, ?_⟩
  intro f z hf
  obtain ⟨g, hg, he, hd⟩ := hr hf
  have ha := analytic_col_iff.mpr hg
  exact ⟨⟨g, ha, he⟩, (horizAt_iff_columns ha he).mpr hd⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Varies
