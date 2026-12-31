module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPClosedPairs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRHGeom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ClosedPrep.GlobalPClosedCovariance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK.Q1HKCut
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPClosedGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.SobBundleFoundation
public import Mathlib.RingTheory.Finiteness.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntFieldDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntChain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobProductsNemy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobProductsIntMul
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcExtend
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK.Q1HK
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.Bundle

/-!
# Closed-manifold constraint estimates for simultaneous preparation

Estimates in the semilinear formulation
(`HK`; see `Global.P.Closed.Covariance`), building on `Pairs`. We do
everything except the model ends and actual assembly of equations —
for those see `Seams`, `PrepAPI`. Three parts:
* Pair calculus in local Sobolev norms (`sob`, `Bound.h...`).
* Estimates for HK in such norms (`coordX`, `Bound.x...`),
  including a cutoff insertion error.
* Global, i.e., exterior (closed-manifold) estimates
  (`outside`, `source`; bundle norms); in particular on the
  nonlinearity `Background.rem`, and local Lipschitz results.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ClosedPrep

set_option autoImplicit false
open Filter Topology
open scoped Accelerate FastAdditive

-- Shortcut the search for finite dimensionality in normed spaces.

attribute [local instance 2100] Module.Finite.self Module.Finite.prod Module.Finite.pi
  ContinuousLinearMap.instModuleFinite

/-!
## Local Sobolev estimates on pairs
-/

section

open Set
open scoped ContDiff

variable {j k : ℕ} {U V : Set (X 3)}

structure Region (U : Set (X 3)) : Prop where
  open_ : IsOpen U
  geom : ∃ L, HGeom U L

structure Alg (j : ℕ) (U : Set (X 3)) : Prop extends Region U where
  high : 3 ≤ j

lemma Region.alg (h : Region U) (hj : 3 ≤ j) : Alg j U := ⟨h, hj⟩

lemma Region.ball (x : X 3) {r : ℝ} (hr : 0 < r) : Region (Metric.ball x r) :=
  ⟨Metric.isOpen_ball, (lipDomain_ball x hr).hGeom Metric.isBounded_ball⟩

lemma Region.compact (h : Region U) : IsCompact (closure U) :=
  h.geom.choose_spec.isBounded.isCompact_closure

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

abbrev sob (j : ℕ) (U : Set (X 3)) : RawSpace (X 3 → E) := hOnSpace j U E

lemma as_HOn {f : X 3 → E} (hf : (sob j U).Has f) : HOn j f U := hf

lemma Region.has (h : Region U) (j : ℕ) {f : X 3 → E} (hf : ContDiff ℝ ∞ f) :
    (sob j U).Has f :=
  let h' : COn j f (closure U) := fun _ _ =>
    (hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  (h'.hOn h.compact).mono subset_closure

section Basic
variable {f g : X 3 → E} {r : ℝ}

lemma sob_restrict (h : (sob j U).Bd r f) (hV : V ⊆ U) : (sob j V).Bd r f :=
  let hf := as_HOn h.has
  ⟨hf.mono hV, (hf.mem.norm_mono hV).trans h.le⟩

lemma sob_eq (h : (sob j U).Bd r f) (he : EqOn f g U) : (sob j U).Bd r g := by
  have hf := as_HOn h.has
  refine ⟨hf.congr he, le_of_eq_of_le (hf.mem.norm_congr ?_).symm h.le⟩
  exact (MeasureTheory.ae_restrict_mem isOpen_interior.measurableSet).mono
    fun _ hx => he (interior_subset hx)

lemma Region.cOn (h : Region U) (hf : (sob j U).Has f) (k : ℕ) (hj : 3 + 2*k < 2*j) :
    COn k f U := by
  simpa only [h.open_.interior_eq] using (as_HOn hf).cOn hj

lemma Alg.C₁ (h : Alg j U) (hf : (sob j U).Has f) : COn 1 f U :=
  h.cOn hf 1 (by have := h.high; omega)

end Basic

variable {τ a b : ℋ ℝ}

namespace Bound

variable {f f' : ℋ (Bool → X 3 → E)}
  {g : ℋ (Bool → X 3 → F)}

lemma hlow (hf : Bound τ (sob j U) a f) (hk : k ≤ j) :
    Bound τ (sob k U) a f :=
  ⟨fun c => (hf.bd c).hLower hk, hf.diff.hLower hk⟩

lemma hres (hf : Bound τ (sob j U) a f) (hV : V ⊆ U) :
    Bound τ (sob j V) a f :=
  ⟨fun c => (hf.bd c).hMono (Ev.const_iff.mpr hV), hf.diff.hMono (Ev.const_iff.mpr hV)⟩

lemma heq (hf : Bound τ (sob j U) a f)
    (he : ∀ c, Ev (∀ x ∈ U, f c x = f' c x)) :
    Bound τ (sob j U) a f' :=
  ⟨fun c => (hf.bd c).hEq ((he c).mono fun h x => h x),
    hf.diff.hEq (((he true).and (he false)).mono fun h x hx =>
      congrArg₂ _ (h.1 x hx) (h.2 x hx))⟩

lemma hpd (hf : Bound τ (sob j U) a f) (hu : Alg j U) (p : Fin 3) :
    Bound τ (sob (j-1) U) a (fun c => pd p (f c)) := by
  obtain _|j := j
  · exact False.elim (by have := hu.high; omega)
  have hc (c) : Ev (COn 1 (f c) U) := (hf.bd c).has.mono fun h => hu.C₁ h
  refine ⟨fun c => (hf.bd c).hPd (hc c) p,
    (hf.diff.hPd (hf.diff.has.mono fun h => hu.C₁ h) p).hEq ?_⟩
  exact ((hc true).and (hc false)).mono fun h x hx =>
    pd_sub p (h.1 x hx).diff1 (h.2 x hx).diff1

lemma hclm (hf : Bound τ (sob j U) a f) (L : E →L[ℝ] F) :
    Bound τ (sob j U) a (fun c x => L (f c x)) :=
  ⟨fun c => (hf.bd c).hClm L,
    (hf.diff.hClm L).congr (.all (funext fun _ => map_sub L _ _))⟩

lemma hpair (hf : Bound τ (sob j U) a f) (hg : Bound τ (sob j U) a g) :
    Bound τ (sob j U) a (fun c x => (f c x, g c x)) :=
  ⟨fun c => (hf.bd c).hPair (hg.bd c), hf.diff.hPair hg.diff⟩

lemma hpi {α : Type} [Fintype α] {v : ℋ (Bool → α → X 3 → E)}
    (hv : ∀ p, Bound τ (sob j U) a (fun c => v c p)) :
    Bound τ (sob j U) a (fun c x p => v c p x) :=
  ⟨fun c => .hPi fun p => (hv p).bd c, .hPi fun p => (hv p).diff⟩

end Bound

omit [FiniteDimensional ℝ E] in
lemma slope_smooth {m : E → F} (hm : ContDiff ℝ ∞ m) : ContDiff ℝ ∞ (slopeMap m) :=
  contDiff_slopeMap (by simpa using hm)

omit [FiniteDimensional ℝ E] in
lemma slope_apply {m : E → F} (hm : ContDiff ℝ ∞ m) (x u : E) :
    slopeMap m (x, u) u = m (x+u) - m x :=
  slopeMap_apply (fun _ _ => (hm.of_le (by decide)).contDiffAt)

omit [FiniteDimensional ℝ E] in
lemma slope_sub {m : E → F} (hm : ContDiff ℝ ∞ m) (x y : E) :
    slopeMap m (y, x-y) (x-y) = m x - m y := by
  rw [slope_apply hm, add_sub_cancel]

namespace Bound
section
variable {f : ℋ (X 3 → E)} {g : ℋ (X 3 → F)}

private lemma hbil_single (hf : RDom (sob j U) f a) (hg : RDom (sob j U) g b)
    (hu : Alg j U) (L : E →L[ℝ] F →L[ℝ] G) :
    RDom (sob j U) (fun x => L (f x) (g x)) (a*b) := by
  obtain ⟨K, hK⟩ := hu.geom
  have hj : 3 + 2*j < 2*(j+j) := by have := hu.high; omega
  obtain ⟨N, C, _, h⟩ := hNorm_bilinear E F G 3 j j j le_rfl le_rfl hj
  refine (RDom.of_bd ?_).trans ((hf.dom.mul_real hg.dom).const_mul (C * K^N * ‖L‖))
  refine (hf.has.and hg.has).mono fun hh => ?_
  rw [← mul_assoc]
  exact ⟨(as_HOn hh.1).bilinear hh.2 hK L le_rfl le_rfl hj,
    h L hK (as_HOn hh.1).mem (as_HOn hh.2).mem⟩

private lemma hcomp_single (hf : RDom (sob j U) f 1)
    (hu : Alg j U) {m : E → F} (hm : ContDiff ℝ ∞ m) :
    RDom (sob j U) (fun x => m (f x)) 1 := by
  obtain ⟨R, _, h⟩ := hf.exists_const
  obtain ⟨K, hK⟩ := hu.geom
  have hj : 3 + 2 < 2*j := by have := hu.high; omega
  have hr : ContDiff ℝ j m := hm.of_le
    (show (↑(j : ℕ∞) : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.mpr le_top)
  obtain ⟨C, _, hc⟩ := hNorm_postcomp_ball hK hj hr R
  refine (RDom.of_bd ?_).trans (.const C)
  evt [h]
  rw [abs_one, mul_one] at h
  exact ⟨(as_HOn h.has).postcomp hK hj (fun _ _ => hr.contDiffAt), hc h.has h.le⟩

end

variable {f : ℋ (Bool → X 3 → E)}
  {g : ℋ (Bool → X 3 → F)}

lemma hbil (hf : Bound τ (sob j U) a f) (hg : Bound τ (sob j U) b g)
    (hu : Alg j U) (L : E →L[ℝ] F →L[ℝ] G) :
    Bound τ (sob j U) (a * b) (fun c x => L (f c x) (g c x)) :=
  hf.hbilinear hg L fun h k => hbil_single h k hu L

lemma happ {L : ℋ (Bool → X 3 → E →L[ℝ] F)} (hL : Bound τ (sob j U) a L)
    (hf : Bound τ (sob j U) b f) (hu : Alg j U) :
    Bound τ (sob j U) (a * b) (fun c x => L c x (f c x)) :=
  hL.hbil hf hu (.id ℝ _)

lemma hsmul {g : ℋ (Bool → X 3 → ℝ)} (hg : Bound τ (sob j U) a g)
    (hf : Bound τ (sob j U) b f) (hu : Alg j U) :
    Bound τ (sob j U) (a * b) (fun c x => g c x • f c x) :=
  hg.hbil hf hu (ContinuousLinearMap.lsmul ℝ ℝ)

lemma hcomp (hf : Bound τ (sob j U) 1 f) (hu : Alg j U) {m : E → F}
    (hm : ContDiff ℝ ∞ m) :
    Bound τ (sob j U) 1 (fun c x => m (f c x)) := by
  refine ⟨fun c => hcomp_single (hf.bd c) hu hm, ?_⟩
  have h := hcomp_single ((hf.bd false).hPair ((hf.bd true).sub (hf.bd false))) hu
    (slope_smooth hm)
  exact ((hbil_single h hf.diff hu (.id ℝ _)).congr_right (.all (one_mul _))).congr
    (.all (funext fun _ => slope_sub hm _ _))

end Bound

omit [FiniteDimensional ℝ F] in
/-- Smooth modification on the bad set, preserving values (and derivatives)
where the discriminator exceeds a threshold. -/
lemma smooth_cut {D : E → ℝ} (hD : Continuous D) {m : E → F}
    (hm : ∀ z, 0 < D z → CAt ⊤ m z) {d : ℝ} (hd : 0 < d) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ z, d < D z → g =ᶠ[𝓝 z] m := by
  obtain ⟨g, hg, he⟩ := COn.extend_closed
    (isClosed_le (continuous_const (y := d)) hD)
    (isOpen_lt (continuous_const (y := 0)) hD)
    (fun _ h => hd.trans_le h) hm
  exact ⟨g, hg, fun z hz => (he z hz.le).symm⟩

namespace Bound
variable {f g : ℋ (Bool → X 3 → E)}

lemma hsafe (hf : Bound τ (sob j U) 1 f) (hu : Alg j U)
    {D : E → ℝ} (hD : Continuous D) {m : E → F}
    (hm : ∀ z, 0 < D z → CAt ⊤ m z) {d : ℝ} (hd : 0 < d)
    (hs : ∀ c, Ev (∀ x ∈ U, d < D (f c x))) :
    Bound τ (sob j U) 1 (fun c x => m (f c x)) := by
  obtain ⟨_, hg, he⟩ := smooth_cut hD hm hd
  exact (hf.hcomp hu hg).heq fun c =>
    (hs c).mono fun h x hx => (he _ (h x hx)).self_of_nhds

lemma hinc (hf : Bound τ (sob j U) 1 f) (hu : Alg j U) {m : E → F}
    (hm : ContDiff ℝ ∞ m)
    (hg : Bound τ (sob j U) a g) (ha : ordinary.Dom a 1) :
    Bound τ (sob j U) a (fun c x => m (f c x + g c x) - m (f c x)) := by
  have h := ((hf.hpair (hg.trans ha)).hcomp hu (slope_smooth hm)).happ hg hu
  exact h.left.congr fun _ => .all (funext fun _ => slope_apply hm _ _)

lemma htaylor (hf : Bound τ (sob j U) 1 f) (hu : Alg j U) {m : E → F}
    (hm : ContDiff ℝ ∞ m)
    (hg : Bound τ (sob j U) a g) (ha : ordinary.Dom a 1) :
    Bound τ (sob j U) (a * a) (fun c x =>
      m (f c x + g c x) - m (f c x) - fderiv ℝ m (f c x) (g c x)) := by
  have h0 := hf.hclm (ContinuousLinearMap.inl ℝ E E)
  have h1 := hg.hclm (ContinuousLinearMap.inr ℝ E E)
  refine ((h0.hinc hu (slope_smooth hm) h1 ha).happ hg hu).congr fun c =>
    .all (funext fun x => ?_)
  simp [slopeMap_zero, slope_apply hm]

end Bound

/-! ### Evaluation -/

variable (E) in
lemma Alg.eval (hu : Alg j U) : ∃ C > 0, ∀ (f : X 3 → E), (sob j U).Has f →
    ∀ x ∈ U, ‖f x‖ ≤ C * (sob j U).size f := by
  obtain ⟨L, hL⟩ := hu.geom
  refine ⟨max 1 (hExtCost E 3 j L), one_pos.trans_le (le_max_left ..), fun f hf x hx =>
    ((as_HOn hf).eval hL (by have := hu.high; omega) hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (hNorm_nonneg ..)

/-! ### Zero extension and scaling -/

lemma sob_extension {f : X 3 → E} {r : ℝ} (h : (sob j U).Bd r f)
    (hs : tsupport f ⊆ interior U) :
    (sob j univ).Bd r f :=
  ⟨(as_HOn h.has).of_tsupport hs,
    ((as_HOn h.has).mem.norm_of_tsupport hs).le.trans h.le⟩

variable {f : ℋ (Bool → X 3 → E)}

lemma Bound.hglobal (hf : Bound τ (sob j U) a f)
    (hs : ∀ c, Ev (tsupport (f c) ⊆ interior U)) :
    Bound τ (sob j univ) a f :=
  ⟨fun c => (hf.bd c).map_le ((hs c).mono fun h hm => sob_extension ⟨hm, le_rfl⟩ h),
   hf.diff.map_le (((hs true).and (hs false)).mono fun h hm =>
     sob_extension ⟨hm, le_rfl⟩ ((tsupport_sub ..).trans (union_subset h.1 h.2)))⟩

/-- A cost for pulling back by a positive dilation. -/
def dilCost (j : ℕ) (s : ℝ) : ℝ := Real.sqrt (|s|⁻¹ ^ 3) * max 1 |s| ^ j

variable {g : ℋ (X 3 → E)}

private lemma hdil_single (hg : RDom (sob j U) g a)
    {s q : ℋ ℝ} (hq : ordinary.Dom (dilCost j s) q)
    (hs : Ev (0 < s ∧ MapsTo (fun x => s • x) V U)) :
    RDom (sob j V) (fun x => g (s • x)) (q*a) :=
  hg.price hq (hs.mono fun h hmem =>
    ⟨(as_HOn hmem).dilate h.1.ne' h.2,
     (as_HOn hmem).mem.norm_dilate h.1.ne' (h.2.mono_left interior_subset)⟩)

lemma Bound.hdil_price (hf : Bound τ (sob j U) a f)
    {s q : ℋ ℝ} (hq : ordinary.Dom (dilCost j s) q)
    (hs : Ev (0 < s ∧ MapsTo (fun x => s • x) V U)) :
    Bound τ (sob j V) (q*a) (fun c x => f c (s • x)) :=
  ⟨fun c => hdil_single (hf.bd c) hq hs,
    (hdil_single hf.diff hq hs).congr_right (.all (mul_assoc ..).symm)⟩

lemma Bound.hdil (hf : Bound τ (sob j U) a f)
    {s : ℝ} (hs : 0 < s) (hm : MapsTo (fun x => s • x) V U) :
    Bound τ (sob j V) a (fun c x => f c (s • x)) :=
  (hf.hdil_price (.const _) (.all ⟨hs, hm⟩)).left

section

variable {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (hj : 5 ≤ j)
  {s : ℋ ℝ} (hs : Ev (0 ≤ s ∧ s*r ≤ R))
include hR hr hj hs

private lemma shrink_sub (hg : RDom (sob j (Metric.ball 0 R)) g a) :
    RDom (sob j (Metric.ball 0 r)) (fun x => g (s • x) - g 0) (s*a) := by
  obtain ⟨C, _, h⟩ := hNorm_dilate_sub E 3 j hj hr hR
  exact hg.price (.const_mul .refl C) (hs.mono fun h' hmem =>
    ⟨(h h'.1 h'.2 hmem).1, (h h'.1 h'.2 hmem).2⟩)

/-- Uniform under shrinking (also for nonstandard factor). -/
lemma shrink (hg : RDom (sob j (Metric.ball 0 R)) g a) :
    RDom (sob j (Metric.ball 0 r)) (fun x => g (s • x)) a := by
  -- Use a fixed full-size dilation to put back the missing constant part.
  let q := R/r
  have hq : 0 < q := div_pos hR hr
  have eq : q*r = R := div_mul_cancel₀ _ hr.ne'
  have hm' : MapsTo (fun x : X 3 => q • x) (Metric.ball 0 r) (Metric.ball 0 R) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg hq.le, ← eq]
    exact mul_lt_mul_of_pos_left hx hq
  have hd : ordinary.Dom s 1 := by
    refine .of_const (C := q) (hs.mono fun h => ?_)
    rw [Real.norm_of_nonneg h.1, abs_one, mul_one]
    exact (le_div_iff₀ hr).mpr h.2
  have h1 := (shrink_sub hR hr hj hs hg).trans (hd.mul_right _)
  have h2 := (shrink_sub hR hr hj (.all ⟨hq.le, eq.le⟩) hg).trans ((Gauge.Dom.const q).mul_right _)
  have h3 := hdil_single hg (.const _) (.all ⟨hq, hm'⟩)
  exact (((h1.sub h2).add h3).congr_right (.all (one_mul _))).congr
    (.all (funext fun _ => by simp))

lemma Bound.hshrink (hf : Bound τ (sob j (Metric.ball 0 R)) a f) :
    Bound τ (sob j (Metric.ball 0 r)) a (fun c x => f c (s • x)) :=
  ⟨fun c => shrink hR hr hj hs (hf.bd c), shrink hR hr hj hs hf.diff⟩

lemma Bound.hshrink_sub (hf : Bound τ (sob j (Metric.ball 0 R)) a f) :
    Bound τ (sob j (Metric.ball 0 r)) (s*a) (fun c x => f c (s • x) - f c 0) :=
  ⟨fun c => shrink_sub hR hr hj hs (hf.bd c),
    ((shrink_sub hR hr hj hs hf.diff).congr_right (.all (mul_assoc ..).symm)).congr
      (.all (funext fun _ => sub_sub_sub_comm ..))⟩

end
end

/-!
## Semilinear constraints: local Sobolev estimates

Local here means on a coordinate region (open bounded Lipschitz). We also
record some elementary identities and the annular error (the cutoff
commutator for the nonlinear operator).
-/

section

open Set Global Global.HK
open scoped ContDiff

abbrev Fields := CData (X 3)
abbrev Slot := Mat 3 × Mat 3

section
variable {P : Type} {v w : CData P} {x : P}

def val (x : P) : CData P →ₗ[ℝ] Slot where
  toFun v := (v.1 x, v.2 x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma val_fst (h : val x v = val x w) : v.1 x = w.1 x := congrArg Prod.fst h
lemma val_snd (h : val x v = val x w) : v.2 x = w.2 x := congrArg Prod.snd h

lemma val_decode (h : val x v = val x w) : val x (decode v) = val x (decode w) := by
  show (decH (v.1 x), decK (v.1 x) (v.2 x)) = _
  rw [val_fst h, val_snd h]; rfl

structure Sym (v : CData P) : Prop where
  H (x : P) : (v.1 x).Symm
  K (x : P) : (v.2 x).Symm

lemma Sym.zero : Sym (0 : CData P) :=
  ⟨fun _ => Mat.Symm.zero, fun _ => Mat.Symm.zero⟩

lemma Sym.add (hv : Sym v) (hw : Sym w) : Sym (v+w) :=
  ⟨fun x => (hv.H x).add (hw.H x), fun x => (hv.K x).add (hw.K x)⟩

lemma Sym.smul (hv : Sym v) (c : ℝ) : Sym (c • v) :=
  ⟨fun x => (hv.H x).smul c, fun x => (hv.K x).smul c⟩

lemma Sym.neg (hv : Sym v) : Sym (-v) :=
  neg_one_smul ℝ v ▸ hv.smul (-1)

lemma Sym.sub (hv : Sym v) (hw : Sym w) : Sym (v-w) := by
  rw [sub_eq_add_neg]; exact hv.add hw.neg

/-- Restrict a raw space to symmetric fields. -/
def sym (S : RawSpace (CData P)) : RawSpace (CData P) where
  Has v := S.Has v ∧ Sym v
  size := S.size
  zero := ⟨S.zero, .zero⟩
  add hv hw := ⟨S.add hv.1 hw.1, hv.2.add hw.2⟩
  smul c _ hv := ⟨S.smul c hv.1, hv.2.smul c⟩
  nonneg hv := S.nonneg hv.1
  add_le hv hw := S.add_le hv.1 hw.1
  size_smul c _ hv := S.size_smul c hv.1

variable {τ a : ℋ ℝ} {f : ℋ (Bool → CData P)} {S : RawSpace (CData P)}

lemma Bound.unsym (hf : Bound τ (sym S) a f) : Bound τ S a f :=
  ⟨fun c => ⟨(hf.bd c).has.mono fun h => h.1, (hf.bd c).dom⟩,
    ⟨hf.diff.has.mono fun h => h.1, hf.diff.dom⟩⟩

lemma Bound.withSym (hf : Bound τ S a f) (hs : ∀ c, Ev (Sym (f c))) :
    Bound τ (sym S) a f :=
  ⟨fun c => ⟨(hf.bd c).has.and (hs c), (hf.bd c).dom⟩,
    ⟨hf.diff.has.and (((hs true).and (hs false)).mono fun h => h.1.sub h.2), hf.diff.dom⟩⟩

end

def flat : Fields := (fun _ => Mat.one 3, 0)

lemma Sym.flat : Sym flat := ⟨fun _ => .one, fun _ => .zero⟩

variable {v w : Fields} {x : X 3}

lemma Sym.dilate (hv : Sym v) (s : ℝ) : Sym (dilate s v) :=
  ⟨fun _ => hv.H _, fun _ => (hv.K _).smul s⟩

lemma eq_phi (Λ : ℝ) (he : ∀ᶠ y in 𝓝 x, val y v = val y w) : phi Λ v x = phi Λ w x :=
  phi_congr Λ (he.mono fun _ => val_fst) (he.mono fun _ => val_snd)

section
variable (f : X 3 → ℝ) (r s : ℝ) (v w : Fields)

lemma val_cut : val x (cut f v) = f x • val x v := rfl

lemma dil_add : dilate s (v+w) = dilate s v + dilate s w :=
  Prod.ext rfl (funext fun _ => smul_add ..)

lemma dil_flat : dilate s flat = flat := Prod.ext rfl (funext fun _ => smul_zero s)

lemma dil_one : dilate 1 v = v := by simp [dilate]

lemma dil_comp : dilate r (dilate s v) = dilate (r*s) v := by
  simp only [dilate, smul_smul, mul_comm s r]

lemma dil_inv {s} (hs : s ≠ 0) : dilate s (dilate s⁻¹ v) = v := by
  rw [dil_comp, mul_inv_cancel₀ hs, dil_one]

lemma val_dil {v w} (h : val (s • x) v = val (s • x) w) :
    val x (dilate s v) = val x (dilate s w) :=
  Prod.ext (val_fst h) (congrArg (s • ·) (val_snd h))

lemma phi0_dil : phi 0 (dilate s v) x = s ^ 2 • phi 0 v (s • x) := by
  simpa only [mul_zero] using phi_dilate 0 s v x

end

abbrev coordX (j : ℕ) (U : Set (X 3)) : RawSpace Fields := (sob j U).prod (sob (j-1) U)

variable {j : ℕ} {U V : Set (X 3)}

structure High (j : ℕ) (U : Set (X 3)) : Prop extends Region U where
  level : 5 ≤ j

lemma Region.high (h : Region U) (hj : 5 ≤ j) : High j U := ⟨h, hj⟩
lemma High.h (h : High j U) : Alg j U := h.alg (by have := h.level; omega)
lemma High.k (h : High j U) : Alg (j-1) U := h.alg (by have := h.level; omega)

lemma High.reg (h : High j U) (hv : (coordX j U).Has v) (hx : x ∈ U) : RegAt v x :=
  ⟨h.cOn hv.1 2 (by have := h.level; omega) x hx, h.k.C₁ hv.2 x hx⟩

lemma Region.flat_mem (h : Region U) (j : ℕ) : (coordX j U).Has flat :=
  ⟨h.has j contDiff_const, (sob (j-1) U).zero⟩

variable {τ a : ℋ ℝ} {p q : ℋ (Bool → Fields)}

namespace Bound

lemma xres (hp : Bound τ (coordX j U) a p) (hv : V ⊆ U) :
    Bound τ (coordX j V) a p :=
  (hp.fst.hres hv).prod (hp.snd.hres hv)

lemma xeq (hp : Bound τ (coordX j U) a p)
    (he : ∀ c, Ev (∀ x ∈ U, val x (p c) = val x (q c))) :
    Bound τ (coordX j U) a q :=
  (hp.fst.heq fun c => (he c).mono fun h x hx => val_fst (h x hx)).prod
    (hp.snd.heq fun c => (he c).mono fun h x hx => val_snd (h x hx))

lemma xreg (hp : Bound τ (coordX j U) a p) (h : High j U) (c : Bool) :
    Ev (∀ x ∈ U, RegAt (p c) x) :=
  (hp.bd c).has.mono fun hp _ hx => h.reg hp hx

lemma xdil (hp : Bound τ (coordX j U) a p)
    {s : ℝ} (hs : 0 < s) (hm : MapsTo (fun x => s • x) V U) :
    Bound τ (coordX j V) a (fun c => dilate s (p c)) :=
  (hp.fst.hdil hs hm).prod ((hp.snd.hdil hs hm).hclm (s • .id ℝ _))

lemma xcut (hp : Bound τ (coordX j U) a p) (h : High j U)
    {f : X 3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    Bound τ (coordX j U) a (fun c => cut f (p c)) :=
  (((std _ _ (h.has _ hf)).hsmul hp.fst h.h).prod
    ((std _ _ (h.has _ hf)).hsmul hp.snd h.k)).left

lemma xval (hp : Bound τ (coordX j U) a p) :
    Bound τ (sob (j-1) U) a (fun c x => val x (p c)) :=
  (hp.fst.hlow (Nat.sub_le j 1)).hpair hp.snd

lemma xjet (hp : Bound τ (coordX j U) a p) (h : High j U) :
    Bound τ (sob (j-1) U) a (fun c => valJet (p c)) :=
  (hp.fst.hlow (Nat.sub_le j 1)).hpair
    ((hpi (hp.fst.hpd h.h)).hpair hp.snd)

private lemma hsum {α : Type} [Fintype α] {f : ℋ (Bool → α → X 3 → ℝ)}
    (hf : ∀ l, Bound τ (sob j U) a (fun c => f c l)) :
    Bound τ (sob j U) a (fun c x => ∑ l, f c l x) :=
  (sum hf).congr fun _ => .all (funext fun _ => Finset.sum_apply ..)

lemma xL (hp : Bound τ (coordX j U) a p) (h : High j U) :
    Bound τ (sob (j-2) U) a (fun c => L (p c)) := by
  let pr (l m : Fin 3) : Mat 3 →L[ℝ] ℝ :=
    (show X 3 →L[ℝ] ℝ from .proj m).comp (show Mat 3 →L[ℝ] X 3 from .proj l)
  have h1 := hsum fun l => hsum fun m => ((hp.fst.hpd h.h m).hpd h.k l).hclm (pr l m)
  have h2 := hpi fun l => hsum fun m => (hp.snd.hpd h.k m).hclm (pr l m)
  exact h1.hpair h2

end Bound

/-- Positive definite neighbourhood (relative to the symmetric matrices)
and determinant margin, uniform over a compact family. -/
lemma positive_margin {K : Set (Mat 3)} (hc : IsCompact K)
    (hp : ∀ A ∈ K, A.PosDef) :
    ∃ d > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ A ∈ K, ∀ B, ‖B-A‖ ≤ ε →
      d < B.det ∧ (B.Symm → B.PosDef) := by
  let P (z : ℝ × Mat 3) (A : Mat 3) :=
    z.1 < (A+z.2).det ∧ ((A+z.2).Symm → (A+z.2).PosDef)
  have h : ∀ᶠ z in 𝓝 0 ×ˢ 𝓝 0, ∀ A ∈ K, P z A := by
    refine tube hc fun A hA => ?_
    have ht : Tendsto (fun z : (ℝ × Mat 3) × Mat 3 => z.2 + z.1.2)
        ((𝓝 0 ×ˢ 𝓝 0) ×ˢ 𝓝 A) (𝓝 (A+0)) :=
      tendsto_snd.add (tendsto_snd.comp tendsto_fst)
    rw [add_zero] at ht
    exact ((tendsto_fst.comp tendsto_fst).eventually_lt
      (Mat.continuous_det.continuousAt.tendsto.comp ht) (hp A hA).det_pos).and
      (ht.eventually (hp A hA).eventually)
  obtain ⟨_, hs, _, ht, H⟩ := mem_prod_iff.mp h
  obtain ⟨d, hd, hd'⟩ := (frequently_gt_nhds (0 : ℝ)).and_eventually hs |>.exists
  obtain ⟨ε, he, he'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
  refine ⟨d, hd, ε, he, fun A hA B hB => ?_⟩
  simpa only [P, add_sub_cancel] using
    H (a := (d, B-A)) ⟨hd', he' (Metric.mem_closedBall.mpr (by simpa using hB))⟩ A hA

def Gap (d : ℝ) (U : Set (X 3)) (v : Fields) : Prop :=
  ∀ x ∈ U, d < (v.1 x).det

def Safe (U : Set (X 3)) (p : ℋ (Bool → Fields)) : Prop :=
  ∃ d > 0, ∀ c, Ev (Gap d U (p c))

lemma Safe.two (hp : Safe U p) (hq : Safe U q) :
    ∃ d > 0, ∀ c, Ev (Gap d U (p c) ∧ Gap d U (q c)) := by
  obtain ⟨_, hd, hp⟩ := hp
  obtain ⟨_, he, hq⟩ := hq
  exact ⟨_, lt_min hd he, fun c => ((hp c).and (hq c)).mono fun h =>
    ⟨fun x hx => (min_le_left ..).trans_lt (h.1 x hx),
     fun x hx => (min_le_right ..).trans_lt (h.2 x hx)⟩⟩

lemma Alg.margin {f : X 3 → Mat 3} (hu : Alg j U) (hc : ContinuousOn f (closure U))
    (hv : ∀ x ∈ closure U, (f x).PosDef) :
    ∃ d > (0 : ℝ), ∃ r > (0 : ℝ), ∀ g, (sob j U).Bd r (g-f) →
      ∀ x ∈ U, d < (g x).det ∧ ((g x).Symm → (g x).PosDef) := by
  obtain ⟨d, hd, ε, he, hm⟩ := positive_margin (hu.compact.image_of_continuousOn hc)
    (forall_mem_image.mpr hv)
  obtain ⟨C, hC, h⟩ := hu.eval (Mat 3)
  exact ⟨d, hd, ε/C, div_pos he hC, fun g hg x hx =>
    hm _ ⟨x, subset_closure hx, rfl⟩ _ ((h _ hg.has x hx).trans ((le_div_iff₀' hC).mp hg.le))⟩

/-! ### Nonlinearities -/

def cosmo (H : Mat 3) : Y := (2 * Real.sqrt H.det, 0)

lemma cosmo_smooth {H} (hh : 0 < H.det) : CAt ⊤ cosmo H :=
  (contDiffAt_const.mul (Mat.smooth_det.contDiffAt.sqrt hh.ne')).prodMk contDiffAt_const

lemma phi_cosmo (Λ : ℝ) (v : Fields) (x) :
    phi Λ v x = phi 0 v x + Λ • cosmo (v.1 x) := by
  rw [phi, phi, N, N, cosmo]
  simp only [mul_zero, zero_mul, Prod.smul_mk, smul_eq_mul, smul_zero]
  rw [show ((0, 0) : Y) = 0 from rfl, add_zero, add_assoc, ← mul_assoc, mul_comm Λ]

abbrev Jet := Mat 3 × Polar
abbrev nu (Λ : ℝ) : Jet → Y := Function.uncurry (N Λ)

lemma nu_smooth (Λ : ℝ) (z : Jet) (hz : 0 < z.1.det) :
    CAt ⊤ (nu Λ) z :=
  (smooth_N hz Λ z.2).chain (f := (Λ, ·)) (contDiffAt_const.prodMk contDiffAt_id)

lemma nu_cut (Λ : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ m : Jet → Y, ContDiff ℝ ∞ m ∧ ∀ z, d < z.1.det → m =ᶠ[𝓝 z] nu Λ :=
  smooth_cut (Mat.continuous_det.comp continuous_fst) (nu_smooth Λ) hd

lemma phi_nu (Λ : ℝ) (v : Fields) (x) :
    phi Λ v x = L v x + nu Λ (valJet v x) := rfl

lemma RegAt.Ladd (hv : RegAt v x) (hw : RegAt w x) :
    L (v+w) x = L v x + L w x :=
  L_add hv.H hv.K hw.H hw.K

lemma RegAt.jadd (hv : RegAt v x) (hw : RegAt w x) :
    valJet (v+w) x = valJet v x + valJet w x :=
  valJet_add hv.h hw.h

lemma RegAt.taylor (hv : RegAt v x) (hw : RegAt w x) (Λ : ℝ) :
    phi Λ (v+w) x - phi Λ v x - dphi Λ v w x =
      nu Λ (valJet (v+w) x) - nu Λ (valJet v x) -
        fderiv ℝ (nu Λ) (valJet v x) (valJet w x) := by
  rw [phi_nu, phi_nu, hv.Ladd hw, dphi]
  unfold nu
  abel

namespace Bound

lemma xcosmo (hp : Bound τ (coordX j U) 1 p) (h : High j U) (hs : Safe U p) :
    Bound τ (sob j U) 1 (fun c x => cosmo ((p c).1 x)) := by
  obtain ⟨_, hd, hs⟩ := hs
  exact hp.fst.hsafe h.h Mat.continuous_det (fun _ => cosmo_smooth) hd hs

lemma xencode (hp : Bound τ (coordX j U) 1 p) (h : High j U) (hs : Safe U p) :
    Bound τ (coordX j U) 1 (fun c => encode (p c)) := by
  obtain ⟨_, hd, hs⟩ := hs
  exact (hp.fst.hsafe h.h Mat.continuous_det (fun _ hz => smooth_encH hz.ne') hd hs).prod
    (hp.xval.hsafe h.k (Mat.continuous_det.comp continuous_fst)
      (m := Function.uncurry encK) (fun _ hz => smooth_encK hz.ne' _) hd hs)

lemma xdecode (hp : Bound τ (coordX j U) 1 p) (h : High j U) (hs : Safe U p) :
    Bound τ (coordX j U) 1 (fun c => decode (p c)) := by
  obtain ⟨_, hd, hs⟩ := hs
  exact (hp.fst.hsafe h.h Mat.continuous_det (fun _ => smooth_decH) hd hs).prod
    (hp.xval.hsafe h.k (Mat.continuous_det.comp continuous_fst)
      (m := Function.uncurry decK) (fun _ hz => smooth_decK hz _) hd hs)

lemma xphi (hp : Bound τ (coordX j U) 1 p) (h : High j U) (hs : Safe U p) (Λ : ℝ) :
    Bound τ (sob (j-2) U) 1 (fun c => phi Λ (p c)) := by
  obtain ⟨_, hd, hs⟩ := hs
  exact (hp.xL h).add (((hp.xjet h).hsafe h.k (Mat.continuous_det.comp continuous_fst)
    (nu_smooth Λ) hd hs).hlow (by omega))

private lemma xtaylor_eq (hv : RegAt v x) (hw : RegAt w x) {Λ : ℝ} {m : Jet → Y}
    (h1 : m =ᶠ[𝓝 (valJet v x)] nu Λ)
    (h2 : m =ᶠ[𝓝 (valJet (v+w) x)] nu Λ) :
    m (valJet v x + valJet w x) - m (valJet v x) =
      nu Λ (valJet (v+w) x) - nu Λ (valJet v x) ∧
    m (valJet v x + valJet w x) - m (valJet v x) -
      fderiv ℝ m (valJet v x) (valJet w x) =
      phi Λ (v+w) x - phi Λ v x - dphi Λ v w x := by
  rw [hv.taylor hw, ← hv.jadd hw, h1.eq_of_nhds, h2.eq_of_nhds, h1.fderiv_eq]
  exact ⟨rfl, rfl⟩

lemma xtaylor (hp : Bound τ (coordX j U) 1 p) (h : High j U)
    (hq : Bound τ (coordX j U) a q) (ha : ordinary.Dom a 1)
    (hs : Safe U p) (ht : Safe U (fun c => p c + q c)) (Λ : ℝ) :
    Bound τ (sob (j-1) U) a (fun c x =>
      nu Λ (valJet (p c + q c) x) - nu Λ (valJet (p c) x)) ∧
    Bound τ (sob (j-1) U) (a*a) (fun c =>
      phi Λ (p c + q c) - phi Λ (p c) - dphi Λ (p c) (q c)) := by
  obtain ⟨_, hd, hs⟩ := hs.two ht
  obtain ⟨m, hm, he⟩ := nu_cut Λ hd
  have heq (c) := (((hs c).and (hp.xreg h c)).and (hq.xreg h c)).mono
    fun hy (x : X 3) (hx : x ∈ U) => xtaylor_eq (hy.1.2 x hx) (hy.2 x hx)
      (he _ (hy.1.1.1 x hx)) (he _ (hy.1.1.2 x hx))
  have hf := hp.xjet h
  have hg := hq.xjet h
  exact ⟨(hf.hinc h.k hm hg ha).heq fun c => (heq c).mono fun h x hx => (h x hx).1,
    (hf.htaylor h.k hm hg ha).heq fun c => (heq c).mono fun h x hx => (h x hx).2⟩

end Bound

/-- The exterior-slot error due to a cutoff insertion; supported on
the transition annulus. -/
def err (f : X 3 → ℝ) (v w : Fields) (x : X 3) : Y :=
  phi 0 (v + cut f w) x - phi 0 v x - f x • (phi 0 (v+w) x - phi 0 v x)

variable {f : X 3 → ℝ}

lemma err_zero (v w : Fields) (hf : ∀ᶠ y in 𝓝 x, f y = 0) :
    err f v w x = 0 := by
  have he : ∀ᶠ y in 𝓝 x, val y (v + cut f w) = val y v :=
    hf.mono fun _ hy => by rw [map_add, val_cut, hy, zero_smul, add_zero]
  rw [err, eq_phi 0 he, hf.self_of_nhds, sub_self, zero_smul, sub_zero]

lemma err_one (v w : Fields) (hf : ∀ᶠ y in 𝓝 x, f y = 1) :
    err f v w x = 0 := by
  have he : ∀ᶠ y in 𝓝 x, val y (v + cut f w) = val y (v+w) :=
    hf.mono fun _ hy => by rw [map_add, map_add, val_cut, hy, one_smul]
  rw [err, eq_phi 0 he, hf.self_of_nhds, one_smul, sub_self]

lemma RegAt.cut (hw : RegAt w x) (hf : CAt 2 f x) : RegAt (cut f w) x :=
  ⟨hf.smul hw.H, (hf.lower (by decide : (1 : ℕ∞) ≤ 2)).smul hw.K⟩

lemma err_formula (hf : CAt 2 f x) (hv : RegAt v x) (hw : RegAt w x) :
    cutBracket (cutDrv f x) (valJet w x) +
    (nu 0 (valJet (v + cut f w) x) - nu 0 (valJet v x)) -
    f x • (nu 0 (valJet (v+w) x) - nu 0 (valJet v x)) = err f v w x := by
  simp only [err, phi_nu, hv.Ladd hw, hv.Ladd (hw.cut hf),
    L_cut hf hw.H hw.K, smul_add, smul_sub]
  abel

private lemma drv_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (cutDrv f) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have h1 (l) : CAt ⊤ (pd l f) x :=
    CAt.pd hf.contDiffAt l (by exact le_top)
  have h2 (l m) : CAt ⊤ (pd l (pd m f)) x :=
    (h1 m).pd l le_top
  exact (contDiffAt_pi.mpr h1).prodMk (contDiffAt_pi.mpr fun l => contDiffAt_pi.mpr (h2 l))

lemma Bound.xerr (hp : Bound τ (coordX j U) 1 p) (h : High j U)
    (hq : Bound τ (coordX j U) a q) (ha : ordinary.Dom a 1)
    (hf : ContDiff ℝ ∞ f)
    (hs : Safe U p) (ht : Safe U (fun c => p c + q c))
    (hc : Safe U (fun c => p c + cut f (q c))) :
    Bound τ (sob (j-1) U) a (fun c => err f (p c) (q c)) := by
  have h1 := (std _ _ (h.has _ (drv_smooth hf))).hbil (hq.xjet h) h.k cutBracket
  have h2 := (hp.xtaylor h (hq.xcut h hf) ha hs hc 0).1
  have h3 := (std _ _ (h.has _ hf)).hsmul (hp.xtaylor h hq ha hs ht 0).1 h.k
  apply ((h1.left.add h2).sub h3.left).heq
  exact fun c => ((hp.xreg h c).and (hq.xreg h c)).mono fun hi x hx =>
    err_formula ((show CAt ⊤ f x from hf.contDiffAt).lower le_top)
      (hi.1 x hx) (hi.2 x hx)

lemma High.decode_lip (h : High j U) (hv : (coordX j U).Has v)
    (hc : ContinuousOn v.1 (closure U)) (hp : ∀ x ∈ closure U, (v.1 x).PosDef) :
    LocalLip (coordX j U) (coordX j U) decode v := by
  obtain ⟨d, hd, _, hr, hm⟩ := h.h.margin hc hp
  refine localLip_of_bound hv fun _ _ hf ht => hf.xdecode h ⟨d, hd, fun c => ?_⟩
  exact ((ht c).ev (eventually_bd _ _ hr)).mono fun hb x hx => (hm _ hb.fst x hx).1

end

/-!
## The separate exterior problem (closed manifold)
-/

open ClosedPrep.Extensions

open Set Atlas Global Global.HK

variable {M : Atlas 3} {c : Chart 3 M} {U : Set (X 3)}
  {τ a : ℋ ℝ} {j k : ℕ}

structure Patch (M : Atlas 3) (c : Chart 3 M) (U : Set (X 3)) : Prop extends Region U where
  chart : c ∈ M.charts
  cl : closure U ⊆ c.box

lemma Patch.sub (hu : Patch M c U) : U ⊆ c.box := subset_closure.trans hu.cl

lemma patch_exists (h : M.Closed) (hc : c ∈ M.charts) {x} (hx : x ∈ c.box) :
    ∃ U, Patch M c U ∧ x ∈ U := by
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.box hc hx)
  exact ⟨_, ⟨.ball x hr, hc, (Metric.closure_ball_subset_closedBall).trans hb⟩,
    Metric.mem_ball_self hr⟩

section Bundle
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {B : M.Bundle E} {f : ℋ (Bool → M → E)}

lemma bHas {g} (hg : (B.raw j).Has g) : B.IsH j g := hg

lemma b_lower {g r} (hg : (B.raw j).Bd r g) (h : k ≤ j) : (B.raw k).Bd r g :=
  ⟨(bHas hg.has).of_le h, (B.hNorm_of_le _ h).trans hg.le⟩

lemma Bound.blow (hf : Bound τ (B.raw j) a f) (h : k ≤ j) :
    Bound τ (B.raw k) a f :=
  ⟨fun c => (hf.bd c).map_le (.all fun h' => b_lower ⟨h', le_rfl⟩ h),
   hf.diff.map_le (.all fun h' => b_lower ⟨h', le_rfl⟩ h)⟩

lemma coord_cost (hB : B.Good) (hc : c ∈ M.charts)
    (hu : IsCompact (closure U)) (hs : closure U ⊆ c.box) (j : ℕ) :
    ∃ C > 0, ∀ g, (B.raw j).Has g →
      (sob j U).Bd (C * (B.raw j).size g) (B.coord c g) := by
  obtain ⟨C, hc', h⟩ := hB.coord_bound j hc hu hs
  exact ⟨C, hc', fun _ hg => sob_restrict ⟨(bHas hg).hOn hc hu hs, h _ hg⟩ subset_closure⟩

lemma Bound.chart (hf : Bound τ (B.raw j) a f) (hB : B.Good) (hu : Patch M c U) :
    Bound τ (sob j U) a (fun t => B.coord c (f t)) := by
  obtain ⟨_, _, h⟩ := coord_cost hB hu.chart hu.compact hu.cl j
  exact ⟨fun b => (hf.bd b).map_const (.all (h _)),
    (hf.diff.map_const (.all (h _))).congr (.all (B.coord_sub ..))⟩

private lemma bundle_est {g : ℋ (M → E)} (hB : B.Good)
    (hg : ∀ c U, Patch M c U → RDom (sob j U) (B.coord c g) a) :
    RDom (B.raw j) g a := by
  have hp (p : M) : ∃ t : M.Tile, p ∈ t.inside ∧
      RDom (sob j t.K) (B.coord t.c g) a := by
    have hc := hB.closed.chart p
    have hd := hB.closed.dom p
    obtain ⟨U, hu, hx⟩ := patch_exists hB.closed hc (hB.closed.maps hc hd)
    obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.open_.mem_nhds hx)
    exact ⟨⟨_, _, hc, isCompact_closedBall _ _, hb.trans hu.sub⟩,
      ⟨hd, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ hr)⟩,
      (hg _ _ hu).hMono (.all fun hx => hb hx)⟩
  obtain ⟨ts, ht, hp⟩ := hB.closed.cover_of_local hp
  obtain ⟨C, _, h⟩ := hB.cover_bound j ht
  have he : Ev (∀ t ∈ ts, (sob j t.K).Has (B.coord t.c g)) :=
    (eventually_all_finset ts).mpr fun t ht => (hp t ht).has
  refine (RDom.of_bd ?_).trans
    ((Gauge.Dom.sum ts (fun t ht => (hp t ht).dom)).const_mul C)
  refine he.mono fun he => ?_
  have hm := hB.isH_of_cover ht he
  exact ⟨hm, h _ hm⟩

lemma Bound.bundle (hB : B.Good)
    (hf : ∀ c U, Patch M c U → Bound τ (sob j U) a (fun t => B.coord c (f t))) :
    Bound τ (B.raw j) a f := by
  exact ⟨fun b => bundle_est hB fun c U hu => (hf c U hu).bd b,
    bundle_est hB fun c U hu => (hf c U hu).diff.congr (.all (B.coord_sub ..).symm)⟩

end Bundle

abbrev pairX (B T : M.Bundle (Mat 3)) (j : ℕ) : RawSpace (CData M) :=
  sym ((B.raw j).prod (T.raw (j-1)))

def pairCoord (B T : M.Bundle (Mat 3)) (c : Chart 3 M) (v : CData M) : Fields :=
  (B.coord c v.1, T.coord c v.2)

variable {p : ℋ (Bool → CData M)} {v : CData M}

section
variable {B T : M.Bundle (Mat 3)}

lemma pair_lower (hv : (pairX B T j).Has v) (h : k ≤ j) : (pairX B T k).Has v :=
  ⟨⟨(bHas hv.1.1).of_le h, (bHas hv.1.2).of_le (Nat.sub_le_sub_right h _)⟩, hv.2⟩

lemma Bound.pairBundle (hB : B.Good) (hT : T.Good)
    (hs : ∀ b, Ev (Sym (p b)))
    (hp : ∀ c U, Patch M c U →
      Bound τ (coordX j U) a (fun b => pairCoord B T c (p b))) :
    Bound τ (pairX B T j) a p :=
  ((bundle hB (fun c U hu => (hp c U hu).fst)).prod
    (bundle hT (fun c U hu => (hp c U hu).snd))).withSym hs

lemma Bound.pairPatch (hp : Bound τ (pairX B T j) a p)
    (hB : B.Good) (hT : T.Good) (hu : Patch M c U) :
    Bound τ (coordX j U) a (fun b => pairCoord B T c (p b)) :=
  (hp.unsym.fst.chart hB hu).prod (hp.unsym.snd.chart hT hu)

lemma patch_margin (hp : Positive v) (hv : (pairX B T j).Has v)
    (hj : 5 ≤ j) (hB : B.Form) (hu : Patch M c U) :
    ∃ d > (0 : ℝ), ∀ᶠ w in near (pairX B T j) v, ∀ x ∈ U,
      d < (B.coord c w.1 x).det ∧ (B.coord c w.1 x).PosDef := by
  obtain ⟨d, hd, _, hr, hm⟩ := (hu.high hj).h.margin
    ((bHas hv.1.1).hOn hu.chart hu.compact hu.cl).continuousOn
    (fun _ hx => hB.pos_coord hu.chart (hu.cl hx) hp)
  obtain ⟨C, hC, h⟩ := coord_cost hB.toGood hu.chart hu.compact hu.cl j
  refine ⟨d, hd, ?_⟩
  filter_upwards [eventually_bd _ _ (div_pos hr hC), eventually_has _ hv] with w hb hw x hx
  replace hb := (show ((B.raw j).prod (T.raw _)).Bd _ (w-v) from ⟨hb.has.1, hb.le⟩).fst
  obtain ⟨h1, h2⟩ := hm (B.coord c w.1) (by
    rw [← Bundle.coord_sub]; exact (h _ hb.has).mono ((le_div_iff₀' hC).mp hb.le)) x hx
  exact ⟨h1, h2 (hB.symm_coord hw.2.H)⟩

lemma positive_safe (hp : Positive v) (hv : (pairX B T j).Has v)
    (hj : 5 ≤ j) (hB : B.Form)
    (ht : ∀ b, Follows (p b) (near (pairX B T j) v))
    (hu : Patch M c U) :
    Safe U (fun b => pairCoord B T c (p b)) := by
  obtain ⟨d, hd, h⟩ := patch_margin hp hv hj hB hu
  exact ⟨d, hd, fun b => ((ht b).ev h).mono fun hi x hx => (hi x hx).1⟩

lemma positive_near (hp : Positive v) (hv : (pairX B T j).Has v)
    (hj : 5 ≤ j) (hB : B.Form) :
    ∀ᶠ w in near (pairX B T j) v, Positive w := by
  suffices ∀ᶠ w in near (pairX B T j) v, ∀ p ∈ M.pts, (w.1 p).PosDef from
    this.mono fun _ h p => h p (hB.closed.mem p)
  refine tube hB.closed.compact fun q _ => ?_
  have hc := hB.closed.chart q
  have hd := hB.closed.dom q
  obtain ⟨U, hu, hx⟩ := patch_exists hB.closed hc (hB.closed.maps hc hd)
  obtain ⟨_, _, h⟩ := patch_margin hp hv hj hB hu
  filter_upwards [tendsto_fst.eventually h,
    tendsto_snd ((hB.closed.dom_open hc).mem_nhds hd),
    tendsto_snd ((hB.closed.nhds_coord hc hd) (hu.open_.mem_nhds hx))]
    with z h₁ h₂ h₃
  exact (hB.pos_at hc h₂).mp (h₁ _ h₃).2

end

variable (M)

/-- Exterior HK perturbation space. -/
abbrev outside (j : ℕ) := pairX M.density2Bundle M.contra2Bundle j

/-- Exterior source space, indexed by the corresponding data regularity. -/
abbrev source (j : ℕ) := (yBundle M).raw (j-2)

/-- Exterior physical variables. -/
abbrev physical (j : ℕ) := pairX M.cov2Bundle M.cov2Bundle j

/-- Ordinary variables in a chart. -/
def ocoord (c : Chart 3 M) (v : CData M) : Fields := (c.metric v.1, c.metric v.2)

variable {M}

lemma Bound.out (hp : Bound τ (outside M j) a p) (h : M.Closed) (hu : Patch M c U) :
    Bound τ (coordX j U) a (fun b => ecoord M c (p b)) :=
  hp.pairPatch h.dens2 h.contra2 hu

lemma decode_lip (h : M.Closed) (hj : 5 ≤ j) (hv : (outside M j).Has v) (hp : Positive v) :
    LocalLip (outside M j) (physical M j) decode v := by
  refine localLip_of_bound hv fun _ _ hb ht =>
    Bound.pairBundle h.cov2 h.cov2 ?_ fun c U hu => ?_
  · refine fun b => (hb.bd b).has.mono fun hi => ?_
    have hs := hi.2
    exact ⟨fun _ => symm_decH (hs.H _), fun _ => symm_decK (hs.H _) (hs.K _)⟩
  · apply ((hb.out h hu).xdecode (hu.high hj)
      (positive_safe hp hv hj h.densForm ht hu)).xeq
    exact fun b => ((ht b).ev (positive_near hp hv hj h.densForm)).mono fun hi _ hx =>
      Prod.ext (hi.metric_decodeH h hu.chart (hu.sub hx)).symm
        (hi.metric_decodeK h hu.chart (hu.sub hx)).symm

lemma encode_lip (h : M.Closed) (hj : 5 ≤ j) (hv : (physical M j).Has v) (hp : Positive v) :
    LocalLip (physical M j) (outside M j) encode v := by
  refine localLip_of_bound hv fun _ _ hb ht =>
    Bound.pairBundle h.dens2 h.contra2 ?_ fun c U hu => ?_
  · refine fun b => (hb.bd b).has.mono fun hi => ?_
    have hs := hi.2
    exact ⟨fun _ => symm_encH (hs.H _), fun _ => symm_encK (hs.H _) (hs.K _)⟩
  · apply ((hb.pairPatch h.cov2 h.cov2 hu).xencode (hu.high hj)
      (positive_safe hp hv hj h.covForm ht hu)).xeq
    exact fun b => ((ht b).ev (positive_near hp hv hj h.covForm)).mono fun hi _ hx =>
      Prod.ext (hi.ecoord_encodeH h hu.chart (hu.sub hx)).symm
        (hi.ecoord_encodeK h hu.chart (hu.sub hx)).symm

lemma outside_mem : (outside M j).Has v ↔ EMem M j v :=
  ⟨fun hv => ⟨hv.2.H, hv.2.K, hv.1.1, hv.1.2⟩, fun hv => ⟨⟨hv.regH, hv.regK⟩, ⟨hv.symmH, hv.symmK⟩⟩⟩

lemma regular (hj : 5 ≤ j) (hv : (outside M j).Has v) : Regular M v where
  symmH := hv.2.H
  symmK := hv.2.K
  reg _ hc _ hx :=
    ⟨(bHas hv.1.1 _ hc _ hx).cAt (k := 2) (by omega),
     (bHas hv.1.2 _ hc _ hx).cAt (k := 1) (by omega)⟩

lemma sound_near (h : M.Closed) (hj : 5 ≤ j) (hv : (outside M j).Has v) (hp : Positive v) :
    ∀ᶠ w in near (outside M j) v, Sound M w :=
  ((eventually_has _ hv).and (positive_near hp hv hj h.densForm)).mono
    fun _ hw => ⟨regular hj hw.1, hw.2⟩

lemma ePhi_lip (h : M.Closed) (hj : 5 ≤ j) (hv : (outside M j).Has v) (hp : Positive v) (Λ : ℝ) :
    LocalLip (outside M j) (source M j) (ePhi M Λ) v := by
  refine localLip_of_bound hv fun _ _ hb ht =>
    Bound.bundle h.y (fun c U hu =>
      ((hb.out h hu).xphi (hu.high hj)
        (positive_safe hp hv hj h.densForm ht hu) Λ).heq ?_)
  exact fun b => ((ht b).ev (sound_near h hj hv hp)).mono
    fun hi _ hx => (hi.coord h Λ hu.chart (hu.sub hx)).symm

def eCosmo (M : Atlas 3) (v : CData M) : M → Y :=
  ePhi M 1 v - ePhi M 0 v

lemma phi_lambda (Λ : ℝ) (v : CData M) :
    ePhi M Λ v = ePhi M 0 v + Λ • eCosmo M v := by
  funext x
  simp only [eCosmo, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, ePhi]
  rw [phi_cosmo Λ, phi_cosmo 1, one_smul, map_add, map_smul, map_add, add_sub_cancel_left]

lemma Sound.coord_cosmo (hv : Sound M v) (h : M.Closed) (hc : c ∈ M.charts) {x} (hx : x ∈ c.box) :
    (yBundle M).coord c (eCosmo M v) x = cosmo ((ecoord M c v).1 x) := by
  rw [eCosmo, Bundle.coord_sub, Pi.sub_apply, hv.coord h 1 hc hx, hv.coord h 0 hc hx,
    phi_cosmo 1, one_smul, add_sub_cancel_left]

lemma cosmo_lip (h : M.Closed) (hj : 5 ≤ j) (hv : (outside M j).Has v) (hp : Positive v)
    (hk : k ≤ j+2) :
    LocalLip (outside M j) (source M k) (eCosmo M) v := by
  refine localLip_of_bound hv fun _ _ hb ht =>
    Bound.bundle h.y (fun c U hu =>
      (((hb.out h hu).xcosmo (hu.high hj)
        (positive_safe hp hv hj h.densForm ht hu)).hlow
          (by omega : k-2 ≤ j)).heq ?_)
  exact fun b => ((ht b).ev (sound_near h hj hv hp)).mono
    fun hi _ hx => (hi.coord_cosmo h hu.chart (hu.sub hx)).symm

lemma source_complete (h : M.Closed) (hj : 5 ≤ j) : (source M j).Complete :=
  h.y.complete (by omega)

lemma source_sep (h : M.Closed) (j : ℕ) : (source M j).Sep := h.y.sep _

namespace Background
variable (B : Background M)

lemma mem (hj : 1200 ≤ j) : (outside M j).Has B.u := outside_mem.mpr (B.reg j hj)

lemma positive : Positive B.u := B.pos

lemma sound : Sound M B.u :=
  ⟨regular (by norm_num : 5 ≤ 1200) (B.mem le_rfl), B.positive⟩

def D : CData M → M → Y := eLinPhi M 0 B.u

lemma D_zero : B.D 0 = 0 := by
  funext x
  simp only [D, eLinPhi, ecoord_zero, dphi_zero, map_zero, Pi.zero_apply]

lemma ri (h : M.Closed) (hj : 1200 ≤ j) :
    ∃ K, RightInv (outside M) (source M) j K B.D B.solver := by
  have hj' : 5 ≤ j := by omega
  obtain ⟨C, hC⟩ := B.solver_bound j hj
  have hr (k) (hk : j ≤ k) (f) (hf : (source M k).Has f) : (outside M k).Has (B.solver f) :=
    outside_mem.mpr (B.solver_mem k (hj.trans hk) _ hf)
  have hp := one_pos.trans_le (le_max_left 1 C)
  refine ⟨_, hp, B.solver_zero, ⟨hp.le, fun _ => id, hr _ le_rfl, fun f hf g hg =>
    (hC f g hf hg).trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      ((source M j).nonneg ((source M j).sub hf hg)))⟩, fun x hx w hw => ?_, hr⟩
  unfold D
  rw [eLinPhi_add h _ _ (regular hj' hx) (regular hj' (hr _ le_rfl w hw))]
  congr 1
  funext x
  have hc := h.chart x
  have hd := h.dom x
  simp only [eLinPhi, B.solves j hj w hw _ hc _ (h.maps hc hd), h.y.ijac_coord hc hd]

def rem (v : CData M) : M → Y := ePhi M 0 (B.u+v) - B.D v

private lemma coord_rem (h : M.Closed) (hc : c ∈ M.charts) {x} (hx : x ∈ c.box)
    (hv : Regular M v) (hs : Sound M (B.u + v)) :
    (phi 0 (ecoord M c B.u + ecoord M c v) -
      phi 0 (ecoord M c B.u) - dphi 0 (ecoord M c B.u) (ecoord M c v)) x =
    (yBundle M).coord c (B.rem v) x := by
  rw [← ecoord_add, Pi.sub_apply, Pi.sub_apply, ← hs.coord h 0 hc hx, ← B.sound.coord h 0 hc hx,
      ← B.sound.coord_lin h 0 hv hc hx, B.eqn, Bundle.coord_zero, Pi.zero_apply, sub_zero,
      ← Pi.sub_apply, ← Bundle.coord_sub]
  rfl

private lemma rem_est (h : M.Closed) (hj : 1200 ≤ j)
    (hp : Bound τ (outside M j) a p) (ha : ordinary.Dom a 1)
    (hv : (outside M j).Has v) (hv' : Positive v)
    (ht : ∀ b, Follows (B.u + p b) (near (outside M j) v)) :
    Bound τ (source M (j+1)) (a*a) (fun b => B.rem (p b)) := by
  have hj' : 5 ≤ j := by omega
  have hs (b) := (ht b).ev (sound_near h hj' hv hv')
  refine .bundle h.y fun c U hu => ?_
  have h1 : Safe U (fun _ => ecoord M c B.u) :=
    positive_safe B.positive (B.mem hj) hj' h.densForm (fun _ => near_const) hu
  have h2 : Safe U (fun b => ecoord M c B.u + ecoord M c (p b)) := by
    simp only [← ecoord_add]
    exact positive_safe hv' hv hj' h.densForm ht hu
  apply (((Bound.std τ _ (B.mem hj)).out h hu).xtaylor (hu.high hj')
    (hp.out h hu) ha h1 h2 0).2.heq
  exact fun b => ((hp.bd b).has.and (hs b)).mono fun hi _ hx =>
    B.coord_rem h hu.chart (hu.sub hx) (regular hj' hi.1) hi.2

lemma rem_bound (h : M.Closed) (hj : 1200 ≤ j)
    (hp : Bound τ (outside M j) a p) (ha : Cv a 0) :
    Bound τ (source M (j+1)) (a*a) (fun b => B.rem (p b)) := by
  refine B.rem_est h hj hp ha.dom (B.mem hj) B.positive ?_
  intro b
  simpa only [add_zero] using (near_const (x := B.u)).near_add ((hp.bd b).near_zero ha)

lemma rem_gain (h : M.Closed) (hj : 1200 ≤ j)
    (hv : (outside M j).Has v) (hp : Positive (B.u + v)) :
    (source M (j+1)).Has (B.rem v) := by
  have hb := Bound.std 0 _ hv
  exact ((B.rem_est h hj hb .refl ((outside M j).add (B.mem hj) hv) hp
    (fun _ => near_const)).bd false).has_std

end Background

/-! ### Smooth approximation with symmetry -/

private def project : Mat 3 →L[ℝ] Mat 3 :=
  (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ _ +
    LinearMap.toContinuousLinearMap ⟨⟨Mat.tp, Mat.tp_add⟩, Mat.tp_smul⟩)

private lemma project_apply (A) : project A = (2 : ℝ)⁻¹ • (A + A.tp) := rfl

private lemma project_lip {B : M.Bundle (Mat 3)} (hB : B.Form)
    {f} (hf : (B.raw j).Has f) :
    LocalLip (B.raw j) (B.raw j) (project ∘ ·) f := by
  refine localLip_of_bound hf fun _ _ hb _ => .bundle hB.toGood fun c U hu => ?_
  apply ((hb.chart hB.toGood hu).hclm project).heq
  refine fun _ => .all fun x _ => ?_
  simp only [Bundle.coord, Function.comp_apply, project_apply, map_smul, map_add, hB.tp]

private lemma approx_sym {B : M.Bundle (Mat 3)} (hB : B.Form)
    {f} (hf : (B.raw j).Has f) (hs : ∀ p, (f p).Symm) {ε : ℝ} (he : 0 < ε) :
    ∃ g, (∀ k, (B.raw k).Has g) ∧ (∀ p, (g p).Symm) ∧ (B.raw j).Bd ε (g-f) := by
  obtain ⟨u, hu, h⟩ := hB.approx (bHas hf)
  have hu' (i k) : (B.raw k).Has (u i) := Bundle.isC_top_iff.mp (hu i) k
  have ht : Tendsto u atTop (near (B.raw j) f) :=
    tendsto_near.mpr fun _ hr => (h.eventually (ge_mem_nhds hr)).mono fun _ hi =>
      ⟨(B.raw j).sub (hu' _ _) hf, hi⟩
  have ht' := (project_lip hB hf).tendsto.comp ht
  rw [show project ∘ f = f by
    funext x
    rw [Function.comp_apply, project_apply, (hs x).tp_eq, ← two_smul ℝ,
      inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]] at ht'
  obtain ⟨i, hi⟩ := (ht'.near_bd he).exists
  refine ⟨project ∘ u i, fun k => (project_lip hB (hu' i k)).mem, fun p => ?_, hi⟩
  rw [Function.comp_apply, project_apply, Mat.symm_iff_tp, Mat.tp_smul, Mat.tp_add,
    Mat.tp_tp, add_comm]

lemma outside_dense (h : M.Closed) (hv : (outside M j).Has v) :
    ∃ᶠ w in near (outside M j) v, All (outside M) j w := by
  intro hno
  obtain ⟨_, hr, hno⟩ := eventually_near.mp hno
  obtain ⟨f, hf, hf', hf''⟩ := approx_sym h.densForm hv.1.1 hv.2.H (half_pos hr)
  obtain ⟨g, hg, hg', hg''⟩ := approx_sym h.contraForm hv.1.2 hv.2.K (half_pos hr)
  have ha (k) : (outside M k).Has (f, g) := ⟨⟨hf _, hg _⟩, hf', hg'⟩
  exact hno (f, g) ⟨(outside M j).sub (ha j) hv, (hf''.prod hg'').le.trans_eq (add_halves _)⟩
    (fun k _ => ha k)

/-! ### Pasting -/

lemma Bound.bpaste {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B : M.Bundle E} {u : ℋ (Bool → X 3 → E)} (hf : Bound τ (sob j univ) a u)
    (hB : B.Good) (hu : Patch M c U)
    (hs : ∀ b, Ev (∀ x, x ∉ U → u b x = 0)) :
    Bound τ (B.raw j) a (fun b => B.paste c (u b)) := by
  obtain ⟨C, _, h⟩ := hB.paste_bound j hu.chart hu.compact hu.cl
  have h0 {r : ℋ ℝ} {f : ℋ (X 3 → E)} (hf : RDom (sob j c.box) f r)
      (hs : Ev (∀ x, x ∉ U → f x = 0)) :
      RDom (B.raw j) (B.paste c f) r := by
    refine hf.map_const (C := C) (hs.mono fun hs hf => ?_)
    obtain ⟨hm, he⟩ := h f hf (fun x hx => subset_closure (by_contra fun hx' => hx (hs x hx')))
    exact ⟨hm, he⟩
  have hg := hf.hres (subset_univ c.box)
  refine ⟨fun b => h0 (hg.bd b) (hs b), (h0 hg.diff ?_).congr (.all (B.paste_sub ..))⟩
  exact ((hs true).and (hs false)).mono fun h x hx => by
    rw [Pi.sub_apply, h.1 x hx, h.2 x hx, sub_zero]

def ePaste (M : Atlas 3) (c : Chart 3 M) : Fields →ₗ[ℝ] CData M :=
  (M.density2Bundle.pasteLinear c).prodMap (M.contra2Bundle.pasteLinear c)

lemma Sym.paste {u : Fields} (hs : Sym u) (h : M.Closed) (hc : c ∈ M.charts) :
    Sym (ePaste M c u) :=
  ⟨fun _ => h.densForm.symm_paste hc (fun _ _ => hs.H _),
    fun _ => h.contraForm.symm_paste hc (fun _ _ => hs.K _)⟩

lemma Bound.epaste {u : ℋ (Bool → Fields)} (hf : Bound τ (coordX j univ) a u)
    (h : M.Closed) (hu : Patch M c U)
    (hs : ∀ b, Ev (Sym (u b)))
    (hz : ∀ b, Ev (∀ x, x ∉ U → val x (u b) = 0)) :
    Bound τ (outside M j) a (fun b => ePaste M c (u b)) :=
  Bound.withSym
    ((hf.fst.bpaste h.dens2 hu
      (fun b => (hz b).mono fun hi x hx => congrArg Prod.fst (hi x hx))).prod
      (hf.snd.bpaste h.contra2 hu
        (fun b => (hz b).mono fun hi x hx => congrArg Prod.snd (hi x hx))))
    (fun b => (hs b).mono fun hi => hi.paste h hu.chart)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ClosedPrep
