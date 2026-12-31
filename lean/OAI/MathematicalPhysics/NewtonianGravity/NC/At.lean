module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisCore
public import OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.Analytic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Closure rules for analytic NC germs

For example:
```lean
example {f : ℝ → ℂ} {x : ℝ} (hf : NCAt f x) :
    NCAt (fun y => (y + f y) ^ 3) x := by nc
```

Like `AnalyticAt`, `NCAt` is local (see `NCAt.congr`, `NCAt.eventually`), and stable
under composition (`NCAt.comp`). Use `NCAt.const` on NC constants, `NCAt.id` on the
variable. This file gives the ordinary operations, e.g., `NCAt.mul` (scalar values),
`NCAt.pi`, `NCAt.clm_apply`, and a convenient test for CLM-valued functions (`NCAt.clm`).
For constants (`NCConst`), one can unfold to `RunsR` and use the rich API there.
The `nc` tactic knows many rules for both
(see `OAI.MathematicalPhysics.NewtonianGravity.NC.Tactic.Auto.Automation`).

* Use lambda form like `fun z => f z + g z` rather than `f + g`; indexing is syntactic.
* No backtracking. E.g., for an inner product space the proof for squared norm can be
  different from "norm, then square"; may need to use `NCAt.pow` explicitly if the
  hypothesis is about the norm. And if a `NCAt` goal with a constant function isn't solved
  as expected, try applying `NCAt.const` first; the corresponding `RunsR` API might behave
  differently than the `NCAt` API. Ideally have hypotheses about constants as `NCConst`.
* If typeclass search struggles with nested CLM types, try `set_option maxSynthPendingDepth 3`
  or similar.
-/

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC

open Filter
open scoped Topology FastNormed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E] {x : E}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X]
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Coord Y]
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Coord Z]

namespace NCAt

attribute [nc] NCAt.comp
attribute [nc 10] NCAt.fun_comp

@[nc] theorem id : NCAt (fun z => z) x :=
  ⟨analyticAt_id, Set.univ, univ_mem, fun _ _ _ h _ => h⟩

@[nc] theorem id' : NCAt _root_.id x :=
  id

-- The constant rule has low priority: first try NCAt-specific rules.
@[nc 50, nc_via] theorem const {c : X} (h : NCConst c) : NCAt (fun _ => c) x :=
  ⟨analyticAt_const, Set.univ, univ_mem, fun _ C _ _ _ => h C⟩

theorem continuousAt {f : E → X} (hf : NCAt f x) : ContinuousAt f x :=
  hf.analyticAt.continuousAt

theorem ncConst {f : E → X} (hf : NCAt f x) (hx : NCConst x) : NCConst (f x) :=
  fun _ C => hf.runsR_nc (hx C) tendsto_const_nhds

/-- `NCAt` for a constant function is equivalent to computability of the value,
even if not based at an NC point. -/
theorem of_const {c : X} (h : NCAt (fun _ => c) x) : NCConst c := by
  obtain ⟨z, hz, hcz⟩ := mem_closure_iff_nhds.mp (dense_ncConst E x) _ h.eventually
  exact NCAt.ncConst hz hcz

theorem unary {f : E → X} {g : E → Y} (hf : NCAt f x) (ha : AnalyticAt ℝ g x)
    (h : ∀ {α : Type} {C : Ctx α} {z : α → E}, RunsR .nc C (fun a => f (z a)) →
      RunsR .nc C (fun a => g (z a))) :
    NCAt g x := by
  obtain ⟨s, hs, hn⟩ := hf.nc
  exact ⟨ha, s, hs, fun _ _ _ hz he => h (hn hz he)⟩

theorem binary {f : E → X} {g : E → Y} {r : E → Z}
    (hf : NCAt f x) (hg : NCAt g x) (ha : AnalyticAt ℝ r x)
    (h : ∀ {α : Type} {C : Ctx α} {z : α → E}, RunsR .nc C (fun a => f (z a)) →
      RunsR .nc C (fun a => g (z a)) → RunsR .nc C (fun a => r (z a))) :
    NCAt r x := by
  obtain ⟨s, hs, hn⟩ := hf.nc
  obtain ⟨t, ht, hm⟩ := hg.nc
  exact ⟨ha, s ∩ t, inter_mem hs ht, fun _ _ _ hz he =>
    h (hn hz (he.mono fun _ hx => hx.1)) (hm hz (he.mono fun _ hx => hx.2))⟩

/-! ### Vector operations -/

@[nc] theorem zero : NCAt (fun _ => (0 : X)) x := .const (by nc)

variable {f g : E → X}

@[nc] theorem add (hf : NCAt f x) (hg : NCAt g x) :
    NCAt (fun z => f z + g z) x :=
  hf.binary hg (hf.analyticAt.fun_add hg.analyticAt) RunsR.add

@[nc] theorem neg (hf : NCAt f x) : NCAt (fun z => - f z) x :=
  hf.unary hf.analyticAt.fun_neg RunsR.neg

@[nc] theorem sub (hf : NCAt f x) (hg : NCAt g x) :
    NCAt (fun z => f z - g z) x :=
  hf.binary hg (hf.analyticAt.fun_sub hg.analyticAt) RunsR.sub

@[nc] theorem smul {r : E → ℝ} (hr : NCAt r x) (hf : NCAt f x) :
    NCAt (fun z => r z • f z) x :=
  hr.binary hf (hr.analyticAt.fun_smul hf.analyticAt) RunsR.smul

@[nc] theorem csmul [NormedSpace ℂ X] [NCComplex X]
    {r : E → ℂ} (hr : NCAt r x) (hf : NCAt f x) :
    NCAt (fun z => r z • f z) x :=
  hr.binary hf (hr.analyticAt.fun_smul hf.analyticAt) RunsR.csmul

@[nc] theorem sum {ι : Type*} {s : Finset ι} {r : E → ι → X}
    (h : ∀ i ∈ s, NCAt (fun z => r z i) x) :
    NCAt (fun z => ∑ i ∈ s, r z i) x :=
  of_runsR (s.analyticAt_fun_sum fun i hi => (h i hi).analyticAt)
    fun _ _ _ hz ht => RunsR.sum fun i hi => (h i hi).runsR_nc hz ht

/-! ### Products and arrays -/

@[nc] theorem pair {r : E → Y} (hf : NCAt f x) (hr : NCAt r x) :
    NCAt (fun z => (f z, r z)) x :=
  hf.binary hr (hf.analyticAt.prod hr.analyticAt) RunsR.pair

@[nc] theorem fst {r : E → X × Y} (hr : NCAt r x) :
    NCAt (fun z => (r z).1) x :=
  hr.unary (AnalyticAt.ngFst hr.analyticAt) RunsR.fst

@[nc] theorem snd {r : E → X × Y} (hr : NCAt r x) :
    NCAt (fun z => (r z).2) x :=
  hr.unary (AnalyticAt.ngSnd hr.analyticAt) RunsR.snd

variable {ι : Type} [Fintype ι]

@[nc] theorem pi {r : E → ι → X} (h : ∀ i, NCAt (fun z => r z i) x) :
    NCAt (fun z i => r z i) x :=
  of_runsR (analyticAt_pi_iff.2 (fun i => (h i).analyticAt))
    fun _ _ _ hz ht => RunsR.pi fun i => (h i).runsR_nc hz ht

@[nc 40] theorem apply {r : E → ι → X} (hr : NCAt r x) (i : ι) :
    NCAt (fun z => r z i) x :=
  hr.unary (AnalyticAt.ngClm hr.analyticAt (.proj i)) fun h => h.apply i

@[nc] theorem single [DecidableEq ι] (hf : NCAt f x) (i : ι) :
    NCAt (fun z => (Pi.single i (f z) : ι → X)) x :=
  hf.unary (AnalyticAt.ngClm hf.analyticAt (.single ℝ (fun _ => X) i)) fun h => h.single i

end NCAt

variable {α : Type*} {C : Ctx α} {m : Mode}

theorem Guarded.of_tendsto {f : α → ℝ} {b : ℝ}
    (hb : 0 < b) (h : Tendsto f C.l (𝓝 b)) : Guarded C f := by
  obtain ⟨c, hc, hcb⟩ := exists_between hb
  exact (Guarded.const hc).mono (h.eventually (le_mem_nhds hcb))

theorem Moderate.of_tendsto {f : α → ℝ} {b : ℝ}
    (h : Tendsto f C.l (𝓝 b)) : Moderate C f := by
  obtain ⟨c, hc⟩ := exists_gt b
  exact (Moderate.const c).mono (h.eventually (ge_mem_nhds hc))

/-! ### Scalar operations -/

namespace NCAt

variable {K : Type} [RCLike K] [Coord K] [NCRCLike K] {f g : E → K}

@[nc] theorem one : NCAt (fun _ => (1 : K)) x := .const NCRCLike.one

@[nc] theorem mul (hf : NCAt f x) (hg : NCAt g x) :
    NCAt (fun z => f z * g z) x :=
  hf.binary hg (hf.analyticAt.fun_mul hg.analyticAt) RunsR.mul

@[nc] theorem pow (hf : NCAt f x) (n : ℕ) :
    NCAt (fun z => f z ^ n) x :=
  hf.unary (hf.analyticAt.fun_pow n) fun h => h.pow n

@[nc] theorem inv (hf : NCAt f x) (hne : f x ≠ 0) :
    NCAt (fun z => (f z)⁻¹) x :=
  of_runsR (hf.analyticAt.fun_inv hne) fun _ _ _ hz ht =>
    (hf.runsR_nc hz ht).inv
      (.of_tendsto (norm_pos_iff.mpr hne) (hf.continuousAt.norm.tendsto.comp ht))

@[nc 1100] theorem inv_const {c : K} (hc : NCAt (fun _ => c) x) :
    NCAt (fun _ => c⁻¹) x :=
  hc.unary analyticAt_const RunsR.inv_const

@[nc] theorem div (hf : NCAt f x) (hg : NCAt g x) (hne : g x ≠ 0) :
    NCAt (fun z => f z / g z) x :=
  (hf.mul (hg.inv hne)).congr (Eventually.of_forall fun _ => (div_eq_mul_inv ..).symm)

@[nc 1100] theorem div_const (hf : NCAt f x)
    {c : K} (hc : NCAt (fun _ => c) x) :
    NCAt (fun z => f z / c) x :=
  (hf.mul hc.inv_const).congr (Eventually.of_forall fun _ => (div_eq_mul_inv ..).symm)

@[nc] theorem zpow (hf : NCAt f x) (n : ℤ) (hne : f x ≠ 0) :
    NCAt (fun z => f z ^ n) x :=
  match n with
  | .ofNat n => (hf.pow n).congr (Eventually.of_forall fun _ => (zpow_natCast ..).symm)
  | .negSucc n =>
    ((hf.pow (n + 1)).inv (pow_ne_zero _ hne)).congr
      (Eventually.of_forall fun _ => (zpow_negSucc ..).symm)

@[nc 1100] theorem zpow_const {c : K} (hc : NCAt (fun _ => c) x) (n : ℤ) :
    NCAt (fun _ => c ^ n) x :=
  match n with
  | .ofNat n => (hc.pow n).congr (Eventually.of_forall fun _ => (zpow_natCast ..).symm)
  | .negSucc n =>
    ((hc.pow (n + 1)).inv_const).congr
      (Eventually.of_forall fun _ => (zpow_negSucc ..).symm)

@[nc] theorem prod {ι : Type*} {s : Finset ι} {r : E → ι → K}
    (h : ∀ i ∈ s, NCAt (fun z => r z i) x) :
    NCAt (fun z => ∏ i ∈ s, r z i) x :=
  (Finset.prod_induction (fun i z => r z i) (fun a => NCAt a x)
    (fun _ _ => mul) one h).congr (Eventually.of_forall fun _ => Finset.prod_apply ..)

@[nc] theorem rclike_re (hf : NCAt f x) :
    NCAt (fun z => RCLike.re (f z)) x :=
  hf.unary (AnalyticAt.ngClm hf.analyticAt RCLike.reCLM) RunsR.rclike_re

@[nc] theorem rclike_im (hf : NCAt f x) :
    NCAt (fun z => RCLike.im (f z)) x :=
  hf.unary (AnalyticAt.ngClm hf.analyticAt RCLike.imCLM) RunsR.rclike_im

@[nc] theorem conj (hf : NCAt f x) :
    NCAt (fun z => starRingEnd K (f z)) x :=
  hf.unary (AnalyticAt.ngClm hf.analyticAt RCLike.conjCLE.toContinuousLinearMap) RunsR.conj

@[nc] theorem star (hf : NCAt f x) : NCAt (fun z => star (f z)) x :=
  hf.conj

@[nc] theorem rclike_normSq (hf : NCAt f x) :
    NCAt (fun z => RCLike.normSq (f z)) x :=
  (hf.rclike_re.mul hf.rclike_re).add (hf.rclike_im.mul hf.rclike_im)

variable {r s : E → ℝ} {a : E → ℂ}

@[nc] theorem rclike_ofReal (hr : NCAt r x) :
    NCAt (fun z => (RCLike.ofReal (r z) : K)) x :=
  hr.unary (AnalyticAt.ngClm hr.analyticAt (RCLike.ofRealCLM (K := K))) RunsR.rclike_ofReal

@[nc] theorem algebraMap (hr : NCAt r x) :
    NCAt (fun z => algebraMap ℝ K (r z)) x :=
  hr.rclike_ofReal

@[nc] theorem ofReal (hr : NCAt r x) :
    NCAt (fun z => (r z : ℂ)) x :=
  hr.rclike_ofReal (K := ℂ)

@[nc] theorem complex_mk (hr : NCAt r x) (hs : NCAt s x) :
    NCAt (fun z => Complex.mk (r z) (s z)) x :=
  hr.binary hs
    (AnalyticAt.ngClm (hr.analyticAt.prod hs.analyticAt)
      Complex.equivRealProdCLM.symm.toContinuousLinearMap)
    RunsR.complex_mk

@[nc] theorem re (ha : NCAt a x) : NCAt (fun z => (a z).re) x :=
  ha.rclike_re

@[nc] theorem im (ha : NCAt a x) : NCAt (fun z => (a z).im) x :=
  ha.rclike_im

@[nc] theorem normSq (ha : NCAt a x) :
    NCAt (fun z => Complex.normSq (a z)) x :=
  ha.rclike_normSq

@[nc] theorem abs (hr : NCAt r x) (hne : r x ≠ 0) :
    NCAt (fun z => |r z|) x :=
  hr.unary (AnalyticAt.ngAbs hr.analyticAt hne) RunsR.abs

@[nc 1100] theorem abs_const {c : ℝ} (hc : NCAt (fun _ => c) x) :
    NCAt (fun _ => |c|) x :=
  hc.unary analyticAt_const RunsR.abs

end NCAt

/-! ### Linear maps -/

namespace NCAt

variable {A : E → X →L[ℝ] Y} {f : E → X}

@[nc] theorem clm_apply (hA : NCAt A x) (hf : NCAt f x) :
    NCAt (fun z => A z (f z)) x :=
  hA.binary hf (AnalyticAt.ngClmApply hA.analyticAt hf.analyticAt) RunsR.clm_apply

@[nc] theorem cle_apply {L : E → X ≃L[ℝ] Y}
    (hL : NCAt (fun z => (L z).toContinuousLinearMap) x) (hf : NCAt f x) :
    NCAt (fun z => L z (f z)) x :=
  hL.clm_apply hf

end NCAt

theorem NCConst.ncAt {L : X →L[ℝ] Y} (hL : NCConst L) {v : X} : NCAt L v :=
  (NCAt.const hL).clm_apply NCAt.id

section

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem ncAt_ofEquiv (L : W ≃L[ℝ] X) {f : E → W} :
    letI := Coord.ofEquiv L
    NCAt f x ↔ NCAt (fun z => L (f z)) x := by
  let := Coord.ofEquiv L
  exact ⟨(NCConst.clm_ofEquiv L).ncAt.fun_comp,
    fun h => ((NCConst.clm_ofEquiv_symm L).ncAt.fun_comp h).congr
      (Eventually.of_forall fun _ => L.symm_apply_apply _)⟩

end

namespace NCAt

variable {A : E → X →L[ℝ] Y}

/-- It suffices to test on NC constants (really, just on the coordinate basis). -/
theorem clm (h : ∀ v, NCConst v → NCAt (fun z => A z v) x) : NCAt A x := by
  apply (ncAt_ofEquiv (Coord.columns X Y)).mpr
  apply pi
  intro i
  exact h ((Coord.e X).symm (Pi.single i 1)) (by nc)

@[nc] theorem clm_comp {B : E → Y →L[ℝ] Z}
    (hB : NCAt B x) (hA : NCAt A x) :
    NCAt (fun z => (B z).comp (A z)) x :=
  .clm fun _ hv => hB.clm_apply (hA.clm_apply (.const hv))

@[nc] theorem clm_mul {A B : E → X →L[ℝ] X} (hA : NCAt A x) (hB : NCAt B x) :
    NCAt (fun z => A z * B z) x :=
  hA.clm_comp hB

@[nc] theorem clm_flip {A : E → X →L[ℝ] Y →L[ℝ] Z} (hA : NCAt A x) :
    NCAt (fun z => (A z).flip) x :=
  .clm fun _ hv => .clm fun _ hw => (hA.clm_apply (.const hw)).clm_apply (.const hv)

@[nc] theorem clm_smulRight {A : E → X →L[ℝ] ℝ} {f : E → Y}
    (hA : NCAt A x) (hf : NCAt f x) :
    NCAt (fun z => (A z).smulRight (f z)) x :=
  .clm fun _ hv => (hA.clm_apply (.const hv)).smul hf

@[nc] theorem clm_prod {B : E → X →L[ℝ] Z}
    (hA : NCAt A x) (hB : NCAt B x) :
    NCAt (fun z => (A z).prod (B z)) x :=
  .clm fun _ hv => (hA.clm_apply (.const hv)).pair (hB.clm_apply (.const hv))

@[nc] theorem clm_coprod {B : E → Z →L[ℝ] Y}
    (hA : NCAt A x) (hB : NCAt B x) :
    NCAt (fun z => (A z).coprod (B z)) x :=
  .clm fun _ hv => (hA.clm_apply (const hv).fst).add (hB.clm_apply (const hv).snd)

@[nc] theorem clm_prodMap {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [Coord W]
    {B : E → Z →L[ℝ] W} (hA : NCAt A x) (hB : NCAt B x) :
    NCAt (fun z => (A z).prodMap (B z)) x :=
  .clm fun _ hv => (hA.clm_apply (const hv).fst).pair (hB.clm_apply (const hv).snd)

@[nc] theorem clm_pi {ι : Type} [Fintype ι] {A : E → ι → X →L[ℝ] Y}
    (hA : NCAt A x) :
    NCAt (fun z => ContinuousLinearMap.pi (A z)) x :=
  .clm fun _ hv => pi fun i => (hA.apply i).clm_apply (.const hv)

end NCAt

theorem NCConst.clm {L : X →L[ℝ] Y} (h : ∀ v, NCConst v → NCConst (L v)) :
    NCConst L :=
  NCAt.of_const (x := (0 : ℝ)) (.clm fun v hv => .const (h v hv))

-- Some constant constructors (see also Core).
namespace RunsR

open ContinuousLinearMap
set_option maxSynthPendingDepth 3

@[nc] theorem clm_compL : RunsR m C (fun _ => compL ℝ X Y Z) :=
  .clm fun _ h => .clm fun _ g => h.clm_comp g

@[nc] theorem clm_applyL :
    RunsR m C (fun _ => ContinuousLinearMap.apply ℝ (E := X) Y) :=
  .clm fun _ h => .clm fun _ g => g.clm_apply h

@[nc] theorem clm_lsmul : RunsR m C (fun _ => lsmul ℝ (E := X) ℝ) :=
  .clm fun _ h => .clm fun _ g => h.smul g

variable {ι : Type} [Fintype ι]

@[nc] theorem clm_proj (i : ι) :
    RunsR m C (fun _ => (proj i : (ι → X) →L[ℝ] X)) :=
  .clm fun _ h => h.apply i

@[nc] theorem clm_single [DecidableEq ι] (i : ι) :
    RunsR m C (fun _ => ContinuousLinearMap.single ℝ (fun _ => X) i) :=
  .clm fun _ h => h.single i

end RunsR

/-! ### WithLp -/

namespace NCAt

variable {ι : Type} [Fintype ι] {p : ENNReal} [Fact (1 ≤ p)]

@[nc] theorem toLp_pi {f : E → ι → X} (hf : NCAt f x) :
    NCAt (fun z => WithLp.toLp p (f z)) x :=
  (ncAt_ofEquiv (PiLp.continuousLinearEquiv p ℝ (fun _ : ι => X))).mpr hf

@[nc] theorem ofLp_pi {f : E → PiLp p (fun _ : ι => X)} (hf : NCAt f x) :
    NCAt (fun z => (f z).ofLp) x :=
  (ncAt_ofEquiv (PiLp.continuousLinearEquiv p ℝ (fun _ : ι => X))).mp hf

@[nc] theorem toLp_prod {f : E → X × Y} (hf : NCAt f x) :
    NCAt (fun z => WithLp.toLp p (f z)) x :=
  (ncAt_ofEquiv (WithLp.prodContinuousLinearEquiv p ℝ X Y)).mpr hf

@[nc] theorem ofLp_prod {f : E → WithLp p (X × Y)} (hf : NCAt f x) :
    NCAt (fun z => (f z).ofLp) x :=
  (ncAt_ofEquiv (WithLp.prodContinuousLinearEquiv p ℝ X Y)).mp hf

@[nc] theorem lp_fst {f : E → WithLp p (X × Y)} (hf : NCAt f x) :
    NCAt (fun z => (f z).fst) x :=
  hf.ofLp_prod.fst

@[nc] theorem lp_snd {f : E → WithLp p (X × Y)} (hf : NCAt f x) :
    NCAt (fun z => (f z).snd) x :=
  hf.ofLp_prod.snd

end NCAt

section
variable {ι : Type} [Fintype ι] {p : ENNReal} [Fact (1 ≤ p)]

@[nc] theorem RunsR.lp_proj (i : ι) :
    RunsR m C (fun _ => PiLp.proj p (𝕜 := ℝ) (fun _ => X) i) :=
  .clm fun _ h => h.ofLp_pi.apply i

@[nc] theorem RunsR.euclidean_proj (i : ι) :
    RunsR m C (fun _ => EuclideanSpace.proj (𝕜 := ℝ) i) :=
  lp_proj i

variable [DecidableEq ι]

@[nc] theorem NCAt.lp_single {f : E → X} (hf : NCAt f x) (i : ι) :
    NCAt (fun z => (PiLp.single p i (f z) : PiLp p (fun _ => X))) x :=
  (hf.single i).toLp_pi

@[nc] theorem RunsR.lp_single {f : α → X} (hf : RunsR m C f) (i : ι) :
    RunsR m C (fun a => (PiLp.single p i (f a) : PiLp p (fun _ => X))) :=
  (hf.single i).toLp_pi

variable {K : Type} [RCLike K] [Coord K]

@[nc] theorem NCAt.euclidean_single {f : E → K} (hf : NCAt f x) (i : ι) :
    NCAt (fun z => EuclideanSpace.single i (f z)) x :=
  hf.lp_single i

@[nc] theorem RunsR.euclidean_single {f : α → K} (hf : RunsR m C f) (i : ι) :
    RunsR m C (fun a => EuclideanSpace.single i (f a)) :=
  hf.lp_single i

end

/-! ### Inner products -/

open scoped RealInnerProductSpace

/-- Real inner product as a bilinear map (so the type doesn't need a conjugation). -/
noncomputable abbrev innerL
    (V : Type*) [SeminormedAddCommGroup V] [InnerProductSpace ℝ V] :
    V →L[ℝ] V →L[ℝ] ℝ :=
  innerSL ℝ

/-- Compatibility of a real inner product with coordinates. -/
class NCInner (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Coord V] : Prop where
  inner : NCConst (innerL V)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Coord V] [NCInner V]

@[nc] theorem RunsR.innerL_const : RunsR m C (fun _ => innerL V) :=
  NCInner.inner.runsR

@[nc] theorem RunsR.innerSL_const :
    RunsR m C (E := V →L[ℝ] V →L[ℝ] ℝ) (fun _ => innerSL ℝ) :=
  innerL_const

@[nc] theorem RunsR.inner {f g : α → V} (hf : RunsR m C f) (hg : RunsR m C g) :
    RunsR m C (fun a => ⟪f a, g a⟫) :=
  (innerL_const.clm_apply hf).clm_apply hg

@[nc] theorem NCAt.inner {f g : E → V} (hf : NCAt f x) (hg : NCAt g x) :
    NCAt (fun z => ⟪f z, g z⟫) x :=
  hf.binary hg (AnalyticAt.ngInner hf.analyticAt hg.analyticAt) RunsR.inner

@[nc 1200] theorem RunsR.norm_sq {f : α → V} (hf : RunsR m C f) :
    RunsR m C (fun a => ‖f a‖ ^ 2) :=
  (hf.inner hf).congr (Eventually.of_forall fun _ => real_inner_self_eq_norm_sq _)

@[nc 1200] theorem NCAt.norm_sq {f : E → V} (hf : NCAt f x) :
    NCAt (fun z => ‖f z‖ ^ 2) x :=
  (hf.inner hf).congr (Eventually.of_forall fun _ => real_inner_self_eq_norm_sq _)

instance NCInner.rclike {K : Type} [RCLike K] [Coord K] [NCRCLike K] : NCInner K :=
  ⟨fun _ _ => .clm fun _ hf => .clm fun _ hg => (hg.mul hf.conj).rclike_re⟩

instance {ι : Type} [Fintype ι] : NCInner (PiLp 2 (fun _ : ι => V)) where
  inner := by
    intro _ _
    refine .clm fun f hf => .clm fun g hg => ?_
    change RunsR _ _ (fun a => ∑ i, ⟪f a i, g a i⟫)
    exact .sum fun i _ => (hf.ofLp_pi.apply i).inner (hg.ofLp_pi.apply i)

instance {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Coord W] [NCInner W] :
    NCInner (WithLp 2 (V × W)) where
  inner :=
    fun _ _ => .clm fun _ h => .clm fun _ g =>
      (h.lp_fst.inner g.lp_fst).add (h.lp_snd.inner g.lp_snd)

end OAI.MathematicalPhysics.NewtonianGravity.NC
