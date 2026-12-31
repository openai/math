module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcRenew -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobEndSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotIntegral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFTC -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Nominal ray operators on the print patch

In ray coordinates `(Y,v)`,
`V = Sight.vec` differentiates in the v-direction, up to negligible
errors (`in_coords`). We construct a zero-trace primitive `prim`
to invert `alongD`, differentiation along V, up to negligible errors:
see `along_prim` and `prim_along` for the two FTC formulas. At
slope `d ≥ 0.8 * Ep.l`, composition with the ray coordinate chart or
its inverse is free. The integration thus gains `0.8 * Ep.l` in price.

Also contains basic facts about the geometry, and estimates on `World`
by interpolation (`World.renew`).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

namespace Fifth.Canon
open scoped Dominance Est EvRW Price

open Ep (K)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Filter Topology ER

-- begin internal

open scoped EstAuto
open MeasureTheory

-- end internal

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.kfderiv {L : Scale} {d a : ℝ} {F ι : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes E ι] [Fintype ι]
    {f : ℋ (E → F)} {x : ℋ E} (h : L.Wander d a f x) :
    L.Sym d (a+d) (fderiv ℝ f) x := /-impl-/ by
  exact Gauge.Sym.fderiv_of_pd (fun i => h.kpd i)

section

variable [Epoch] {d : ℝ} {x : ℋ (X 4)}

lemma World.bd (hx : World x) : K.Bd (-0.8 * Ep.l) x := /-impl-/
  hx

lemma World.zero : World 0 := /-impl-/
  Scale.Bd.zero

lemma World.coord (hx : World x) (i : Fin 4) : K.Bd (-0.8 * Ep.l) (x i) := /-impl-/ by
  est [hx.bd]

-- begin internal

omit [Epoch] [NormedSpace ℝ E] in
private lemma near_ball {z : ℋ E} (hz : K.Bd d z) {P : ℋ (E → Prop)}
    (h : ∀ y : ℋ E, K.Bd d y → Ev (P y)) :
    Ev (∀ᶠ y in 𝓝 z, P y) :=
  Scale.monad_nhds (K := K) fun y hy => h y (by dominance only [hz, hy d])

-- end internal

lemma World.nearby_mem (hx : World x) {P : ℋ (X 4 → Prop)}
    (h : ∀ y : ℋ (X 4), World y → Ev (P y)) :
    Ev (∀ᶠ y in 𝓝 x, P y) := /-impl-/
  near_ball hx.bd h

lemma World.sym_congr {f g : ℋ (X 4 → E)} {a : ℝ} (hx : World x)
    (he : ∀ y : ℋ (X 4), World y → Ev (f y = g y)) (h : K.Sym d a f x) :
    K.Sym d a g x := /-impl-/ by
  exact h.congr (hx.nearby_mem (P := fun y => g y = f y) fun y hy => by
    evt [he y hy] with hy; exact hy.symm)

/-- Thick-patch interpolation: at slope `≥ 0.8 * Ep.l`, can change price to
whatever holds for values everywhere on World. -/
lemma World.renew {f : ℋ (X 4 → E)} {a b : ℝ} (hx : World x)
    (hd : 0.8 * Ep.l ≤ d) (h : ∀ y : ℋ (X 4), World y → K.Sym d a f y)
    (hb : ∀ y : ℋ (X 4), World y → K.Bd b (f y)) :
    K.Sym d b f x := /-impl-/ by
  refine K.renew_ball (a := a) (fun y hy => ?_)
  have hw : World y := by unfold World; dominance only [hd, hx.bd, hy]
  exact ⟨h y hw, hb y hw⟩

variable {b : ℋ Base} {s : ℋ Sight}

lemma Base.Ok.tensor_sym (hb : Base.Ok b) (hx : World x) :
    K.Sym Ep.z 0 (tensor b.g) x := /-impl-/ by
  unfold tensor unpack
  est [hb.g x hx]

lemma Base.Ok.tensor_inv_sym (hb : Base.Ok b) (hx : World x) :
    K.Sym Ep.z 0 (fun y => (tensor b.g y).inv) x := /-impl-/ by
  have h := hb.tensor_sym hx
  have hv := h.kval.mat_inv₀ (hb.metric x hx)
  exact h.drift.sym_mat_inv (hb.metric x hx).ne_zero hv.dom (by dominance only)

namespace Sight.Ok

lemma cov_sym (hs : Ok s b) (hx : World x) : K.Sym Ep.z 0 s.cov x := /-impl-/ by
  unfold cov grad4
  est [hs.phi_reg x hx]

lemma vec_sym (hs : Ok s b) (hb : Base.Ok b) (hx : World x) :
    K.Sym Ep.z 0 (s.vec b) x := /-impl-/ by
  unfold vec
  est [hb.tensor_inv_sym hx, hs.cov_sym hx]

lemma Y_wander (hs : Ok s b) (hx : World x) (hd : Ep.z ≤ d) :
    K.Wander d (-d) s.Y x := /-impl-/
  (hs.Y_reg x hx).kpay hd (by price)

lemma back_wander (hs : Ok s b) (hx : World x) (hd : Ep.z ≤ d) :
    K.Wander d (-d) s.back (s.forward x) := /-impl-/
  (hs.back_reg x hx).kpay hd (by price)

lemma forward_wander (hs : Ok s b) (hx : World x) (hd : Ep.z ≤ d) :
    K.Wander d (-d) s.forward x := /-impl-/ by
  unfold forward
  open scoped SymbolEst.Linear in est [hs.Y_wander hx hd]

lemma back_fderiv (hs : Ok s b) (hx : World x) :
    Ev (∀ v : X 4, fderiv ℝ s.back (s.forward x) (fderiv ℝ s.Y x v, v 1) = v) := /-impl-/ by
  have hid : Ev (s.back ∘ s.forward =ᶠ[𝓝 x] id) := hx.nearby_mem (fun y => hs.left_inv y)
  evt [(hs.Y_reg x hx).1.diff le_top, (hs.back_reg x hx).1.diff le_top, hid] with hY hb he
  let p : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have h := hb.hasFDerivAt.comp x (hY.hasFDerivAt.prodMk p.hasFDerivAt)
  have e := h.unique (he.hasFDerivAt_iff.mpr (hasFDerivAt_id x))
  exact fun v => DFunLike.congr_fun e v

lemma foot_world (hs : Ok s b) (hx : World x) : World (s.foot x) := /-impl-/
  hs.closed x hx 0 .zero

lemma foot_zero (hs : Ok s b) : Ev (s.foot 0 = 0) := /-impl-/
  hs.left_inv 0 .zero

lemma foot_eq (hs : Ok s b) (hx : World x) :
    Ev (s.Y (s.foot x) = s.Y x ∧ s.foot x 1 = 0) := /-impl-/ by
  evt [hs.right_inv x hx 0 .zero] with he
  exact Prod.mk.inj he

-- begin internal

open scoped SymbolEst.Linear in
private lemma at_wander (hs : Ok s b) (hx : World x) (hd : Ep.z ≤ d)
    {v : ℋ ℝ} (hv : K.Bd (-0.8*Ep.l) v) :
    K.Wander d (-d) (fun p => s.atV p.1 p.2) (x, v) := by
  have hf : K.Wander d (-d) (fun p => (s.Y p.1, p.2)) (x, v) :=
    (Gauge.Drift.kthenD (f := Prod.fst) (x := (x, v)) (by est) (hs.Y_wander hx hd)).prodMk (by est)
  suffices K.Wander d (-d) s.back (s.Y x, v) from hf.kthenD this
  evrw [←hs.right_inv x hx v hv]
  exact hs.back_wander (hs.closed x hx v hv) hd

private lemma at_const (hs : Ok s b) (hx : World x) (hd : Ep.z ≤ d)
    {v : ℋ ℝ} (hv : K.Bd (-0.8*Ep.l) v) :
    K.Wander d (-d) (fun y => s.atV y v) x := by
  open scoped SymbolEst.Linear in
    exact Gauge.Drift.kthenD (f := fun y => (y, v)) (x := x) (by est) (hs.at_wander hx hd hv)

-- end internal

lemma foot_wander (hs : Ok s b) (hx : World x) (hd : Ep.z ≤ d) :
    K.Wander d (-d) s.foot x := /-impl-/
  hs.at_const hx hd .zero

end Sight.Ok
end

namespace Sight

@[expose] section

/-- Points along the ray in the patch, with `|v|` at most the given `|x₁|`. -/
def Seg [Epoch] (s : ℋ Sight) (x y : ℋ (X 4)) : Prop :=
  World y ∧ Ev (s.Y y = s.Y x ∧ |y 1| ≤ |x 1|)

def trace (s : Sight) (f : X 4 → E) (x : X 4) : E :=
  f (s.foot x)

def alongD (s : Sight) (b : Base) (f : X 4 → E) (x : X 4) : E :=
  ∑ i, (s.vec b x i) • pd i f x

end

lemma alongD_eq (s : Sight) (b : Base) (f : X 4 → E) (x : X 4) :
    s.alongD b f x = fderiv ℝ f x (s.vec b x) := /-impl-/ by
  rw [fderiv_eq_sum]; rfl

-- begin internal

private def src (s : Sight) (b : Base) (f : X 4 → E) (x : X 4) : E :=
  (s.vec b x 1)⁻¹ • f x

-- end internal

/-- Ray primitive, to invert `alongD` with trace zero. -/
def prim {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Sight) (b : Base) (f : X 4 → E) (x : X 4) : E := /-impl-/
  ∫ t in 0..x 1, s.src b f (s.atV x t)

variable [Epoch]
variable {b : ℋ Base} {s : ℋ Sight} {f : ℋ (X 4 → E)} {d h : ℝ}
variable {x y z : ℋ (X 4)}

theorem Seg.refl (s : ℋ Sight) (hx : World x) : Seg s x x := /-impl-/
  ⟨hx, by evt []; exact ⟨rfl, le_rfl⟩⟩

theorem Seg.trans (h : Seg s x y) (h' : Seg s y z) : Seg s x z := /-impl-/ by
  refine ⟨h'.1, ?_⟩
  evt [h.2, h'.2] with h h'
  exact ⟨h'.1.trans h.1, h'.2.trans h.2⟩

namespace Ok
open Extensions

theorem seg_foot (hs : Ok s b) (hx : World x) : Seg s x (s.foot x) := /-impl-/ by
  refine ⟨hs.foot_world hx, ?_⟩
  evt [hs.foot_eq hx] with h
  exact ⟨h.1, by rw [h.2, abs_zero]; exact abs_nonneg _⟩

theorem seg_atV (hs : Ok s b) (hy : Seg s x y) : Ev (s.atV x (y 1) = y) := /-impl-/ by
  evt [hs.left_inv y hy.1, hy.2] with e ey
  unfold atV; rw [← ey.1]; exact e

theorem foot_foot (hs : Ok s b) (hx : World x) : Ev (s.foot (s.foot x) = s.foot x) := /-impl-/ by
  evt [hs.foot_eq hx] with ey
  change s.back (s.Y (s.foot x), 0) = _
  rw [ey.1]; rfl

variable [ladder : Ladder]

theorem trace_sym (hs : Ok s b) (hd : 0.8 * Ep.l ≤ d) (hx : World x)
    (hf : K.Sym d h f (s.foot x)) : K.Sym d h (s.trace f) x := /-impl-/ by
  exact (hs.foot_wander hx (by price only [hd])).kthen hf

/-- Trace estimates propagate along rays without derivative losses. -/
theorem trace_seg (hs : Ok s b) (hd : 0.8 * Ep.l ≤ d) (hx : World x)
    (hf : K.Sym d h (s.trace f) x) (hy : Seg s x y) : K.Sym d h (s.trace f) y := /-impl-/ by
  have hxy : Ev (s.atV y (x 1) = x) := by
    evt [hy.2, hs.left_inv x hx] with ey ex
    unfold atV; rw [ey.1]; exact ex
  have hv := hx.coord 1
  have ha := hs.at_const hy.1 (show Ep.z ≤ d by price only [hd]) hv
  have hg : K.Sym d h (s.trace f) (s.atV y (x 1)) := by evrw [hxy]; exact hf
  refine hy.1.sym_congr (fun z hz => ?_) (ha.kthen hg)
  evt [hs.right_inv z hz (x 1) hv] with e
  have e' := (Prod.mk.inj e).1
  change f (s.back (s.Y (s.atV z (x 1)), 0)) = _
  rw [e']; rfl

-- begin internal
-- In ray coordinates V points (up to negligible error) in the v direction.

omit ladder in
private lemma in_coords (hs : Ok s b) (hy : World y) (hf : K.Sym d h f y)
    {t : ℋ ℝ} (he : Ev (s.forward y = (s.Y x, t))) :
    Ev (DifferentiableAt ℝ (f ∘ s.atV x) t) ∧
    K.Negl (s.alongD b f y - s.vec b y 1 • deriv (f ∘ s.atV x) t) := by
  let B : ℋ (X 3 × ℝ →L[ℝ] X 4) := fderiv ℝ s.back (s.forward y)
  let D : ℋ (X 4 →L[ℝ] E) := fderiv ℝ f y
  have hv : Ev (HasDerivAt (f ∘ s.atV x) (D (B (0, 1))) t) := by
    evt [he, hs.left_inv y hy, (hs.back_reg y hy).1.diff le_top, hf.1.diff le_top]
      with e ey hB hD
    have hB' : HasFDerivAt s.back B (s.Y x, t) := e ▸ hB.hasFDerivAt
    have ha : HasDerivAt (s.atV x) (B (0, 1)) t :=
      hB'.comp_hasDerivAt (f := fun v => (s.Y x, v)) t
        ((hasDerivAt_const t _).prodMk (hasDerivAt_id' t))
    have hf' : HasFDerivAt f D (s.atV x t) := by
      rw [atV, ← e, ey]; exact hD.hasFDerivAt
    exact hf'.comp_hasDerivAt t ha
  refine ⟨?_, ?_⟩
  · evt [hv]; exact hv.differentiableAt
  have hn := hs.along y hy
  simp_rw [jac_mv] at hn
  have : K.Negl (D (B (fderiv ℝ s.Y y (s.vec b y), 0))) := by
    have hd : K.Bd (h+d) D := hf.drift.kfderiv.kval
    have hb : K.Bd (-Ep.z + Ep.z) B := (hs.back_reg y hy).kfderiv.kval
    intro a
    have h0 : K.Bd (a-(h+d)) (fderiv ℝ s.Y y (s.vec b y), (0 : ℝ)) :=
      (hn _).prodMk .zero
    est
  apply this.congr
  evt [hv, hs.back_fderiv hy] with hv e
  rw [hv.deriv, alongD_eq, eq_sub_iff_add_eq, ← map_smul, ← map_smul,
    ← map_add, ← map_add]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add, smul_eq_mul, mul_one]
  exact congrArg D (e _)

-- end internal

/-- Trace is constant along rays. (`_hb` redundant.) -/
theorem along_trace (hs : Ok s b) (_hb : Base.Ok b) (hx : World x)
    (hf : K.Sym d h f (s.foot x)) :
    K.Negl (s.alongD b (s.trace f) x) := /-impl-/ by
  have hf' := hs.trace_sym (le_max_right d _) hx (hf.kcost (le_max_left _ _))
  have he : Ev (s.trace f ∘ s.atV x =ᶠ[𝓝 (x 1)] fun _ => s.trace f x) := by
    refine near_ball (hx.coord 1) ?_
    intro t ht
    evt [hs.right_inv x hx t ht] with he
    change f (s.back (s.Y (s.atV x t), 0)) = _
    rw [(Prod.mk.inj he).1]; rfl
  apply (hs.in_coords hx hf' (x := x) (t := x 1) (by evt []; rfl)).2.congr
  evt [he]; rw [he.deriv_eq, deriv_const, smul_zero, sub_zero]

-- begin internal

omit ladder in
private lemma src_sym (hs : Ok s b) (hb : Base.Ok b) (hx : World x) (hd : Ep.z ≤ d)
    (hf : K.Sym d h f x) : K.Sym d h (s.src b f) x := by
  unfold src
  est [(hs.vec_sym hb hx).kcost hd, hs.transverse x hx] <;> dominance!

omit ladder in
private lemma t_bd (hx : World x) {t : ℋ ℝ} (ht : Ev (t ∈ Set.uIcc 0 (x 1))) :
    K.Bd (-0.8 * Ep.l) t := by
  have h : Ev (|t| ≤ |x 1|) := by evt [ht]; simpa using Set.abs_sub_left_of_mem_uIcc ht
  dominance only [hx.coord 1, h]

-- end internal

variable [CompleteSpace E]

/-- A sharp local estimate: gain the length via the symbol estimate for
variable-endpoint integrals. At this slope, endpoint drift is no worse
than the patch scale. -/
theorem prim_sym (hs : Ok s b) (hb : Base.Ok b) (hd : 0.8 * Ep.l ≤ d) (hx : World x)
    (hf : ∀ y : ℋ (X 4), Seg s x y → K.Sym d h f y) :
    K.Sym d (h - 0.8 * Ep.l) (s.prim b f) x := /-impl-/ by
  have hd' : Ep.z ≤ d := by price only [hd]
  have hg (t : ℋ ℝ) (ht : Ev (t ∈ Set.uIcc 0 (x 1))) :
      K.Sym d h (fun p : X 4 × ℝ => s.src b f (s.atV p.1 p.2)) (x, t) := by
    have hv := t_bd hx ht
    have hy := hs.closed x hx _ hv
    have he : Seg s x (s.atV x t) := by
      refine ⟨hy, ?_⟩
      evt [ht, hs.right_inv x hx _ hv] with ht e
      refine ⟨(Prod.mk.inj e).1, ?_⟩
      rw [(Prod.mk.inj e).2]; simpa using Set.abs_sub_left_of_mem_uIcc ht
    exact (hs.at_wander hx hd' hv).kthen (hs.src_sym hb hy hd' (hf _ he))
  have hu : K.Wander d (-d) (fun y : X 4 => y 1) x := by
    open scoped SymbolEst.Linear in est
  exact (Gauge.sym_integral_var (C := fun _ => K.val ^ d) (l := K.val ^ (-0.8 * Ep.l))
    (.const 0) hu (by dominance only [hd]) (by dominance only) (by dominance only [hx.coord 1])
    hg).mono (by dominance only)

-- begin internal

section
omit ladder [CompleteSpace E]

private lemma cont_src (hs : Ok s b) (hb : Base.Ok b) (hx : World x)
    (hf : ∀ y : ℋ (X 4), World y → K.Sym d h f y)
    (t : ℋ ℝ) (ht : K.Bd (-0.8 * Ep.l) t) :
    Ev (ContinuousAt (s.src b f ∘ s.atV x) t) := by
  have hy := hs.closed x hx t ht
  have hs' := hs.src_sym hb hy (le_max_left _ d) ((hf _ hy).kcost (le_max_right _ _))
  evt [hs'.1.diff le_top, (hs.at_wander hx le_rfl ht).1.diff le_top] with hc ha
  apply hc.continuousAt.comp
  exact ha.continuousAt.comp (f := fun y => (x, y)) (by fun_prop)

private lemma int_src (hs : Ok s b) (hb : Base.Ok b) (hx : World x)
    (hf : ∀ y : ℋ (X 4), World y → K.Sym d h f y) :
    Ev (IntervalIntegrable (s.src b f ∘ s.atV x) volume 0 (x 1)) := by
  have : Ev (∀ t ∈ Set.uIcc 0 (x 1), ContinuousAt (s.src b f ∘ s.atV x) t) :=
    Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => hs.cont_src hb hx hf t (t_bd hx ht)
  evt [this]
  exact ContinuousOn.intervalIntegrable fun t ht => (this t ht).continuousWithinAt

end

-- end internal

theorem along_prim (hs : Ok s b) (hb : Base.Ok b)
    (hf : ∀ y : ℋ (X 4), World y → K.Sym d h f y) (hx : World x) :
    K.Negl (s.alongD b (s.prim b f) x - f x) := /-impl-/ by
  have hp := hs.prim_sym hb (le_max_left _ d) hx
    (fun y hy => (hf y hy.1).kcost (le_max_right _ _))
  apply (hs.in_coords hx hp (x := x) (t := x 1) (by evt []; rfl)).2.congr
  have he : Ev (s.prim b f ∘ s.atV x =ᶠ[𝓝 (x 1)]
      fun v => ∫ t in 0..v, (s.src b f ∘ s.atV x) t) := by
    refine near_ball (hx.coord 1) (fun v hv => ?_)
    evt [hs.right_inv x hx v hv] with hv
    obtain ⟨hY, h1⟩ := Prod.mk.inj hv
    rw [Function.comp_apply, prim, h1]
    simp_rw [Function.comp_apply, atV]
    unfold atV at hY; rw [hY]
  have hc := near_ball (hx.coord 1) (hs.cont_src hb hx hf)
  evt [he, hc, hs.int_src hb hx hf, hs.left_inv x hx, (hs.transverse x hx).ne_zero]
    with he hc hi ex hne
  rw [he.deriv_eq, (hi.integral_hasDerivAt hc).deriv, Function.comp_apply]
  change s.atV x (x 1) = x at ex
  rw [ex, src, smul_inv_smul₀ hne]

omit ladder [CompleteSpace E] in
theorem trace_prim (hs : Ok s b) (hx : World x) (f : ℋ (X 4 → E)) :
    Ev (s.trace (s.prim b f) x = 0) := /-impl-/ by
  evt [hs.foot_eq hx] with e
  rw [trace, prim, e.2, intervalIntegral.integral_same]

-- begin internal

omit ladder [CompleteSpace E] in
private lemma const_ray (hs : Ok s b)
    (hf : ∀ y : ℋ (X 4), World y → K.Sym d h f y)
    (hz : ∀ y : ℋ (X 4), World y → K.Negl (s.alongD b f y))
    (hx : World x) : K.Negl (f x - s.trace f x) := by
  have : K.Negl ((f ∘ s.atV x) (x 1) - (f ∘ s.atV x) 0) := by
    intro a
    refine .of_dom (Gauge.dom_segment' fun t ht => ?_)
    simp_rw [segment_eq_uIcc] at ht
    have hv := t_bd hx ht
    have hy := hs.closed x hx t hv
    obtain ⟨hd, he⟩ := hs.in_coords hy (hf _ hy) (hs.right_inv x hx t hv)
    refine ⟨hd, Scale.Bd.dom ?_⟩
    simp_rw [sub_zero, fderiv_eq_smul_deriv]
    dominance! only [he, hz _ hy, hs.transverse _ hy, hx.coord 1]
  apply this.congr
  evt [hs.left_inv x hx] with e
  change s.atV x (x 1) = x at e
  rw [Function.comp_apply, e]; rfl

-- end internal

theorem prim_along (hs : Ok s b) (hb : Base.Ok b)
    (hf : ∀ y : ℋ (X 4), World y → K.Sym d h f y) (hx : World x) :
    K.Negl (s.prim b (s.alongD b f) x - (f x - s.trace f x)) := /-impl-/ by
  let a := max (0.8*Ep.l) d
  have had : d ≤ a := le_max_right _ _
  have ha : 0.8*Ep.l ≤ a := le_max_left _ _
  have hF (y : ℋ (X 4)) (hy : World y) : K.Sym a (h+a) (s.alongD b f) y := by
    unfold alongD
    est [(hs.vec_sym hb hy).kcost (show Ep.z ≤ a by price only [ha]), (hf y hy).kcost had]
  let g : ℋ (X 4 → E) := s.prim b (s.alongD b f)
  have hg (y : ℋ (X 4)) (hy : World y) : K.Sym a (h+a - 0.8*Ep.l) g y :=
    hs.prim_sym hb ha hy (fun z hz => hF z hz.1)
  have hm (y : ℋ (X 4)) (hy : World y) : K.Sym a (h+a - 0.8*Ep.l) (g-f) y :=
    (hg y hy).sub (((hf y hy).kcost had).kmono (by price only [ha]))
  have hz (y : ℋ (X 4)) (hy : World y) : K.Negl (s.alongD b (g-f) y) := by
    have hk : K.Negl (s.alongD b g y - s.alongD b f y) := hs.along_prim hb hF hy
    apply hk.congr
    evt [(hf y hy).1.diff le_top, (hg y hy).1.diff le_top] with h1 h2
    simp_rw [alongD_eq]
    rw [fderiv_sub h2 h1]; rfl
  apply (hs.const_ray hm hz hx).congr
  evt [hs.trace_prim hx (s.alongD b f)] with he
  change s.trace g x = 0 at he
  change g x - f x - (s.trace g x - s.trace f x) = g x - _
  rw [he]
  abel

omit ladder [CompleteSpace E] in
theorem prim_plot {f : ℋ (ℝ → X 4 → E)} {m : PlotKind}
    (hs : Ok s b) (hb : Base.Ok b)
    (hf : ∀ t : ℋ ℝ, K.PlotDom m t → ∀ y : ℋ (X 4), World y → K.Sym d h (f t) y)
    (hp : ∀ y : ℋ (X 4), World y → K.Plot m (fun t => f t y)) (hx : World x) :
    K.Plot m (fun t => s.prim b (f t) x) := /-impl-/ by
  unfold prim
  refine Scale.plot_intervalIntegral (by dominance! only [hx.coord 1])
    (fun t ht => hs.int_src hb hx (hf t ht)) ?_
  intro z hz
  have hy := hs.closed x hx z (t_bd hx (by evt [hz]; exact Set.uIoc_subset_uIcc hz))
  have hv : K.Modt ((s.vec b (s.atV x z) 1)⁻¹) := by dominance only [hs.transverse _ hy]
  exact Scale.Plot.smul (.const hv) (hp _ hy)

end Ok
end Sight

end Fifth.Canon

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
