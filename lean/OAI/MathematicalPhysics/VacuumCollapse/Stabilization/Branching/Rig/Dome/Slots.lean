module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome.DelayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.SymbolFrame
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome

/-!
# Slots for expanding the reduced jump

We will estimate nonlinear interactions by splitting the **relative**
jump into slots. For any small-value (not necessarily small-derivative)
increment u:

```
F(u) = alpha(u) j² u + bilin(u) (∂u) (∂u)
```

including gauge-fixing. The two coefficients depend pointwise on the state
(background and block data) and on u at order **zero** only; we use
cylindrical jets throughout. Thus if u is a sum, we can send one slot
(the jet, or one of the first derivatives) to each summand. The terms
that then need special care are the applications of alpha on the rank-one
Hessian; we record this action in terms of `Pulse.symbol`.

The analogous expansion for gravity itself uses `bare` in place of
`alpha`. The part without gauge fixing uses only derivative-scaling
homogeneity and the fact that the second derivative enters linearly.
The gauge formulas used here are already in `Gravity.API`.

We also handle all the assembly common between the weak and strong
placements: collar estimates (`WithMacro.crownJets`), macro drift,
pairing slope costs, and reducing the key residual estimate to a
single slot per site (`WithMacro.residual`). This last result uses
pair geometry, an extra angular slope hypothesis for the adjacent
case, and the gravity API.

We read off the linearized and quadratic slots (useful for
the weak case).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Rig.Zoom Bench SmoothBranching.Cyl SmoothBranching.Ultra _root_.Filter _root_.Set
open scoped _root_.Matrix Matrix.Norms.Elementwise
  SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise Topology

sb_fix_matrix

open Branching.Rig.Pulse SmoothBranching.Rig.Pulse SmoothBranching.Render SmoothBranching.Render.Gravity SmoothBranching.WJ SmoothBranching.EAlg _root_.Matrix
open scoped _root_.ContDiff

/-! ### More local instance shortcuts -/

local macro "fastSlot " E:term : command =>
  `(
  @[reducible] scoped instance (priority := 1010) : NormedAddCommGroup $E := inferInstance
  @[reducible] scoped instance (priority := 1010) : NormedSpace ℝ $E := inferInstance
  @[reducible] scoped instance (priority := 1010) : TopologicalSpace $E := inferInstance
  )

namespace FastSlots

fastSlot (Ten ℝ)
fastSlot (V 4)
fastSlot (V 3)
fastSlot (Jet2 (Ten ℝ))
fastSlot (Jet2 Block)

end FastSlots

open scoped FastSlots

namespace Slot

local notation "H" => Ten ℝ
local notation "J" => Jet2 H
local notation "D" => Ix → H

section General

variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

/-- As in `contDiffOn_clm_apply`. -/
lemma clm_cd [FiniteDimensional ℝ F] {f : E → F →L[ℝ] G} {x : E} {n : ℕ∞ω}
    (h : ∀ y, ContDiffAt ℝ n (fun z => f z y) x) : ContDiffAt ℝ n f x := by
  let d := Module.finrank ℝ F
  have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e₁ := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : G ≃L[ℝ] G)).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.contDiff.contDiffAt.comp x (contDiffAt_pi.mpr fun _ => h _)

lemma second_read {f : E → F} {x v : E} (hf : ContDiffAt ℝ 2 f x)
    {A : ℝ → F} (ha : ContDiffAt ℝ 2 A 0)
    (he : ∀ᶠ t : ℝ in 𝓝 0, f (x + t • v) - f x = t • A t) :
    fderiv ℝ f x v = A 0 ∧
      (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ f) x v v = deriv A 0 := by
  have d (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hf' : ContDiffAt ℝ 2 f (x + (0 : ℝ) • v) := by simpa
  have e : (fun t : ℝ => fderiv ℝ f (x + t • v) v) =ᶠ[𝓝 0]
      (fun t => t • deriv A t + A t) := by
    filter_upwards [he.eventually_nhds, ha.eventually (by decide),
      (d 0).continuousAt.eventually (hf'.eventually (by decide))] with t he ha hf
    have u := ((hf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (d t)).sub_const (f x)
    have w := (hasDerivAt_id' t).smul (ha.differentiableAt (by decide)).hasDerivAt
    simpa only [one_smul] using u.unique (w.congr_of_eventuallyEq he)
  refine ⟨by simpa using e.self_of_nhds, ?_⟩
  have u := (((hf'.fderiv_right (show 1 + 1 ≤ (2 : ℕ∞ω) from le_rfl)).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 (d 0)).clm_apply (hasDerivAt_const 0 v)
  have w := ((hasDerivAt_id' (0 : ℝ)).smul
    ((ha.derivWithin le_rfl).differentiableAt one_ne_zero).hasDerivAt).add
      (ha.differentiableAt (by decide)).hasDerivAt
  have h := u.unique (w.congr_of_eventuallyEq e)
  simp only [zero_smul, add_zero, map_zero, one_smul, zero_add] at h
  rw [h]
  module

end General

/-! ## The pure derivative dependence of the density -/

def value : H →L[ℝ] J :=
  (ContinuousLinearMap.inl ..).comp (.inl ..)

def derivs : D →L[ℝ] J :=
  (ContinuousLinearMap.inl ..).comp (.inr ..)

/-- Pure slope-square coefficient. -/
def slopePair (g : H) : D →L[ℝ] D →L[ℝ] H :=
  (2 : ℝ)⁻¹ • (fderiv ℝ (fderiv ℝ (ein 0)) (value g)).bilinearComp derivs derivs

lemma ein_smooth {g : J} (hg : (mat g.1.1).det ≠ 0) (n : ℕ∞ω) :
    ContDiffAt ℝ n (ein 0) g :=
  ein_cd contDiffAt_const contDiffAt_id hg

lemma slopePair_cd {g : H} (hg : (mat g).det ≠ 0) :
    ContDiffAt ℝ ∞ slopePair g := by
  have h := (((ein_smooth (g := value g) hg (∞ + 1 + 1)).fderiv_right le_rfl).fderiv_right
    le_rfl).comp g value.contDiff.contDiffAt
  exact clm_cd fun x => clm_cd fun y =>
    (contDiffAt_const (c := (2 : ℝ)⁻¹)).smul <|
      (h.clm_apply (contDiffAt_const (c := derivs x))).clm_apply
        (contDiffAt_const (c := derivs y))

lemma slopePair_eq {g : H} (hg : (mat g).det ≠ 0) (d : D) :
    slopePair g d d = ein 0 ((g, d), 0) := by
  let c := ein 0 ((g, d), 0)
  have e (t : ℝ) : ein 0 (value g + t • derivs d) = t ^ 2 • c := by
    unfold c
    rw [← ein_scale_zero]
    congr 1
    change ((g, 0), 0) + t • (((0, d), 0) : J) = ((g, t • d), t ^ 2 • 0)
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add]
  have z : ein 0 (value g) = 0 := by simpa using e 0
  have v := (second_read (v := derivs d) (ein_smooth (g := value g) hg _)
    (A := fun t => t • c) (contDiffAt_id.smul contDiffAt_const)
    (.of_forall fun t => by rw [e, z, sub_zero, sq, mul_smul])).2
  rw [((hasDerivAt_id' (0 : ℝ)).smul_const c).deriv, one_smul] at v
  exact v

lemma ein_eq {g : H} (hg : (mat g).det ≠ 0) (d : D) (w : Hess H) :
    ein 0 ((g, d), w) = slopePair g d d + prin g w := by
  rw [slopePair_eq hg, ein_hess, sub_eq_add_neg, prin]

/-! ## Slots -/

/-- Background jet, block jet, and cylinder direction. -/
abbrev State := J × Jet2 Block × V 4

/-- Add the value of the increment. -/
abbrev Input := State × H

def Good (s : State) : Prop := (mat s.1.1.1).det ≠ 0

variable {s : State}

def offset (p : Input) : J := p.1.1 + value p.2

def secant (p : Input) : J →L[ℝ] H :=
  chord (ein 0) (offset p, p.1.1)

/-- Region where the slots apply. -/
def Safe (p : Input) : Prop :=
  Good p.1 ∧ (mat (offset p).1.1).det ≠ 0 ∧
  secant p (value p.2) = ein 0 (offset p) - ein 0 p.1.1

/-- Quadratic slope coefficient. -/
def bilin (p : Input) : D →L[ℝ] D →L[ℝ] H :=
  slopePair (offset p).1.1

/-- Jet slot (without gauge). -/
def bare (p : Input) : J →L[ℝ] H :=
  LinearMap.toContinuousLinearMap {
    toFun u :=
      secant p (value u.1.1) + prin (offset p).1.1 u.2 +
        (bilin p u.1.2 p.1.1.1.2 + bilin p p.1.1.1.2 u.1.2)
    map_add' u v := by
      simp only [Prod.fst_add, Prod.snd_add, map_add, (prin_linear _).map_add,
        _root_.add_apply]; abel
    map_smul' a u := by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, (prin_linear _).map_smul,
        _root_.smul_apply, smul_add, RingHom.id_apply] }

/-- Jet slot for the reduced linearization. -/
def full (s : State) : J →L[ℝ] H :=
  LinearMap.toContinuousLinearMap {
    toFun u :=
      -(∑ i, ∑ j, linA s.1.1.1 s.2.1.1.1 i j *ᵥ u.2 i j)
        - (∑ i, linB s.1.1 s.2.1.1 i *ᵥ u.1.2 i)
        - linC s.2.2 s.1 s.2.1 *ᵥ u.1.1
    map_add' u v := by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mulVec_add, Finset.sum_add_distrib]
      abel
    map_smul' a u := by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, mulVec_smul,
        ← Finset.smul_sum, smul_sub, smul_neg, RingHom.id_apply] }

/-- The contribution of ZC. -/
def coat (s : State) : J →L[ℝ] H :=
  full s - fderiv ℝ (ein 0) s.1

/-- Jet slot. -/
def alpha (p : Input) : J →L[ℝ] H :=
  bare p + coat p.1

/-- Gauge detector. -/
def detector (s : State) : Jet1 H →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap (IsLinearMap.mk' _ (cJet_linear s.2.1.1))

lemma bare_apply (p : Input) (u : J) :
    bare p u = secant p (value u.1.1) + prin (offset p).1.1 u.2 +
      (bilin p u.1.2 p.1.1.1.2 + bilin p p.1.1.1.2 u.1.2) := rfl

lemma full_apply (s : State) (u : J) :
    full s u =
      -(∑ i, ∑ j, linA s.1.1.1 s.2.1.1.1 i j *ᵥ u.2 i j)
      - (∑ i, linB s.1.1 s.2.1.1 i *ᵥ u.1.2 i)
      - linC s.2.2 s.1 s.2.1 *ᵥ u.1.1 := rfl

lemma coat_apply (s : State) (u : J) :
    coat s u = full s u - fderiv ℝ (ein 0) s.1 u := rfl

lemma alpha_apply (p : Input) (u : J) :
    alpha p u = bare p u + coat p.1 u := rfl

/-! ## Smoothness -/

lemma offset_zero (s : State) : offset (s, 0) = s.1 := by simp only [offset, map_zero, add_zero]

lemma offset_cd (p : Input) : ContDiffAt ℝ ∞ offset p :=
  contDiffAt_fst.fst.add (value.contDiff.contDiffAt.comp _ contDiffAt_snd)

lemma bilin_cd (h : Good s) : ContDiffAt ℝ ∞ bilin (s, 0) :=
  (slopePair_cd (g := (offset (s, 0)).1.1) (by rw [offset_zero]; exact h)).comp
    (s, 0) (offset_cd _).fst.fst

lemma ein_seg (h : Good s) (n : ℕ∞ω) :
    ∀ z ∈ segment ℝ (offset (s, 0)) s.1, ContDiffAt ℝ n (ein 0) z := by
  simpa [offset_zero] using ein_smooth h n

lemma secant_cd (h : Good s) : ContDiffAt ℝ ∞ secant (s, 0) :=
  (contDiffAt_chord (ein_seg h _) (by simp)).comp (s, 0)
    ((offset_cd _).prodMk contDiffAt_fst.fst)

lemma good_eventually (h : Good s) : ∀ᶠ x in 𝓝 s, Good x :=
  ((mat.continuous.continuousAt.comp continuousAt_fst.fst.fst).matrix_det).eventually_ne h

lemma safe_eventually (h : Good s) : ∀ᶠ p in 𝓝 ((s, 0) : Input), Safe p := by
  have j := (offset_cd (s, 0)).continuousAt
  have a := (mat.continuous.continuousAt.comp j.fst.fst).matrix_det
  have b : (mat (offset (s, 0)).1.1).det ≠ 0 := by rw [offset_zero]; exact h
  filter_upwards [continuousAt_fst.eventually (good_eventually h), a.eventually_ne b,
    (j.prodMk continuousAt_fst.fst).eventually (eventually_chord_apply_sub (ein_seg h _))]
    with p hp hq hc
  refine ⟨hp, hq, ?_⟩
  rw [offset, add_sub_cancel_left] at hc
  exact hc

lemma bare_cd (h : Good s) : ContDiffAt ℝ ∞ bare (s, 0) := by
  apply clm_cd
  intro u
  simp only [bare_apply]
  have j : ContDiffAt ℝ ∞ (fun p : Input => p.1.1.1.2) (s, 0) :=
    contDiffAt_fst.fst.fst.snd
  exact (((secant_cd h).clm_apply contDiffAt_const).add
    (prin_cd (offset_cd _).fst.fst contDiffAt_const (safe_eventually h).self_of_nhds.2.1)).add
    ((((bilin_cd h).clm_apply contDiffAt_const).clm_apply j).add
      (((bilin_cd h).clm_apply j).clm_apply contDiffAt_const))

lemma full_cd (h : Good s) : ContDiffAt ℝ ∞ full s := by
  apply clm_cd
  intro u
  simp only [full_apply]
  have a : ContDiffAt ℝ ∞ Prod.fst s := contDiffAt_fst
  have b : ContDiffAt ℝ ∞ (fun z => z.2.1) s := contDiffAt_snd.fst
  refine .sub (.sub (.neg (.sum fun i _ => .sum fun j _ => ?_)) (.sum fun i _ => ?_)) ?_
  · exact (contDiffAt_pi.mp (contDiffAt_pi.mp (linA_cd a.fst.fst b.fst.fst h) i)
      j).matrix_mulVec contDiffAt_const
  · exact (contDiffAt_pi.mp (linB_cd a.fst b.fst h) i).matrix_mulVec contDiffAt_const
  · exact (linC_cd contDiffAt_snd.snd a b h).matrix_mulVec contDiffAt_const

lemma coat_cd (h : Good s) : ContDiffAt ℝ ∞ coat s :=
  (full_cd h).sub (ein_fderiv_cd contDiffAt_fst h)

lemma alpha_cd (h : Good s) : ContDiffAt ℝ ∞ alpha (s, 0) :=
  (bare_cd h).add ((coat_cd h).comp (s, 0) contDiffAt_fst)

lemma detector_cd (s : State) : ContDiffAt ℝ ∞ detector s :=
  clm_cd fun u => cJet_cd contDiffAt_snd.fst.fst (contDiffAt_const (c := u))

/-! ## Expansions -/

lemma add_ein (u : J) (hs : Safe (s, u.1.1)) :
    ein 0 (s.1 + u) - ein 0 s.1 =
      bare (s, u.1.1) u + bilin (s, u.1.1) u.1.2 u.1.2 := by
  rw [bare_apply, hs.2.2]
  let p := (s, u.1.1)
  let g := (offset p).1.1
  let d := s.1.1.2
  let w := s.1.2
  have e : offset p = ((g, d), w) := Prod.ext (Prod.ext rfl (add_zero _)) (add_zero _)
  have hd : (mat g).det ≠ 0 := hs.2.1
  change ein 0 ((g, d + u.1.2), w + u.2) - ein 0 s.1 =
    ein 0 (offset p) - ein 0 s.1 + prin g u.2 +
      (slopePair g u.1.2 d + slopePair g d u.1.2) + slopePair g u.1.2 u.1.2
  rw [ein_eq hd, e, ein_eq hd, (prin_linear _).map_add, map_add, map_add,
    _root_.add_apply, _root_.add_apply]
  abel

/-- Also the coefficient in the first variation through the value of the increment. -/
def dab (s : State) : H →L[ℝ] J →L[ℝ] H :=
  (fderiv ℝ alpha (s, 0)).comp (.inr ..)

lemma dab_cd (h : Good s) : ContDiffAt ℝ ∞ dab s :=
  (((alpha_cd h).fderiv_right (m := ∞) (by simp)).comp s
    (contDiffAt_id.prodMk contDiffAt_const)).clm_comp contDiffAt_const

lemma read_alpha (h : Good s) (u : J) :
    alpha (s, 0) u = full s u ∧
    quadJet s.1 u = dab s u.1.1 u + bilin (s, 0) u.1.2 u.1.2 := by
  let p (t : ℝ) : Input := (s, t • u.1.1)
  let A (t : ℝ) := alpha (p t) u - coat s u
  let B (t : ℝ) := bilin (p t) u.1.2 u.1.2
  have p0 : p 0 = (s, 0) := by simp [p]
  have hp : ContDiffAt ℝ ∞ p 0 :=
    contDiffAt_const.prodMk (contDiffAt_id.smul contDiffAt_const)
  have ha : ContDiffAt ℝ ∞ alpha (p 0) := by rw [p0]; exact alpha_cd h
  have hb : ContDiffAt ℝ ∞ bilin (p 0) := by rw [p0]; exact bilin_cd h
  have hc : ContDiffAt ℝ ∞ A 0 :=
    ((ha.comp 0 hp).clm_apply contDiffAt_const).sub contDiffAt_const
  have hd : ContDiffAt ℝ ∞ B 0 :=
    ((hb.comp 0 hp).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have e : ∀ᶠ t : ℝ in 𝓝 0, ein 0 (s.1 + t • u) - ein 0 s.1 =
      t • (A t + t • B t) := by
    filter_upwards [hp.continuousAt.eventually
      (show ∀ᶠ z in 𝓝 (p 0), Safe z by rw [p0]; exact safe_eventually h)] with t ht
    rw [add_ein (t • u) ht, map_smul]
    change t • bare (p t) u + bilin (p t) (t • u.1.2) (t • u.1.2) = _
    unfold A
    rw [map_smul, map_smul, _root_.smul_apply, smul_add, alpha_apply]
    rw [show (p t).1 = s from rfl, add_sub_cancel_right]
  obtain ⟨g, k⟩ := second_read (A := fun t => A t + t • B t) (ein_smooth h _)
    ((hc.add (contDiffAt_id.smul hd)).of_le (by decide)) e
  constructor
  · rw [zero_smul, add_zero] at g
    unfold A at g
    rw [p0, coat_apply] at g
    rw [eq_sub_iff_add_eq, add_comm, sub_add_cancel] at g
    exact g.symm
  have dp : HasDerivAt p (0, u.1.1) 0 :=
    (hasDerivAt_const 0 s).prodMk (by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const u.1.1)
  have w := ((((ha.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 dp).clm_apply
    (hasDerivAt_const 0 u)).sub_const (coat s u)).add
      ((hasDerivAt_id' (0 : ℝ)).smul (hd.differentiableAt (by simp)).hasDerivAt)
  refine k.trans (w.deriv.trans ?_)
  simp only [map_zero, add_zero, zero_smul, one_smul, zero_add, B, p0]
  rfl

/-! ## Principal actions -/

variable {Y : V 4}

lemma bare_double (s : State) (m : H) (ξ : V 4) (a : H) :
    bare (s, m) (0, double ξ a) = -(einSymbol (s.1.1.1 + m) ξ *ᵥ a) := by
  rw [bare_apply]
  simp only [Prod.fst_zero, Prod.snd_zero, map_zero, _root_.zero_apply, add_zero, zero_add, prin,
    double, mulVec_smul, einSymbol_eq, sum_mulVec, smul_mulVec]
  rfl

lemma full_double (hb : s.2.1.1.1 = block s.1.1 Y) (ξ : V 4) (a : H) :
    full s (0, double ξ a) = -(symbol s.1.1.1 Y 0 ξ *ᵥ a) := by
  rw [full_apply, ← block_linA, add_zero, ← hb]
  simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mulVec_zero, Finset.sum_const_zero,
    sub_zero, double, mulVec_smul, sum_mulVec, smul_mulVec]

lemma alpha_double (h : Good s) (hb : s.2.1.1.1 = block s.1.1 Y)
    (m : H) (ξ : V 4) (a : H) :
    alpha (s, m) (0, double ξ a) = -(symbol s.1.1.1 Y m ξ *ᵥ a) := by
  have e : coat s (0, double ξ a) = full s (0, double ξ a) - bare (s, 0) (0, double ξ a) := by
    rw [← (read_alpha h _).1, alpha_apply, add_sub_cancel_left]
  rw [alpha_apply, e, full_double hb, bare_double, bare_double]
  simp only [symbol, TT.symbol, add_mulVec]
  abel

lemma detector_quill (hb : s.2.1.1.1 = block s.1.1 Y)
    (ξ : V 4) (a : H) :
    detector s (0, quill ξ a) = s.2.1.1.1.A *ᵥ (cSym s.1.1.1 Y ξ *ᵥ a) := by
  change cJet s.2.1.1 _ = _
  rw [← block_symbol, ← hb]
  simp only [cJet, mulVec_zero, zero_add, quill, mulVec_smul, gaugeSymbol, sum_mulVec, smul_mulVec]

/-! ## For physical fields -/

lemma rj2_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : V 4 → E} {x} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    rj2 (f + g) x = rj2 f x + rj2 g x := by
  let a : Fin 2 → V 4 → E := ![f, g]
  have h (i : Fin 2) (_ : i ∈ Finset.univ) : ContDiffAt ℝ 2 (a i) x := by
    fin_cases i
    · exact hf
    · exact hg
  simpa only [Fin.sum_univ_two] using! rj2_sum (g := f + g) h
    (.of_forall fun y => by simp only [Fin.sum_univ_two]; rfl)

def state (g : Fabric) (Y : VField) (x : V 4) : State :=
  (rj2 g x, rj2 (panel g Y) x, dir x)

structure Ground (g : Fabric) (Y : VField) (x : V 4) : Prop where
  ne : x ≠ 0
  bg : ContDiffAt ℝ 2 g x
  panel_cd : ContDiffAt ℝ 2 (panel g Y) x
  good : Good (state g Y x)

namespace Ground

variable {g h : Fabric} {Y : VField} {x : V 4} (hx : Ground g Y x)
include hx

lemma det : (mat (g x)).det ≠ 0 := hx.good

lemma block_eq :
    (state g Y x).2.1.1.1 = block (state g Y x).1.1 (Y x) :=
  panel_eq g Y hx.ne

lemma gauge (h : Fabric) :
    C g Y h x = detector (state g Y x) (rj1 h x) := by
  rw [C, gaugeC, puncture_eq _ hx.ne]; rfl

lemma grav_eq (hc : ContDiffAt ℝ 2 h x) (hs : Safe (state g Y x, h x)) :
    grav (g + h) x - grav g x =
      bare (state g Y x, h x) (rj2 h x) + bilin (state g Y x, h x) (slope h x) (slope h x) := by
  simp only [grav, puncture_eq _ hx.ne, rj2_add hx.bg hc]
  exact add_ein (s := state g Y x) (rj2 h x) hs

lemma quad (h : Fabric) :
    Pulse.quad g h x = dab (state g Y x) (h x) (rj2 h x) +
      bilin (state g Y x, 0) (slope h x) (slope h x) :=
  (Pulse.quad_eq g h hx.ne).trans (read_alpha hx.good _).2

variable [Gravity.API]

lemma P_eq (hc : ContDiffAt ℝ 2 h x) :
    P g Y h x = alpha (state g Y x, 0) (rj2 h x) := by
  rw [(read_alpha hx.good _).1, full_apply, P, Pi.add_apply]
  exact Gravity.API.lin_expand hx.ne hx.det hx.panel_cd hc

lemma coat_eq (hc : ContDiffAt ℝ 2 h x) :
    gaugeZ (panel g Y) (C g Y h) x = coat (state g Y x) (rj2 h x) := by
  rw [coat_apply, ← (read_alpha hx.good _).1, ← hx.P_eq hc, P, Pi.add_apply]
  change _ = gravLin g h x + gaugeZ (panel g Y) (C g Y h) x - _
  rw [gravLin, puncture_eq _ hx.ne, add_comm]
  exact (add_sub_cancel_right _ _).symm

lemma F_eq (hc : ContDiffAt ℝ 2 h x) (hs : Safe (state g Y x, h x)) :
    F g Y h x =
      alpha (state g Y x, h x) (rj2 h x) + bilin (state g Y x, h x) (slope h x) (slope h x) := by
  rw [F, Pi.add_apply, Pi.sub_apply, hx.grav_eq hc hs, hx.coat_eq hc, alpha_apply]
  exact add_right_comm ..

end Ground

attribute [irreducible] bare alpha bilin full coat detector

end Slot

/-! ## Jet estimates with smooth maps -/

variable {β : Budget} {x : Hy (V 4)} {l a A B : Hy ℝ}

section Here

/-- Near the estimation point, variation parameters included. -/
abbrev Here (x : Hy (V 4)) (p : Hy (Nil Prop)) : Prop :=
  Ev (∀ᶠ z in 𝓝 ((0 : V 2), x), p z.1 z.2)

variable {p q : Hy (Nil Prop)}

lemma Here.at_zero (hp : Here x p) : Ev (p 0 x) :=
  hp.mono fun h => h.self_of_nhds

lemma Here.both (hp : Here x p) (hq : Here x q) : Here x (fun t y => p t y ∧ q t y) :=
  (hp.and hq).mono fun ⟨h, g⟩ => h.and g

lemma Here.imp (hp : Here x p)
    (h : ∀ [UIdx] t y, p t y → q t y) : Here x q :=
  hp.mono fun g => g.mono fun _ => h _ _

lemma Here.all (h : ∀ [UIdx] t y, p t y) : Here x p :=
  .of_forall (.of_forall fun _ => h _ _)

end Here

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : Hy (Nil E)}

lemma Joint.transport (hu : Joint β A a u x)
    (e : Here x (fun t y => v t y = u t y)) : Joint β A a v x :=
  hu.congr e

lemma Joint.cd2 (hu : Joint β A a u x) (ha : Ev (a ≠ 0)) :
    Here x (fun t y => ContDiffAt ℝ 2 (u t) y) := by
  simpa only [Nat.cast_ofNat] using hu.near_fixed_cd ha 2

lemma Joint.act {f : Hy (Nil (E →L[ℝ] F))}
    (hf : Joint β A a f x) (hu : Joint β B a u x) :
    Joint β (A * B) a (fun t y => f t y (u t y)) x :=
  AllJetAt.clm_apply hf hu

lemma Joint.act_one {f : Hy (Nil (E →L[ℝ] F))}
    (hf : Joint β 1 a f x) (hu : Joint β A a u x) :
    Joint β A a (fun t y => f t y (u t y)) x := by
  simpa only [one_mul] using hf.act hu

/-- Jet control by a budget and contact of the value with
a macro-standard point `c`. Used for smooth operations just as
ordinary nearstandard contact. -/
structure Halo (β : Budget) (x : Hy (V 4)) (l : Hy ℝ) (u : Hy (Nil E)) (c : Hy E) : Prop where
  large : mac ≤ β
  nz : Ev (l * rad x ≠ 0)
  jet : AtScale β x l 1 u
  std : Std 2 c
  near : ‖u 0 x - c‖ ≺[mac] 1

namespace Halo

variable {c : Hy E}

lemma nearAt (h : Halo β x l u c) : NearAt 2 (𝓝 c) (u 0 x) :=
  (nearAt_nhds_iff h.std).mpr (by simpa only [dist_eq_norm] using h.near)

lemma pair (h : Halo β x l u c) {d : Hy F} {w : Hy (Nil F)} (g : Halo β x l w d) :
    Halo β x l (fun t y => (u t y, w t y)) (c, d) := by
  refine ⟨h.large, h.nz, h.jet.prodMk g.jet, by ustd [h.std, g.std], ?_⟩
  simp only [Prod.mk_sub_mk, Prod.norm_def]
  ugrow [h.near, g.near, show Ev (_ ∨ _) from .of_forall (max_choice ‖u 0 x - c‖ ‖w 0 x - d‖)]

lemma narrow (h : Halo β x l u c) {γ : Budget} (hb : β ≤ γ) {k : Hy ℝ}
    (hk : Ev (k * rad x ≠ 0)) (hk' : k ≲[γ] l) :
    Halo γ x k u c :=
  ⟨h.large.trans hb, hk, (h.jet.mono_budget hb).narrow h.nz (by ugrow [hk']), h.std, h.near⟩

lemma event (h : Halo β x l u c) {p : E → Prop} (hp : Ev (∀ᶠ z in 𝓝 c, p z)) :
    Here x (fun t y => p (u t y)) := by
  have h₁ : Ev (∀ᶠ z in 𝓝 (u 0 x), p z) :=
    h.nearAt.ev (by ustd []) (hp.mono fun hp => hp.eventually_nhds)
  filter_upwards [h₁, h.jet.cd h.nz 0] with _ g r
  exact r.continuousAt.eventually g

lemma smooth (h : Halo β x l u c) {f : E → F} (hf : Ev (ContDiffAt ℝ ∞ f c)) :
    AtScale β x l 1 (fun t y => f (u t y)) := by
  apply h.jet.then_left
  intro n
  let M : Hy ℝ := jnorm n f c + 1
  have ms : Std 2 M := by unfold M; ustd [h.std]
  have hm : Ev (ContDiffAt ℝ n f (u 0 x) ∧ jnorm n f (u 0 x) ≤ M) := by
    apply h.nearAt.ev (p := fun z => ContDiffAt ℝ n f z ∧ jnorm n f z ≤ M) (by ustd [ms])
    filter_upwards [hf] with _ hf
    have hn := (contDiffAt_infty.mp hf) n
    exact (hn.eventually (by simp)).and
      (hn.continuousAt_jnorm.eventually (ge_mem_nhds (lt_add_of_pos_right _ zero_lt_one)))
  exact JetAt.of_bound (ms.level_bound.mono h.large) hm

variable [CompleteSpace F] {f : E → F}

omit [CompleteSpace F] in
lemma chord_cd (hf : Ev (ContDiffAt ℝ ∞ f c)) :
    Ev (ContDiffAt ℝ ∞ (chord f) (c, c)) := by
  filter_upwards [hf] with _ hf
  exact contDiffAt_chord (by simpa using hf) (by simp)

lemma chord_eq (h : Halo β x l u c) (g : Halo β x l v c)
    (hf : Ev (ContDiffAt ℝ ∞ f c)) :
    Here x (fun t y => chord f (u t y, v t y) (u t y - v t y) = f (u t y) - f (v t y)) := by
  refine (h.pair g).event (p := fun p => chord f p (p.1 - p.2) = f p.1 - f p.2) ?_
  filter_upwards [hf] with _ hf
  exact eventually_chord_apply_sub (by simpa using hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by decide))

lemma diff (h : Halo β x l u c) (g : Halo β x l v c)
    (hf : Ev (ContDiffAt ℝ ∞ f c))
    (hu : AtScale β x l A (fun t y => u t y - v t y)) :
    AtScale β x l A (fun t y => f (u t y) - f (v t y)) :=
  (((h.pair g).smooth (chord_cd hf)).act_one hu).transport
    ((h.chord_eq g hf).imp fun _ _ => Eq.symm)

/-- Taylor estimate with derivative at a third input. -/
lemma linearize {w : Hy (Nil E)}
    (h : Halo β x l u c) (g : Halo β x l v c) (j : Halo β x l w c)
    (hf : Ev (ContDiffAt ℝ ∞ f c))
    (hd : AtScale β x l A (fun t y => u t y - v t y))
    (hu : AtScale β x l B (fun t y => u t y - w t y))
    (hv : AtScale β x l B (fun t y => v t y - w t y)) :
    AtScale β x l (B * A)
      (fun t y => f (u t y) - f (v t y) - fderiv ℝ f (w t y) (u t y - v t y)) := by
  have a := (h.pair g).diff (j.pair j) (chord_cd hf) (hu.prodMk hv)
  apply (a.act hd).transport
  exact (h.chord_eq g hf).imp fun _ _ e => by rw [chord_diag, _root_.sub_apply, e]

end Halo

end

lemma solo_dir (hx : Ev (x ≠ 0)) : Solo β 1 (rad x) dir x := by
  have h : AllJetAt β 1 dir (dir x) :=
    .of_compact (isCompact_rad_eq 1) (fun y hy =>
      contDiffAt_dir (rad_eq_zero.not.mp (by rw [show rad y = 1 from hy]; exact one_ne_zero)))
      (hx.mono rad_dir)
  have k : AllJetAt β 1 (fun y => dir (dir x + y)) 0 :=
    AllJetAt.comp_add_left _ (by simpa only [add_zero] using h)
  apply k.congr
  filter_upwards [hx] with _ hx
  exact .of_forall fun y => by
    dsimp only
    rw [← dir_smul (rad_pos_iff.mpr hx) (dir x + y), smul_add, rad_smul_dir]

lemma unit_meter (hx : Ev (x ≠ 0)) : Meter β x 1 :=
  ⟨hx.mono fun hx => ⟨rad_pos_iff.mpr hx, zero_lt_one⟩, .refl _⟩

namespace Slot

local notation "H" => Ten ℝ

/-- The state field of a kit. -/
abbrev background [Bench] : Hy (Kit → V 4 → State) :=
  fun d => state d.g (pole d)

section
variable [Zoom] [Depth] [Bench] {d : Hy Kit} (hd : Post d)
include hd

lemma ground (hx : Ev (x ≠ 0)) :
    Here x (fun _ y => Ground d.g (pole d) y) := by
  have g : AtScale mac x 1 1 (fun _ => d.g) := Solo.joint (hd.g_jet hx)
  have b : AtScale mac x 1 1 (fun _ => panel d.g (pole d)) := Solo.joint (hd.block_jet hx)
  have nz := (unit_meter (β := mac) hx).nz
  filter_upwards [hx, hd.good, g.cd2 nz, b.cd2 nz] with _ hx gd g b
  filter_upwards [g, b, continuousAt_snd.eventually_ne (x := ((0 : V 2), x)) hx] with _ g b hy
  exact ⟨hy, g, b, det_ne_of_good gd hy⟩

lemma background_jet (hx : Ev (x ≠ 0)) :
    AtScale mac x 1 1 (fun _ => background d) := by
  have m := unit_meter (β := mac) hx
  have g := m.rj2 (Solo.joint (hd.g_jet hx))
  have b := m.rj2 (Solo.joint (hd.block_jet hx))
  simp only [one_pow, div_one] at g b
  exact g.prodMk (b.prodMk (m.of_unit (solo_dir hx).joint))

lemma shadow (hx : Ev (x ≠ 0)) :
    ∃ s : Hy State, Ev (Good s) ∧ Halo mac x 1 (fun _ => background d) s := by
  obtain ⟨C, hC, h⟩ := hd.fair.range
  have j := background_jet hd hx
  obtain ⟨M, hM, _, hb⟩ := Budget.bound_level_iff.mp j.val
  let K : Hy (Set State) := Metric.closedBall 0 M ∩ (fun s => mat s.1.1.1) ⁻¹' C
  have std : Std 2 K := by unfold K; ustd [hM, hC]
  have cp : Ev (IsCompact K) := by
    filter_upwards [h] with _ h
    exact (isCompact_closedBall ..).inter_right
      (h.1.isClosed.preimage (mat.continuous.comp continuous_fst.fst.fst))
  have hm : Ev (background d x ∈ K) := by
    filter_upwards [h, hx, hb] with _ h hx hb
    exact ⟨by simpa using hb, h.2.2 x hx⟩
  obtain ⟨s, hs, hm, hn⟩ := nearAt_of_isCompact std cp hm
  have near := (nearAt_nhds_iff hs).mp hn
  refine ⟨s, ?_, le_rfl, (unit_meter (β := mac) hx).nz, j, hs, by simpa only [dist_eq_norm] using near⟩
  filter_upwards [h, hm] with _ h hm using (h.2.1 _ hm.2).det_ne

end

lemma halo [Zoom] [Depth] [Bench] {d : Hy Kit}
    (hd : Post d) (hb : mac ≤ β) (m : Meter β x l) :
    ∃ s : Hy State, Ev (Good s) ∧ Halo β x l (fun _ => background d) s := by
  obtain ⟨s, g, h⟩ := shadow hd m.ne
  exact ⟨_, g, h.narrow hb m.nz m.size⟩

end Slot

namespace Halo

variable {z : Hy (Nil Slot.State)} {s : Hy Slot.State}
  (h : Halo β x l z s) {u : Hy (Nil (Ten ℝ))}
include h

lemma input (hu : AtScale β x l 1 u) (hu' : ‖u 0 x‖ ≺[mac] 1) :
    Halo β x l (fun t y => (z t y, u t y)) (s, 0) :=
  h.pair ⟨h.large, h.nz, hu, .const 0, by simpa only [sub_zero]⟩

lemma small (hu : AtScale β x l A u) (ha : A ≺[β] 1) :
    Halo β x l (fun t y => (z t y, u t y)) (s, 0) :=
  h.input (hu.mono (by ugrow [ha])) (by ugrow [hu.val, ha, h.large])

lemma zero :
    Halo β x l (fun t y => (z t y, 0)) (s, (0 : Ten ℝ)) :=
  h.input .zero (by simp; ugrow [])

end Halo

/-! ## Frame rule, and killing pure ranks -/

local notation "H" => Ten ℝ

namespace Slot

structure Framed (s : State) (M : Mat 4 4) : Prop where
  good : Good s
  det : M.det ≠ 0
  pull : pull (mat s.1.1.1) M = eta 4
  panel : s.2.1.1.1 = block s.1.1 (M *ᵥ e₀)

namespace Framed

variable {s : State} {M : Mat 4 4} (h : Framed s M)
include h

lemma detector_frame (ξ : V 4) (a : H) :
    Mᵀ *ᵥ detector s (0, quill ξ a) =
      cFlat (Mᵀ *ᵥ ξ) *ᵥ action M *ᵥ a := by
  rw [mulVec_mulVec a, c_frame h.det h.pull, detector_quill h.panel, h.panel, block_A,
    mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

lemma alpha_frame (m : H) (ξ : V 4) (a : H) :
    alpha (s, m) (0, double ξ a) =
      -(encode M⁻¹ *ᵥ Λ (action M *ᵥ m) (Mᵀ *ᵥ ξ) *ᵥ action M *ᵥ a) := by
  rw [alpha_double h.good h.panel, encode]
  simp only [mulVec_mulVec]
  rw [Matrix.mul_assoc (weigh _), ← Matrix.mul_assoc W, symbol_frame h.det h.pull,
    ← Matrix.mul_assoc, ← weigh_mul, mat_mul_inv h.det, weigh_one, Matrix.one_mul]

lemma kill {w : V 3} (hw : w ⬝ᵥ w = 1) {ξ : V 4} {p : ℝ}
    (he : Mᵀ *ᵥ ξ = p • wick w)
    {a v : H} (ha : action M *ᵥ a = tt w *ᵥ v) :
    detector s (0, quill ξ a) = 0 ∧
      alpha (s, 0) (0, double ξ a) = 0 ∧ bare (s, 0) (0, double ξ a) = 0 := by
  have g : detector s (0, quill ξ a) = 0 := by
    apply mv_inj (show Mᵀ.det ≠ 0 by rw [det_transpose]; exact h.det)
    rw [h.detector_frame, he, ha, cFlat_smul, smul_mulVec, mulVec_mulVec, c_tt hw,
      zero_mulVec, smul_zero, mulVec_zero]
  have k : alpha (s, 0) (0, double ξ a) = 0 := by
    rw [h.alpha_frame, he, ha, mulVec_zero, Λ_smul, smul_mulVec,
      mulVec_mulVec, Λ_tt hw, zero_mulVec, smul_zero, mulVec_zero, neg_zero]
  refine ⟨g, k, ?_⟩
  rw [detector_quill h.panel, h.panel, block_A] at g
  rw [alpha_double h.good h.panel, symbol, TT.symbol, add_mulVec,
    ← mulVec_mulVec a, ← mulVec_mulVec, g, mulVec_zero, add_zero] at k
  rw [bare_double]
  exact k

end Framed

variable [Zoom] [Depth] [Bench] {d : Hy Kit} {i : Hy Lift}

lemma framed (hd : Post d) (p : Sight d i x) :
    Ev (Framed (background d x) (mount d i x)) := by
  filter_upwards [(ground hd p.ne).at_zero, p.mount_frame] with _ g f
  refine ⟨g.good, f.2.2, f.1, ?_⟩
  rw [f.2.1]
  exact g.block_eq

variable [Early] [Slow] [Brief]

lemma kill_all (hd : Spot d) :
    Ev (∀ i x,
      (∀ e, Stave d i x e → detector (background d x) (0, e) = 0) ∧
      (∀ e, Posture d i x e →
        alpha (background d x, 0) (0, e) = 0 ∧ bare (background d x, 0) (0, e) = 0)) := by
  refine ev_forall.mpr fun i => ev_forall.mpr fun x => ?_
  have g : Ev (Screen 4 d i x → ∀ h, Cone d i h x → ∀ a,
      let v := projectTT d i h x *ᵥ a
      detector (background d x) (0, quill (reed d i h x) v) = 0 ∧
      alpha (background d x, 0) (0, double (reed d i h x) v) = 0 ∧
      bare (background d x, 0) (0, double (reed d i h x) v) = 0) := by
    refine ev_imp.mpr fun hi => ev_forall.mpr fun h => ev_imp.mpr fun hc => ?_
    have p := hd.venue.sight hi
    filter_upwards [framed hd.toPost p, sky_dot hc,
      p.reed_frame (hd.venue.lift_length p.has) hc, p.read_project] with _ f hw he hp a
    apply f.kill (v := a) hw he
    unfold readout at hp
    unfold projectTT
    rw [mulVec_mulVec, ← mul_assoc, hp.1, one_mul]
  filter_upwards [g] with _ g
  constructor
  · rintro _ ⟨h, a, hi, hc, rfl⟩
    exact (g hi h hc a).1
  · rintro _ ⟨h, a, hi, hc, rfl⟩
    exact (g hi h hc a).2

end Slot

/-! ## Consequences for the collar -/

lemma mac_poly [Zoom] [Early] : mac ≤ poly := mac_subp.trans subp_poly

lemma boost_meter [Zoom] [Depth] [Early] [Slow] (hx : Ev (x ≠ 0)) : Meter β x r :=
  ⟨(hx.mono rad_pos_iff.mpr).and r_pos, by ugrow [r_pos, r_lt]⟩

/-- Ignore an error killed by a linear map. -/
lemma trim {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E × F →L[ℝ] G) {x : E} {a b : F}
    (h : a = b ∨ L (0, a - b) = 0) :
    L (x, a) = L (x, b) := by
  rcases h with rfl|h
  · rfl
  rw [← sub_eq_zero, ← map_sub, Prod.mk_sub_mk, sub_self, h]

section Collar

open Slot

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief]
  {d : Hy Kit} (hd : Spot d) {i : Hy Lift} {u : Hy (Nil H)}
include hd

lemma Fluted.detector_jet (p : Sight d i x) (f : Fluted d i x A u) :
    AtScale poly x (thin d i x) (A / age d i x)
      (fun t y => detector (background d y) (rj1 (u t) y)) := by
  obtain ⟨g, hg, eg⟩ := f.peel_slope p
  obtain ⟨s, _, z⟩ := halo hd.toPost mac_poly (p.thinMeter.loosen subp_poly)
  have hu : AtScale poly x (thin d i x) (A / age d i x) u :=
    f.size_poly.mono (by ugrow [p.ticks, subp_poly])
  apply ((z.smooth (.of_forall (detector_cd s))).act_one (hu.prodMk hg)).congr
  filter_upwards [eg, kill_all hd] with _ e h
  filter_upwards [continuousAt_snd.eventually e] with q eq
  exact trim _ (a := slope (u q.1) q.2) ((eq q.1).imp_right ((h i q.2).1 _))

lemma Fluted.gauge_jet (p : Sight d i x) (f : Fluted d i x A u) :
    AtScale poly x (thin d i x) (A / age d i x)
      (fun t => C d.g (pole d) (u t)) :=
  (f.detector_jet hd p).transport ((ground hd.toPost p.ne).imp fun _ _ h => h.gauge _)

lemma Fluted.bare_jet (p : Sight d i x) (f : Fluted d i x A u) :
    AtScale poly x (thin d i x) (A / (age d i x * thin d i x))
      (fun t y => bare (background d y, 0) (rj2 (u t) y)) := by
  obtain ⟨g, hg, eg⟩ := f.peel_bend p
  have m := p.thinMeter.loosen subp_poly
  obtain ⟨s, hs, z⟩ := halo hd.toPost mac_poly m
  apply ((z.zero.smooth (hs.mono bare_cd)).act_one
    (((m.rj1 f.size_poly).mono (by ugrow [p.ticks, subp_poly])).prodMk hg)).congr
  filter_upwards [eg, kill_all hd] with _ e h
  filter_upwards [continuousAt_snd.eventually e] with q eq
  exact trim _ (a := bend (u q.1) q.2) ((eq q.1).imp_right fun h' => ((h i q.2).2 _ h').2)

variable {k : Hy (Gusts H)}

lemma NilMold.gauge_jet (hk : NilMold d A k) (hx : Ev (x ≠ 0)) (hc : Ev (Crown x)) :
    AtScale poly x r (A * r) (fun t => C d.g (pole d) (gust k t)) := by
  have j : AtScale poly x r (A * r)
      (fun t y => detector (background d y) (rj1 (gust k t) y)) := by
    apply hk.observe hd.venue hx (fun _ y z => detector (background d y) z.1)
    · exact .of_forall fun _ _ _ _ => map_add _ _ _
    · intro i hi
      exact ((hk.slot hi).detector_jet hd (hd.venue.sight hi)).mono
        (by ugrow [hd.venue.high_age hi hc, subp_poly])
  exact j.transport ((ground hd.toPost hx).imp fun _ _ h => h.gauge _)

lemma NilMold.bare_jet (hk : NilMold d A k) (hx : Ev (x ≠ 0)) (hc : Ev (Crown x)) :
    AtScale poly x r (A * r * fee d x)
      (fun t y => bare (background d y, 0) (rj2 (gust k t) y)) := by
  apply hk.observe hd.venue hx (fun _ y => bare (background d y, 0))
  · exact .of_forall fun _ _ _ _ => map_add _ _ _
  · intro i hi
    exact ((hk.slot hi).bare_jet hd (hd.venue.sight hi)).mono
      (by ugrow [hd.venue.high_age hi hc, subp_poly, hd.venue.pays_fee hi])

end Collar

/-! ## Macro drift

In the jump over a macro increment plus a gust, subtract the jump for
just the macro increment. The terms paying directly are those where
a derivative slot sees the macro field (and the derivative of
order 0 is included here). -/

namespace Slot

def bareTerm (p : Input) (f : Fabric) (x : V 4) : H :=
  bare p (rj2 f x) + bilin p (slope f x) (slope f x)

/-- The slotted contribution of an individual field to the jump:
all terms where that field occupies the derivative slot(s). -/
def term (p : Input) (f : Fabric) (x : V 4) : H :=
  alpha p (rj2 f x) + bilin p (slope f x) (slope f x)

lemma Ground.jump {x : V 4} {g v h : Fabric} {Y : VField}
    (hx : Ground g Y x) (hv : ContDiffAt ℝ 2 v x) (hh : ContDiffAt ℝ 2 h x)
    (hs : Safe (state g Y x, v x + h x)) (hs' : Safe (state g Y x, v x)) :
    let p := (state g Y x, v x + h x)
    let q := (state g Y x, v x)
    grav (g + v + h) x - grav (g + v) x - bareTerm p h x =
      (bare p - bare q) (rj2 v x) +
        (bilin p - bilin q) (slope v x) (slope v x) +
        bilin p (slope h x) (slope v x) +
        bilin p (slope v x) (slope h x) := by
  dsimp only
  have e : slope (v + h) x = slope v x + slope h x :=
    congrArg (fun z => z.1.2) (rj2_add hv hh)
  rw [add_assoc, ← sub_sub_sub_cancel_right _ (grav (g + v) x) (grav g x),
    hx.grav_eq (h := v + h) (hv.add hh) hs, hx.grav_eq hv hs', rj2_add hv hh, e]
  simp only [bareTerm, Pi.add_apply, map_add, _root_.add_apply, _root_.sub_apply]
  abel

/-- The total input in the strong placement at a given point
(the state and the value of the increment). -/
abbrev total [Bench] : Hy (Kit → Nil H → Gusts H → Nil Input) :=
  fun d v k t y => (background d y, v t y + gust k t y)

end Slot

open Slot

structure WithMacro [Zoom] [Depth] [Bench] (d : Hy Kit) (A : Hy ℝ)
    (v : Hy (Nil H)) (k : Hy (Gusts H)) : Prop where
  spot : Spot d
  small : A ≲[subp] √b
  macroJet : Canvas v
  mold : NilMold d A k

lemma Halo.safe {p : Hy (Nil Input)} {s : Hy State}
    (h : Halo β x l p (s, 0)) (hs : Ev (Slot.Good s)) :
    Here x (fun t y => Safe (p t y)) :=
  h.event (hs.mono safe_eventually)

lemma Halo.expand {p : Hy (Nil Input)} {s : Hy State}
    (h : Halo β x l p (s, 0)) (hs : Ev (Slot.Good s)) :
    AtScale β x l 1 (fun t y => alpha (p t y)) ∧
      AtScale β x l 1 (fun t y => bilin (p t y)) :=
  ⟨h.smooth (hs.mono alpha_cd), h.smooth (hs.mono bilin_cd)⟩

lemma Halo.with_small {z : Hy (Nil State)} {s : Hy State}
    (h : Halo β x l z s) {γ : Budget} (hb : γ ≤ β) (hm : mac ≤ γ)
    {u : Hy (Nil H)} (hu : AtScale γ x l A u) (ha : A ≺[γ] 1) :
    Halo β x l (fun t y => (z t y, u t y)) (s, 0) :=
  h.input ((hu.mono (by ugrow [ha])).mono_budget hb) (by ugrow [hu.val, ha, hm])

section

variable [Zoom] [Depth] [Bench] [Early] [Slow] {d : Hy Kit} {v : Hy (Nil H)} {k : Hy (Gusts H)}

omit [Bench] in
lemma Canvas.boost (hv : Canvas v) (hx : Ev (x ≠ 0)) : AtScale subp x r r v :=
  (boost_meter hx).of_unit (hv _ hx)

omit [Bench] in
lemma Canvas.rj (hv : Canvas v) (hx : Ev (x ≠ 0)) :
    AtScale poly x r r (fun t => rj2 (v t)) := by
  have m := unit_meter (β := subp) hx
  exact (m.narrow ((m.rj2 (m.of_unit (hv _ hx))).mono (by ugrow []))
    (boost_meter hx).size).mono_budget subp_poly

namespace WithMacro

variable (h : WithMacro d A v k)
include h

omit [Slow] in
lemma amp : A ≺[subp] 1 := by ugrow [h.small, b_tick]

variable [Deep] [Brief] {s : Hy State}

lemma cd2 (hx : Ev (x ≠ 0)) :
    Here x (fun t y => ContDiffAt ℝ 2 (gust k t) y) :=
  (h.mold.size h.spot.venue hx).cd2 (boost_meter (β := poly) hx).nz

lemma halo (hx : Ev (x ≠ 0)) (z : Halo poly x r (fun _ => background d) s) :
    Halo poly x r (total d v k) (s, 0) := by
  have hv := h.macroJet.boost hx
  have hk := h.mold.size h.spot.venue hx
  apply z.with_small subp_poly mac_subp
    ((hv.mono (B := √b) (by ugrow [r_tick, b_tick])).add (hk.mono h.small))
    (by ugrow [b_tick])

lemma input (hx : Ev (x ≠ 0)) :
    ∃ s : Hy State, Ev (Slot.Good s) ∧ Halo poly x r (total d v k) (s, 0) := by
  obtain ⟨s, hs, z⟩ := Slot.halo h.spot.toPost mac_poly (boost_meter hx)
  exact ⟨_, hs, h.halo hx z⟩

/-- Through boost jets, the difference between the gravity jump
and the term for the gust is small. -/
lemma drift (hx : Ev (x ≠ 0)) :
    AtScale poly x r (A * r ^ 2 * wool d x) (fun t y =>
      grav (d.g + v t + gust k t) y - grav (d.g + v t) y -
        bareTerm (total d v k t y) (gust k t) y) := by
  have m := boost_meter (β := poly) hx
  obtain ⟨s, hs, z⟩ := Slot.halo h.spot.toPost mac_poly m
  have hv := h.macroJet.boost hx
  have p := h.halo hx z
  have q := z.with_small subp_poly mac_subp hv (by ugrow [r_tick, b_tick])
  have w := h.mold.wool_first h.spot.venue hx
  have δ : AtScale poly x r (A * r * wool d x) (fun t y =>
      total d v k t y - (background d y, v t y)) := by
    unfold total
    simp only [Prod.mk_sub_mk, sub_self, add_sub_cancel_left]
    exact Joint.zero.prodMk w.fst
  have da := p.diff q (hs.mono bare_cd) δ
  have db := p.diff q (hs.mono bilin_cd) δ
  have b := (p.expand hs).2
  have j := h.macroJet.rj hx
  have a₁ := (da.act j).mono (B := A * r ^ 2 * wool d x) (by ugrow [])
  have a₂ := a₁.add (((db.act j.fst.snd).act j.fst.snd).mono (by ugrow [m.size]))
  have a₃ := a₂.add (((b.act_one w.snd).act j.fst.snd).mono (by ugrow []))
  apply (a₃.add (((b.act_one j.fst.snd).act w.snd).mono (by ugrow []))).congr
  filter_upwards [ground h.spot.toPost hx, hv.cd2 m.nz, h.cd2 hx, p.safe hs, q.safe hs]
    with _ g hv hk hp hq
  filter_upwards [g, hv, hk, hp, hq] with _ g hv hk hp hq using g.jump hv hk hp hq

lemma drift_reduced [Gravity.API] (hx : Ev (x ≠ 0)) :
    AtScale poly x r (A * r ^ 2 * wool d x) (fun t y =>
      before d (v t) (gust k t) y - term (total d v k t y) (gust k t) y) := by
  apply (h.drift hx).transport
  apply ((ground h.spot.toPost hx).both (h.cd2 hx)).imp
  intro _ t y g
  unfold before panelField
  rw [Pi.add_apply, Pi.sub_apply, g.1.coat_eq g.2, term, bareTerm, alpha_apply]
  rw [add_right_comm (bare _ _), add_sub_add_right_eq_sub]

lemma crown_bare (hx : Ev (x ≠ 0)) (hc : Ev (Crown x)) :
    AtScale poly x r (A * r * fee d x) (fun t y =>
      bareTerm (total d v k t y) (gust k t) y) := by
  have m := boost_meter (β := poly) hx
  obtain ⟨s, hs, z⟩ := Slot.halo h.spot.toPost mac_poly m
  have p := h.halo hx z
  have ha : A ≲[poly] 1 := by ugrow [h.amp, subp_poly]
  have δ : AtScale poly x r r (fun t y =>
      total d v k t y - (background d y, (0 : H))) := by
    unfold total
    simp only [Prod.mk_sub_mk, sub_self, sub_zero]
    exact Joint.zero.prodMk (((h.macroJet.boost hx).mono_budget subp_poly).add
      ((h.mold.crown h.spot.venue hx hc).mono (by ugrow [ha])))
  have da := p.diff z.zero (hs.mono bare_cd) δ
  have d₁ := da.act (h.mold.wool_second h.spot.venue hx)
  have w := (h.mold.wool_first h.spot.venue hx).snd
  have d₂ := ((p.expand hs).2.act_one w).act w
  have hw := h.spot.venue.high_wool hc
  have d₃ := (h.mold.bare_jet h.spot hx hc).add (d₁.mono (by ugrow [hw, subp_poly]))
  simp only [_root_.sub_apply, add_sub_cancel] at d₃
  exact d₃.add (d₂.mono (by ugrow [ha, hw, h.spot.venue.fee_tick x, subp_poly]))

lemma crownJets (hx : Ev (x ≠ 0)) (hc : Ev (Crown x)) :
    CrownJets d A v k x := by
  refine ⟨h.mold.gauge_jet h.spot hx hc, ?_⟩
  have j := (h.crown_bare hx hc).add ((h.drift hx).mono
    (by ugrow [h.spot.venue.high_wool hc, subp_poly, r_tick, b_tick]))
  simpa only [add_sub_cancel] using! j

end WithMacro
end

/-! ## Cross terms and assembly

Subtracting the drift has left us a quadratic-slot expression plus a
linear-slot expression. Split all derivative slots over the gust. Since
only first derivatives are paired, all mixed terms pay by the following
argument:

* off adjacency, pay the ledger pair weight;
* on adjacency, use the improved slope estimate of F with its
  **quadratic** angle factor. On an aligned encounter this can be traded
  for the thickness of the other pulse, with gain at that pulse's vertex.

This leaves one expression (`term`) per site; each will in turn be
compared to a single pulse quantity.
-/

section Assemble

variable [Zoom] [Depth] [Bench]

/-- A slope bound at boost scale, needed just at the summation point. -/
abbrev SlopeBound (x : Hy (V 4)) (f : Hy (Nil H)) (B : Hy ℝ) :=
  AtScale poly x r B (fun t => slope (f t))

/-- Extra hypothesis for adjacent pairs. -/
def SlopeGain (d : Hy Kit) (A : Hy ℝ) (k : Hy (Gusts H)) (x : Hy (V 4)) : Prop :=
  ∀ {i j : Hy Lift}, Ev (View d i x) → Ev (View d j x) →
    Encounter d i j x → AlignedPair d i j x →
    SlopeBound x (k i) (A * r * (1 + angle d i j x ^ 2 / thin d i x))

variable {d : Hy Kit} {k : Hy (Gusts H)} {i j : Hy Lift}

lemma weak_gain (hw : weak = true) : SlopeGain d A k x := by
  intro _ _ _ _ _ p
  have ne := p.adj.exists.choose_spec.1
  exact absurd hw (by rw [ne]; decide)

private def Bill (d : Hy Kit) (A : Hy ℝ) (x : Hy (V 4)) (f g : Hy (Nil H)) : Prop :=
  ∃ U V : Hy ℝ, SlopeBound x f U ∧ SlopeBound x g V ∧ U * V ≲[poly] A ^ 2 * r ^ 2 * ledger d x

private lemma Bill.swap {f g : Hy (Nil H)} (h : Bill d A x f g) : Bill d A x g f := by
  obtain ⟨_, _, hf, hg, h⟩ := h
  exact ⟨_, _, hg, hf, by ugrow [h]⟩

variable [Early] [Slow] [Brief]

namespace NilMold

variable (hk : NilMold d A k) (hd : Venue d)
include hk

include hd in
lemma slope (hi : Ev (View d i x)) :
    SlopeBound x (k i) (A * r / age d i x / thin d i x) :=
  (hd.sight hi).thin_boost subp_poly
    (((hd.sight hi).thinMeter.loosen subp_poly).slope (hk.slot hi).size_poly)

include hd in
private lemma bill_broad (hi : Ev (View d i x)) (hj : Ev (View d j x))
    (hb : 1 ≲[poly] thin d i x) :
    Bill d A x (k i) (k j) :=
  ⟨_, _, hk.slope hd hi, hk.slope hd hj,
    by ugrow [hb, (hd.sight hi).ticks, (hd.sight hj).ticks, subp_poly, hd.pays hj]⟩

include hd in
private lemma bill_aligned (hg : SlopeGain d A k x)
    (hi : Ev (View d i x)) (hj : Ev (View d j x))
    (he : Encounter d i j x) (ha : AlignedPair d i j x) :
    Bill d A x (k i) (k j) :=
  ⟨_, _, hg hi hj he ha, hk.slope hd hj,
    by ugrow [ha.sky, (hd.sight hi).ticks, (hd.sight hj).ticks,
      subp_poly, hd.pays hi, hd.pays hj]⟩

variable [Deep] [PairAPI]

private lemma bill (hs : Spot d) (hg : SlopeGain d A k x)
    (hi : Ev (View d i x)) (hj : Ev (View d j x)) (hne : Ev (i ≠ j)) :
    Bill d A x (k i) (k j) := by
  have hd := hs.venue
  by_cases h₁ : 1 ≲[poly] thin d i x
  · exact hk.bill_broad hd hi hj h₁
  by_cases h₂ : 1 ≲[poly] thin d j x
  · exact (hk.bill_broad hd hj hi h₂).swap
  have he : Encounter d i j x := ⟨view_window hi, view_window hj, h₁, h₂⟩
  by_cases ha : Ev (Adj d i j)
  · rcases PairAPI.aligned hs he ha with h|h
    · exact hk.bill_aligned hd hg hi hj he h
    · exact (hk.bill_aligned hd hg hj hi ⟨he.right, he.left, h₂, h₁⟩ h).swap
  · have ho : Ev (Off d i j) := hne.and (ev_not.mpr ha)
    have h := PairAPI.across hs he ho
    exact ⟨_, _, hk.slope hd hi, hk.slope hd hj, by ugrow [h.left, h.right, hd.pays_pair hi hj ho]⟩

end NilMold

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Hy (Gusts E)}

lemma roster_sum (hd : Venue d)
    (h : ∀ i : Hy Lift, Ev (View d i x) → AtScale poly x l B (u i)) :
    AtScale poly x l B (fun t y => ∑ i ∈ roster d x, u i t y) :=
  (Joint.hsum fun i hi => h i (hd.mem_roster.mp hi)).mono
    (by ugrow [hd.card_roster x, count_tick, subp_poly])

lemma roster_sum_erase (hd : Venue d)
    (h : ∀ j : Hy Lift, Ev (View d j x) → Ev (j ≠ i) → AtScale poly x l B (u j)) :
    AtScale poly x l B (fun t y => ∑ j ∈ (roster d x).erase i, u j t y) := by
  have g (j : Hy Lift) (hj : Ev (j ∈ (roster d x).erase i)) : AtScale poly x l B (u j) :=
    h j (hd.mem_roster.mp (hj.mono fun h => (Finset.mem_erase.mp h).2))
      (hj.mono fun h => (Finset.mem_erase.mp h).1)
  have e : Ev ((((roster d x).erase i).card : ℝ) ≤ (roster d x).card) :=
    .of_forall (Nat.cast_le.mpr Finset.card_erase_le)
  have z : Ev (0 ≤ (((roster d x).erase i).card : ℝ)) := .of_forall (Nat.cast_nonneg _)
  exact (Joint.hsum g).mono (by ugrow [hd.card_roster x, count_tick, subp_poly, e, z])

end

omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] in
lemma Slot.term_sum (p : Input) (s : Finset Lift) (f : Fabric) (y : V 4) (g : Fans H)
    (h : rj2 f y = ∑ i ∈ s, rj2 (g i) y) :
    term p f y =
      (∑ i ∈ s, term p (g i) y) +
        ∑ i ∈ s, ∑ j ∈ s.erase i, bilin p (slope (g i) y) (slope (g j) y) := by
  have e : slope f y = ∑ i ∈ s, slope (g i) y := by
    change (rj2 f y).1.2 = _
    rw [h, Prod.fst_sum, Prod.snd_sum]
    rfl
  unfold term
  rw [h, e, map_sum, map_sum (bilin p), _root_.sum_apply, Finset.sum_add_distrib,
    add_assoc, add_right_inj, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => by rw [map_sum, Finset.sum_erase_eq_sub hi, add_sub_cancel]

variable [Deep] [PairAPI] {v : Hy (Nil H)}

namespace WithMacro

variable (h : WithMacro d A v k)
include h

lemma mixed (hx : Ev (x ≠ 0)) (hg : SlopeGain d A k x) :
    AtScale poly x r (A ^ 2 * r ^ 2 * ledger d x)
      (fun t y => term (total d v k t y) (gust k t) y -
        ∑ i ∈ roster d x, term (total d v k t y) (k i t) y) := by
  obtain ⟨s, hs, p⟩ := h.input hx
  let mix : Hy (Lift → Gusts H) :=
    fun i j t y => bilin (total d v k t y) (slope (k i t) y) (slope (k j t) y)
  let rest : Hy (Gusts H) := fun i t y => ∑ j ∈ (roster d x).erase i, mix i j t y
  have m (i : Hy Lift) (hi : Ev (View d i x)) :
      AtScale poly x r (A ^ 2 * r ^ 2 * ledger d x) (rest i) := by
    apply roster_sum_erase h.spot.venue (u := mix i)
    intro j hj ne
    obtain ⟨_, _, di, dj, w⟩ := h.mold.bill h.spot hg hi hj (ne.mono Ne.symm)
    exact (((p.expand hs).2.act_one di).act dj).mono w
  apply (roster_sum h.spot.venue m).congr
  filter_upwards [h.mold.local_rj2 h.spot.venue hx] with _ e
  filter_upwards [e] with q eq
  rw [term_sum _ _ _ _ (fun i => k i q.1) eq, add_sub_cancel_left]

/-- For the residual estimate it suffices to subtract each single
comparison field from its own slotted contribution. -/
lemma residual [Gravity.API] (hx : Ev (x ≠ 0)) (hg : SlopeGain d A k x)
    (hb : A * r ^ 2 ≲[poly] B)
    {f : Hy (Fans H)} (hf : Plays d f)
    (hc : ∀ i : Hy Lift, Ev (View d i x) →
      AtScale poly x r (B * ledger d x)
        (fun t y => term (total d v k t y) (k i t) y - f i y)) :
    AtScale poly x r (B * ledger d x)
      (fun t => before d (v t) (gust k t) - chorus f) := by
  have j := roster_sum h.spot.venue
    (u := fun i t y => term (total d v k t y) (k i t) y - f i y) hc
  have j' := j.add ((h.mixed hx hg).mono (by ugrow [hb, h.amp, subp_poly]))
  apply (j'.add ((h.drift_reduced hx).mono
    (by ugrow [hb, h.spot.venue.wool_ledger x, subp_poly]))).congr
  filter_upwards [hf.local_chorus h.spot.venue hx] with _ e
  filter_upwards [continuousAt_snd.eventually e] with q eq
  rw [Pi.sub_apply, eq, Finset.sum_apply, Finset.sum_sub_distrib]
  abel

end WithMacro

end Assemble

/-! ## Gauge sum -/

lemma NilMold.gauge_sum [Zoom] [Depth] [Bench] [Early] [Slow] [Brief]
    {d : Hy Kit} {k : Hy (Gusts H)}
    (hd : Spot d) (hk : NilMold d A k) (hx : Ev (x ≠ 0)) :
    Here x (fun t y => C d.g (pole d) (gust k t) y =
      ∑ i ∈ roster d x, C d.g (pole d) (k i t) y) := by
  filter_upwards [hk.local_rj2 hd.venue hx, ground hd.toPost hx] with _ e g
  filter_upwards [e, g] with q eq g
  simp only [g.gauge, ← map_sum]
  rw [← rj2_fst, eq, Prod.fst_sum]
  rfl

lemma NilMold.gauge_sub [Zoom] [Depth] [Bench] [Early] [Slow] [Brief]
    {d : Hy Kit} {k : Hy (Gusts H)}
    (hd : Spot d) (hk : NilMold d A k) (hx : Ev (x ≠ 0))
    {f : Hy (Fans (V 4))} (hf : Plays d f)
    (hc : ∀ i : Hy Lift, Ev (View d i x) →
      AtScale poly x r B (fun t => C d.g (pole d) (k i t) - f i)) :
    AtScale poly x r B (fun t => C d.g (pole d) (gust k t) - chorus f) := by
  apply (roster_sum hd.venue (u := fun i t => C d.g (pole d) (k i t) - f i) hc).congr
  filter_upwards [hk.gauge_sum hd hx, hf.local_chorus hd.venue hx] with _ e g
  filter_upwards [e, continuousAt_snd.eventually g] with q eq g
  simp only [Pi.sub_apply, g, eq, Finset.sum_apply, Finset.sum_sub_distrib]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome
