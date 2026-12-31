module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Peel.PeelMean
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Peel.PeelProfile
public import OAI.MathematicalPhysics.NewtonianGravity.Extra
import OAI.MathematicalPhysics.NewtonianGravity.Poincare

/-!
# Lie normalization

## Regular Hamiltonian flows in a tube

We use them both with p as independent variable and with p fixed
(Lie transforms). Includes:

* uniform domains using deck symmetry,
* canonicity, conserved integrals, symmetries,
* p-variation formula for Lie transforms.

`Arc` is a convenience for working locally around an orbit segment.
`Transit` means the orbit segment is defined, and remains in a region
where the Hamiltonian has the requisite regularity and symmetries.

## Averaging by Lie transformation

Given the Hamiltonian (pole + R) and the current splitting into slow part Q
and remainder R−Q, consider Lie transforms parametrized by candidate
Hamiltonians B. Their generator solves the *linear* homological equation
with datum osc B; its explicit factor D² cancels the singular derivative of
the pole.

* The new regular Hamiltonian is `pull R B`. Set
  `step R Q B = pull R B − Q + osc B`.
* The linear cancellation makes `step` a **formal contraction**: an input
  change at order n affects the result only at order n+1.
* Thus approximate fixed points give the desired averaging, since
  `pull R B − (Q + mean B) = step R Q B − B`.

This file contains the contraction and the Lie change-of-coordinates formula.
At the end we iterate this, to finite and infinite order.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology Real ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed

set_option maxSynthPendingDepth 3

/-! ## Regular flows -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Peel

open Symp

/-! ### Localizing along a flow -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Arc (X : VF E) (Q : E → Prop) (t : ℝ) (x : E) : Prop where
  time : t ∈ X.times x
  all : ∀ s ∈ uIcc 0 t, Q (X.flow s x)

namespace Arc

variable {X : VF E} {Q R : E → Prop} {x : E} {t s : ℝ}

theorem last (h : Arc X Q t x) : Q (X.flow t x) :=
  h.all t right_mem_uIcc

theorem mono (h : Arc X Q t x) (m : ∀ y, Q y → R y) : Arc X R t x :=
  ⟨h.time, fun s hs => m _ (h.all s hs)⟩

theorem and (h : Arc X Q t x) (k : Arc X R t x) :
    Arc X (fun y => Q y ∧ R y) t x :=
  ⟨h.time, fun s hs => ⟨h.all s hs, k.all s hs⟩⟩

theorem start (h : Arc X Q t x) : Q x :=
  X.flow_zero x ▸ h.all 0 left_mem_uIcc

theorem during (h : Arc X Q t x) (hs : s ∈ uIcc 0 t) : Arc X Q s x :=
  ⟨X.uIcc_subset_times h.time hs, fun _ hr => h.all _ (uIcc_subset_uIcc_left hs hr)⟩

theorem uIcc_scale (t : ℝ) : uIcc 0 t = (fun r => r*t) '' Icc 0 1 := by
  rw [← segment_eq_uIcc, segment_eq_image_lineMap]
  simp only [AffineMap.lineMap_apply_module', sub_zero, smul_eq_mul, add_zero]

theorem during_mul (h : Arc X Q t x) (hs : s ∈ Icc (0:ℝ) 1) : Arc X Q (s*t) x :=
  h.during (by rw [uIcc_scale]; exact mem_image_of_mem _ hs)

variable [CompleteSpace E]

theorem locally (h : Arc X (fun y => ∀ᶠ z in 𝓝 y, Q z) t x) :
    ∀ᶠ p in 𝓝 (t,x), Arc X Q p.1 p.2 := by
  have hall : ∀ᶠ p in 𝓝 (t,x), ∀ r ∈ Icc (0:ℝ) 1, Q (X.flow (r*p.1) p.2) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun r hr => ?_
    have hm : Tendsto (fun z => (z.2*z.1.1, z.1.2)) (𝓝 ((t,x),r)) (𝓝 (r*t,x)) :=
      (continuousAt_snd.mul continuousAt_fst.fst).prodMk_nhds continuousAt_fst.snd
    exact hm.eventually ((X.continuousAt_flow (h.during_mul hr).time).eventually (h.during_mul hr).last)
  filter_upwards [hall, X.domain_mem_nhds h.time] with p hp hp'
  exact ⟨hp', by rwa [uIcc_scale, forall_mem_image]⟩

variable [CompleteSpace F]

theorem linear (h : Arc X Q t x) {f : E → F} {v : F}
    (hd : ∀ y, Q y → Dx y (X.vec y) f v) :
    f (X.flow t x) = f x + t • v := by
  have der (r) (hr : r ∈ uIcc 0 t) :
      HasDerivAt (fun s => f (X.flow s x)) v r :=
    ((hd _ (h.all r hr)).comp (f := fun s => X.flow s x)
      (Dx.of_hasDerivAt (X.hasDerivAt_flow (h.during hr).time) 1
        |>.congr (one_smul _ _))).hasDerivAt
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt der intervalIntegrable_const
  rw [intervalIntegral.integral_const, sub_zero, X.flow_zero] at e
  rw [e, add_sub_cancel]

theorem conserved (h : Arc X Q t x) {f : E → F}
    (hd : ∀ y, Q y → Dx y (X.vec y) f 0) : f (X.flow t x) = f x := by
  rw [h.linear hd, smul_zero, add_zero]

theorem map (h : Arc X Q t x) {Y : VF F} (f : E → F)
    (hm : ∀ y, Q y → f y ∈ Y.dom ∧ Dx y (X.vec y) f (Y.vec (f y))) :
    t ∈ Y.times (f x) ∧ Y.flow t (f x) = f (X.flow t x) := by
  have e := X.flow_map_arc Y 1 h.time f (fun _ hr =>
    let ⟨hy, hd⟩ := hm _ (h.all _ hr)
    ⟨hy, hd.diff, hd.eq.trans (one_smul ..).symm⟩)
  rwa [one_mul] at e

end Arc
end

/-! ### The regular vector field -/

variable {M Z : Type}
variable [NormedAddCommGroup M] [NormedSpace ℝ M]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {P : Problem M Z} {T : Tube P}
variable {c : ℝ} {H : Point M Z → ℝ} {σ : ℕ∞ω}
variable {x : Point M Z} {t : ℝ}

namespace Problem

theorem cd_vec {τ} (h : ContDiffAt ℝ σ H x) (hs : τ+1 ≤ σ) :
    ContDiffAt ℝ τ (fun y => (((0,c), P.field H y) : Point M Z)) x :=
  contDiffAt_const.prodMk (P.contDiffAt_field h hs)

/-- Regular vector field with fixed p-speed c. -/
def vf (P : Problem M Z) (c : ℝ) (H : Point M Z → ℝ) : VF (Point M Z) where
  dom := {y | ContDiffAt ℝ 3 H y}
  isOpen := isOpen_iff_mem_nhds.mpr fun _ hx => ContDiffAt.eventually hx (by decide)
  vec y := ((0,c), P.field H y)
  contDiff := fun y hx =>
    (cd_vec (P := P) (c := c) (show ContDiffAt ℝ 3 H y from hx) (by decide)).contDiffWithinAt

theorem mem_vf [High σ] (h : ContDiffAt ℝ σ H x) : x ∈ (P.vf c H).dom :=
  h.of_le ((show 3 ≤ ∞ by decide).trans High.le)

end Problem

theorem HAt.mem [High σ] (h : HAt P σ H x) : x ∈ (P.vf c H).dom :=
  Problem.mem_vf h.cd

variable [FiniteDimensional ℝ M] [FiniteDimensional ℝ Z]

namespace Problem

private theorem cd_flow (ht : t ∈ (P.vf c H).times x) :
    ContDiffAt ℝ 2 (Function.uncurry (P.vf c H).flow) (t,x) :=
  (P.vf c H).contDiffAt_flow (fun y hx =>
    (cd_vec (P := P) (c := c) (show ContDiffAt ℝ 3 H y from hx) (by decide)).contDiffWithinAt) ht

theorem flow_params (ht : t ∈ (P.vf c H).times x) :
    ((P.vf c H).flow t x).1 = x.1 + t • (0,c) :=
  Arc.linear (Q := fun _ => True) ⟨ht, fun _ _ => trivial⟩
    (f := Prod.fst) (fun _ _ => (Dx.id ..).fst)

theorem flow_params_zero :
    ((P.vf 0 H).flow t x).1 = x.1 := by
  by_cases ht : t ∈ (P.vf 0 H).times x
  · rw [flow_params ht, show ((0,0) : M × ℝ) = 0 from rfl, smul_zero, add_zero]
  · rw [(P.vf 0 H).flow_of_notMem ht]

omit [FiniteDimensional ℝ M] [FiniteDimensional ℝ Z] in
private theorem cd_landing (ht : t ∈ (P.vf c H).times x) :
    ContDiffAt ℝ 2 H ((P.vf c H).flow t x) :=
  (show ContDiffAt ℝ 3 H _ from (P.vf c H).flow_mem ht).of_le (by decide)

theorem dx_time (ht : t ∈ (P.vf c H).times x) :
    Dx t 1 (fun s => (P.vf c H).flow s x)
      ((0,c), P.field H ((P.vf c H).flow t x)) :=
  (Dx.of_hasDerivAt ((P.vf c H).hasDerivAt_flow ht) 1).congr (one_smul ..)

private theorem vel_ham (ht : t ∈ (P.vf c H).times x) {p : M × ℝ}
    (hp : ((P.vf c H).flow t x).1 = p) :
    HasFDerivAt (fun u => H (p,u))
      (P.Ω (deriv (fun s => ((P.vf c H).flow s x).2) t))
      ((P.vf c H).flow t x).2 := by
  rw [← hp, (dx_time ht).snd.hasDerivAt.deriv]
  have hd : DiffAt H _ := (cd_landing ht).differentiableAt two_ne_zero
  exact Dx.hasFDerivAt (fun v => (hd.vertical v).congr (P.Ω_field hd v).symm)

theorem preserves_flow (ht : t ∈ (P.vf c H).times x) :
    Preserves P.Ω P.Ω (fiberD ((P.vf c H).flow t) x) := by
  let X := P.vf c H
  refine preserves_of_hamilton (a := 0) (b := t) (x := x.2)
    (f := fun s u => (X.flow s (x.1,u)).2) (Ω := fun _ => P.Ω)
    (H := fun s u => H (x.1 + s • (0,c), u))
    (fun _ _ => isClosedAt_const P.isSymp.skew _)
    ?_ ?_ (.of_forall fun u => congrArg Prod.snd (X.flow_zero _))
  · intro s hs
    exact ((cd_flow (X.uIcc_subset_times ht hs)).comp
      (f := fun q => (q.1, x.1, q.2)) (s,x.2)
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))).snd
  · intro s hs
    have hv : ∀ᶠ u in 𝓝 x.2, s ∈ X.times (x.1,u) :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
        ((X.isOpen_source s).mem_nhds (X.uIcc_subset_times ht hs))
    exact hv.mono fun u hu => vel_ham hu (flow_params hu)

/-- The p-correction in a time-dependent Lie transform. -/
def correction (P : Problem M Z) (H : Point M Z → ℝ) (x : Point M Z) : ℝ :=
  avg (fun s => partialP H ((P.vf 0 H).flow s x))

section Correction

local notation "X" => P.vf 0 H
local notation "Zp" => ℝ × Ext Z

private def inj (m : M) (z : Zp) : Point M Z := ((m,z.1),z.2)

private def run (P : Problem M Z) (H : Point M Z → ℝ) (m : M)
    (s : ℝ) (z : Zp) : Ext Z :=
  ((P.vf 0 H).flow s (inj m z)).2

private theorem inj_run :
    inj x.m (x.p, run P H x.m t (x.p,x.2)) = (X).flow t x :=
  Prod.ext (flow_params_zero (x := x)).symm rfl

private theorem K_cd (ht : t ∈ (X).times x) :
    ContDiffAt ℝ 2 (fun q : ℝ × (Zp) => H (inj x.m q.2))
      (t,x.p,run P H x.m t (x.p,x.2)) := by
  refine ContDiffAt.comp (f := fun q : ℝ × (Zp) => inj x.m q.2) (g := H) _ ?_
    ((contDiffAt_const.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)
  rw [inj_run]
  exact cd_landing ht

private theorem run_cd (ht : t ∈ (X).times x) :
    ContDiffAt ℝ 2 (Function.uncurry (run P H x.m)) (t,x.p,x.2) :=
  ((cd_flow ht).comp (f := fun q => (q.1, inj x.m q.2)) (t,x.p,x.2)
    (contDiffAt_fst.prodMk
      ((contDiffAt_const.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd))).snd

private theorem K_partial (ht : t ∈ (X).times x) :
    df (H ∘ inj x.m) (x.p, run P H x.m t (x.p,x.2)) (1,0) =
      partialP H ((X).flow t x) := by
  let z : Zp := (x.p, run P H x.m t (x.p,x.2))
  have he : inj x.m z = (X).flow t x := inj_run
  have hd : DiffAt H (inj x.m z) := by
    rw [he]; exact (cd_landing ht).differentiableAt two_ne_zero
  have hi : Dx z (1,0) (inj x.m) pDir :=
    ((Dx.const ..).prodMk (Dx.id ..).fst).prodMk (Dx.id ..).snd
  exact (dx_post hi hd).eq.trans (congrArg (partialP H) he)

private theorem run_vel (ht : t ∈ (X).times x) :
    ∀ᶠ z in 𝓝 (x.p,x.2), HasFDerivAt (fun w => H (inj x.m (z.1,w)))
      (P.Ω (vel (run P H x.m) t z)) (run P H x.m t z) := by
  have hc : Tendsto (inj x.m) (𝓝 (x.p,x.2)) (𝓝 x) :=
    (tendsto_const_nhds.prodMk_nhds continuousAt_fst).prodMk_nhds continuousAt_snd
  have he : ∀ᶠ z in 𝓝 (x.p,x.2), t ∈ (X).times (inj x.m z) :=
    hc.eventually (((X).isOpen_source t).mem_nhds ht)
  exact he.mono fun z hz => vel_ham hz flow_params_zero

private def pcov (P : Problem M Z) (H : Point M Z → ℝ)
    (t : ℝ) (x : Point M Z) : Lin (Ext Z) ℝ :=
  flux (fun _ => P.Ω) (Function.curry (run P H x.m t)) x.p x.2

private theorem hasF_correction (ht : 1 ∈ (X).times x) :
    HasFDerivAt (fun y => P.correction H (x.1,y))
      (pcov P H 1 x - pcov P H 0 x) x.2 := by
  have hs := (X).uIcc_subset_times ht
  refine (hasFDerivAt_integral_param (Ω := fun _ => P.Ω)
    (f := run P H x.m) (p := x.p) (x := x.2) (a := 0) (b := 1)
    (H := fun _ => H ∘ inj x.m)
    (fun _ _ => isClosedAt_const P.isSymp.skew _)
    (fun _ h => run_cd (hs h)) (fun _ h => K_cd (hs h)) (fun _ h => run_vel (hs h))
    ).congr_of_eventuallyEq ?_
  have he : ∀ᶠ y in 𝓝 x.2, 1 ∈ (X).times (x.1,y) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
      (((X).isOpen_source 1).mem_nhds ht)
  exact he.mono fun y hy => intervalIntegral.integral_congr
    (fun _ h => (K_partial ((X).uIcc_subset_times hy h)).symm)

private theorem pcov_apply (ht : t ∈ (X).times x) (v : Ext Z) :
    pcov P H t x v =
      P.Ω (df ((X).flow t) x pDir).2 (fiberD ((X).flow t) x v) := by
  have hv : vel (Function.curry (run P H x.m t)) x.p x.2 = (df ((X).flow t) x pDir).2 :=
    (dx_post (x.dx_atP x.p) ((X).differentiableAt_flow_const ht)).snd.hasDerivAt.deriv
  rw [pcov, flux_apply, hv]
  rfl

/-- p-variation formula for a Lie transform. -/
theorem correction_eq (ht : 1 ∈ (X).times x)
    (hd : DiffAt (P.correction H) x) (v : Ext Z) :
    df (P.correction H) x (0,v) =
      P.Ω (df ((X).flow 1) x pDir).2 (fiberD ((X).flow 1) x v) := by
  have hz : pcov P H 0 x v = 0 := by
    have he : vel (Function.curry (run P H x.m 0)) x.p x.2 = 0 :=
      ((hasDerivAt_const x.p x.2).congr_of_eventuallyEq
        (f₁ := fun s => run P H x.m 0 (s,x.2))
        (.of_forall fun _ => by dsimp only; rw [run, (X).flow_zero]; rfl)).deriv
    rw [pcov, flux_apply, he, map_zero]; rfl
  refine (hd.vertical v).eq.symm.trans ?_
  rw [(hasF_correction ht).fderiv, sub_apply, hz, sub_zero]
  exact pcov_apply ht v

end Correction
end Problem

/-! ### Regular transit -/

/-- Interior of the region where we can use the regularity and symmetry
assumptions, including at transformed points. -/
def Patch (P : Problem M Z) (σ : ℕ∞ω) (H : Point M Z → ℝ) (x : Point M Z) : Prop :=
  ∀ᶠ y in 𝓝 x, P.Nice y ∧
    ∀ z, P.radius z = P.radius y → P.D z = P.D y → HAt P σ H z

/-- Flow defined up to t, in the above patch. -/
def Transit (P : Problem M Z) (σ : ℕ∞ω) (c : ℝ) (H : Point M Z → ℝ)
    (t : ℝ) (x : Point M Z) : Prop :=
  Arc (P.vf c H) (Patch P σ H) t x

section
omit [FiniteDimensional ℝ M] [FiniteDimensional ℝ Z]

theorem Tube.Invariant.patch (hh : T.Invariant σ H) :
    ∀ᶠ x in T.l, Patch P σ H x :=
  T.locally (T.nice.and (T.saturate hh))

namespace Patch

theorem nice (h : Patch P σ H x) : P.Nice x := h.self_of_nhds.1

theorem hat (h : Patch P σ H x) : HAt P σ H x := h.self_of_nhds.2 x rfl rfl

private theorem loc (h : Patch P σ H x) : ∀ᶠ y in 𝓝 x, Patch P σ H y :=
  h.eventually_nhds

end Patch

theorem Transit.sub (h : Transit P σ c H t x) {s} (hs : s ∈ uIcc 0 t) :
    Transit P σ c H s x := Arc.during h hs

end

variable [High σ]
local notation "X" => P.vf c H

namespace Transit

omit [High σ] in
theorem loc (h : Transit P σ c H t x) :
    ∀ᶠ p in 𝓝 (t,x), Transit P σ c H p.1 p.2 :=
  Arc.locally (Arc.mono h (fun _ => Patch.loc))

theorem cd (h : Transit P σ c H t x) :
    ContDiffAt ℝ σ (Function.uncurry (X).flow) (t,x) :=
  (X).contDiffAt_flow_of_arc h.time
    (fun s hs => Problem.cd_vec (h.all s hs).hat.cd high_add)

theorem fixed_cd (h : Transit P σ c H t x) :
    ContDiffAt ℝ σ ((X).flow t) x :=
  h.cd.comp (f := fun y => (t,y)) x (contDiffAt_const.prodMk contDiffAt_id)

theorem energy (h : Transit P σ c H t x) :
    ((X).flow t x).h = x.h :=
  Arc.conserved h (f := Point.h) fun _ hy =>
    (Dx.id ..).snd.snd.snd.congr hy.hat.field_h_zero

theorem J (h : Transit P σ c H t x) {J} (hm : J ∈ P.conserved) :
    J ((X).flow t x).z = J x.z :=
  Arc.conserved h (f := fun y => J y.z) fun y hy =>
    (dx_post (Dx.id y ((X).vec y)).snd.fst.snd
      (hy.nice.conserved J hm).differentiableAt).congr (hy.hat.conserved_field hm)

theorem Jdir (h : Transit P σ 0 H t x) {J} (hm : J ∈ P.conserved) :
    Dx x (P.Jdir J x) ((P.vf 0 H).flow t) (P.Jdir J ((P.vf 0 H).flow t x)) := by
  have d := high_diff h.fixed_cd
  refine (d.dx _).congr (P.map_Jdir J d (fun _ => Problem.flow_params_zero)
    (Problem.preserves_flow h.time)
    (h.start.nice.conserved J hm).differentiableAt
    (h.last.nice.conserved J hm).differentiableAt ?_)
  have ht : Tendsto (fun u => (t,x.1,u)) (𝓝 x.2) (𝓝 (t,x)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  exact (ht.eventually h.loc).mono fun _ hy => hy.J hm

private theorem deck_both (h : Transit P σ c H t x) (n b) :
    t ∈ (X).times (x.deck n b) ∧ (X).flow t (x.deck n b) = ((X).flow t x).deck n b :=
  Arc.map h (Y := X) (fun y => y.deck n b) fun y hy =>
    let k : HAt P σ H (y.deck n b) := hy.self_of_nhds.2 _ rfl rfl
    ⟨k.mem, (y.dx_shift ((X).vec y) (2*π*n) b).congr (Prod.ext rfl
      (P.field_shift _ _ hy.hat.diff k.diff
        (hy.loc.mono fun _ hz => hz.hat.deck n b)).symm)⟩

theorem deck (h : Transit P σ c H t x) (n b) :
    (X).flow t (x.deck n b) = ((X).flow t x).deck n b := (h.deck_both n b).2

theorem sym (h : Transit P σ c H t x) (g) (hg : g ∈ P.sym) :
    (X).flow t (x.mapZ g) = ((X).flow t x).mapZ g :=
  (Arc.map h (Y := X) (fun y => y.mapZ g) fun y hy =>
    let k := hy.self_of_nhds.2 _ (P.radius_mapZ y g) rfl
    ⟨k.mem, (y.dx_mapZ ((X).vec y) g).congr (Prod.ext rfl
      (P.field_mapZ hg hy.hat.diff k.diff
        (hy.loc.mono fun _ hz => hz.hat.sym g hg)).symm)⟩).2

theorem rev (h : Transit P σ 0 H t x)
    (hr : Arc (P.vf 0 H) (fun y => ∀ᶠ z in 𝓝 y, H (P.rev z) = -H z) t x) :
    (P.vf 0 H).flow t (P.rev x) = P.rev ((P.vf 0 H).flow t x) :=
  (Arc.map (h.and hr) (Y := P.vf 0 H) P.rev fun y hy =>
    let k := hy.1.self_of_nhds.2 _ (P.radius_rev y) (P.D_rev y)
    ⟨k.mem, (P.dx_rev y ((P.vf 0 H).vec y)).congr
      (Prod.ext (Prod.ext rfl neg_zero)
        (P.field_rev_of_odd hy.1.hat.diff k.diff hy.2).symm)⟩).2

theorem hat (h : Transit P σ 0 H t x) {K : Point M Z → ℝ}
    (hk : HAt P σ K ((P.vf 0 H).flow t x)) :
    HAt P σ (fun y => K ((P.vf 0 H).flow t y)) x :=
  hk.comp h.fixed_cd h.deck h.sym (fun _ => h.Jdir)

theorem action (h : Transit P σ c H t x)
    (hf : Arc X (fun y => ∀ a, H (y.add a 0) = H y) t x) :
    ((X).flow t x).L = x.L :=
  Arc.conserved (h.and hf) (f := Point.L) fun _ hy =>
    (Dx.id ..).snd.fst.fst.snd.congr (P.field_L_zero hy.1.hat.diff hy.2)

theorem adds (h : Transit P σ c H t x)
    (hf : Arc X (fun y => ∀ᶠ z in 𝓝 y, ∀ a b, H (z.add a b) = H z) t x)
    (a b) :
    (X).flow t (x.add a b) = ((X).flow t x).add a b :=
  (Arc.map (h.and hf) (Y := X) (fun y => y.add a b) fun y hy =>
    let k : HAt P σ H (y.add a b) := hy.1.self_of_nhds.2 _ rfl rfl
    ⟨k.mem, (y.dx_shift ((X).vec y) a b).congr (Prod.ext rfl
      (P.field_shift _ _ hy.1.hat.diff k.diff (hy.2.mono fun _ hz => hz a b)).symm)⟩).2

/-- To propagate arc conditions to a translate, it suffices that they hold on the
original arc after translating. -/
private theorem deck_arc (h : Transit P σ c H t x)
    {Q} (hq : Arc X (fun y => ∀ n b, Q (y.deck n b)) t x)
    (n b) : Arc X Q t (x.deck n b) :=
  ⟨(h.deck_both n b).1, fun s hs => by
    rw [(h.sub hs).deck]
    exact hq.all s hs n b⟩

end Transit

/-! ### Uniform domains -/

namespace Tube.Invariant

/-- Uniform existence/properties along a finite arc. Condition: from each core
point, the reference arc is defined and stays in the core. -/
theorem arcs (hh : T.Invariant σ H)
    (hc : ∀ y ∈ T.core, Arc X (· ∈ T.core) t y)
    {Q} (hq : ∀ᶠ y in T.l, Q y) :
    ∀ᶠ p in 𝓝 t ×ˢ T.l, Arc X Q p.1 p.2 := by
  refine T.uniform_prod (fun y hy => ?_)
  rw [← nhds_prod_eq]
  -- Ensure the desired conditions for all translates of the arc.
  have h : Arc X (fun z => ∀ᶠ w in 𝓝 z, ∀ n b, Q (w.deck n b)) t y :=
    (hc y hy).mono fun _ hz => T.nhds_le hz (T.deck hq)
  -- Also ensure the arc stays in the patch to identify these translates
  -- as true arcs.
  have hp : Transit P σ c H t y :=
    (hc y hy).mono fun _ hz => T.on_core hh.patch hz
  filter_upwards [h.locally, hp.loc] with p h hp
  exact hp.deck_arc h

theorem small_arcs (hh : T.Invariant σ H) {Q} (hq : ∀ᶠ y in T.l, Q y) :
    ∀ᶠ p in 𝓝 (0:ℝ) ×ˢ T.l, Arc X Q p.1 p.2 := by
  refine hh.arcs (fun y hy => ⟨(X).zero_mem_times.mpr ((T.on_core hh hy).mem), ?_⟩) hq
  simpa only [uIcc_self, mem_singleton_iff, forall_eq, VF.flow_zero]

theorem small_transit (hh : T.Invariant σ H) :
    ∀ᶠ p in 𝓝 (0:ℝ) ×ˢ T.l, Transit P σ c H p.1 p.2 :=
  hh.small_arcs hh.patch

theorem small_tendsto (hh : T.Invariant σ H) :
    Tendsto (Function.uncurry (X).flow) (𝓝 (0:ℝ) ×ˢ T.l) T.l :=
  fun _ h => (hh.small_arcs (c := c) h).mono fun _ hp => hp.last

theorem stationary_arcs (hh : T.Invariant σ H)
    (he : ∀ y ∈ T.core, (X).vec y = 0) (t : ℝ) {Q} (hq : ∀ᶠ y in T.l, Q y) :
    ∀ᶠ y in T.l, Arc X Q t y := by
  refine (hh.arcs (c := c) (t := t) ?_ hq).curry.self_of_nhds
  intro y hy
  have h := (X).flow_equilibrium (T.on_core hh hy).mem (he y hy)
  exact ⟨(h t).1, fun s _ => (h s).2.symm ▸ hy⟩

end Tube.Invariant

/-! ### Duhamel and vanishing -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {x₀ : E} {n : ℕ}

private theorem vanish_diff {f g : E → ℝ → E}
    (hd : ∀ s, ∀ᶠ p in 𝓝 (x₀,s), HasDerivAt (f p.1) (g p.1 p.2) p.2)
    (hv : ∀ s, Vanish n (Function.uncurry g) (x₀,s))
    (t : ℝ) :
    Vanish n (fun y => f y t - f y 0) x₀ := by
  have h : Vanish n (fun y => avg (fun s => t • g y (s*t))) x₀ := by
    refine Vanish.integral' (u := fun y s => t • g y (s*t)) (fun s _ => ?_)
    have v := (hv (s*t)).comp_of_eq (x := (x₀,s))
      (contDiffAt_fst.prodMk (contDiffAt_snd.mul (contDiffAt_const (c := t)))) rfl
    exact ((Vanish.order_zero (contDiffAt_const (c := t))).smul v).of_le
      (Nat.le_add_left ..)
  refine h.congr ?_
  have he : ∀ᶠ y in 𝓝 x₀, ∀ s ∈ uIcc 0 t,
      HasDerivAt (f y) (g y s) s ∧ ContinuousAt (Function.uncurry g) (y,s) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s _ =>
      (hd s).and ((((hv s).cd.of_le (show 0 ≤ ∞ by decide)).eventually (by decide)).mono
        fun _ hx => hx.continuousAt)
  filter_upwards [he] with y hy
  have hc : ContinuousOn (g y) (uIcc 0 t) := fun s hs =>
    ((hy s hs).2.comp (f := fun r => (y,r))
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  rw [avg_smul, avg, intervalIntegral.smul_integral_comp_mul_right, zero_mul, one_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => (hy s hs).1) hc.intervalIntegrable

structure Stationary (A : VF E) (x : E) : Prop where
  mem : x ∈ A.dom
  zero : A.vec x = 0
  smooth : ContDiffAt ℝ ∞ A.vec x

namespace Stationary

variable {A B : VF E}

omit [CompleteSpace E] in
theorem fixed (h : Stationary A x₀) (s) : A.flow s x₀ = x₀ :=
  (A.flow_equilibrium h.mem h.zero s).2

omit [CompleteSpace E] in
theorem time (h : Stationary A x₀) (s) : s ∈ A.times x₀ :=
  (A.flow_equilibrium h.mem h.zero s).1

private theorem cd (h : Stationary A x₀) (s) :
    ContDiffAt ℝ ∞ (fun p => A.flow p.2 p.1) (x₀,s) :=
  (A.contDiffAt_flow_of_arc (h.time s)
    (fun r _ => by rw [h.fixed]; exact h.smooth)).comp
      (f := Prod.swap) (x₀,s) (contDiffAt_snd.prodMk contDiffAt_fst)

private theorem valid (h : Stationary A x₀) (s) :
    ∀ᶠ p in 𝓝 (x₀,s), p.2 ∈ A.times p.1 :=
  (continuousAt_snd.prodMk_nhds continuousAt_fst).eventually (A.domain_mem_nhds (h.time s))

theorem displacement (h : Stationary A x₀)
    (hv : Vanish n A.vec x₀) (t) :
    Vanish n (fun y => A.flow t y - y) x₀ :=
  (vanish_diff (f := fun y s => A.flow s y) (g := fun y s => A.vec (A.flow s y))
    (fun s => (h.valid s).mono fun _ hp => A.hasDerivAt_flow hp)
    (fun s => hv.comp_of_eq (h.cd s) (h.fixed s)) t).congr (.of_forall fun y =>
      congrArg (_ - ·) (A.flow_zero y))

private theorem cd_df (h : Stationary A x₀) (s) :
    ContDiffAt ℝ ∞ (fun p => df (A.flow p.2) p.1) (x₀,s) :=
  ContDiffAt.fderiv (f := fun p => A.flow p.2)
    ((h.cd s).comp (f := fun q => (q.2,q.1.2)) ((x₀,s),x₀)
      (contDiffAt_snd.prodMk contDiffAt_fst.snd))
    contDiffAt_fst (by decide)

theorem flow_sub (ha : Stationary A x₀) (hb : Stationary B x₀)
    (hv : Vanish n (fun y => A.vec y - B.vec y) x₀)
    (t) : Vanish n (fun y => A.flow t y - B.flow t y) x₀ := by
  let k (p : E × ℝ) := (A.flow p.2 p.1, t - p.2)
  have kc (s) : ContDiffAt ℝ ∞ k (x₀,s) :=
    (ha.cd s).prodMk (contDiffAt_const.sub contDiffAt_snd)
  have ke (s) : k (x₀,s) = (x₀,t-s) := Prod.ext (ha.fixed s) rfl
  refine (vanish_diff
    (f := fun y s => B.flow (t-s) (A.flow s y))
    (g := fun y s => df (B.flow (t-s)) (A.flow s y)
      (A.vec (A.flow s y) - B.vec (A.flow s y)))
    ?_ ?_ t).congr ?_
  · intro s
    have kt := (kc s).continuousAt.tendsto
    rw [ke] at kt
    filter_upwards [ha.valid s, kt.eventually (hb.valid (t-s))] with p hp hp'
    have h := B.deriv_comp_flow (I := univ)
      (A.hasDerivAt_flow hp).hasDerivWithinAt
      ((hasDerivAt_id' p.2).const_sub t).hasDerivWithinAt hp'
    rw [neg_one_smul, ← sub_eq_add_neg] at h
    exact hasDerivWithinAt_univ.mp h
  · exact fun s =>
      (((Vanish.order_zero (hb.cd_df (t-s))).comp_of_eq (kc s) (ke s)).clm_apply
        (hv.comp_of_eq (ha.cd s) (ha.fixed s))).of_le (Nat.le_add_left ..)
  · exact .of_forall fun _ => by dsimp only; rw [sub_self, sub_zero, B.flow_zero, A.flow_zero]

end Stationary
end
end OAI.MathematicalPhysics.NewtonianGravity.Two.Peel

/-! ## Lie transform -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Peel

open Symp

variable {M Z : Type}
variable [NormedAddCommGroup M] [NormedSpace ℝ M]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {P : Problem M Z} {T : Tube P}
variable {H B C R Q : Point M Z → ℝ}

namespace Problem
variable (P)

/-- Generator multiplier. -/
def factor (x : Point M Z) : ℝ :=
  (P.D x * P.D x) * (-(2*π)/(P.κ x.m * P.freq x.m x.L))

def gen (B : Point M Z → ℝ) (x : Point M Z) : ℝ :=
  P.factor x * prim B x

def load (B : Point M Z → ℝ) (x : Point M Z) : ℝ :=
  osc B x + partialP (P.gen B) x

def lie (B : Point M Z → ℝ) := P.vf 0 (P.gen B)

/-- Correction integrand, subtracting the order-leading part osc B. -/
def work (B : Point M Z → ℝ) (x : Point M Z) (s : ℝ) : ℝ :=
  P.load B ((P.lie B).flow s x) - osc B x

def cost (B : Point M Z → ℝ) (x : Point M Z) : ℝ :=
  avg (P.work B x)

/-- The transformed regular Hamiltonian. -/
def pull (R B : Point M Z → ℝ) (x : Point M Z) : ℝ :=
  R ((P.lie B).flow 1 x) - P.cost B x - osc B x

/-- Averaging iteration. -/
def step (R Q B : Point M Z → ℝ) (x : Point M Z) : ℝ :=
  R ((P.lie B).flow 1 x) - P.cost B x - Q x

end Problem

variable {σ : ℕ∞ω} [High σ] {n m : ℕ} {x : Point M Z}

namespace Problem.Nice

omit [High σ] in
private theorem aux (h : P.Nice x) :
    ContDiffAt ℝ σ (fun y => -(2*π)/(P.κ y.m * P.freq y.m y.L)) x :=
  contDiffAt_const.div (h.cd_κ.mul h.cd_freq) (mul_pos h.κ_pos h.freq_pos).ne'

theorem hat_factor (h : P.Nice x) : HAt P σ P.factor x :=
  HAt.independent ((h.cd_D.mul h.cd_D).mul h.aux) (fun _ => rfl) (fun _ _ => rfl)

theorem order_factor (h : P.Nice x) (hd : P.D x = 0) : Vanish 2 P.factor x :=
  let hd' := Vanish.order_one h.cd_D hd
  (hd'.mul hd').mul (Vanish.order_zero h.aux)

end Problem.Nice

namespace Tube

/-- Candidate input to the averaging iteration. -/
structure Candidate (T : Tube P) (σ : ℕ∞ω) (m : ℕ) (B : Point M Z → ℝ) : Prop where
  rev : T.Reversible σ B
  order : T.Order m B

namespace Candidate

omit [High σ] in
theorem zero : T.Candidate σ m (fun _ => 0) :=
  ⟨.const _, Eventually.of_forall fun _ _ => .zero⟩

theorem gen (b : T.Candidate σ m B) : T.Invariant σ (P.gen B) :=
  (T.nice.and b.rev.inv.prim_inv).mono fun _ h => h.1.hat_factor.mul h.2

omit [High σ] in
theorem anti (b : T.Candidate σ m B) : T.Anti (P.gen B) := by
  filter_upwards [b.rev.prim_anti] with y hy
  have e : P.factor (P.rev y) = P.factor y := by
    rw [Problem.factor, P.D_rev]; rfl
  rw [Problem.gen, Problem.gen, e, hy, mul_neg]

theorem load (b : T.Candidate σ m B) : T.Reversible σ (P.load B) :=
  b.rev.osc_rev.add (b.anti.derivative b.gen)

omit [High σ] in
theorem gen_order (b : T.Candidate σ m B) : T.Order (m+2) (P.gen B) :=
  (T.nice.and b.order.prim_order).mono fun _ h hd =>
    ((h.1.order_factor hd).mul (h.2 hd)).of_le (Nat.add_comm m 2).le

omit [High σ] in
theorem load_order (b : T.Candidate σ m B) : T.Order m (P.load B) :=
  b.order.osc_order.add (b.gen_order.mono fun _ hy hd =>
    ((hy hd).dir pDir).of_le (Nat.le_succ _))

end Candidate
end Tube

/-! ### Flow behavior -/

namespace Vanish

section
variable {E F G : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem sndOnly {f : E → F} {z} (h : Vanish n f z) :
    Vanish n (fun y => ((0:G), f y)) z :=
  h.clm (ContinuousLinearMap.inr ℝ G F)

end

private theorem vf (h : Vanish (n+1) H x) :
    Vanish n (P.vf 0 H).vec x := by
  refine ((h.der.clm P.clmField).sndOnly (G := M × ℝ)).congr ?_
  have c := h.cd.of_le (show 1 ≤ ∞ by decide)
  filter_upwards [c.eventually (by decide)] with y hy
  exact Prod.ext rfl (P.field_eq_clm (hy.differentiableAt one_ne_zero)).symm

end Vanish

namespace Tube.Candidate

omit [High σ] in
theorem lie_order (b : T.Candidate σ m B) : T.Order (m+1) (P.lie B).vec :=
  b.gen_order.mono fun _ hy hd => (hy hd).vf

theorem stationary (b : T.Candidate σ m B) :
    ∀ᶠ y in T.l, P.D y = 0 → Stationary (P.lie B) y :=
  (b.gen.and b.lie_order).mono fun _ h hd =>
    ⟨h.1.mem, (h.2 hd).eq_succ, (h.2 hd).cd⟩

end Tube.Candidate

variable [FiniteDimensional ℝ M] [FiniteDimensional ℝ Z]

namespace Tube.Candidate

theorem arcs (b : T.Candidate σ m B) (t : ℝ)
    {S} (h : ∀ᶠ y in T.l, S y) :
    ∀ᶠ y in T.l, Arc (P.lie B) S t y :=
  b.gen.stationary_arcs (fun _ hy => (T.on_core b.stationary hy hy.2).zero) t h

theorem transit (b : T.Candidate σ m B) (t : ℝ) :
    ∀ᶠ y in T.l, Transit P σ 0 (P.gen B) t y :=
  b.arcs t b.gen.patch

theorem tendsto (b : T.Candidate σ m B) (t : ℝ) : Tendsto ((P.lie B).flow t) T.l T.l :=
  fun _ h => (b.arcs t h).mono fun _ hy => hy.last

theorem flow_rev (b : T.Candidate σ m B) (t : ℝ) :
    ∀ᶠ y in T.l, ∀ s ∈ uIcc 0 t,
      (P.lie B).flow s (P.rev y) = P.rev ((P.lie B).flow s y) :=
  ((b.transit t).and (b.arcs t (T.locally b.anti))).mono fun _ h _ hs =>
    (h.1.sub hs).rev (h.2.during hs)

private theorem disp (b : T.Candidate σ m B) :
    ∀ᶠ y in T.l, P.D y = 0 → ∀ t, Vanish (m+1) (fun z => (P.lie B).flow t z - z) y :=
  (b.stationary.and b.lie_order).mono fun _ h hd => (h.1 hd).displacement (h.2 hd)

theorem displacement (b : T.Candidate σ m B) (t : ℝ) :
    T.Order (m+1) (fun y => (P.lie B).flow t y - y) :=
  b.disp.mono fun _ h hd => h hd t

/-! ### Reversibility of cost and step -/

private theorem moved_hat (b : T.Candidate σ m B) (h : T.Invariant σ H) :
    ∀ᶠ y in T.l, ∀ s ∈ unitInterval,
      HAt P σ (fun z => H ((P.lie B).flow s z)) y := by
  filter_upwards [b.transit 1, b.arcs 1 h] with y hy ha s hs
  have h' : s ∈ uIcc (0:ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
  exact (hy.sub h').hat (ha.all s h')

private theorem moved_rev (b : T.Candidate σ m B) (h : T.Reversible σ H) :
    ∀ᶠ y in T.l, ∀ s ∈ unitInterval,
      H ((P.lie B).flow s (P.rev y)) = H ((P.lie B).flow s y) := by
  filter_upwards [b.flow_rev 1, b.arcs 1 h.rev] with y hy ha s hs
  have h' : s ∈ uIcc (0:ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
  rw [hy s h']
  exact ha.all s h'

private theorem moved (b : T.Candidate σ m B) (h : T.Reversible σ H) :
    T.Reversible σ (fun y => H ((P.lie B).flow 1 y)) :=
  ⟨(b.moved_hat h.inv).mono fun _ hy => hy 1 unitInterval.one_mem,
    (b.moved_rev h).mono fun _ hy => hy 1 unitInterval.one_mem⟩

private theorem moved_family (b : T.Candidate σ m B) (h : T.Invariant σ H) :
    ∀ᶠ y in T.l, Family σ (fun z s => H ((P.lie B).flow s z)) y := by
  filter_upwards [b.transit 1, b.arcs 1 h] with y hy ha s hs
  have h' : s ∈ uIcc (0:ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
  exact ((ha.all s h').cd.comp
    (f := Function.uncurry (P.lie B).flow) (s,y) (hy.sub h').cd).comp
      (f := Prod.swap) (y,s) (contDiffAt_snd.prodMk contDiffAt_fst)

private theorem work_family (b : T.Candidate σ m B) :
    ∀ᶠ y in T.l, Family σ (P.work B) y := by
  filter_upwards [b.moved_family b.load.inv, b.rev.osc_rev.inv]
    with y hy ho s hs
  exact (hy s hs).sub (ho.cd.comp (y,s) contDiffAt_fst)

private theorem cost (b : T.Candidate σ m B) : T.Reversible σ (P.cost B) where
  inv := by
    filter_upwards [b.work_family, b.moved_hat b.load.inv, b.rev.osc_rev.inv]
      with y hy ha ho
    exact HAt.integral hy (fun s hs => (ha s hs).sub ho)
  rev := by
    filter_upwards [b.moved_rev b.load, b.rev.osc_rev.rev] with y hy ho
    exact avg_congr fun s hs => congrArg₂ (· - ·) (hy s hs) ho

theorem pull (b : T.Candidate σ m B) (r : T.Reversible σ R) :
    T.Reversible σ (P.pull R B) :=
  ((b.moved r).sub b.cost).sub b.rev.osc_rev

end Tube.Candidate

theorem Vanish.of_disp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {x} (h : Vanish n (fun y => f y - y) x) :
    ContDiffAt ℝ ∞ f x :=
  (h.cd.add contDiffAt_id).congr_of_eventuallyEq
    (.of_forall fun _ => (sub_add_cancel ..).symm)

namespace Tube.Candidate

private theorem cost_order (b : T.Candidate σ m B) : T.Order m (P.cost B) := by
  filter_upwards [b.work_family, b.disp, b.load_order, b.order.osc_order]
    with y hw hd hl ho he
  refine Vanish.integral (hw.of_le High.le) (fun s _ => ?_)
  exact ((hl he).comp_of_eq (hd he s).of_disp
    (sub_eq_zero.mp (hd he s).eq_succ)).sub (ho he)

theorem step (b : T.Candidate σ m B) (r : T.Split σ m R Q) :
    T.Candidate σ m (P.step R Q B) where
  rev := ((b.moved r.full).sub b.cost).sub r.slow
  order := by
    filter_upwards [b.disp, b.cost_order, r.full.inv, r.order]
      with y hd hc hr hq he
    have h := hd he 1
    have v := (h.post h.of_disp contDiffAt_id
      (sub_eq_zero.mp h.eq_succ) (hr.cd.of_le High.le)).of_le (Nat.le_succ m)
    exact ((v.trans (hq he)).sub (hc he)).congr
      (.of_forall fun _ => sub_right_comm ..)

end Tube.Candidate

/-! ### Formal contraction -/

namespace Vanish

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : E → E} {z : E}

private theorem outer {h : E → ℝ}
    (hf : Vanish (m+1) (fun y => f y - y) z)
    (hg : Vanish (m+1) (fun y => g y - y) z)
    (hd : Vanish n (fun y => f y - g y) z)
    (hh : ContDiffAt ℝ ∞ h z) :
    Vanish n (fun y => h (f y) - h (g y)) z := by
  refine hd.post hf.of_disp hg.of_disp ?_ ?_
  · exact (sub_eq_zero.mp hf.eq_succ).trans (sub_eq_zero.mp hg.eq_succ).symm
  · rwa [sub_eq_zero.mp hg.eq_succ]

private theorem rearrange (a b c d e f g h : ℝ) :
    ((a-b)-(c-d)) + (e-f) + ((b+f) - (g+h)) =
      (a+e-c) - (g+h-d) := by abel

private theorem gain {a b p q : E → ℝ} (hm : 0 < m)
    (hf : Vanish (m+1) (fun y => f y - y) z)
    (hg : Vanish (m+1) (fun y => g y - y) z)
    (hd : Vanish (n+2) (fun y => f y - g y) z)
    (hc : ContDiffAt ℝ ∞ (fun y => b y + q y) z)
    (ha : Vanish (n+1) (fun y => a y - b y) z)
    (hp : Vanish (n+2) (fun y => p y - q y) z) :
    Vanish (n+2) (fun y =>
      (a (f y) + p (f y) - a y) - (b (g y) + q (g y) - b y)) z := by
  have e := sub_eq_zero.mp hf.eq_succ
  -- Difference of oscillations pulled back by the same flow, minus itself:
  -- (n+1) from oscillation difference, gain m from composition difference.
  have h := (hf.post_gain hf.of_disp contDiffAt_id e ha.cd ha.der).of_le
    (Nat.add_le_add_left (Nat.succ_le_succ hm) n)
  -- Pull back the p-derivative difference; then change flows.
  exact ((h.add (hp.comp_of_eq hf.of_disp e)).add (outer hf hg hd hc)).congr
    (.of_forall fun _ => rearrange ..)

end
end Vanish

namespace Tube

namespace Invariant

variable {K : Point M Z → ℝ}

omit [FiniteDimensional ℝ M] [FiniteDimensional ℝ Z]

private theorem vf_diff
    (h : T.Invariant σ H) (k : T.Invariant σ K)
    (v : T.Order (n+1) (fun y => H y - K y)) :
    T.Order n (fun y => (P.vf 0 H).vec y - (P.vf 0 K).vec y) := by
  have w : T.Order n (P.vf 0 (fun y => H y - K y)).vec :=
    v.mono fun _ hy hd => (hy hd).vf
  refine w.congr ?_
  filter_upwards [h, k] with y hy ky
  exact Prod.ext (sub_self _).symm (P.field_sub hy.diff ky.diff)

private theorem partial_diff
    (h : T.Invariant σ H) (k : T.Invariant σ K)
    (v : T.Order (n+1) (fun y => H y - K y)) :
    T.Order n (fun y => partialP H y - partialP K y) := by
  have w : T.Order n (partialP (fun y => H y - K y)) :=
    v.mono fun _ hy hd => (hy hd).dir pDir
  refine w.congr ?_
  filter_upwards [h, k] with y hy ky
  exact ((hy.diff.dx pDir).sub (ky.diff.dx pDir)).eq

end Invariant

omit [FiniteDimensional ℝ M] [FiniteDimensional ℝ Z] in
private theorem avg_sub_order {u v : Point M Z → ℝ → ℝ}
    (hu : ∀ᶠ y in T.l, Family σ u y)
    (hv : ∀ᶠ y in T.l, Family σ v y)
    (hd : ∀ᶠ y in T.l, P.D y = 0 → ∀ s, Vanish n (fun z => u z s - v z s) y) :
    T.Order n (fun y => avg (u y) - avg (v y)) := by
  filter_upwards [T.locally hu, T.locally hv, hd] with y hy ky dy he
  have h := (hy.self_of_nhds.sub ky.self_of_nhds).of_le High.le
  exact (Vanish.integral h (fun s _ => dy he s)).congr ((hy.and ky).mono
    fun _ hz => avg_sub hz.1.continuous hz.2.continuous)

/-- Changing the candidate to order n produces a change only of order n+1.
This holds within one tube (no shrinking of its core). -/
theorem contract
    (r : T.Reversible σ R) (hm : 0 < m)
    (b : T.Candidate σ m B) (c : T.Candidate σ m C) (hn : 0 < n)
    (h : T.Order n (fun y => B y - C y)) :
    T.Order (n+1) (fun y => P.step R Q B y - P.step R Q C y) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hg : T.Order (j+1+2) (fun y => P.gen B y - P.gen C y) := by
    filter_upwards [T.nice, h.prim_sub b.rev.inv c.rev.inv] with y hy hv he
    exact (((hy.order_factor he).mul (hv he)).of_le (Nat.add_comm _ _).le).congr
      (.of_forall fun _ => mul_sub ..)
  have hd : ∀ᶠ y in T.l, P.D y = 0 → ∀ s, Vanish (j+2) (fun z =>
      (P.lie B).flow s z - (P.lie C).flow s z) y := by
    filter_upwards [b.stationary, c.stationary, b.gen.vf_diff c.gen hg]
      with y hb hc hv he
    exact (hb he).flow_sub (hc he) (hv he)
  have hk : T.Order (j+2) (fun y => P.cost B y - P.cost C y) := by
    refine avg_sub_order b.work_family c.work_family ?_
    filter_upwards [b.disp, c.disp, hd, c.load.inv, h.osc_sub b.rev.inv c.rev.inv,
      b.gen.partial_diff c.gen hg] with y hb hc hv hl ho hp he s
    exact Vanish.gain hm (hb he s) (hc he s) (hv he s)
      (hl.cd.of_le High.le) (ho he) (hp he)
  filter_upwards [b.disp, c.disp, hd, r.inv, hk] with y hb hc hv hr hk he
  have hy := Vanish.outer (hb he 1) (hc he 1) (hv he 1) (hr.cd.of_le High.le)
  exact (hy.sub (hk he)).congr (.of_forall fun _ =>
    (sub_sub_sub_comm ..).trans (sub_sub_sub_cancel_right ..).symm)

end Tube

/-! ### Change of coordinates -/

private theorem cancel_pole {k w p d f a : ℝ}
    (hk : 0 < k) (hw : 0 < w) (hp : 0 < p) (hd : d ≠ 0)
    (he : p*a = -((d*d*(-p/(k*w))) * f)) :
    -k*w/d^2 * a = -f := by
  rw [(eq_div_iff hp.ne').mpr ((mul_comm a p).trans he)]
  field_simp

namespace Tube.Candidate

omit [FiniteDimensional ℝ M] in
/-- Cancellation: the factor D² in the generator cancels exactly with
the pole derivative. -/
private theorem pole_dx (b : T.Candidate σ m B) :
    ∀ᶠ y in T.l, P.D y ≠ 0 → Dx y ((P.lie B).vec y) P.pole (-osc B y) := by
  filter_upwards [T.nice, b.gen, b.rev.inv.deriv_prim]
    with y hy hg hp hd
  have hg' : HasDerivAt (fun s => P.gen B (y.rot s)) (P.factor y * osc B y) 0 :=
    hp.const_mul (P.factor y)
  have hz := (hg.diff.hasDerivAt_add
    (((Dx.id _ _).const_mul (2*π)).congr (mul_one _))
    (Dx.const _ _ 0) (mul_zero _) rfl).unique hg'
  have h := P.drift_field hg.diff (2*π) 0
  rw [zero_mul, add_zero, hz] at h
  have d := high_diff (σ := ∞) (hy.cd_pole hd)
  refine (d.dx _).congr ((P.Ω_field d (P.field (P.gen B) y)).symm.trans ?_)
  rw [P.field_pole hy.L_pos.ne' hd, P.Ω_drift, hg.field_h_zero, mul_zero, add_zero]
  exact cancel_pole hy.κ_pos hy.freq_pos Real.two_pi_pos hd h

theorem nonzero (b : T.Candidate σ m B) :
    ∀ᶠ y in T.l, P.D y ≠ 0 → ∀ s ∈ unitInterval, P.D ((P.lie B).flow s y) ≠ 0 := by
  filter_upwards [b.arcs 1 b.stationary] with y hy hd s hs hz
  have hs' : s ∈ uIcc (0:ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
  have e := (P.lie B).flow_neg (hy.during hs').time
  rw [(hy.all s hs' hz).fixed] at e
  exact hd (e ▸ hz)

private theorem pole_deriv (b : T.Candidate σ m B) :
    ∀ᶠ y in T.l, P.D y ≠ 0 → ∀ s ∈ unitInterval,
      HasDerivAt (fun t => P.pole ((P.lie B).flow t y))
        (-osc B ((P.lie B).flow s y)) s := by
  filter_upwards [b.nonzero, b.arcs 1 b.pole_dx] with y hn hy hd s hs
  have hs' : s ∈ uIcc (0:ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
  exact ((hy.all s hs' (hn hd s hs)).comp (f := fun t => (P.lie B).flow t y)
    (Problem.dx_time (hy.during hs').time)).hasDerivAt

private theorem cost_eq {u f g : ℝ → ℝ}
    (hf : ContinuousOn f unitInterval) (hg : ContinuousOn g unitInterval)
    (hd : ∀ s ∈ unitInterval, HasDerivAt u (-f s) s)
    (c r : ℝ) :
    u 0 + (r - avg (fun s => (f s + g s) - c) - c) =
      u 1 + r - avg g := by
  have he := avg_ftc hd hf.neg
  rw [avg_neg] at he
  rw [avg_sub (u := fun s => f s + g s) (hf.add hg) continuousOn_const, avg_add hf hg, avg_const,
    (neg_eq_iff_eq_neg.mp he)]
  abel

private theorem pull_eq (b : T.Candidate σ m B) (R : Point M Z → ℝ) :
    ∀ᶠ y in T.l, P.D y ≠ 0 →
      P.full (P.pull R B) y =
        P.full R ((P.lie B).flow 1 y) - P.correction (P.gen B) y := by
  filter_upwards [b.pole_deriv, b.moved_family b.rev.osc_rev.inv,
    b.moved_family b.gen.derivative] with y hd hf hg hn
  have e := cost_eq hf.continuous hg.continuous (hd hn)
    (osc B y) (R ((P.lie B).flow 1 y))
  rw [(P.lie B).flow_zero] at e
  exact e

theorem push (b : T.Candidate σ m B) (r : T.Reversible σ R) :
    ∀ᶠ y in T.l, P.D y ≠ 0 →
      P.Push (P.full (P.pull R B)) (P.full R) ((P.lie B).flow 1) y := by
  filter_upwards [b.transit 1, b.nonzero, (b.pull r).inv,
    (b.tendsto 1).eventually r.inv, T.locally (b.pull_eq R),
    b.moved_family b.gen.derivative]
    with y hy hn hp hr he hc hd
  refine P.push_of_pull (high_diff hy.fixed_cd) (fun _ => Problem.flow_params_zero)
    (Problem.preserves_flow hy.time)
    (high_diff ((hy.start.nice.cd_pole hd).add hp.cd))
    (high_diff ((hy.last.nice.cd_pole (hn hd 1 unitInterval.one_mem)).add hr.cd))
    (P.correction (P.gen B)) ?_ (Problem.correction_eq hy.time (high_diff hc.cd))
  exact (he.and (hy.start.nice.continuous_D.eventually_ne hd)).mono fun _ h => h.1 h.2

end Tube.Candidate

/-! ### The output change of coordinates, restricted again to `near` -/

/-- A canonical transformation `a` from new coordinates to old coordinates,
normalizing to `R'` the regular part `R` of the Hamiltonian. `m` controls
the size of the change, `σ` the regularity of `a`. -/
structure Normalizes (P : Problem M Z) (σ : ℕ∞ω) (m : ℕ)
    (R R' : Point M Z → ℝ) (a : Point M Z → Point M Z) : Prop where
  canonical : Canonical P P.near a
  cd : ∀ᶠ y in P.near, ContDiffAt ℝ σ a y
  displacement : P.tube.Order (m+1) (fun y => a y - y)
  inverse : ∃ f, Inverse P.near a f
  rev : ∀ᶠ y in P.near, a (P.rev y) = P.rev (a y)
  push : ∀ᶠ y in P.near, P.D y ≠ 0 → P.Push (P.full R') (P.full R) a y

namespace Tube

omit [High σ] [FiniteDimensional ℝ M] [FiniteDimensional ℝ Z] in
theorem Candidate.mono (b : T.Candidate σ m B) {U : Tube P} (h : U.l ≤ T.l) :
    U.Candidate σ m B :=
  ⟨b.rev.mono h, h b.order⟩

theorem Candidate.normalizes (b : T.Candidate σ m B) (r : T.Reversible σ R) :
    Normalizes P σ m R (P.pull R B) ((P.lie B).flow 1) := by
  have k := b.mono T.near_le (U := P.tube)
  have tr := k.transit 1
  have cd := tr.mono fun _ hy => hy.fixed_cd
  refine ⟨?_, cd, k.displacement 1, ?_, ?_, T.near_le (b.push r)⟩
  · exact {
      tendsto := k.tendsto 1
      params := fun _ => Problem.flow_params_zero
      energy := tr.mono fun _ hy => hy.energy
      smooth := cd.mono fun _ hy => hy.of_le High.le
      preserves := tr.mono fun _ hy => Problem.preserves_flow hy.time
      periodic := tr.mono fun _ hy => hy.deck
      sym := tr.mono fun _ hy => hy.sym
      conserved := tr.mono fun _ hy _ => hy.J
    }
  · refine ⟨(P.lie B).flow (-1), k.tendsto (-1),
      tr.mono (fun _ hy => (P.lie B).flow_neg hy.time), ?_⟩
    exact (k.transit (-1)).mono fun _ hy => by
      have h := (P.lie B).flow_neg hy.time
      rwa [neg_neg] at h
  · exact (k.flow_rev 1).mono fun _ hy => hy 1 right_mem_uIcc

/-! ### Formal iteration -/

omit [FiniteDimensional ℝ M] [FiniteDimensional ℝ Z] in
private theorem step_identity (y : Point M Z) :
    P.pull R B y - (Q y + mean B y) = P.step R Q B y - B y := by
  unfold Problem.step Problem.pull osc
  abel

/-- An approximate fixed point gives a new splitting. -/
private theorem Candidate.split (b : T.Candidate σ m B) (r : T.Split σ m R Q)
    (d : T.Order n (fun y => P.step R Q B y - B y)) :
    T.Split σ n (P.pull R B) (fun y => Q y + mean B y) where
  full := b.pull r.full
  slow := r.slow.add b.rev.mean_rev
  phase := (r.phase.and b.rev.inv.mean_phase).mono fun _ h a =>
    congrArg₂ _ (h.1 a) (h.2 a)
  order := d.congr (.of_forall fun y => (step_identity y).symm)

namespace Split

private theorem sequence (r : T.Split σ m R Q) (hm : 0 < m) :
    ∃ a : ℕ → Point M Z → ℝ,
      (∀ k, T.Candidate σ m (a k)) ∧
      (∀ k, a (k+1) = P.step R Q (a k)) ∧
      (∀ k, T.Order (m+k) (fun y => a (k+1) y - a k y)) := by
  let a (k) := (P.step R Q)^[k] (fun _ => 0)
  have e (k) : a (k+1) = P.step R Q (a k) := Function.iterate_succ_apply' ..
  have h (k) : T.Candidate σ m (a k) := by
    induction k with
    | zero => exact Candidate.zero
    | succ k ih => rw [e]; exact ih.step r
  refine ⟨a, h, e, fun k => ?_⟩
  induction k with
  | zero => exact (h 1).order.sub (h 0).order
  | succ k ih =>
    have d := contract (Q := Q) r.full hm (h (k+1)) (h k) (Nat.add_pos_left hm k) ih
    rwa [← e, ← e] at d

/-- Finite-order averaging; no loss of analyticity. -/
theorem normalize (r : T.Split σ m R Q) (hm : 0 < m) (n : ℕ) :
    ∃ R' Q' a, T.Split σ n R' Q' ∧ Normalizes P σ m R R' a := by
  obtain ⟨b,h,e,d⟩ := r.sequence hm
  have v := (d n).of_le (Nat.le_add_left ..)
  rw [e] at v
  exact ⟨_, _, _, (h n).split r v, (h n).normalizes r.full⟩

omit [FiniteDimensional ℝ M] [FiniteDimensional ℝ Z] in
private theorem flip (d : T.Order n (fun y => B y - C y)) :
    T.Order n (fun y => C y - B y) :=
  d.mono fun _ hy he => (hy he).neg.congr (.of_forall fun _ => neg_sub ..)

/-- Smooth all-order averaging. A single transformation and a common tube. -/
theorem normalize_smooth (r : T.Split ∞ m R Q) (hm : 0 < m) (ht : 0 < T.r) :
    ∃ U : Tube P, ∃ R' Q' a, 0 < U.r ∧ (∀ n, U.Split ∞ n R' Q') ∧ Normalizes P ∞ m R R' a := by
  obtain ⟨a,h,e,d⟩ := r.sequence hm
  obtain ⟨U,hu,l⟩ := exists_smaller ht
  obtain ⟨b,hr,hb⟩ := borel l hm (fun k => (h k).rev) d
  have raw (k) := (h k).mono (Tube.mono l.le)
  have limit : U.Candidate ∞ m b :=
    ⟨hr, ((hb 0).add (raw 0).order).congr (.of_forall fun _ => sub_add_cancel ..)⟩
  have input := r.mono (Tube.mono l.le)
  refine ⟨U, _, _, _, hu, fun n => limit.split input ?_, limit.normalizes input.full⟩
  have delta := contract (Q := Q) input.full hm limit (raw n)
    (Nat.add_pos_left hm n) (hb n)
  rw [← e] at delta
  exact (delta.trans (flip (hb (n+1)))).of_le
    ((Nat.le_add_left n m).trans (Nat.le_succ _))

end Split
end Tube
end OAI.MathematicalPhysics.NewtonianGravity.Two.Peel
