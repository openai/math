module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportShift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPathDefs
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PathAux
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportCos
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFirstZero
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.CalcArrayCalc
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
-- end internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Homogeneous phase-space flows and transport

The ray is the Hamilton flow. The cocycle is a matrix ODE along
this ray. Under `Flow.Reg` (k ≥ 1) they are global on the slab off zero.
We give their covariance under dilation and periodicity, as well
as formulas for shifted and dual systems.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Ray (Phase freq)
open Set Torus
open scoped Matrix.Norms.Elementwise
open PathAux Filter Topology Function -- internal

variable {d : ℕ} {ι E : Type} {k : ℕ∞} {I : Set ℝ} {s t u m : ℝ}
  {z : Phase d}

theorem tc_freqRate {p : ℝ → Phase d → ℝ} (hp : TCos I (k+1) 1 p) :
    TCos I k 0 (fun t => freqRate (p t)) := /-impl-/ by
  have h := (cos_momentum.fixed I).bilin_fd (ham_snd hp) (dotProductBilin ℝ ℝ)
  have h' := h.smul ((cos_freq_rpow (-2)).fixed I)
  simpa only [show (1:ℝ)+1+-2=0 by norm_num, freqRate, div_eq_mul_inv,
    Real.rpow_neg_eq_inv_rpow, Real.rpow_two, inv_pow] using! h'

namespace Flow

theorem ray_self (F : Flow d ι) (s : ℝ) (z : Phase d) :
    F.ray s s z = z := /-impl-/
  Ode.flow_self

variable [Fintype ι]

section
variable [DecidableEq ι]

theorem wt_zero (F : Flow d ι) (s t : ℝ) (z : Phase d) :
    F.wt 0 s t z = F.fiber s t z := /-impl-/ by
  simp [wt]

theorem wt_self (F : Flow d ι) (j s : ℝ) (hz : z.2 ≠ 0) :
    F.wt j s s z = 1 := /-impl-/
  PathAux.wt_self _ _ hz

theorem pull_self (F : Flow d ι) (j s : ℝ) (A : Phase d → EndMat ι) (hz : z.2 ≠ 0) :
    F.pull j s s A z = A z := /-impl-/ by
  simp [pull, wt_self _ _ _ hz, ray_self]

end

namespace Reg
open VacuumCollapse.Extensions StableAttractors.Extensions

variable {F : Flow d ι} (h : F.Reg k I)
include h

theorem mono {J : Set ℝ} (hj : J ⊆ I) : F.Reg k J := /-impl-/
  ⟨h.p.mono hj, h.b.mono hj⟩

theorem lower {l : ℕ∞} (hl : l ≤ k) : F.Reg l I := /-impl-/
  ⟨h.p.lower (add_le_add_left hl _), h.b.lower hl⟩

theorem dual_reg : F.dual.Reg k I := /-impl-/
  ⟨h.p, h.b.conjTranspose.neg⟩

theorem shift_reg [DecidableEq ι] (r : ℝ) : (F.shift r).Reg k I := /-impl-/ by
  have hr := (TCos.const r).smul0 (tc_freqRate h.p)
  exact ⟨h.p, h.b.add (hr.smul0 (TCos.const (1 : EndMat ι)))⟩

/-! ### Rays -/

variable (hk : 1 ≤ k) (hi : uIcc s t ⊆ I) (hz : z.2 ≠ 0)
include hk hi hz

-- begin internal

private theorem seg : FiberSeg (hamrhs F.p) F.b k s t z := by
  have g := complete h.p hk hi hz
  exact ⟨g.flows, fun r hr =>
    ⟨g.stays r hr, ham_cat h.p (hi hr) (g.stays r hr), h.b.cat r (hi hr) _ (g.stays r hr)⟩⟩

-- end internal

theorem flows :
    Ode.Flows (fun r => Ray.hamil (F.p r)) s t z := /-impl-/
  (h.seg hk hi hz).flows

theorem ray_deriv :
    HasDerivAt (fun r => F.ray s r z) (Ray.hamil (F.p t) (F.ray s t z)) t := /-impl-/
  (h.flows hk hi hz).hasDerivAt

theorem ray_ne : (F.ray s t z).2 ≠ 0 := /-impl-/
  (h.seg hk hi hz).finish.1

theorem ray_symm : F.ray t s (F.ray s t z) = z := /-impl-/
  (h.flows hk hi hz).flow_symm

theorem ray_trans (hu : uIcc t u ⊆ I) :
    F.ray t u (F.ray s t z) = F.ray s u z := /-impl-/ by
  exact (h.flows hk hi hz).flow_trans (h.flows hk hu (h.ray_ne hk hi hz))

theorem ray_cAt :
    CAt k (fun w : ℝ × ℝ × Phase d => F.ray w.1 w.2.1 w.2.2) (s, t, z) := /-impl-/
  (h.seg hk hi hz).flow_cAt

-- begin internal

private theorem ray_move_eq (n : Z d) {a : ℝ} (ha : 0 < a) :
    F.ray s t (move (step n) a z) = move (step n) a (F.ray s t z) :=
  (seg_move h.p hk hi n ha (complete h.p hk hi hz)).2 t right_mem_uIcc

-- end internal

theorem ray_dil {a : ℝ} (ha : 0 < a) :
    F.ray s t (Ray.dil a z) = Ray.dil a (F.ray s t z) := /-impl-/ by
  simpa only [move, step_zero, add_zero] using! h.ray_move_eq hk hi hz 0 ha

theorem ray_per (n : Z d) :
    F.ray s t (z.1+step n, z.2) = ((F.ray s t z).1+step n, (F.ray s t z).2) := /-impl-/ by
  simpa only [move, one_smul] using h.ray_move_eq hk hi hz n one_pos

omit hz in
theorem comp_ray [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Phase d → E}
    (ha : Cos k m A) :
    Cos k m (A ∘ F.ray s t) := /-impl-/ by
  refine ⟨⟨?_, ?_⟩, fun z hz => ?_⟩
  · intro ξ hξ x n
    simp only [comp_apply]
    have hz' : (x, ξ).2 ≠ 0 := hξ
    rw [h.ray_per hk hi hz' n]
    exact ha.per _ (h.ray_ne hk hi hz') _ n
  · intro a hpos z hz
    simp only [comp_apply, h.ray_dil hk hi hz hpos]
    exact ha.dil a hpos _ (h.ray_ne hk hi hz)
  · exact (h.ray_cAt hk hi hz).right.right.thenPost (ha.cat _ (h.ray_ne hk hi hz))

/-! ### Weighted fiber transport -/

variable [DecidableEq ι]

theorem wt_deriv (j : ℝ) :
    HasDerivAt (fun r => F.wt j s r z)
      ((F.shift j).b t (F.ray s t z) * F.wt j s t z) t := /-impl-/
  (h.seg hk hi hz).wt_deriv j

theorem wt_cAt (j : ℝ) :
    CAt k (fun w : ℝ × ℝ × Phase d => F.wt j w.1 w.2.1 w.2.2) (s, t, z) := /-impl-/
  (h.seg hk hi hz).wt_cAt hk j

theorem wt_trans (hu : uIcc t u ⊆ I) (j : ℝ) :
    F.wt j t u (F.ray s t z) * F.wt j s t z = F.wt j s u z := /-impl-/ by
  exact (h.seg hk hi hz).wt_trans (h.seg hk hu (h.ray_ne hk hi hz)) j

theorem wt_symm (j : ℝ) :
    F.wt j t s (F.ray s t z) * F.wt j s t z = 1 := /-impl-/ by
  rw [h.wt_trans hk hi hz (by rwa [uIcc_comm]), wt_self _ _ _ hz]

-- begin internal

private theorem wt_move (j : ℝ) (n : Z d) {a : ℝ} (ha : 0 < a) :
    F.wt j s t (move (step n) a z) = F.wt j s t z := by
  have g := h.seg hk hi hz
  have hi' : uIcc (s+0) (t+0) ⊆ I := by simpa
  have m := g.fiber_move_to (P := fun _ x => x.2 ≠ 0) 0 (step n) ha.ne'
    (fun f => h.seg hk hi' f.start) (fun r hr => by
      rw [add_zero]
      have hn := (g.stays r hr).1
      refine ⟨ham_move h.p hk (hi hr) hn n ha, ?_⟩
      rw [hom_move (h.b.hom r (hi hr)) n ha hn, Real.rpow_zero, one_smul])
  simpa only [add_zero] using! (m.2 t right_mem_uIcc).2.2 j

-- end internal

omit hz in
theorem cos_wt (j : ℝ) : Cos k 0 (F.wt j s t) := /-impl-/ by
  refine ⟨⟨?_, ?_⟩, fun z hz => ?_⟩
  · intro ξ hξ x n
    simpa [move] using h.wt_move hk hi (z := (x, ξ)) hξ j n one_pos
  · intro a ha z hz
    simpa [step_zero, move, Ray.dil] using h.wt_move hk hi hz j 0 ha
  · exact (h.wt_cAt hk hi hz j).right.right

/-- Compare time-translated systems on the punctured cotangent bundle. -/
theorem time_shift {G : Flow d ι} {I' : Set ℝ} (hg : G.Reg k I') (a : ℝ)
    (hi' : uIcc (s+a) (t+a) ⊆ I')
    (hp : ∀ r ∈ uIcc s t, ∀ y : Phase d, y.2 ≠ 0 → G.p (r+a) y = F.p r y)
    (hb : ∀ r ∈ uIcc s t, ∀ y : Phase d, y.2 ≠ 0 → G.b (r+a) y = F.b r y) :
    G.ray (s+a) (t+a) z = F.ray s t z ∧
      ∀ j, G.wt j (s+a) (t+a) z = F.wt j s t z := /-impl-/ by
  have hf := h.seg hk hi hz
  have m := hf.fiber_move_to (P := fun _ x => x.2 ≠ 0) a 0 one_ne_zero
    (fun g => hg.seg hk hi' g.start) (fun r hr => by
      have hn := (hf.stays r hr).1
      have hp' : G.p (r+a) =ᶠ[𝓝 (Ode.flow (hamrhs F.p) s r z)] F.p r :=
        (continuousAt_snd.eventually_ne hn).mono fun y hy => hp r hr y hy
      simp only [move, Ray.dil, one_smul, add_zero, Prod.mk.eta]
      refine ⟨⟨?_, ham_regular hg.p hk (hi' ((shift_mem a).mpr hr)) hn, hn⟩, hb r hr _ hn⟩
      generalize Ode.flow _ s r z = x at hp' ⊢
      unfold hamrhs Ray.hamil pd
      rw [hp'.fderiv_eq])
  obtain ⟨hray, _, hw⟩ := m.2 t right_mem_uIcc
  simpa [move] using! And.intro hray hw

/-- Add a scalar to the generator. -/
theorem add_scalar {G : Flow d ι} (hg : G.Reg k I) (hp : G.p = F.p)
    {f c : ℝ → ℝ} (hf : f s ≠ 0)
    (hd : ∀ r ∈ uIcc s t, HasDerivWithinAt f (c r * f r) (uIcc s t) r)
    (hb : ∀ r ∈ uIcc s t, G.b r (F.ray s r z) =
      F.b r (F.ray s r z) + c r • (1 : EndMat ι)) (j : ℝ) :
    G.wt j s t z = (f t / f s) • F.wt j s t z := /-impl-/ by
  have hray : G.ray = F.ray := by unfold ray; rw [hp]
  have he : G.fiber s t z = (f t / f s) • F.fiber s t z := by
    refine (h.seg hk hi hz).fiber_factor (hg.seg hk hi hz) hf (fun r hr => ⟨_, ?_, hd r hr⟩)
    change G.b r (G.ray s r z) = _
    rw [hray]
    exact hb r hr
  unfold wt
  rw [hray, he, smul_comm]

-- begin internal

private theorem fiber_shift (r : ℝ) :
    (F.shift r).fiber s t z = F.wt r s t z := by
  have hf : F.wt r s t z = (F.shift r).fiber s t z * F.wt r s s z :=
    ((h.shift_reg r).seg hk hi hz).fiber_unique (g := fun u => F.wt r s u z)
      (fun u hu => (h.wt_deriv hk ((uIcc_subset_uIcc_left hu).trans hi) hz r).hasDerivWithinAt)
  rwa [wt_self _ _ _ hz, mul_one, eq_comm] at hf

-- end internal

theorem shift_wt (r j : ℝ) :
    (F.shift r).wt j s t z = F.wt (j+r) s t z := /-impl-/ by
  have hp : 0 < freq (F.ray s t z) / freq z :=
    div_pos (len_pos.mpr (h.ray_ne hk hi hz)) (len_pos.mpr hz)
  rw [wt, h.fiber_shift hk hi hz, wt, wt, smul_smul, Real.rpow_add hp]
  rfl

/-- The weighted cocycle is a fundamental matrix for transport with
shifted generator. -/
theorem wt_unique (j : ℝ) {κ : Type} [Fintype κ] {Y : ℝ → Matrix ι κ ℂ}
    (hd : ∀ r ∈ uIcc s t,
      HasDerivWithinAt Y ((F.shift j).b r (F.ray s r z) * Y r) (uIcc s t) r) :
    Y t = F.wt j s t z * Y s := /-impl-/ by
  rw [← h.fiber_shift hk hi hz]
  exact ((h.shift_reg j).seg hk hi hz).fiber_unique hd

theorem dual_wt (j : ℝ) :
    F.dual.wt j s t z = star (F.wt (-j) t s (F.ray s t z)) := /-impl-/ by
  -- Conserved pairing
  have hx := h.ray_ne hk hi hz
  let C r := star (F.wt (-j) t r (F.ray s t z)) * F.dual.wt j s r z
  have hb (r x) : (F.dual.shift j).b r x = -star ((F.shift (-j)).b r x) := by
    simp [dual, shift, add_comm]
  have hd (r) (hr : r ∈ uIcc s t) : HasDerivAt C 0 r := by
    have ht := (uIcc_subset_uIcc right_mem_uIcc hr).trans hi
    have d := (h.wt_deriv hk ht hx (-j)).star.matrix_mul_vc
      (h.dual_reg.wt_deriv hk ((uIcc_subset_uIcc_left hr).trans hi) hz j)
    rw [h.ray_trans hk hi hz ht, hb, show F.dual.ray = F.ray from rfl,
      star_mul, mul_assoc, neg_mul, mul_neg, add_neg_cancel] at d
    exact d
  have ht : C t = C s := by
    have h₁ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) (f' := fun _ => 0)
      (fun r hr => (hd r hr).hasDerivWithinAt) (by simp)
      (convex_Icc ..) left_mem_uIcc right_mem_uIcc
    simpa [sub_eq_zero] using h₁
  simpa [C, wt_self _ _ _ hx, wt_self _ _ _ hz] using ht

/-! ### Observable pullback -/

theorem pull_trans (hu : uIcc t u ⊆ I) (j : ℝ) (A : Phase d → EndMat ι) :
    F.pull j s t (F.pull j t u A) z = F.pull j s u A z := /-impl-/ by
  unfold pull
  rw [h.ray_trans hk hi hz hu, ← h.wt_trans hk hi hz hu, star_mul]
  simp only [mul_assoc]

theorem pull_cAt {A : Phase d → EndMat ι} (ha : Cos k m A) (j : ℝ) :
    CAt k (fun w : ℝ × ℝ × Phase d => F.pull j w.1 w.2.1 A w.2.2) (s, t, z) := /-impl-/ by
  have hw := h.wt_cAt hk hi hz j
  have hv := (h.ray_cAt hk hi hz).thenPost (ha.cat _ (h.ray_ne hk hi hz))
  have hs : CAt k (fun w : ℝ × ℝ × Phase d => star (F.wt j w.1 w.2.1 w.2.2)) (s, t, z) :=
    hw.clm (starL' ℝ).toContinuousLinearMap
  exact (hs.matrix_mul_vc hv).matrix_mul_vc hw

omit hz in
theorem pull_cos {A : Phase d → EndMat ι} (ha : Cos k m A) (j : ℝ) :
    Cos k m (F.pull j s t A) := /-impl-/ by
  have hw := h.cos_wt hk hi j
  simpa only [zero_add, add_zero] using!
    (hw.conjTranspose.mm (h.comp_ray hk hi ha)).mm hw

omit hz hi in
theorem pull_tcos {J : Set ℝ} (hj : ∀ s ∈ J, uIcc s t ⊆ I)
    {A : Phase d → EndMat ι} (ha : Cos k m A) (j : ℝ) :
    TCos J k m (fun r => F.pull j r t A) := /-impl-/ by
  refine ⟨fun r hr => (h.pull_cos hk (hj r hr) ha j).toHom, fun r hr z hz => ?_⟩
  have h₀ : CAt k (fun w => (w.1, t, w.2)) (r, z) :=
    contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd)
  exact h₀.thenPost (h.pull_cAt hk (hj r hr) hz ha j)

/-- Backward observable equation. -/
theorem pull_equation (ho : IsOpen I) {A : Phase d → EndMat ι}
    (ha : Cos k m A) (j : ℝ) :
    fderiv ℝ (fun w : ℝ × Phase d => F.pull j w.1 t A w.2)
        (s, z) (1, Ray.hamil (F.p s) z) +
      star ((F.shift j).b s z) * F.pull j s t A z +
      F.pull j s t A z * (F.shift j).b s z = 0 := /-impl-/ by
  let P := fun w : ℝ × Phase d => F.pull j w.1 t A w.2
  have hP : DifferentiableAt ℝ P (s, z) :=
    ((h.pull_tcos hk (J := {s}) (by simpa) ha j).cat s rfl z hz).diff hk
  -- Differentiate P along the ray, between weight matrices starting now at s.
  have hs : uIcc s s ⊆ I := (uIcc_subset_uIcc_left left_mem_uIcc).trans hi
  have hw := h.wt_deriv hk hs hz j
  have hr := h.ray_deriv hk hs hz
  rw [wt_self _ _ _ hz, ray_self, mul_one] at hw
  rw [ray_self] at hr
  have hd := hP.along_path ((hasDerivAt_id' _).prodMk hr) (by rw [ray_self])
  let C (r : ℝ) := star (F.wt j s r z) * P (r, F.ray s r z) * F.wt j s r z
  have he : C =ᶠ[𝓝 s] fun _ => F.pull j s t A z := by
    have hev : ∀ᶠ r in 𝓝 s, ∀ u ∈ uIcc t r, u ∈ I :=
      eventually_all_uIcc continuousAt_const continuousAt_id (fun u hu =>
        continuousAt_snd.eventually (ho.eventually_mem (hi (by rwa [uIcc_comm]))))
    filter_upwards [hev] with r hr
    exact h.pull_trans hk (uIcc_subset_uIcc_union_uIcc.trans (union_subset hi (hr ·)))
      hz (by rw [uIcc_comm]; exact hr ·) j A
  have e := ((hw.star.matrix_mul_vc hd).matrix_mul_vc hw).unique
    ((hasDerivAt_const s (F.pull j s t A z)).congr_of_eventuallyEq he)
  rw [add_comm (fderiv ℝ _ _ _)]
  simpa only [wt_self _ _ _ hz, star_one, ray_self, one_mul, mul_one] using! e

end Reg

end Flow

/-! ### Flow for the wave equation -/

variable [Fintype ι] [DecidableEq ι] {L : LinearEq ι} {e : Bool}

theorem flow_reg (ho : IsOpen I) (hl : L.Backdrop (k+1) I) (e : Bool) :
    (flow L e).Reg k I := /-impl-/ by
  constructor
  · refine ham_tcos (fun x hx => (hl.reg x hx).fst) ?_ hl.good e
    exact fun r hr x n => (congrArg Prod.fst (hl.per r hr x n) : _)
  · let a := (Algebra.ofId ℝ ℂ).mapMatrix (m := ι)
    exact ((bmat_tcos hl ho le_rfl e).clm a.toLinearMap.toContinuousLinearMap : _)

omit [Fintype ι] in
theorem flow_ray (L : LinearEq ι) (e : Bool) :
    (flow L e).ray = traj L.prin e := rfl

theorem flow_wt {z : Phase 3} (ht : Track L e s t z) (j : ℝ) :
    (flow L e).wt j s t z =
      (weightedTransport L e j s t z).map Complex.ofReal := /-impl-/ by
  let F := flow L e
  let a := (Algebra.ofId ℝ ℂ).mapMatrix (m := ι)
  let c := a.toLinearMap.toContinuousLinearMap
  have g := fiber_track ht
  have g' : FiberSeg (rhs L.prin e) F.b 1 s t z :=
    ⟨g.flows, fun r hr =>
      ⟨(g.stays r hr).1, (g.stays r hr).2.1, ((g.stays r hr).2.2.clm c : _)⟩⟩
  have hf : a (transport L e s t z) = F.fiber s t z * a (transport L e s s z) := by
    refine g'.fiber_unique (g := fun r => a (transport L e s r z)) (fun r hr => ?_)
    change HasDerivWithinAt _ (a (bmat L e r _) * _) _ _
    rw [← map_mul]
    exact (c.hasFDerivAt.comp_hasDerivAt r (g.mono hr).fiber_deriv).hasDerivWithinAt
  rw [show transport L e s s z = 1 from Ode.flow_self, map_one, mul_one] at hf
  change F.wt j s t z = a (weightedTransport L e j s t z)
  rw [weightedTransport, map_smul, hf]
  rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF
