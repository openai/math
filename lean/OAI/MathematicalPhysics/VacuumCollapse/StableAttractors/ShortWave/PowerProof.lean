module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ShortWave.FourthPathShortPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Cauchy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TimeMask
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Estimate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLeibniz
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBoundary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EO
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Commutation estimates on a short box

Here is how we get the frequency-capped estimate, `raw`.
For a fixed order requested, tune derivative cost L (slightly
above the coefficient slope). Allow size budget R large enough
to cover input jets through the needed order at this slope, even
if inputs normally get a much higher slope after n orders. Allow
a separate cost M for coefficient symbols; `M` subpower, with the
time length infinitesimal against a large power of M. A **first**
derivative on a principal coefficient is free.

* Foot of file, `Tuned`: structure of this problem.
* `field`: finite stack of commuted waves, with derivative weight
  δ = 1/L; stack the equations in **spacetime**, with sources
  allowed to depend on the energy variables. Pointwise bounds on
  these variables correspond to symbol bounds (`state_iff`).
* `frozen`: the key local estimate. Commutator cost paid by the stack.
* TimeMask induction for initializing the stack from data (`initial`).
* Thus we are set up for the energy inequality, `Ready` (a standard
  finite-order estimate). For pointwise control, spend three extra
  derivatives and use the fundamental theorem of calculus.
* Back at `Tuned`, get the bound, then optimize parameters.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ShortWave.PowerProof

open scoped Accelerate FastAdditive

set_option autoImplicit false

open scoped Dominance EO Price
open Wave Wave.Energy Set Filter MeasureTheory Metric
open scoped Topology

variable {ι : Type} [Fintype ι]

abbrev Word := List (Fin 4)

/-! Pointwise costs three derivatives by the fundamental theorem. -/

namespace FTC
open Extensions

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- As in Wave.Cauchy.Slice, here also in lower dimensions.

theorem restrict (t : ℝ) (v : List (Fin d)) {f : X (d+1) → E}
    (h : ∀ p, CAt v.length f p) :
    pds v (fun y => f (X.cons t y)) = fun y => pds (v.map Fin.succ) f (X.cons t y) := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    rw [pds_cons, ih (fun p => (h p).lower (by simp))]
    funext x
    have ax : pd i (X.cons t) x = axis (X (d+1)) i.succ := by
      change (fderiv ℝ (fun y => X.cons t (id y)) x) _ = _
      rw [X.fderiv_cons (differentiableAt_const _) differentiableAt_id]
      funext j
      refine Fin.cases ?_ (fun k => ?_) j <;>
        simp [axis_pi, Pi.single_apply, (Fin.succ_ne_zero _).symm]
    rw [pd_chain i ((h _).pds (v.map Fin.succ) (by simp [add_comm])).diff1 (by fun_prop), ax]
    rfl

theorem compact (w : List (Fin d)) {f : X d → E} (hc : HasCompactSupport f) :
    HasCompactSupport (pds w f) := by
  induction w with
  | nil => exact hc
  | cons i w ih => exact ih.fderiv_apply ℝ _

/-- One word suffices for the pointwise bound. -/
theorem embed [CompleteSpace E] (n : ℕ) :
    ∃ w : List (Fin n), w.length = n ∧ ∀ f : X n → E, (∀ x, CAt n f x) →
      HasCompactSupport f → ∀ x, ‖f x‖ ≤ ∫ y, ‖pds w f y‖ := by
  induction n with
  | zero =>
    refine ⟨[], rfl, fun f _ _ x => ?_⟩
    rw [integral_unique, Measure.real, volume_pi, Measure.pi_univ, Finset.prod_of_isEmpty,
      ENNReal.toReal_one, one_smul, pds_nil]
    exact le_of_eq (congrArg (fun x => ‖f x‖) (Subsingleton.elim ..))
  | succ n ih =>
    obtain ⟨v, len, ih⟩ := ih
    let w := (v.map Fin.succ) ++ [0]
    have lw : w.length = n+1 := by simp [w, len]
    refine ⟨w, lw, fun f h hc p => ?_⟩
    have hi : Integrable fun y => ‖pds w f y‖ := by
      have ct := continuous_iff_continuousAt.mpr fun y =>
        ((h y).pds (l := 0) w (by simp [lw])).continuousAt
      exact (ct.integrable_of_hasCompactSupport (compact w hc)).norm
    rw [integral_cons hi]

    let z t := X.cons t p.tail
    let g := pd 0 f
    have rg y : CAt n g y := (h y).pd 0 (by simp)
    have dg (t) : HasDerivAt (f ∘ z) (g (z t)) t :=
      ((h _).diff (by simp)).along_time
    obtain ⟨b, hb⟩ := (hc.image (continuous_apply 0)).bddBelow
    obtain ⟨a, ha⟩ := exists_lt (min b (p 0))
    have fa : (f ∘ z) a = 0 :=
      by_contra fun ne => (lt_min_iff.mp ha).1.not_ge (hb ⟨_, subset_closure ne, rfl⟩)
    have gi := ((continuous_iff_continuousAt.mpr fun y => (rg y).continuousAt).comp
      (show Continuous z by unfold z; fun_prop)).intervalIntegrable (μ := volume) a (p 0)
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dg t) gi
    rw [fa, sub_zero, show (f ∘ z) (p 0) = f p by simp [z],
        intervalIntegral.integral_of_le (lt_min_iff.mp ha).2.le] at e

    have outer : Integrable fun t => ∫ y, ‖pds w f (X.cons t y)‖ :=
      (((volume_cons n).integrable_comp_emb (measurableEmbedding_cons n)).mpr hi).integral_prod_left
    rw [← e]
    refine (norm_integral_le_integral_norm _).trans (le_trans
      (setIntegral_mono_on gi.1.norm outer.integrableOn measurableSet_Ioc ?_)
      (setIntegral_le_integral outer (Eventually.of_forall fun _ =>
        integral_nonneg (fun _ => norm_nonneg _))))
    intro t _
    have iso : Isometry (X.cons t : X n → _) :=
      Isometry.of_dist_eq (fun x y => by
        rw [dist_eq_norm, ← X.cons_sub, X.norm_cons]
        simp [dist_eq_norm])
    have ih' := ih (fun y => g (X.cons t y))
      (fun _ => (rg _).chain (by unfold CAt; fun_prop))
      ((compact [0] hc).comp_isClosedEmbedding iso.isClosedEmbedding) p.tail
    rw [restrict t v (by rw [len]; exact rg)] at ih'
    simpa only [w, pds_snoc] using ih'

end FTC

/-! Stack the normalized spacetime derivatives into one wave system. -/

abbrev W (m : ℕ) := {w : Word // w.length ≤ m}

local instance (m : ℕ) : Fintype (W m) := (List.finite_length_le _ _).fintype

abbrev Vec (ι : Type) (m : ℕ) := W m → ι → ℂ

/-- Stack of spacetime derivatives, all at once as a wave field. -/
def field (m : ℕ) (δ : ℝ) (u : Field ι) (p : X 4) : Vec ι m :=
  fun w => δ^w.val.length • pds w.val u p

/-- Energy variables, i.e., first jet of the stack. -/
def state (m : ℕ) (δ : ℝ) (u : Field ι) :=
  jet (field m δ u) (pd 0 (field m δ u))

/-- Principal equation error on the stack (for the energy estimate). -/
def source (a : LinearEq ι) (m : ℕ) (δ : ℝ) (u : Field ι) :=
  error a.prin (field m δ u) (pd 0 (field m δ u))

section
variable {m : ℕ} {δ : ℝ} {u : Field ι} {p : X 4}
    (hu : CAt (m+2) u p)
include hu

theorem reg (w : W m) : CAt 2 (pds w.val u) p :=
  hu.pds w.val (by have := w.property; enat_omega)

theorem reg_field : CAt 2 (field m δ u) p :=
  CAt.pi_iff.mpr (fun w => (contDiffAt_const (c := δ^w.val.length)).smul (reg hu w))

theorem pds_field (w : W m) (l : Word) (hl : l.length ≤ 2) :
    pds l (field m δ u) p w = δ^w.val.length • pds l (pds w.val u) p := by
  rw [← pds_apply l ((reg_field hu).lower (by exact_mod_cast hl))]
  exact pds_clm ((δ^w.val.length) • ContinuousLinearMap.id ℝ (ι → ℂ)) l
    ((reg hu w).lower (by exact_mod_cast hl))

end

/-! ## Finite-order energy bound -/

/-- Ready to apply the energy inequality (source allowed to cost `N` times
the stack itself; also an inhomogeneous term `N * R`). -/
structure Ready (m : ℕ) (b : Box) (M N δ R : ℝ) (a : LinearEq ι)
    (t : ℝ) (u : Field ι) (order : ℕ∞) : Prop extends Good b M a order where
  start : t ∈ b.I
  tight : Tight b (9*b.r/10) u
  reg : COn (m+2) u b.slab
  coeff : COn 1 a b.zone
  pos : 0 < δ
  rad : 0 < R
  cost : M ≤ N
  small_time : N^10 * b.dt ≤ 1
  init (x) (hx : dist x b.x < b.r) : ‖state m δ u (X.cons t x)‖ ≤ R
  rhs (p : X 4) (hp : p ∈ b.slab) (hx : dist p.tail b.x < b.r) :
    ‖source a m δ u p‖ ≤ N * ‖state m δ u p‖ + N * R

namespace EnergyProof

variable {m : ℕ} {b : Box} {M N δ R : ℝ} {a : LinearEq ι} {t : ℝ} {order : ℕ∞}
    {u : Field ι} (h : Ready m b M N δ R a t u order) {p : X 4}

include h

theorem N_one : 1 ≤ N := by price only [h.cost, h.big]

theorem zero (hp : p ∈ b.slab) (hx : 9*b.r/10 < dist p.tail b.x) : state m δ u p = 0 := by
  funext i w
  have z (l : Word) (hl : l.length ≤ 2) : pds l (field m δ u) p w = 0 := by
    rw [pds_field (h.reg p hp) w l hl, ← pds_append, h.tight.zero_pds h.len hp hx _
        ((h.reg p hp).lower (by have := w.property; rw [List.length_append]; enat_omega)),
        smul_zero]
  cases i with
  | none => exact z [] (by decide)
  | some i =>
    rw [state, jet_pd]
    exact z [i] (by simp)

omit h

def vol (n : ℕ) := volume.real (closedBall (0 : X n) 1)

def loss (ι : Type) [Fintype ι] (m : ℕ) (N : ℝ) :=
  tax (Vec ι m) * N^10 * Real.exp (tax (Vec ι m)) * (vol 3 + vol 4 * N^2)

theorem vol_bound {n : ℕ} {s : Set (X n)} {x : X n}
    (hs : s ⊆ closedBall x 1) :
    volume.real s ≤ vol n :=
  calc
    _ ≤ volume.real (closedBall x 1) :=
      measureReal_mono hs (isCompact_closedBall ..).measure_lt_top.ne
    _ = _ := by
      have e : closedBall x 1 = (· + -x) ⁻¹' closedBall 0 1 := by
        ext; simp [dist_eq_norm, sub_eq_add_neg]
      rw [e, Measure.real, measure_preimage_add_right]; rfl

def win (b : Box) (t s : ℝ) :=
  {p : X 4 | p 0 ∈ uIcc t s ∧ dist p.tail b.x < b.r}

theorem cut_win {s t' : ℝ} (ht : t' ∈ uIcc t s) :
    cut (win b t s) t' = ball b.x b.r := by ext; simp [cut, win, ht]

include h

theorem integral_ok {s : ℝ} (hs : s ∈ b.I) :
    IntegrableOn (fun x => ‖state m δ u (X.cons s x)‖ ^ 2)
      (ball b.x b.r) := by
  have ct : Continuous fun x => ‖state m δ u (X.cons s x)‖ ^ 2 :=
    continuous_iff_continuousAt.mpr fun x =>
      have r := reg_field (δ := δ) (h.reg (X.cons s x) hs)
      ((r.jet (n := 1) (r.pd 0 le_rfl)).continuousAt.comp (by fun_prop)).norm.pow _
  exact (ct.continuousOn.integrableOn_compact (isCompact_closedBall ..)).mono_set
    ball_subset_closedBall

theorem apply_estimate {s : ℝ} (hs : s ∈ b.I) :
    Estimates t s (win b t s) (state m δ u) (fun _ => N * R)
      (tax (Vec ι m) * N^10) := by
  have sub : win b t s ⊆ b.zone := fun _ hy =>
    ⟨uIcc_subset_Icc h.start hs hy.1, hy.2.le⟩
  have sub' := closure_minimal sub b.compact.isClosed
  have sl : win b t s ⊆ slab (uIcc t s) := fun _ hyp => hyp.1
  have hp : Regular a.prin (closure (win b t s)) :=
    ⟨fun y hy => (h.coeff y (sub' hy)).fst,
      fun y hy => h.hyp y (sub' hy)⟩
  have cc : Cost a.prin (closure (win b t s)) M :=
    ⟨fun y hy => (le_max_left ..).trans (h.low y (sub' hy)),
      fun y hy => h.lip y (sub' hy), fun y hy => h.ellip y (sub' hy)⟩
  have rt : COn 2 (field m δ u) (closure (win b t s)) :=
    fun y hy => reg_field (h.reg y (sub' hy).1)
  refine estimate ⟨sl, ?_, b.compact.isBounded.subset sub⟩ hp (.inr ?_) rt
    (fun y hy => (rt y hy).pd 0 le_rfl) (N_one h) (cc.raise hp h.cost)
    continuousOn_const (fun y hy => h.rhs _ (sub hy).1 hy.2)

  · intro x hx
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      ((X.continuous_tail.dist continuous_const).continuousAt (gt_mem_nhds hx.2)))
  · intro x hx hnot
    have tx : x ∈ slab (uIcc t s) :=
      closure_minimal sl (isClosed_Icc.preimage (continuous_apply 0)) hx
    have dx : b.r ≤ dist x.tail b.x := not_lt.mp fun hh => hnot ⟨tx, hh⟩
    have dx' : 9*b.r/10 < dist x.tail b.x := by price only [dx, h.rpos]
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [(X.continuous_tail.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds dx')] with y dy hy
    exact zero h (sub hy).1 dy

lemma const_int :
    IntegrableOn (fun _ => R^2) (ball b.x b.r) ∧
    (∫ _ in ball b.x b.r, R^2) ≤ vol 3 * R^2 := by
  refine ⟨integrableOn_const measure_ball_lt_top.ne, ?_⟩
  rw [setIntegral_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (vol_bound (ball_subset_closedBall.trans (closedBall_subset_closedBall h.small)))
    (sq_nonneg _)

theorem start_bd :
    (∫ x in ball b.x b.r, ‖state m δ u (X.cons t x)‖ ^ 2) ≤
      vol 3 * R^2 := by
  apply le_trans _ (const_int h).2
  exact setIntegral_mono_on (integral_ok h h.start) (const_int h).1 measurableSet_ball
    (fun x hx => pow_le_pow_left₀ (norm_nonneg _) (h.init x hx) _)

theorem energy {s : ℝ} (hs : s ∈ b.I) :
    (∫ x in ball b.x b.r, ‖state m δ u (X.cons s x)‖ ^ 2) ≤
      loss ι m N * R^2 := by
  have hm := N_one h
  have dt : 0 ≤ b.dt := sub_nonneg.mpr h.len.le
  have short := h.small_time
  have d {x} (hx : x ∈ b.I) : |x-t| ≤ b.dt := by
    unfold Box.dt
    price only [hx.1, hx.2, h.start.1, h.start.2]
  have vw : volume.real (win b t s) ≤ vol 4 := by
    refine vol_bound (x := X.cons t b.x) ?_
    intro p hp
    rw [mem_closedBall, dist_eq_norm]
    conv_lhs => arg 1; lhs; rw [← X.cons_tail p]
    rw [← X.cons_sub, X.norm_cons, Real.norm_eq_abs]
    exact max_le ((d (uIcc_subset_Icc h.start hs hp.1)).trans
        ((le_mul_of_one_le_left dt (one_le_pow₀ hm)).trans short))
      (by simpa [dist_eq_norm] using hp.2.le.trans h.small)

  have fee := tax_pos (Vec ι m)
  have exp : tax (Vec ι m) * N^10 * |s-t| ≤ tax (Vec ι m) := by
    rw [mul_assoc]
    exact mul_le_of_le_one_right fee.le
      ((mul_le_mul_of_nonneg_left (d hs) (by positivity)).trans short)
  have bound := (apply_estimate h hs).energy
  rw [sliceSq, sliceSq, cut_win right_mem_uIcc, cut_win left_mem_uIcc, setIntegral_const,
    smul_eq_mul] at bound
  refine le_trans (le_add_of_nonneg_right (integral_nonneg (fun x => sq_nonneg _)))
    (bound.trans ?_)
  calc
    _ ≤ tax (Vec ι m) * N^10 * Real.exp (tax (Vec ι m)) *
        (vol 3 * R^2 + vol 4 * (N*R)^2) := by
      have := start_bd h
      gcongr
    _ = _ := by unfold loss; ring

/-- Energy to pointwise via FTC on a slice, then Young. -/
theorem eval {r : Word} (len : r.length+3 ≤ m) (hp : p ∈ b.slab) :
    δ^(r.length+3) * ‖pds r u p‖ ≤ (loss ι m N + vol 3) * R := by
  let v := slice (pds r u) (p 0)
  have rv (x) : CAt 3 (pds r u) (X.cons (p 0) x) :=
    (h.reg (X.cons (p 0) x) hp).pds r (by enat_omega)
  let D := closedBall b.x (9*b.r/10)
  have supp : Function.support v ⊆ D := by
    intro x hx
    unfold D
    rw [mem_closedBall]
    by_contra! far
    exact hx (h.tight.zero_pds (p := X.cons (p 0) x) h.len hp (by simpa using far) r
      ((h.reg (X.cons (p 0) x) hp).lower (by enat_omega)))
  have cv : HasCompactSupport v := .of_support_subset_isCompact (isCompact_closedBall ..) supp
  obtain ⟨w, lw, emb⟩ := FTC.embed (E := ι → ℂ) 3
  have e := emb v (fun x => cAt_slice (rv x)) cv p.tail
  rw [show v p.tail = _ from congrArg (pds r u) (X.cons_tail p)] at e
  have z : ∀ x ∉ ball b.x b.r, ‖pds w v x‖ = 0 := by
    intro x hx
    have far : x ∉ D := fun xd =>
      hx (closedBall_subset_ball (by price only [h.rpos]) xd)
    exact norm_eq_zero.mpr (pds_eq_zero_of_notMem_tsupport w
      (fun hx => far (closure_minimal supp isClosed_closedBall hx)))

  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero z] at e
  refine (mul_le_mul_of_nonneg_left e (pow_nonneg h.pos.le _)).trans ?_
  apply le_of_mul_le_mul_left _ h.rad
  obtain ⟨ki, rad⟩ := const_int h
  refine le_trans ?_ ((add_le_add (energy h hp) rad).trans (le_of_eq (by ring)))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (integral_ok h hp) ki]
  have nn := pow_nonneg h.pos.le (r.length+3)
  refine integral_mono_of_nonneg
    (Eventually.of_forall (fun _ => mul_nonneg h.rad.le (mul_nonneg nn (norm_nonneg _))))
    ((integral_ok h hp).add ki) (Eventually.of_forall fun x => ?_)
  let A := ‖state m δ u (X.cons (p 0) x)‖
  refine le_trans ?_ (show R*A ≤ A^2 + R^2 by price only [sq_nonneg (A-R)])
  apply mul_le_mul_of_nonneg_left _ h.rad.le

  have len' : (w.map Fin.succ ++ r).length = r.length+3 := by simp [lw, add_comm]
  let idx : W m := ⟨_, len'.le.trans len⟩
  have le := (norm_le_pi_norm (state m δ u (X.cons (p 0) x) none) idx).trans
    (norm_le_pi_norm _ _)
  change ‖δ^(w.map Fin.succ ++ r).length •
    pds (w.map Fin.succ ++ r) u (X.cons (p 0) x)‖ ≤ A at le
  rwa [len', norm_smul, Real.norm_of_nonneg (pow_nonneg h.pos.le _), pds_append,
    ← pds_slice w (by rw [lw]; exact rv x)] at le

end EnergyProof

/-! ## The stack reflects symbol bounds -/

open Gauge
variable {G : Gauge} {m : ℕ} {L M R : ℋ ℝ} {u f : ℋ (Field ι)} {p : ℋ (X 4)}

lemma to_field (hu : G.Sym m u p (fun _ => L) R) :
    G.Dom (field m L⁻¹ u p) R := by
  refine .pi fun w => ?_
  have b := hu.bound_iso w.val (Nat.cast_le.mpr w.property)
  unfold field
  dominance only [b]

lemma from_field (hL : Ev (1 ≤ L)) (hu : UCAt m u p)
    (h : G.Dom (field m L⁻¹ u p) R) :
    G.Sym m u p (fun _ => L) R := by
  refine .of_iso_cost hu fun w hw _ => ?_
  have b : G.Dom ((L⁻¹)^w.length • pds w u p) R :=
    h.mono_left (Ev.all
      (norm_le_pi_norm (field m L⁻¹ u p) (⟨w, Nat.cast_le.mp hw⟩ : W m)))
  dominance only [hL, b]

lemma state_some (hu : UCAt ⊤ u p) (i : Fin 4) :
    Ev (state m L⁻¹ u p (some i) = field m L⁻¹ (pd i u) p) := by
  have reg : Ev (CAt (m+2) u p) := by simpa using hu (m+2) le_top
  evt [reg]
  funext w
  rw [state, jet_pd]
  refine (pds_field reg w [i] (by simp)).trans ?_
  have len : (([i] ++ w.val).length : ℕ∞) ≤ m+2 := by
    change (↑(w.val.length+1) : ℕ∞) ≤ _
    have := w.property
    enat_omega
  rw [← pds_append, pds_perm List.perm_append_comm (reg.lower len), pds_append]
  rfl

/-- The energy variables exactly measure jet symbol size. -/
lemma state_iff (hL : Ev (1 ≤ L)) (hu : UCAt ⊤ u p) :
    G.Dom (state m L⁻¹ u p) R ↔
      G.Sym m u p (fun _ => L) R ∧ ∀ i, G.Sym m (pd i u) p (fun _ => L) R := by
  constructor
  · intro h
    have row i : G.Dom (state m L⁻¹ u p i) R :=
      h.mono_left (Ev.all (norm_le_pi_norm _ _))
    exact ⟨from_field hL (hu.lower le_top) (row none),
      fun i => from_field hL (hu.pd i le_top) ((row _).congr (state_some hu i))⟩
  · rintro ⟨h, dh⟩
    refine .pi ?_
    rintro (_ | i)
    · exact to_field h
    · exact (to_field (dh i)).congr ((state_some hu i).mono Eq.symm)

/-! ## Frozen operator -/

def H (u : Field ι) (p : X 4) (i : Fin 3) (j : Fin 4) := pds [i.succ, j] u p

def residual (a : WP) (u : Field ι) (p : X 4) := pds [0, 0] u p - a.acc u p

section
variable {u : Field ι} {p : X 4} {δ : ℝ}

lemma regH {k : ℕ∞} (hu : CAt (k+2) u p) : CAt k (H u) p :=
  CAt.pi_iff.mpr fun _ => CAt.pi_iff.mpr fun _ => hu.pds _ (by simp)

lemma commute (a : WP) (w : Word) (hu : CAt (w.length+2) u p) :
    pds w (residual a u) p = residual a (pds w u) p := by
  have e (i j) : pds w (pds [i, j] u) p = pds [i, j] (pds w u) p := by
    rw [← pds_append, pds_perm List.perm_append_comm (hu.lower (by simp)), pds_append]
  have r := regH hu
  have h : pds w (H u) p = H (pds w u) p := by
    funext i j
    rw [← pds_apply w r i, ← pds_apply w (CAt.pi_iff.mp r i) j]
    exact e _ _
  let T := Cauchy.principal (ι → ℂ) a
  rw [show residual a u = fun y => pds [0, 0] u y - T (H u y) from rfl,
    pds_sub w (hu.pds _ (by simp)) (r.clm T),
    pds_clm T w r, h, e]
  rfl

lemma source_norm (a : LinearEq ι) (hu : CAt (m+2) u p) :
    ‖source a m δ u p‖ = ‖field m δ (residual (a p).p u) p‖ := by
  rw [source, norm_error_time]
  congr 1
  funext w
  have acc : (a.prin p).acc (field m δ u) p w =
      δ^w.val.length • (a.prin p).acc (pds w.val u) p :=
    ((a.prin p).acc_clm (.proj w) (reg_field hu)).symm.trans
      ((a.prin p).acc_smul (δ^w.val.length) (reg hu w))
  rw [Pi.sub_apply, pds_field hu w _ (by simp), acc, ← smul_sub, field,
    commute _ w.val (hu.lower (by have := w.property; enat_omega))]
  rfl

end

/-- Ordinary bilinear symbol lemma with one fewer derivative bound
on the second factor, if the first factor vanishes.
As in `Gauge.Sym.bilinear`, checking the extra split separately. -/
lemma bilinear_vanish {E F Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : E →L[ℝ] F →L[ℝ] Z)
    {x : ℋ (X 4 → E)} {y : ℋ (X 4 → F)}
    (hx : G.Sym m x p (fun _ => L) M) (vz : Ev (x p = 0))
    (hy : G.Sym (m-1 : ℕ) y p (fun _ => L) R) (r : UCAt m y p) :
    G.Sym m (fun z => T (x z) (y z)) p (fun _ => L) (M*R) := by
  refine .of_iso_cost (hx.uc.bilinear r T) fun w hw _ => ?_
  refine Dom.congr ?_ (((hx.uc _ hw).and (r _ hw)).mono fun h =>
    (pds_bilinear T w h.1 h.2).symm)
  refine Dom.list_sum _ ?_
  rintro ⟨v, z⟩ h
  by_cases hv : v = []
  · subst v
    exact Dom.zero.congr (vz.mono fun he => by simp [he])
  have len : v.length + z.length = w.length := by simpa using (splits_perm h).length_eq
  have pv := List.length_pos_iff.mpr hv
  have zcost := hy.bound_iso z (by enat_omega)
  refine ((hx.bound_iso v (by enat_omega)).bilinear zcost T).congr_right ?_
  evt []
  rw [← len, pow_add]
  exact mul_mul_mul_comm ..

variable {a : ℋ (LinearEq ι)}

/-- Principal commutator estimate by freezing. The first derivative on
a principal coefficient is free, so the varying part of that coefficient
costs M/L (as a symbol based at p). This pays for the spatial derivative
of the jet; potential overrun of available derivatives in the product
doesn't occur since that varying part vanishes at p. -/
lemma frozen (hm : 1 ≤ m) (hL : Ev (1 ≤ L))
    (hu : UCAt ⊤ u p)
    (stack : G.Dom (state m L⁻¹ u p) R)
    (low : G.Sym m a p (fun _ => L) M)
    (top : G.Drift m a.prin p (fun _ => L) (M/L))
    (force : G.Sym m f p (fun _ => L) (M*R))
    (eqn : Ev (p ∈ closure (interior {z | (a z).acc u z + f z = pds [0, 0] u z}))) :
    G.Dom (source a m L⁻¹ u p) (M*R) := by
  obtain ⟨v, d⟩ := (state_iff hL hu).mp stack
  have j : G.Sym m (jet u (pd 0 u)) p (fun _ => L) R := by
    refine .pi ?_
    rintro (_ | i)
    · exact v
    · simp only [jet_pd]; exact d i
  have Hess : G.Sym (m-1 : ℕ) (H u) p (fun _ => L) (R*L) :=
    .pi fun _ => .pi fun _ => (d _).pd _ (by enat_omega)
  have rh : UCAt m (H u) p :=
    .pi fun _ => .pi fun _ => hu.pds _ le_top
  have high := (bilinear_vanish (Cauchy.principal (ι → ℂ))
    ((top.sub (.const (a.prin p))).sym (by simp only [sub_self]; exact .zero))
    (Ev.all (sub_self _)) Hess rh).mono
    (show G.Dom ((M/L)*(R*L)) (M*R) by dominance only [hL])
  have lo := low.snd.bilinear j (Cauchy.lower ℂ ι)
  have accel := (UCAt.const (a.prin p)).bilinear rh (Cauchy.principal _)
  have reg : UCAt m (residual (a.prin p) u) p := by
    intro n hn
    have d2 : UCAt m (pds [0, 0] u) p := hu.pds _ le_top
    evt [d2 n hn, accel n hn] with e g
    exact e.sub g
  refine (to_field (((high.add lo).add force).via_thick reg eqn ?_)).mono_left ?_
  · evt []
    refine Eventually.of_forall fun z hz => ?_
    rw [map_sub, sub_apply, residual, ← hz, sub_add_eq_add_sub, sub_add_eq_add_sub]
    rfl
  · have rp : Ev (CAt (m+2) u p) := by simpa using hu (m+2) le_top
    exact rp.mono fun h => (source_norm _ h).le

/-! ## Tuning the energy estimate -/

/-- Solution with symbol bounds on data. The low-order cost `M` on
the coefficients also suffices for their symbols (at appropriate cost
scale); its powers are negligible on the scale of exponents. -/
structure Tuned (K : Scale) (m : ℕ) (b : ℋ Box) (M L R : ℋ ℝ) (a : ℋ (LinearEq ι))
    (t : ℋ ℝ) (g : ℋ (Data ι)) (f u : ℋ (Field ι)) (order : ℕ∞) : Prop where
  many : 1 ≤ m
  good : Ev (Good b M a order)
  small : ∀ c : ℝ, 0 < c → Ev (b.dt * M ^ (1000 : ℕ) < c)
  tame : K.Bd 0 M
  large : Ev (1 ≤ L)
  pos : Ev (0 < R)
  start : Ev (t ∈ b.I)
  init : Ev (traces u t = g)
  tight : Ev (Tight b (9 * b.r / 10) u)
  eqn : Ev (EqOn (P a u) f b.zone)
  reg (y : ℋ (X 4)) : Ev (y ∈ b.slab) → UCAt ⊤ u y
  data (x : ℋ (X 3)) : K.g.Sym (m+1 : ℕ) g x (fun _ => L) R
  force (y : ℋ (X 4)) : Ev (y ∈ b.zone) → ordinary.Sym m f y (fun _ => L) R
  coeff (y : ℋ (X 4)) : Ev (y ∈ b.zone) → ordinary.Sym m a y (fun _ => L) M
  high (y : ℋ (X 4)) : Ev (y ∈ b.zone) → ordinary.Drift m a.prin y (fun _ => L) (M/L)

variable {K : Scale} {b : ℋ Box} {t : ℋ ℝ} {g : ℋ (Data ι)} {order : ℕ∞}

namespace Tuned

variable (h : Tuned K m b M L R a t g f u order)
include h

lemma big : Ev (1 ≤ M) := h.good.mono fun e => le_trans (by norm_num) e.big

lemma thick (hp : Ev (p ∈ b.slab)) (hx : Ev (dist p.tail b.x < b.r)) :
    Ev (p ∈ closure (interior {z | (a z).acc u z + f z = pds [0, 0] u z})) := by
  evt [hp, hx, h.good, h.eqn] with hp hx g e
  apply thick_nhds (Box.dense g.len hp)
  filter_upwards [(X.continuous_tail.dist continuous_const).continuousAt.eventually
    (ge_mem_nhds hx)] with z hz hs
  exact (eq_add_of_sub_eq' (e (show z ∈ b.zone from ⟨hs, hz⟩))).symm

/-- Restore initial spacetime derivatives using the equation. -/
lemma initial (x : ℋ (X 3)) (hx : Ev (dist x b.x < b.r)) :
    K.g.Dom (state m L⁻¹ u (X.cons t x)) (R*L) := by
  let y : ℋ (X 4) := X.cons t x
  have hu := h.reg y h.start
  have hy : Ev (y ∈ b.zone) := by
    evt [h.start, hx] with ht hx
    exact (Box.cons_zone _).mpr ⟨ht, hx.le⟩
  have d : K.g.Sym (m+1 : ℕ) (traces u (y 0)) y.tail (fun _ => L) R :=
    (h.data y.tail).congr
      (h.init.mono fun e => Eventually.of_forall (congrFun e))
  have up : K.g.Dom R (R*L) := by dominance only [h.large]
  have jet : K.g.Sym (m+1 : ℕ) u y (fun _ => L) R :=
    TimeMask.linear_reach
      (TimeMask.start (hu.lower le_top) d.fst fun _ =>
        (d.snd.lower (by enat_omega)).mono up)
      (h.thick (p := y) h.start (by simpa [y] using hx))
      (((h.coeff y hy).of_ordinary.lower (by enat_omega)).mono (by dominance only [h.tame]))
      ((h.force y hy).of_ordinary.lower (by enat_omega))
      (by dominance only [h.large])
  exact (state_iff h.large hu).mpr
    ⟨(jet.lower (by enat_omega)).mono up, fun i => jet.pd i (by enat_omega)⟩

lemma bill (hp : Ev (p ∈ b.slab)) (hx : Ev (dist p.tail b.x < b.r)) :
    ordinary.Dom (source a m L⁻¹ u p) (M * (‖state m L⁻¹ u p‖ + R)) := by
  have hy : Ev (p ∈ b.zone) := (hp.and hx).mono fun e => ⟨e.1, e.2.le⟩
  exact frozen h.many h.large (h.reg _ hp) (by dominance only [h.pos])
    (h.coeff _ hy) (h.high _ hy)
    ((h.force _ hy).mono (by dominance only [h.pos, h.big])) (h.thick hp hx)

lemma dt {D : ℋ ℝ} (hd : ordinary.Dom D 1) (ge : Ev (1 ≤ D)) :
    Ev ((D*M)^10 * b.dt ≤ 1) := by
  obtain ⟨c, hc⟩ := hd
  let d := max c 1
  have dp : 1 ≤ d := le_max_right ..
  evt [hc, h.big, h.good, ge, h.small (1 / d^10) (by positivity)] with hc hm g ge sm
  have le : D ≤ d := by unfold d; price only [hc]
  have t : 0 ≤ b.dt := sub_nonneg.mpr g.len.le
  calc
    _ ≤ d^10 * M^(1000 : ℕ) * b.dt := by rw [mul_pow]; gcongr; decide
    _ = d^10 * (b.dt * M^(1000 : ℕ)) := by ac_rfl
    _ ≤ 1 := ((lt_div_iff₀' (by positivity)).mp sm).le

/-- Two uniformizations: initial bound can lose subpowers; the
inflation of `M` in estimating the error must be by an ordinary constant.
Then shortness indeed controls the exponential growth. -/
lemma ready :
    ∃ N S : ℋ ℝ, K.Bd 0 N ∧ K.g.Dom S (R*L) ∧ Ev (Ready m b M N L⁻¹ S a t u order) := by
  obtain ⟨C, hc, ci⟩ := Dom.uniform (p := fun x => dist x b.x < b.r)
    (x := fun x => state m L⁻¹ u (X.cons t x)) (a := fun _ => R*L) h.initial
  obtain ⟨D, hd, df⟩ := Dom.uniform (p := fun p => p ∈ b.slab ∧ dist p.tail b.x < b.r)
    (x := source a m L⁻¹ u) (a := fun p => M * (‖state m L⁻¹ u p‖ + R))
    fun _ e => h.bill (e.mono And.left) (e.mono And.right)
  refine ⟨D*M, C*(R*L), by dominance only [hd, h.tame], by dominance only [hc], ?_⟩
  have reg : Ev (COn (m+2) u b.slab) := Ev.forall_imp.mpr fun p hp => by
    simpa using h.reg p hp (m+2) le_top
  have coeff : Ev (COn 1 a b.zone) := Ev.forall_imp.mpr fun p hp => by
    simpa using (h.coeff p hp).uc 1 (Nat.cast_le.mpr h.many)
  evt [h.good, h.start, h.tight, reg, coeff, h.large, h.pos, ci, df, h.big,
    h.dt hd (df.mono And.left)] with g st ti reg coeff hl hr ci df hm dt
  have up : R ≤ C*(R*L) := by price only [hl, hr, ci.1]
  refine ⟨g, st, ti, reg, coeff, by positivity, hr.trans_le up,
    by price only [df.1, hm], dt, ?_, ?_⟩
  · intro x hx
    simpa only [abs_of_pos (show 0 < R*L by positivity)] using ci.2 x hx
  · intro p hp hx
    price only [df.2 p ⟨hp, hx⟩, up, hr, df.1, hm]

open EnergyProof

lemma bound (w : Word) (len : w.length+3 ≤ m) (hp : Ev (p ∈ b.slab)) :
    K.g.Dom (pds w u p) (R * L^(w.length+4)) := by
  obtain ⟨N, S, hn, hs, ready⟩ := h.ready
  have cheap : K.g.Dom (loss ι m N + vol 3) 1 := by
    unfold loss
    dominance only [hn]
  have e := (ready.and hp).mono (fun c => eval c.1 len c.2)
  dominance only [e, hs, cheap, h.large]

end Tuned

/-! ## Choosing L -/

variable {σ x c ε : ℝ} {n : ℕ}

/-- Enlarge the size budget to cover all needed derivatives at slope σ. -/
lemma enlarge {E : Type} [NormedAddCommGroup E] {v : ℋ E}
    (hσ : 0 ≤ σ) (hx : σ ≤ x) (he : 0 < ε) {j : ℕ} (hj : j ≤ m+1)
    (hv : K.Bd (c + ((j-n : ℕ) : ℝ) * max x 0) v) :
    ordinary.Dom v
      (K.val ^ (c + ((m+1-n : ℕ) : ℝ)*(x-σ) + ε) * (K.val ^ (σ+ε))^j) := by
  have e : c + ((j-n : ℕ) : ℝ) * max x 0 <
      (c + ((m+1-n : ℕ) : ℝ)*(x-σ) + ε) + j * (σ+ε) := by
    rw [max_eq_left (hσ.trans hx)]
    price only [hj, hσ, hx, he]
  dominance only [hv, e]

lemma gain {E : Type} [NormedAddCommGroup E] {v : ℋ E}
    (hσ : 0 ≤ σ) (he : 0 < ε) (hM : Ev (10 ≤ M)) {d j : ℕ} (hj : d < j)
    (hv : K.Bd (0 + ((j-d : ℕ) : ℝ) * max σ 0) v) :
    ordinary.Dom v (M / (K.val ^ (σ+ε))^d * (K.val ^ (σ+ε))^j) := by
  dominance only [hσ, he, hM, hj, hv]

lemma budget_coeff (h : PowerBox K σ b a order) (good : Ev (Good b M a order))
    (hp : Ev (p ∈ b.zone)) (he : 0 < ε) :
    ordinary.Sym m a p (fun _ => K.val ^ (σ+ε)) M := by
  refine .of_iso_cost ((h.band.uc _ hp).lower le_top) fun w _ _ => ?_
  by_cases hw : w = []
  · subst w
    simp only [pds_nil, List.length_nil, pow_zero, mul_one]
    exact Dom.of_le ((good.and hp).mono fun e => (e.1.low _ e.2).trans (le_abs_self _))
  simpa only [pow_zero, div_one] using!
    gain h.nonneg he (good.mono Good.big) (List.length_pos_iff.mpr hw)
      ((h.band.jet w).of_val p hp)

lemma budget_high (h : PowerBox K σ b a order) (good : Ev (Good b M a order))
    (hp : Ev (p ∈ b.zone)) (he : 0 < ε) :
    ordinary.Drift m a.prin p (fun _ => K.val ^ (σ+ε)) (M / K.val ^ (σ+ε)) := by
  refine ⟨((h.principal.uc _ hp).lower le_top), fun w hw _ _ => ?_⟩
  simp only [List.map_const', List.prod_replicate]
  by_cases len : 1 < w.length
  · simpa only [pow_one] using!
      gain h.nonneg he (good.mono Good.big) len ((h.principal.jet w).of_val p hp)
  have one : w.length = 1 := by have := List.length_pos_iff.mpr hw; omega
  obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp one
  apply Dom.of_le
  evt [good, hp]
  rw [List.length_singleton, pow_one, div_mul_cancel₀ _ (Real.rpow_pos_of_pos K.pos _).ne']
  exact (good.lip _ hp i).trans (le_abs_self _)

public theorem raw (h : PowerBox K σ b a order)
    (hx : σ ≤ x)
    (ht : Ev (t ∈ b.I))
    (hs : ∀ p : ℋ (X 4), Ev (p ∈ b.slab) → UCAt ⊤ u p)
    (tight : Ev (Tight b (9 * b.r / 10) u))
    (hd : Ev (traces u t = g))
    (he : Ev (EqOn (P a u) f b.zone))
    (hg : (View.all K (X 3)).Band n x c g)
    (hf : (View.of K b.zone).Band n x c f) :
    (View.of K b.slab).Band n x (c + n * σ + 10 * x) u := by
  have nn := h.nonneg
  have nx := nn.trans hx
  obtain ⟨M, hM, sm, good⟩ := h.short
  refine .intro hs fun r => View.bd_of.mpr (fun p hp => ?_)
  rw [max_eq_left nx]
  refine .close fun top ht' => ?_
  let m := r.length+3
  let q := c + ((m+1-n : ℕ) : ℝ)*(x-σ)
  have gap : q + (r.length+4 : ℕ) * σ < top := by
    unfold q m
    price only [ht', nn, hx]
  obtain ⟨ε, ep, small⟩ : ∃ ε : ℝ, 0 < ε ∧
      q+ε + (r.length+4 : ℕ) * (σ+ε) < top := by
    obtain ⟨ε, ep, up⟩ := exists_between (show 0 <
      (top - (q + (r.length+4 : ℕ) * σ)) / (↑(r.length+4 : ℕ) + 1) from
      div_pos (sub_pos.mpr gap) (by positivity))
    exact ⟨ε, ep, by price only [up]⟩

  have ready : Tuned K m b M (K.val^(σ+ε)) (K.val^(q+ε)) a t g f u order := {
    many := by unfold m; omega
    good := good
    small := sm
    tame := hM
    large := Ev.all (Real.one_le_rpow K.one_lt.le (by positivity))
    pos := Ev.all (Real.rpow_pos_of_pos K.pos _)
    start := ht
    init := hd
    tight := tight
    eqn := he
    reg := hs
    data y := .of_iso_cost ((hg.uc y trivial).lower le_top) fun w hw _ =>
      (enlarge nn hx ep (Nat.cast_le.mp hw) ((hg.jet w).all_val y)).of_ordinary
    force y hy := .of_iso_cost ((hf.uc y hy).lower le_top) fun w hw _ =>
      enlarge nn hx ep ((Nat.cast_le.mp hw).trans m.le_succ) ((hf.jet w).of_val y hy)
    coeff _ hy := budget_coeff h good hy ep
    high _ hy := budget_high h good hy ep
  }
  dominance only [ready.bound r le_rfl hp, small]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ShortWave.PowerProof
