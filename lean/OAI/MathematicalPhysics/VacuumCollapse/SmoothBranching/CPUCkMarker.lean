module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Annual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeBuilt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeCalendarAlive
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkStyle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkSignals

/-!
# Mark copies

We need all gates on every echo, regardless of schedule. See Ck2.
`Stamp` indicates a copy in the year halo, where we know mark locations
and cutoff radii have the intended properties.

`spot` aggregates fields indexed by copies, gluing with an outer position
cutoff. It's linear, returning globally smooth fields (even on bad inputs).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section

noncomputable section

namespace CPU
open Code Ultra Param
open scoped ContDiff

@[expose] def _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Gate.shelf (g : Gate) : Shelf :=
  if g.kind = .write then .write else .logic

/-- The sign on an input arm; `true` for positive. -/
@[expose] def armPol (u : Bool) (j : Fin 4) : Bool :=
  if j < 2 then u else !u

@[expose] def Beam.polar (u : Bool) (b : Beam) : Beam :=
  if u then b else b.neg

/-- A high frequency well within the positive clamp. -/
@[expose] def Hot [Scale] (f : Hy Face) (b : Hy Beam) : Prop :=
  hh ^ (-(0.999 : ℝ)) ≲[sub] ‖b.k‖ ∧
  Mic (2 * σ0) f.center b.x ∧
  dirErr b.k f.stamp.k ≲[sub] hh ^ (2 * σ0)

/-- A necessary condition for passing the positive clamp. -/
@[expose] def Matches [Scale] (f : Hy Face) (b : Hy Beam) : Prop :=
  hh ^ (-(0.994 : ℝ)) ≲[sub] ‖b.k‖ ∧
  Mic (0.05 * σ0) f.center b.x ∧
  dirErr b.k f.stamp.k ≲[sub] hh ^ (0.05 * σ0)

/-! ## A linear projection to smooth fields with a given support constraint -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def waits (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set (V 4)) : Submodule ℝ (V 4 → E) where
  carrier := {f | ContDiff ℝ ∞ f ∧ ∀ x ∉ s, f x = 0}
  zero_mem' := ⟨contDiff_const, fun _ _ => rfl⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, fun x hx => by
    rw [Pi.add_apply, hf.2 x hx, hg.2 x hx, add_zero]⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, fun x hx => by
    rw [Pi.smul_apply, hf.2 x hx, smul_zero]⟩

def smoothIn (s : Set (V 4)) : (V 4 → E) →ₗ[ℝ] (V 4 → E) :=
  (waits E s).projection _ (waits E s).exists_isCompl.choose_spec

lemma smoothIn_spec (s : Set (V 4)) (f : V 4 → E) :
    ContDiff ℝ ∞ (smoothIn s f) ∧ ∀ x ∉ s, smoothIn s f x = 0 :=
  ((waits E s).projectionOnto _ (waits E s).exists_isCompl.choose_spec f).property

lemma smoothIn_eq {s : Set (V 4)} {f : V 4 → E} (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x ∉ s, f x = 0) : smoothIn s f = f :=
  Submodule.projection_apply_left (waits E s).exists_isCompl.choose_spec ⟨f, hf, hs⟩

/-! ## Position cutoffs -/

section
variable {h p : ℝ} {o x : V 4}

lemma chi_smooth (h p : ℝ) (o : V 4) : ContDiff ℝ ∞ (chi h p o) :=
  contDiff_prod fun i _ => Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((((contDiff_apply ℝ ℝ i).sub contDiff_const).div_const _).pow _))

lemma chi_one (hp : 0 < h) (hx : ‖x - o‖ ≤ h ^ p) : chi h p o x = 1 := by
  refine Finset.prod_eq_one fun i _ => Real.smoothTransition.one_of_one_le ?_
  suffices ((x i - o i) / h ^ p) ^ 2 ≤ 1 ^ 2 by linarith only [this]
  have pos := Real.rpow_pos_of_pos hp p
  rw [sq_le_sq, abs_one, abs_div, abs_of_pos pos, div_le_one pos]
  exact (norm_le_pi_norm _ i).trans hx

lemma chi_support (hp : 0 < h) (hx : chi h p o x ≠ 0) :
    ‖x - o‖ ≤ 2 * h ^ p := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have pos := Real.rpow_pos_of_pos hp p
  rw [← div_le_iff₀ pos, Real.norm_eq_abs, ← abs_of_pos pos, ← abs_div]
  conv_rhs => rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [← sq_le_sq]
  refine le_of_not_gt fun hh => Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ _) ?_
  apply Real.smoothTransition.zero_of_nonpos
  rw [Pi.sub_apply] at hh
  linarith only [hh]

end

/-! ## Direction estimates -/

lemma dirErr_nonneg (k q : V 4) : 0 ≤ dirErr k q :=
  norm_nonneg _

lemma dirErr_triangle (k p q : V 4) :
    dirErr k q ≤ dirErr k p + dirErr p q :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

lemma dirErr_self (k : V 4) : dirErr k k = 0 := by simp [dirErr]

lemma dirErr_symm (k q : V 4) : dirErr k q = dirErr q k := norm_sub_rev _ _

lemma dirErr_neg_neg (k q : V 4) : dirErr (-k) (-q) = dirErr k q := by
  simp only [dirErr, norm_neg, smul_neg, neg_sub_neg]
  exact norm_sub_rev _ _

lemma dirErr_smul {r : ℝ} (hr : 0 < r) (k q : V 4) :
    dirErr (r • k) q = dirErr k q := by
  rw [dirErr, norm_smul, Real.norm_eq_abs, abs_of_pos hr, smul_smul, mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
  rfl

lemma axisErr_le_dirErr (k q : V 4) : axisErr k q ≤ dirErr k q :=
  min_le_left ..

lemma Beam.polar_k (b : Beam) (u) : (b.polar u).k = if u then b.k else -b.k := by
  cases u <;> rfl

lemma dirErr_le (k q : V 4) : dirErr k q * ‖k‖ ≤ 2 * ‖k - q‖ := by
  have can (k : V 4) : ‖k‖ • ‖k‖⁻¹ • k = k := by
    by_cases hk : k = 0
    · simp [hk]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hk) k
  rw [mul_comm, dirErr, ← Real.norm_of_nonneg (norm_nonneg k), ← norm_smul, smul_sub]
  simp only [Real.norm_of_nonneg (norm_nonneg k), can]
  rw [two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ q _).trans (add_le_add le_rfl ?_)
  have e : q - ‖k‖ • ‖q‖⁻¹ • q = (‖q‖ - ‖k‖) • ‖q‖⁻¹ • q := by rw [sub_smul, can]
  rw [e, norm_smul, Real.norm_eq_abs, abs_sub_comm]
  refine le_trans (mul_le_of_le_one_right (abs_nonneg _) ?_) (abs_norm_sub_norm_le _ _)
  by_cases hq : q = 0
  · simp [hq]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]

/-! ## References to marks on any live cycle -/

open Cal
open Ribbons (mark)
variable [Device] [Built]

structure Stamp [Scale] (g : Hy Gate) (i : Hy ℤ) : Prop where
  mem : Ev (g ∈ layout.gates)
  alive : AliveCycle i

structure StampOn [Scale] (s : Shelf) (g : Hy Gate) (i : Hy ℤ) : Prop
    extends Stamp g i where
  shelf : Ev (g.shelf = s)

lemma Stamp.ok [Scale] {g : Hy Gate} {i : Hy ℤ} (h : Stamp g i) : Scale.Ok :=
  h.alive.ok

variable [Ribbons]

/-- Geometry of the marks needed for the cutoff calculus.
See Cj, Ck. Different copies are spatially or temporally
separated; distinct input directions are separated up to sign. -/
class StampOK : Prop where
  inner [Scale] {g : Hy Gate} {i : Hy ℤ} : Stamp g i → Inner (mark g i)
  here [Scale] {g : Hy Gate} {i : Hy ℤ} : Stamp g i → ∀ {t : Hy ℝ}, Mic 0 (mark g i 0) t →
    Ev (cal.cycle t = i)
  apart [Scale] {g g' : Hy Gate} {i i' : Hy ℤ} : Stamp g i → Stamp g' i' →
    Mic 0 (mark g i) (mark g' i') → Ev (g = g' ∧ i = i')
  inCenter [Scale] {g : Hy Gate} {i : Hy ℤ} : Stamp g i → ∀ j : Hy (Fin 4),
    Ev ((inFace g i j).center = mark g i)
  outCenter [Scale] {g : Hy Gate} {i : Hy ℤ} : StampOn .logic g i →
    Ev ((outFace g i).center = mark g i)
  direction [Scale] {g : Hy Gate} {i : Hy ℤ} : Stamp g i →
    ∀ {j j' : Fin 4} {v v' : Bool},
      dirErr ((inFace g i j).stamp.polar v).k ((inFace g i j').stamp.polar v').k
        ≺[Budget.level YY] 1 → j = j' ∧ v = v'

namespace Stamp
export StampOK (inner here apart inCenter direction)
end Stamp

namespace StampOn
export StampOK (outCenter)
end StampOn

/-! ## Spot assembly -/

variable [Annual]

/-- The outer cutoff at a mark, at exponent `p`. -/
@[expose] def stampCut : Hy (ℝ → Gate → ℤ → V 4 → ℝ) :=
  fun p g i => chi (gateH g i) p (mark g i)

@[expose] def spotPiece [UIdx] (p : ℝ) (g : Gate) (i : ℤ) :
    (V 4 → E) →ₗ[ℝ] (V 4 → E) :=
  let cut := stampCut p g i
  let s := {x : V 4 | cal.cycle (x 0) = i ∧ cut x ≠ 0}
  (smoothIn s).comp
    ({ toFun := fun f x => cut x • f x
       map_add' := fun _ _ => funext fun _ => smul_add ..
       map_smul' := fun _ _ => funext fun _ => by
         simp only [Pi.smul_apply, RingHom.id_apply]
         exact smul_comm .. }
      : (V 4 → E) →ₗ[ℝ] (V 4 → E))

/-- Point-source spot assembly. Globally smooth and exactly linear.
On valid copies with locally smooth input the projection `smoothIn`
is a no-op: we just get the natural cutoff. -/
@[expose] def spot : Hy (ℝ → (Gate → ℤ → V 4 → E) → V 4 → E) :=
  fun p f x =>
    let i := cal.cycle (x 0)
    ∑ g ∈ layout.gates, spotPiece p g i (f g i) x

section
variable [UIdx] (p : ℝ) (g : Gate) (i : ℤ) (f : V 4 → E)
omit [Built]

lemma spotPiece_smooth : ContDiff ℝ ∞ (spotPiece p g i f) :=
  (smoothIn_spec _ _).1

lemma spotPiece_active {x : V 4} (hx : spotPiece p g i f x ≠ 0) :
    cal.cycle (x 0) = i ∧ stampCut p g i x ≠ 0 := by
  by_contra h
  exact hx ((smoothIn_spec _ _).2 x h)

/-- A sufficient condition for the smoothness/global-support projector
to be a no-op. -/
lemma spotPiece_eq (hp : 0 < gateH g i)
    (hs : ∀ x : V 4, ‖x - mark g i‖ ≤ 2 * gateH g i ^ p →
      cal.cycle (x 0) = i ∧ ContDiffAt ℝ ∞ f x) :
    spotPiece p g i f = fun x => stampCut p g i x • f x := by
  let r := 2 * gateH g i ^ p
  have active (x : V 4) (hne : stampCut p g i x ≠ 0) : ‖x - mark g i‖ ≤ r :=
    chi_support hp hne
  apply smoothIn_eq
  · rw [contDiff_iff_contDiffAt]
    intro x
    rcases le_or_gt ‖x - mark g i‖ r with h | h
    · exact (chi_smooth ..).contDiffAt.smul (hs x h).2
    refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    have c : ContinuousAt (fun y => ‖y - mark g i‖) x :=
      (continuousAt_id.sub continuousAt_const).norm
    filter_upwards [c.eventually (lt_mem_nhds h)] with y hy
    have z : stampCut p g i y = 0 := not_ne_iff.mp fun e => hy.not_ge (active y e)
    change stampCut p g i y • f y = 0
    rw [z, zero_smul]
  · intro x hx
    have z : stampCut p g i x = 0 := not_ne_iff.mp fun e =>
      hx ⟨(hs x (active x e)).1, e⟩
    change stampCut p g i x • f x = 0
    rw [z, zero_smul]

end

variable [UIdx] (p : ℝ)

lemma spot_add (f g : Gate → ℤ → V 4 → E) :
    spot p (f + g) = spot p f + spot p g := by
  funext x
  simp only [spot, Pi.add_apply, map_add, Finset.sum_add_distrib]

lemma spot_smul (a : ℝ) (f : Gate → ℤ → V 4 → E) :
    spot p (a • f) = a • spot p f := by
  funext x
  simp only [spot, Pi.smul_apply, map_smul, Finset.smul_sum]

lemma spot_zero : spot p 0 = (0 : V 4 → E) := by
  funext x
  simp [spot]

open Finset
lemma spot_smooth (f : Gate → ℤ → V 4 → E) :
    ContDiff ℝ ∞ (spot p f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let I := Icc (cal.cycle (x 0 - 1)) (cal.cycle (x 0 + 1))
  let F (y : V 4) :=
    ∑ g ∈ layout.gates, ∑ i ∈ I, spotPiece p g i (f g i) y
  have hF : ContDiff ℝ ∞ F :=
    ContDiff.sum fun _ _ => ContDiff.sum fun _ _ => spotPiece_smooth ..
  apply hF.contDiffAt.congr_of_eventuallyEq
  have c : ContinuousAt (fun x : V 4 => x 0) x := (continuous_apply _).continuousAt
  filter_upwards [c.eventually (Icc_mem_nhds (sub_lt_self _ one_pos)
    (lt_add_of_pos_right _ one_pos))] with y hy
  have mem : cal.cycle (y 0) ∈ I :=
    mem_Icc.mpr ⟨cal.cycle_monotone hy.1, cal.cycle_monotone hy.2⟩
  symm
  refine sum_congr rfl fun g _ => sum_eq_single_of_mem _ mem (fun i _ n => ?_)
  exact not_ne_iff.mp fun e => n (spotPiece_active _ _ _ _ e).1.symm

end CPU

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
