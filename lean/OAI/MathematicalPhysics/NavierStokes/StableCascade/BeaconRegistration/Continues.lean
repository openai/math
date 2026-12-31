module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.BeaconRegistration.Propagation
public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
public import OAI.Analysis.Harmonic.SolidHarmonic.Gauge
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.Analysis.Harmonic.SolidHarmonic.HarmProof.Bounds
import OAI.Analysis.Harmonic.SolidHarmonic.Sampling
import OAI.Analysis.VectorCalculus.DifferentialOperators
import OAI.Analysis.AsymptoticField.VectorRepresentatives
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
import OAI.MathematicalPhysics.NavierStokes.StableCascade.RotatingShear.WeakCalc
import OAI.Analysis.NormEstimates.Triangle
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LineDeriv.Basic


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace StableCascade.BeaconRegistration

open Analysis.AsymptoticField VJet RotatingShear Filter Metric Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastNormed FastVector FastRealJet FastCol FastVJet

namespace Continuation

section StencilReal

/-! ## The short Taylor map separating regular and exterior jets

In the CF continuation argument of Paper IV, we have truncated harmonic
expansions of both signs up to mode `d`. We can read them off from the Taylor
polynomial at the aperture, needing degree only linear in `d`.

Proof over ℝ (we will transfer the resulting finite linear algebra).
If the Taylor data through degree `3(d+1)` are zero, apply the Euler operator
to distinguish the modes of the scalar potential: they have distinct nonzero
homogeneities, so each must vanish through at least degree `d+1`.
That kills them: multiply the exterior ones by suitable powers of radius
to get homogeneous polynomials.

We work specifically at our center `center` (= axis vector #2);
this makes the Euler operator particularly simple to use via its effect
on partials there.
-/

abbrev center : R3 := unitVec 2

theorem center_ne : center ≠ 0 := norm_ne_zero_iff.mp (by simp [center])

abbrev Slots := List (Fin 3)

/-- Euler equation for the Taylor coefficients about the aperture center. -/
theorem euler {f : R3 → ℝ} {k : ℤ} (hf : ContDiffAt ℝ ω f center)
    (hom : ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = t ^ k * f x) (is : Slots) :
    iteratedPartialDeriv (2 :: is) f center =
      (k - (is.length : ℝ)) * iteratedPartialDeriv is f center := by
  have h := HarmProof.euler_homog (k - is.length)
    ((contDiffAt_iteratedPartialDeriv hf is le_top).differentiableAt one_ne_zero) (fun t ht => by
      rw [zpow_sub₀ ht.ne', zpow_natCast, smul_eq_mul, div_mul_eq_mul_div,
        eq_div_iff (by positivity), mul_comm, ← smul_eq_mul, ← iteratedPartialDeriv_comp_smul,
        funext (hom t ht)]
      exact iteratedPartialDeriv_const_smul is (t ^ k) f center)
  simpa [iteratedPartialDeriv_cons, partialDeriv, center] using h

/-- Vandermonde in Euler form. If radial derivatives can be taken up to
`card ι` times, and every *non-empty* derivative of the sum encountered is
zero, then we can isolate this coefficient in each mode separately.
The empty slot is covered as well (all degrees are nonzero). -/
theorem separate {ι : Type} [Fintype ι] (c : ι → Slots → ℝ) (k : ι → ℝ)
    (recurrence : ∀ i is, c i (2 :: is) = (k i - (is.length : ℝ)) * c i is)
    (inj : Function.Injective k) (nz : ∀ i, k i ≠ 0)
    {N : ℕ} (zero : ∀ is : Slots, is ≠ [] → is.length ≤ N → ∑ i, c i is = 0)
    (i : ι) (is : Slots) (h : is.length + Fintype.card ι ≤ N) :
    c i is = 0 := by
  -- Take moments in the Euler degree.
  have sep (n : ℕ) (l : Slots) (ne : n = 0 → l ≠ []) (len : l.length + n ≤ N) :
      ∑ j, c j l * k j ^ n = 0 := by
    induction n generalizing l with
    | zero => simpa using zero l (ne rfl) (by simpa using len)
    | succ n ih =>
      calc
        _ = (∑ j, c j (2 :: l) * k j ^ n) + l.length * (∑ j, c j l * k j ^ n) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [recurrence, pow_succ]
          ring
        _ = 0 := by
          rw [ih _ (by simp) (by simp; omega), zero_add]
          rcases eq_or_ne l [] with rfl | hl
          · simp
          rw [ih _ (fun _ => hl) (by omega), mul_zero]
  let e := (Fintype.equivFin ι).symm
  have t : (fun j => c (e j) is * k (e j)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (inj.comp e.injective)
    intro n
    simp_rw [Function.comp_apply, mul_assoc, ← pow_succ']
    exact (e.sum_comp (fun j => c j is * k j ^ (n.val + 1))).trans
      (sep _ _ (by simp) (by omega))
  simpa [nz] using congrFun t (e.symm i)

variable {d : ℕ}

abbrev Mode (d) := Fin (d + 1) ⊕ Fin (d + 1)
abbrev Score (d) := VJet d × VJet d

/-- Potential mode, regular or exterior according to the sign of `degree`. -/
def note (j : Score d) : Mode d → (R3 → ℝ)
  | .inl i => (j.1 i).eval
  | .inr i => (j.2 i).outer

def degree : Mode d → ℤ
  | .inl i => (i.1 + 1 : ℕ)
  | .inr i => -((i.1 + 2 : ℕ) : ℤ)

theorem distinct : Function.Injective (degree (d := d)) := by
  rintro (i | i) (j | j) <;> simp [degree] <;> omega

theorem distinct_zero (i : Mode d) : degree i ≠ 0 := by
  cases i <;> simp [degree] <;> omega

theorem homogeneous (j : Score d) (i : Mode d) (t : ℝ) (ht : 0 < t) (x) :
    note j i (t • x) = t ^ (degree i) * note j i x := by
  cases i with
  | inl i => rw [degree, note, Solid.eval_smul, zpow_natCast]
  | inr i => rw [degree, note, Solid.outer_smul _ ht, zpow_neg, zpow_natCast, inv_pow]

def velocity (j : Score d) (x : R3) : R3 :=
  j.1.eval x + j.2.outer x

variable [HarmTheory]

theorem harmonic (j : Score d) (i : Mode d) : IsHarmonicAt (note j i) center :=
  match i with
  | .inl _ => Solid.harm_eval ..
  | .inr _ => Solid.harm_outer _ center_ne

theorem pot (j : Score d) {x} (hx : x ≠ 0) : IsPotentialAt (velocity j) x :=
  (pot_eval _ _).add (pot_outer _ hx)

/-- Non-constant Taylor coefficients of scalar modes sum to velocity
coefficients. -/
theorem pds_velocity (j : Score d) (l : Fin 3) (is : Slots) :
    ∑ i, iteratedPartialDeriv (is ++ [l]) (note j i) center =
      (iteratedPartialDeriv is (velocity j) center) l := by
  have eqn : partialDeriv l (fun x => ∑ i, note j i x) =ᶠ[𝓝 center] fun x => velocity j x l := by
    simp_rw [Fintype.sum_sum_type, note, ← potential_eq_sum, ← outerPotential_eq_sum]
    filter_upwards [eventually_ne_nhds center_ne] with x hx
    rw [partialDeriv_add l
        ((harm_potential _ _).cd2.differentiableAt (by simp))
        ((harm_outerPotential _ hx).cd2.differentiableAt (by simp)),
      ← grad_apply, ← grad_apply, grad_potential, grad_outerPotential _ hx]
    rfl
  rw [← iteratedPartialDeriv_sum _ (fun i _ => (harmonic j i).contDiffAt),
    iteratedPartialDeriv_append, iteratedPartialDeriv_cons, iteratedPartialDeriv_nil,
    (eventuallyEq_iteratedPartialDeriv eqn is).self_of_nhds,
      iteratedPartialDeriv_val is (pot j center_ne).contDiffAt]

theorem separated (j : Score d) {n} (hn : 3 * (d + 1) ≤ n)
    (h : taylor n (velocity j) center = 0) (i : Mode d) (is : Slots) (hi : is.length ≤ d + 1) :
    iteratedPartialDeriv is (note j i) center = 0 := by
  apply separate (fun m s => iteratedPartialDeriv s (note j m) center) (fun m => (degree m : ℝ))
    (fun m => euler (harmonic j m).contDiffAt (homogeneous j m))
    (Int.cast_injective.comp distinct) (fun m => Int.cast_ne_zero.mpr (distinct_zero m))
    (N := n)
  · intro s
    induction s using List.reverseRecOn with
    | nil => simp
    | append_singleton s l _ =>
      intro _ hs
      simp at hs
      rw [pds_velocity, iteratedPartialDeriv_eq_iteratedFDeriv _ (pot j center_ne).contDiffAt,
        ← deriv_taylor n (pot j center_ne) (by omega), h]
      rw [show VJet.eval (d := n) 0 = 0 from funext fun x => map_zero (evalL x)]
      simp
  · simp [Mode]; omega

theorem regular_zero {k} (m : Solid k)
    (h : ∀ is : Slots, is.length ≤ k → iteratedPartialDeriv is m.eval center = 0) : m = 0 := by
  have b := norm_iteratedFDeriv_le_sum_iteratedPartialDeriv k (m.harm_eval center).contDiffAt
  rw [Finset.sum_eq_zero (fun is hi => by rw [h is (mem_pdLists.mp hi).le, norm_zero]),
    norm_le_zero_iff, m.deriv_eval] at b
  exact Solid.ext ((smul_eq_zero.mp b).resolve_left (by positivity))

theorem exterior_zero {k} (m : Solid k)
    (h : ∀ is : Slots, is.length ≤ k → iteratedPartialDeriv is m.outer center = 0) : m = 0 := by
  have e : m.eval =ᶠ[𝓝 center] fun x => ‖x‖ ^ (2 * k + 1) * m.outer x := by
    filter_upwards [eventually_ne_nhds center_ne] with x hx
    rw [Solid.outer_eq, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))]
  refine regular_zero m fun is hi => ?_
  have reg : ContDiffAt ℝ is.length (fun x : R3 => ‖x‖ ^ (2 * k + 1)) center :=
    (contDiffAt_id.norm ℝ center_ne).pow _
  rw [(eventuallyEq_iteratedPartialDeriv e is).self_of_nhds,
    iteratedPartialDeriv_mul is reg (m.harm_outer center_ne).contDiffAt]
  exact Finset.sum_eq_zero fun b _ => by
    rw [h _ ((pdRight_sublist is b).length_le.trans hi), mul_zero]

theorem silent (j : Score d) {n} (hn : 3 * (d + 1) ≤ n)
    (h : taylor n (velocity j) center = 0) : j = 0 := by
  apply Prod.ext
  · funext i
    exact regular_zero _ (fun is _ => separated j hn h (.inl i) is (by omega))
  · funext i
    exact exterior_zero _ (fun is _ => separated j hn h (.inr i) is (by omega))

/-- Aperture stencil: reading the two jets by a Taylor polynomial. -/
def stencil (d n : ℕ) : Score d →L[ℝ] VJet n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun j => taylor n (velocity j) center
      map_add' := fun j k => by
        have e : velocity (j + k) = velocity j + velocity k := by
          funext x
          simp only [velocity, VJet.eval, VJet.outer, Prod.fst_add, Prod.snd_add,
            Pi.add_apply, map_add]
          abel
        funext i
        simp only [taylor, e, iteratedFDeriv_add_apply
          (pot j center_ne).contDiffAt (pot k center_ne).contDiffAt, Pi.add_apply, map_add]
      map_smul' := fun a j => by
        have e : velocity (a • j) = a • velocity j := by
          funext x
          simp [velocity, VJet.eval, VJet.outer, smul_add]
        funext i
        simp [taylor, e, iteratedFDeriv_const_smul_apply (pot j center_ne).contDiffAt] }

theorem stencil_eq (j : Score d) (n : ℕ) :
    stencil d n j = taylor n (velocity j) center := rfl

theorem stencil_cut (j : Score d) {n N : ℕ} (h : n ≤ N) :
    cut n (stencil d N j) = stencil d n j := by
  funext i
  rw [cut_apply, dite_eq_left (by omega)]
  rfl

omit [HarmTheory] in
theorem away {x : R3} (h : x ∈ closedBall center (1 / 2)) : x ≠ 0 := by
  rintro rfl
  norm_num at h

theorem velocity_bound (d : ℕ) :
    ∃ C, ∀ j : Score d, ∀ x ∈ ball center (1 / 2), ‖velocity j x‖ ≤ C * ‖j‖ := by
  let f (x : R3) := ‖evalL (d := d) x‖ + ‖outerL (d := d) x‖
  have h : ContinuousOn f (closedBall center (1 / 2)) := fun x hx =>
    (((contDiff_evalL d).continuous.continuousAt.norm).add
      (contDiffAt_outerL d (away hx)).continuousAt.norm).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn h
  refine ⟨C, fun j x hx => (norm_add_le ..).trans ?_⟩
  have bound : f x ≤ C := (le_abs_self _).trans (hC x (ball_subset_closedBall hx))
  apply le_trans _ (mul_le_mul_of_nonneg_right bound (norm_nonneg j))
  unfold f
  rw [add_mul]
  exact add_le_add ((evalL x).le_opNorm_of_le (le_max_left ..))
    ((outerL x).le_opNorm_of_le (le_max_right ..))

theorem tail (d n : ℕ) :
    ∃ C, ∀ j : Score d, ∀ x : R3, ‖x‖ ≤ 1 / 4 →
      ‖velocity j (center + x) - (stencil d n j).eval x‖ ≤ C * ‖j‖ * ‖x‖ ^ (n + 1) := by
  obtain ⟨C, hC⟩ := velocity_bound d
  obtain ⟨B, _, h⟩ := taylor_tail n
  refine ⟨B * C * 2 ^ (n + 1), fun j x hx => ?_⟩
  rw [stencil_eq]
  by_cases he : x = 0
  · simp [he, eval_taylor_zero_pt]
  have hv : IsPotentialOn (velocity j) (ball center (1 / 2)) :=
    fun _ hy => pot j (away (ball_subset_closedBall hy))
  apply (h (norm_pos_iff.mpr he) (by linarith) hv (hC j) x
    (mem_closedBall_zero_iff.mpr le_rfl)).trans
  rw [div_div_eq_mul_div, div_one, mul_pow]
  exact le_of_eq (by ring)

/-! ### Reading regular jets on a plane

Vanishing on the plane implies vanishing derivatives: tangential
obvious, normal by the div-curl equations.
-/

omit [HarmTheory] in
theorem plane_step {v : R3 → R3} {x : R3}
    (hz : ∀ y : R3, y 1 = 0 → v y = 0)
    (hx : x 1 = 0) (hy : DifferentiableAt ℝ v x)
    (hc : curl v x = 0) (hd : coordDivergence v x = 0) (i : Fin 3) :
    partialDeriv i v x = 0 := by
  have tangent (k : Fin 3) (hk : k ≠ 1) : partialDeriv k v x = 0 := by
    have h : HasDerivAt (fun t : ℝ => v (x + t • unitVec k)) (partialDeriv k v x) 0 := by
      exact hy.hasFDerivAt.hasLineDerivAt (unitVec k)
    rw [show (fun t : ℝ => v (x + t • unitVec k)) = fun _ => 0 from
      funext fun t => hz _ (by simp [hx, unitVec, hk.symm])] at h
    exact h.unique (hasDerivAt_const _ _)
  rcases ne_or_eq i 1 with hi | rfl
  · exact tangent _ hi
  simp [coordDivergence, curl, Fin.sum_univ_succ,
    tangent 0 (by decide), tangent 2 (by decide)] at hd hc
  ext j
  fin_cases j
  · exact hc.2
  · exact hd
  · exact hc.1

theorem plane_zero (j : VJet d)
    (hz : ∀ x : R3, x 1 = 0 → j.eval x = 0) : j = 0 := by
  have vanishes (is : Slots) : ∀ x : R3, x 1 = 0 → iteratedPartialDeriv is j.eval x = 0 := by
    induction is with
    | nil => exact hz
    | cons i is ih =>
      intro x hx
      rw [iteratedPartialDeriv_cons]
      have hp := j.pot_eval x
      apply plane_step ih hx
        ((contDiffAt_iteratedPartialDeriv hp.contDiffAt is le_top).differentiableAt one_ne_zero)
      · rw [← curl_op.iteratedPartialDeriv_comm _ hp.contDiffAt,
          show curl j.eval = 0 from funext fun _ => (j.pot_eval _).curl_zero]
        simp
      · rw [← coordDivergence_op.iteratedPartialDeriv_comm _ hp.contDiffAt,
          show coordDivergence j.eval = 0 from funext fun _ => (j.pot_eval _).coordDivergence_zero]
        simp
  have gone (k : ℕ) : iteratedFDeriv ℝ k j.eval 0 = 0 := by
    rw [← norm_le_zero_iff]
    exact (norm_iteratedFDeriv_le_sum_iteratedPartialDeriv k (j.pot_eval 0).contDiffAt).trans_eq
      (Finset.sum_eq_zero fun is _ => by rw [vanishes is 0 rfl, norm_zero])
  rw [← cut_self j, ← taylor_eval]
  funext i
  simp [taylor, gone]

end StencilReal

section Transfer

/-! ## Transferring the Taylor arguments

Three algebraic tools for the continuation:
the Taylor maps at center (bounds and norm recovery), an observer norm with
plane samples, and the regular jet translation formula via the infinitesimal
generator (for multiplier arguments).
-/

/-- Separating families over ℝ detect sharp norm, in finite
dimension. (The other inequality holds for every member by `cLin_const`.)
Choose a left inverse over ℝ on a finite sample and transfer it. -/
theorem exists_norm_detector [Scale]
    {X E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Model X (fun _ => E)] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [ModelNorm X (fun _ => E)] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [Nonempty ι]
    (L : ι → E →L[ℝ] F) (sep : ∀ x : E, (∀ i, L i x = 0) → x = 0)
    (x : X) (y : ι → Col F)
    (rep : ∀ {v}, Represents v x → ∀ i, Represents (fun n => L i (v n)) (y i)) :
    ∃ i, ‖x‖ ≤ ‖y i‖ := by
  obtain ⟨s, K, hK⟩ := finite_tests L sep
  obtain ⟨x', hx⟩ := exists_represents x
  let z (i : s) := y i
  have hz : Represents (fun n => fun i : s => L i (x' n)) z := fun i => rep hx i
  have d := cLin_const (s → Col F) X K
  have le : ‖x‖ ≤ ‖z‖ :=
    ((d.rep hz).eq_pt hx (fun _ => hK _)) ▸ shrinks_norm d.norm z
  by_contra! h
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact le.not_gt ((pi_norm_lt_iff ((norm_nonneg _).trans_lt (h i))).mpr fun j => h j)

variable [HarmTheory] {d : ℕ}

section Stencil

variable [Scale]

def family (d n : ℕ) : Chord d d →L[𝓡] Note n :=
  cLin _ _ fun _ => stencil d n

theorem represents_family {j' : ℕ → Score d} {j : Chord d d}
    (h : Represents j' j) (n) :
    Represents (fun i => stencil d n (j' i)) (family d n j) :=
  (cLin_const _ _ _).rep h

theorem family_cut [HarmColShift] (j : Chord d d) {n N} (h : n ≤ N) :
    ccut n (family d N j) = family d n j :=
  let hj := represents_reprSeq j
  (represents_ccut n (represents_family hj N)).eq_of_eq (represents_family hj n)
    (.of_forall fun _ => stencil_cut _ h)

theorem family_recover {n} (h : 3 * (d + 1) ≤ n) (j : Chord d d) :
    ‖j‖ ≤ ‖family d n j‖ :=
  (exists_norm_detector (fun _ : Unit => stencil d n)
    (fun x hx => silent x h (hx ())) j (fun _ => family d n j)
    (fun hv _ => represents_family hv n)).choose_spec

theorem family_tail [HarmCol] (j : Chord d d) (n) {x : AsymptoticVector3} (hx : ‖x‖ < 1) :
    ‖play j (asymptoticUnitVec 2 + x) - ceval (family d n j) x‖ ≤ ‖j‖ * ‖x‖ ^ (n + 1) := by
  obtain ⟨C, hC⟩ := tail d n
  obtain ⟨x', hr⟩ := VRep.exists_rep x
  obtain ⟨j', hj⟩ := exists_represents j
  have axis := vrep_unitVec (2 : Fin 3)
  have hne : asymptoticUnitVec 2 + x ≠ 0 := by
    intro e
    rw [add_eq_zero_iff_neg_eq.mp e |>.symm, norm_neg, norm_asymptoticUnitVec] at hx
    exact lt_irrefl _ hx
  have R : VRep (fun i => velocity (j' i) (center + x' i) -
        (stencil d n (j' i)).eval (x' i))
          (play j (asymptoticUnitVec 2 + x) - ceval (family d n j) x) :=
    VRep.sub (VRep.add (represents_ceval hj.fst (axis.add hr))
      (represents_couter hj.snd (axis.add hr) hne)) (represents_ceval (represents_family hj _) hr)
  have small : Ev i, ‖x' i‖ < 1 / 4 := by
    apply hr.rep.cmag.lt (represents_fixed (1 / 4 : ℝ))
    apply col_lt (fixed_pos_iff.mpr (by norm_num)).le
    rwa [norm_fixed (by norm_num), norm_cmag, LinearIsometryEquiv.norm_map]
  have b := R.rep.norm_le_of_ev (((represents_fixed C).mul hj.cmag).mul (hr.rep.cmag.pow (n + 1)))
    (small.mono fun _ h => hC _ _ h.le)
  simp [norm_mul, norm_pow, norm_cmag, -map_sub] at b
  exact b.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) (norm_fixed_le C)) (by positivity))

end Stencil

/-- Evaluate on the fixed plane at full precision. The realizing point
can depend on the given jet, but not on a running time parameter.
-/
theorem observe [Scale] [HarmCol] (j : Note d) :
    ∃ x ∈ plane, ‖j‖ ≤ ‖ceval j x‖ := by
  let Plane := {y : R3 // y 1 = 0}
  have : Nonempty Plane := ⟨⟨0, rfl⟩⟩
  let x (y : Plane) := toVc (fixed y.val)
  have hx y : VRep (fun _ => y.val) (x y) := (represents_fixed _).vc
  obtain ⟨y, h⟩ := exists_norm_detector (fun y : Plane => evalL y.val)
    (fun k hk => plane_zero k fun z hz => hk ⟨z, hz⟩) j
    (fun y => toVc.symm (ceval j (x y)))
    (fun hv y => (represents_ceval hv (hx y)).rep)
  refine ⟨x y, ⟨?_, ?_⟩, by simpa using h⟩
  · simpa [x] using norm_fixed_le y.val
  exact ((hx y).comp 1).eq_pt Represents.zero (fun _ => y.property)

/-! ### Polynomial translation -/

section

variable [HarmGauge]

omit [HarmTheory] in
theorem step (y : R3) (j : VJet d) (x) :
    (gen (0, 0, -y.ofLp) j).eval x = fderiv ℝ j.eval x y := by
  simpa using HarmGauge.generates_gen d 0 0 (-y) j x

theorem iter (y : R3) (j : VJet d) (k : ℕ) (x) :
    ((gen (0, 0, -y.ofLp))^[k] j).eval x =
      iteratedFDeriv ℝ k j.eval x (fun _ => y) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have cd := (pot_eval j x).contDiffAt (n := (k : ℕ∞ω) + 1)
    have hk : (k : ℕ∞ω) < k + 1 := by exact_mod_cast Nat.lt_succ_self k
    rw [Function.iterate_succ_apply', step, funext ih]
    exact ((cd.differentiableAt_iteratedFDeriv hk).iteratedFDeriv_succ_apply_left'
      (m := fun _ => y)).symm

theorem translate (j : VJet d) (x y : R3) :
    j.eval (x + y) = ∑ k ∈ Finset.range (d + 1),
      (k.factorial : ℝ)⁻¹ • ((gen (0, 0, -y.ofLp))^[k] j).eval x := by
  simp_rw [iter]
  exact (taylorApprox_of_high (k := d) (fun _ _ => (pot_eval _ _).contDiffAt)
    (fun z _ => congrFun (high_deriv_eval j (Nat.lt_succ_self d)) z)).symm

theorem ceval_add_sub [Scale] [HarmCol] (j : Note d) (x y) :
    ceval j (x + y) - ceval j x = ∑ k ∈ Finset.range d,
      fixed (((k + 1).factorial : ℝ)⁻¹) • ceval ((cgen (0, 0, -y))^[k + 1] j) x := by
  obtain ⟨j', hj⟩ := exists_represents j
  obtain ⟨x', hx⟩ := VRep.exists_rep x
  obtain ⟨y', hy⟩ := VRep.exists_rep y
  have each (k : ℕ) :
      Represents (fun i => (gen (0, 0, -(y' i).ofLp))^[k] (j' i)) ((cgen (0, 0, -y))^[k] j) := by
    induction k with
    | zero => exact hj
    | succ k ih =>
      simp_rw [Function.iterate_succ_apply']
      exact represents_cgen _ (Represents.zero.prod (Represents.zero.prod (Represents.neg hy))) ih
  have sum (n : ℕ) : VRep (fun i => ∑ k ∈ Finset.range n, (k.factorial : ℝ)⁻¹ •
        ((gen (0, 0, -(y' i).ofLp))^[k] (j' i)).eval (x' i))
      (∑ k ∈ Finset.range n, fixed ((k.factorial : ℝ)⁻¹) • ceval ((cgen (0, 0, -y))^[k] j) x) := by
    apply VRep.iff_represents.mpr
    rw [map_sum]
    exact Represents.sum
      (fun k => (VRep.smul (represents_ceval (each k) hx) (represents_fixed _)).rep) _
  have e := sum (d + 1)
  simp_rw [← translate] at e
  rw [e.eq (represents_ceval hj (hx.add hy)) |>.symm, Finset.sum_range_succ']
  simp

end
end Transfer

variable [Scale] {d e m : ℕ}
variable {W : Window} {A B M : ℝ}

/-! ## Weak continuation -/

section

variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedSpace 𝓡 X] [NormedSpace 𝓡 Y]
  [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀]

theorem via {f g : 𝓡 → X}
    (hf : Weak W f M) (hg : NearlyInternalOn g W.span) (h : ∀ t ∈ W.span, ‖f t - g t‖ ≤ M) :
    Weak W g M := by simpa using hf.sub (.of_bound (hf.ni.sub hg) h)

theorem map [FiniteDimensional 𝓡 X] {f : 𝓡 → X}
    (hf : Weak W f M) (L : X →L[𝓡] Y) (h : ‖L‖ ≤ 1) :
    Weak W (fun t => L (f t)) M :=
  (hf.lin (.of_clm L)).mono (mul_le_of_le_one_left hf.nonneg h)

/-- Lift through a norming family of linear operators. Apply the observer
to the time integral itself. -/
theorem lift [FiniteDimensional 𝓡 X] {f : 𝓡 → X}
    (nf : NearlyInternalOn f W.span)
    (detect : ∀ x : X, ∃ L : X →L[𝓡] Y, ‖x‖ ≤ ‖L x‖ ∧ Weak W (fun t => L (f t)) M) :
    Weak W f M where
  ni := nf
  bound t ht := by
    obtain ⟨L, le, hL⟩ := detect (f t)
    exact (mul_le_mul_of_nonneg_left le (Real.exp_pos _).le).trans (hL.bound t ht)
  test φ hφ := by
    obtain ⟨L, le, hL⟩ := detect (W.pair φ f)
    apply le.trans
    rw [← (Lin.of_clm L).pair_map hφ.ni nf]
    exact hL.test hφ

end

/-! ### Cutting -/

def edit (m n : ℕ) : Chord d e →L[𝓡] Chord m n :=
  (ccut m).prodMap (ccut n)

section

variable [HarmColShift]

theorem edit_norm (d e m n) : ‖edit (d := d) (e := e) m n‖ ≤ 1 := by
  exact opNorm_le_one_iff.mpr fun z =>
    max_le_max (shrinks_norm (norm_ccut_le d m) z.1) (shrinks_norm (norm_ccut_le e n) z.2)

theorem error (z : Note d) (m) {p : 𝓡} (hp : ‖p‖ ≤ 1) :
    ‖cscale p z - ccut d (ccut m (cscale p z))‖ ≤ ‖p‖ ^ (m + 1) * ‖z‖ := by
  rcases le_total d m with h | h
  · rw [ccut_ccut _ (by omega), ccut_self, sub_self, norm_zero]
    positivity
  rw [ccut_cscale, ccut_cscale, ← map_sub]
  apply (norm_cscale_small (e := m) ?_ hp).trans
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply um_sub le_rfl
    exact (shrinks_norm (norm_ccut_le _ _) _).trans (shrinks_norm (norm_ccut_le _ _) z)
  rw [map_sub, ccut_ccut _ (by omega), ccut_self, sub_self]

theorem edit_error (z : Chord d e) (m) {p q : 𝓡} (hp : ‖p‖ ≤ 1) (hq : ‖q⁻¹‖ ≤ 1)
    (hz : ‖z‖ ≤ B) (h₁ : ‖p‖ ^ (m + 1) * B ≤ M) (h₂ : ‖q⁻¹‖ ^ (m + 1) * B ≤ M) :
    ‖scalePair p q z - edit d e (edit m m (scalePair p q z))‖ ≤ M := by
  apply max_le
  · exact (error z.1 m hp).trans (le_trans
      (mul_le_mul_of_nonneg_left (le_trans (le_max_left ..) hz) (by positivity)) h₁)
  change ‖cscaleOut q z.2 - ccut e (ccut m (cscaleOut q z.2))‖ ≤ M
  rw [cscaleOut, smul_apply, map_smul, map_smul, ← smul_sub, norm_smul, norm_pow]
  apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq)).trans
  exact (error z.2 m hq).trans (le_trans
    (mul_le_mul_of_nonneg_left (le_trans (le_max_right ..) hz) (by positivity)) h₂)

theorem restored (z : Chord d e) (m) :
    play (edit d e (edit m m z)) = play (edit m m z) := by
  have h : ceval (ccut d (ccut m z.1)) = ceval (ccut m z.1) := by
    rcases le_total m d with h | h
    · exact ceval_ccut _ h
    · rw [ccut_ccut _ (by omega), ccut_self, ceval_ccut _ h]
  have g : couter (ccut e (ccut m z.2)) = couter (ccut m z.2) := by
    rcases le_total m e with h | h
    · exact couter_ccut _ h
    · rw [ccut_ccut _ (by omega), ccut_self, couter_ccut _ h]
  exact funext fun x => congrArg₂ (· + ·) (congrFun h x) (congrFun g x)

end

variable [HarmCol]

theorem play_sub (z z' : Chord d e) {x} (hx : ‖x‖ = 1) :
    ‖play z x - play z' x‖ ≤ ‖z - z'‖ := by
  rw [play, play, add_sub_add_comm, ← ceval_sub, ← couter_sub]
  exact um_add' (cjet_ceval_unit _ hx.le).norm (cjet_couter_unit _ hx).norm

/-! ### Reading on a moving plane -/

variable {j : 𝓡 → Note d}

theorem eval (hj : Weak W j M) {x} (hx : ‖x‖ ≤ 1) :
    Weak W (fun t => ceval (j t) x) M :=
  map hj (cevalL x) (opNorm_le_one_iff.mpr fun _ => (cjet_ceval_unit _ hx).norm)

theorem fromPlane [HarmTheory] (nj : NearlyInternalOn j W.span)
    (h : ∀ x ∈ plane, Weak W (fun t => ceval (j t) x) M) :
    Weak W j M := by
  refine lift (Y := AsymptoticVector3) nj fun k => ?_
  obtain ⟨x, hx, le⟩ := observe k
  exact ⟨cevalL x, le, h x hx⟩

omit [HarmCol] in
theorem genBil : Bil (fun p : CFrame3 => fun j : Note d => cgen p j) where
  ni := ni_cgen _
  add_left _ _ _ := by rw [map_add, add_apply]
  add_right _ _ _ := map_add ..
  smul_left _ _ _ := by rw [map_smul, smul_apply]
  smul_right _ _ _ := map_smul ..
  bound p j := ((cgen p).le_opNorm j).trans
    (mul_le_mul_of_nonneg_right (shrinks_norm (norm_cgen _) p) (norm_nonneg _))

variable [HarmTheory] [HarmGauge]

theorem evalChange (hj : Weak W j M) {x} (hx : ‖x‖ ≤ 1) {y : 𝓡 → AsymptoticVector3}
    (hy : Band W y A) (hA : A ≤ 1) :
    Weak W (fun t => ceval (j t) (x + y t) - ceval (j t) x) (A * M) := by
  have hp : Band W (fun t => ((0, 0, -y t) : CFrame3)) A :=
    (Band.zero.prod (Band.zero.prod hy.neg)).mono
      (max_le hy.nonneg (max_le hy.nonneg le_rfl))
  have nonneg := mul_nonneg hy.nonneg hj.nonneg
  have each (k : ℕ) :
      Weak W (fun t => (cgen (0, 0, -y t))^[k + 1] (j t)) (A * M) := by
    induction k with
    | zero =>
      simp only [zero_add, Function.iterate_one]
      exact hp.bil_weak hj genBil
    | succ k ih =>
      simp_rw [Function.iterate_succ_apply' _ (k + 1)]
      exact (hp.bil_weak ih genBil).mono (mul_le_of_le_one_left nonneg hA)
  simp_rw [ceval_add_sub]
  exact Weak.sum nonneg fun k _ =>
    ((eval (each k) hx).smul_const _).mono
      (mul_le_of_le_one_left nonneg (norm_fixed_le _))

theorem evalBand (hj : Weak W j M) {y : 𝓡 → AsymptoticVector3}
    (hy : Band W y 1) : Weak W (fun t => ceval (j t) (y t)) M := by
  have h : ‖(0 : AsymptoticVector3)‖ ≤ 1 := by simp
  simpa using (evalChange hj h hy le_rfl).add (eval hj h)

variable [HarmColAlgebra]

theorem moving (nj : NearlyInternalOn j W.span) (hM : 0 ≤ M) (hA : A < 1)
    (R : 𝓡 → AsymptoticMatrix3) (ortho : ∀ t, R t * (R t)ᵀ = 1) (hR : Band W R 1)
    (y : AsymptoticVector3 → 𝓡 → AsymptoticVector3) (hy : ∀ x ∈ plane, Band W (y x) A)
    (h : ∀ x ∈ plane, Weak W (fun t => ceval (j t) (R t *ᵥ (x + y x t))) M) :
    Weak W j M := by
  let k t := crotate (R t)ᵀ (j t)
  have rt (t) : (R t)ᵀᵀ * (R t)ᵀ = 1 := by simpa using ortho t
  have e (t x) : ceval (k t) x = (R t)ᵀ *ᵥ ceval (j t) (R t *ᵥ x) := by
    simpa using ceval_crotate (rt t) (j t) x
  have nk : NearlyInternalOn k W.span := by
    have h := (regular_crotate d).ni.after (hR.transpose.ni.prod nj)
    dsimp only at h
    exact h
  -- Remove jitter by absorption.
  have wk : Weak W k M := by
    refine Weak.price.absorb_max hM hA (Weak.finite nk) fun b _ ih =>
      fromPlane nk fun x hx => ?_
    have at_sample : Weak W (fun t => ceval (k t) (x + y x t)) M := by
      simp_rw [e]
      exact (hR.transpose.mulVec_weak (h x hx)).mono (one_mul _).le
    simpa using at_sample.sub (evalChange ih hx.1 (hy x hx) hA.le)
  -- Go back through rotation.
  apply fromPlane nj
  intro x hx
  have bx : Band W (fun t => (R t)ᵀ *ᵥ x) 1 :=
    (hR.transpose.mulVec ((Band.const x).mono hx.1)).mono (one_mul _).le
  simpa [e, Matrix.mulVec_mulVec, ortho] using hR.mulVec_weak (evalBand wk bx)

variable [HarmColShift]

omit [HarmCol] [HarmColAlgebra] [HarmGauge] in
/-- Undo aperture scaling, paying only for degree `n`. -/
theorem invert {l : 𝓡 → Chord m m} (nl : NearlyInternalOn l W.span)
    {r : 𝓡} (bigger : 1 ≤ ‖r‖⁻¹) {n N} (hn : 3 * (m + 1) ≤ n) (hN : n ≤ N)
    (h : Weak W (fun t => cscale r (family m N (l t))) M) :
    Weak W l (‖r‖⁻¹ ^ n * M) := by
  refine lift nl fun _ => ⟨family m n, family_recover hn _, ?_⟩
  have hne : r ≠ 0 := by rintro rfl; norm_num at bigger
  have hc : ‖cscale (d := n) r⁻¹‖ ≤ ‖r‖⁻¹ ^ n := by
    simpa [norm_inv, max_eq_right bigger] using norm_cscale_le n r⁻¹
  have wk := (map h _ (norm_ccut_le N n)).lin (.of_clm (cscale r⁻¹))
  simp_rw [ccut_cscale, family_cut _ hN, cscale_cscale, mul_inv_cancel₀ hne, cscale_one] at wk
  exact wk.mono (mul_le_mul_of_nonneg_right hc h.nonneg)

/-- Weakly continue from moving samples all the way to the two jets. -/
theorem aperture (hM : 0 < M) (hA : A < 1)
    (R : 𝓡 → AsymptoticMatrix3) (ortho : ∀ t, R t * (R t)ᵀ = 1) (hR : Band W R 1)
    (y : AsymptoticVector3 → 𝓡 → AsymptoticVector3) (hy : ∀ x ∈ plane, Band W (y x) A)
    (f : 𝓡 → Chord d e) (nf : NearlyInternalOn f W.span) (bd : ∀ t ∈ W.span, ‖f t‖ ≤ B)
    (p q r : 𝓡) (hp : ‖p‖ ≤ 1) (hq : ‖q⁻¹‖ ≤ 1) (hr : ‖r‖ < 1) (hne : r ≠ 0)
    (s : ∀ x ∈ plane, Weak W (fun t =>
      play (scalePair p q (f t)) (asymptoticUnitVec 2 + r • (R t *ᵥ (x + y x t)))) M)
    (m : ℕ) (h₁ : ‖p‖ ^ (m + 1) * B ≤ M) (h₂ : ‖q⁻¹‖ ^ (m + 1) * B ≤ M) :
    Weak W (fun t => scalePair p q (f t)) (‖r‖⁻¹ ^ (3 * (m + 1)) * M) := by
  let n := 3 * (m + 1)
  let g t := scalePair p q (f t)
  let l t := edit m m (g t)
  have ng : NearlyInternalOn g W.span := nf.clm _
  have nl : NearlyInternalOn l W.span := ng.clm _
  have close : ∀ t ∈ W.span, ‖g t - edit d e (l t)‖ ≤ M :=
    fun t ht => edit_error _ m hp hq (bd t ht) h₁ h₂

  -- Taylor at aperture scale to high degree N.
  obtain ⟨C, bl⟩ := nl.interval_bounded
  obtain ⟨N, hN, tail⟩ : ∃ N, n ≤ N ∧ C * ‖r‖ ^ (N + 1) ≤ M := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hr).const_mul C
    rw [mul_zero] at h
    exact ((Filter.eventually_ge_atTop n).and
      ((Filter.tendsto_add_atTop_nat 1).eventually (h.eventually (ge_mem_nhds hM)))).exists
  let J t := cscale r (family m N (l t))
  have nj : NearlyInternalOn J W.span := (nl.clm _).clm _
  have w : Weak W J M := by
    refine moving nj hM.le hA R ortho hR y hy fun x hx => ?_
    let a t := R t *ᵥ (x + y x t)
    have ba : Band W a 1 := (hR.mulVec
      (((Band.const x).add (hy x hx)).mono (max_le hx.1 hA.le))).mono (one_mul _).le
    have ni := (regular_ceval N).ni.after (nj.prod ba.ni)
    dsimp only [Function.uncurry] at ni
    refine via (s x hx) ni fun t ht => ?_
    let z := r • a t
    have hz : ‖z‖ ≤ ‖r‖ := um_smul_right le_rfl (ba.norm t ht)
    have center : ‖asymptoticUnitVec 2 + z‖ = 1 := by
      rw [um_add_eq_left, norm_asymptoticUnitVec]
      rw [norm_asymptoticUnitVec]
      exact hz.trans_lt hr
    have b₁ := (play_sub (g t) (edit d e (edit m m (g t))) center).trans (close t ht)
    rw [restored] at b₁
    change ‖play (g t) (asymptoticUnitVec 2 + z) - ceval (cscale r (family m N (l t))) (a t)‖ ≤ M
    rw [ceval_cscale]
    apply um_trans b₁
    exact (family_tail (l t) N (hz.trans_lt hr)).trans ((mul_le_mul (bl t ht)
      (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity)
      ((norm_nonneg _).trans (bl t ht))).trans tail)

  -- Return to the original degree.
  have bigger : 1 ≤ ‖r‖⁻¹ := (one_le_inv₀ (norm_pos_iff.mpr hne)).mpr hr.le
  have wl := invert nl bigger le_rfl hN w
  refine via (map wl _ (edit_norm m m d e)) ng fun t ht => ?_
  rw [norm_sub_rev]
  exact (close t ht).trans (le_mul_of_one_le_left hM.le (one_le_pow₀ bigger))

end Continuation

/-! ## Conclusion

Numerical application. Both radii margins are
`c = Ex.N * Ex.side`, a million times the aperture unit exponent `wp`.
Choose `m` by balancing `c * m` with the target accuracy exponent.
-/

open Analysis.AsymptoticField HarmonicTransfer SensingAperture
open Real (exp)

private theorem prices {δ c w : ℝ} (hc : 0 < c) (hd : c ≤ δ) (hw : 1e6 * w = c) :
    ∃ m : ℕ,
      exp (-c) ^ (m + 1) * exp (0.001 * δ) ≤ exp (-0.988 * δ) ∧
      (exp (-2 * w))⁻¹ ^ (3 * (m + 1)) * exp (-0.988 * δ) ≤ exp (-0.977 * δ) := by
  let m := ⌊δ / c⌋₊
  have hd₀ := hc.trans_le hd
  have lo : δ < (m + 1 : ℝ) * c := (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one _)
  have hi : m * c ≤ δ := (le_div_iff₀ hc).mp (Nat.floor_le (by positivity))
  rw [← hw] at hi hd
  refine ⟨m, ?_, ?_⟩
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    linarith
  · rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    linarith

public theorem continues [HarmTheory] [HarmGauge] [HarmCol] [HarmColShift] [HarmColAlgebra] :
    WStep (FarApart) (: Propagation) := by
  refine .of_forall fun _ _ _ => ⟨?_⟩
  intro s i g d e h scan
  let c := Ex.N * Ex.side
  have hc : 0 < c := by unfold c; separate
  have hd : c ≤ gain i := by cases i <;> simp [gain, c] <;> separate
  have hw : 1e6 * wp = c := by unfold wp c; ring
  have hp : ‖TwoRegionControl.rSide / Rc‖ = exp (-c) := by
    unfold TwoRegionControl.rSide Rc ns Ex.Rc c
    rw [norm_div, norm_cpowN, norm_cpowN, ← Real.exp_sub]
    congr 1; ring
  have hq : ‖(TwoRegionControl.rSide / innerRing)⁻¹‖ = exp (-c) := by
    unfold TwoRegionControl.rSide innerRing ns c
    rw [inv_div, norm_div, norm_cpowN, norm_cpowN, ← Real.exp_sub]
    congr 1; ring
  have hc' : exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc.le)
  obtain ⟨m, cut, cost⟩ := prices hc hd hw
  apply (Continuation.aperture (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (win s i).ω_pos))
    _ scan.ortho scan.turn _ scan.jitter h scan.ni scan.bound
    _ _ stripWidth (hp.le.trans hc') (hq.le.trans hc')
    (by rw [stripWidth, norm_cpowN, Real.exp_lt_one_iff]; linarith)
    (cpowN_pos _).ne' scan.read m (hp.symm ▸ cut) (hq.symm ▸ cut)).mono
  rwa [stripWidth, norm_cpowN]

end StableCascade.BeaconRegistration

end

end OAI.MathematicalPhysics.NavierStokes
