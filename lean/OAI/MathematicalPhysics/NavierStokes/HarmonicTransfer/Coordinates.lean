module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ObservationCoordinates
public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
import OAI.Analysis.VectorCalculus.DifferentialOperators

/-!
# Cauchy coordinates determine the harmonic jet

These are the real (Euclidean) coordinates corresponding to `observe`.
The velocity components satisfy a Cauchy system for the y derivative:
curl and divergence give all three y derivatives from x and z derivatives.
Also, among the tangential derivatives, ∂x u_z = ∂z u_x.
-/

open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer

open scoped ContDiff FastVector FastNormed FastRealJet
open Function

variable [HarmTheory] {d : ℕ} {v : R3 → R3} {x : R3}

private theorem curl_pds (hv : IsPotentialAt v x) (w) : curl (iteratedPartialDeriv w v) x = 0 := by
  rw [← curl_op.iteratedPartialDeriv_comm w hv.contDiffAt]
  have e : Filter.EventuallyEq (nhds x) (curl v) 0 := hv.curl_eq
  rw [(eventuallyEq_iteratedPartialDeriv e w).self_of_nhds, iteratedPartialDeriv_zero]
  rfl

private theorem divg_pds (hv : IsPotentialAt v x) (w) :
    coordDivergence (iteratedPartialDeriv w v) x = 0 := by
  rw [← coordDivergence_op.iteratedPartialDeriv_comm w hv.contDiffAt]
  have e : Filter.EventuallyEq (nhds x) (coordDivergence v) 0 := hv.coordDivergence_eq
  rw [(eventuallyEq_iteratedPartialDeriv e w).self_of_nhds, iteratedPartialDeriv_zero]
  rfl

private def tangential (p k : ℕ) : List (Fin 3) :=
  List.replicate k 2 ++ List.replicate p 0

omit [HarmTheory] in
private theorem perm_x (p k) :
    (tangential (p + 1) k).Perm (0 :: tangential p k) := by
  rw [tangential, List.replicate_succ]
  exact List.perm_middle

omit [HarmTheory] in
private theorem more_z (p k) :
    tangential p (k + 1) = 2 :: tangential p k := by
  rw [tangential, List.replicate_succ]
  rfl

private theorem tangent_zero (hv : IsPotentialAt v x)
    (h : ∀ l : ObsKey d, iteratedPartialDeriv l.word v x l.i = 0)
    (p k) (hle : p + k ≤ d) :
    iteratedPartialDeriv (tangential p k) v x = 0 := by
  ext i
  by_cases hi : i = 2
  · subst i
    cases p with
    | zero => exact h ⟨2, 0, k, hle, fun _ => rfl⟩
    | succ p =>
      have hx := congrArg (fun a : R3 => a 1) (curl_pds hv (tangential p k))
      change iteratedPartialDeriv (2 :: tangential p k) v x 0 -
        iteratedPartialDeriv (0 :: tangential p k) v x 2 = 0 at hx
      rw [iteratedPartialDeriv_perm (perm_x ..) hv.contDiffAt, ← sub_eq_zero.mp hx, ← more_z]
      exact h ⟨0, p, k + 1, by omega, by simp⟩
  exact h ⟨i, p, k, hle, fun e => (hi e).elim⟩

private theorem extend_zero (hv : IsPotentialAt v x) (w)
    (hx : iteratedPartialDeriv (0 :: w) v x = 0) (hz : iteratedPartialDeriv (2 :: w) v x = 0)
    (i) : iteratedPartialDeriv (i :: w) v x = 0 := by
  fin_cases i
  · exact hx
  · rw [iteratedPartialDeriv_cons] at hx hz ⊢
    have hc := curl_pds hv w
    have hd := divg_pds hv w
    rw [curl, hx, hz] at hc
    rw [coordDivergence, Fin.sum_univ_three, hx, hz] at hd
    ext i
    fin_cases i
    · have := congrArg (fun a : R3 => a 2) hc
      change 0 - _ = (0 : ℝ) at this
      exact (sub_eq_zero.mp this).symm
    · change 0 + _ + 0 = (0 : ℝ) at hd
      rw [zero_add, add_zero] at hd
      exact hd
    · have := congrArg (fun a : R3 => a 0) hc
      change _ - 0 = (0 : ℝ) at this
      exact sub_eq_zero.mp this
  · exact hz

private theorem pds_zero' (hv : IsPotentialAt v x)
    (h : ∀ l : ObsKey d, iteratedPartialDeriv l.word v x l.i = 0)
    (w : List (Fin 3)) (hw : w.length ≤ d) :
    iteratedPartialDeriv w v x = 0 := by
  suffices ∀ (w : List (Fin 3)) (p k), w.length + p + k ≤ d →
      iteratedPartialDeriv (w ++ tangential p k) v x = 0 by
    simpa only [tangential, List.replicate_zero, List.append_nil] using this w 0 0 hw
  intro w
  induction w with
  | nil => simpa using tangent_zero hv h
  | cons i w ih =>
    intro p k hle
    rw [List.length_cons] at hle
    rw [List.cons_append]
    refine extend_zero hv _ ?_ ?_ _
    · have P := ((perm_x p k).append_left w).trans List.perm_middle
      rw [← iteratedPartialDeriv_perm P hv.contDiffAt]
      exact ih _ _ (by omega)
    · rw [iteratedPartialDeriv_perm List.perm_middle.symm hv.contDiffAt, ← more_z]
      exact ih _ _ (by omega)

private def encode (d : ℕ) : VJet d →ₗ[ℝ] (ObsKey d → ℝ) where
  toFun j l := iteratedPartialDeriv l.word j.eval 0 l.i
  map_add' a b := by
    funext l
    have e : (a + b).eval = fun x => a.eval x + b.eval x :=
      funext (fun x => map_add (VJet.evalL x) a b)
    rw [e, iteratedPartialDeriv_add l.word (a.pot_eval 0).contDiffAt (b.pot_eval 0).contDiffAt]
    rfl
  map_smul' c a := by
    funext l
    have e : (c • a).eval = fun x => c • a.eval x :=
      funext (fun x => map_smul (VJet.evalL x) c a)
    rw [e, iteratedPartialDeriv_const_smul]
    rfl

private theorem encode_inj : Injective (encode d) := by
  rw [injective_iff_map_eq_zero]
  intro j hj
  have hp := j.pot_eval 0
  rw [← j.cut_self, ← j.taylor_eval]
  funext i
  have van : iteratedFDeriv ℝ i.1 j.eval 0 = 0 := by
    apply norm_le_zero_iff.mp
    refine (norm_iteratedFDeriv_le_sum_iteratedPartialDeriv _ hp.contDiffAt).trans ?_
    apply Finset.sum_nonpos
    intro w hw
    rw [pds_zero' hp (d := d) (fun l => congrFun hj l) w, norm_zero]
    rw [mem_pdLists.mp hw]
    exact Nat.le_of_lt_succ i.isLt
  rw [VJet.taylor, van, map_zero]
  rfl

/-- We can encode a potential jet using the sparse observation lanes, and
decode the whole potential jet linearly from those lanes. -/
public theorem exists_coordinates (d : ℕ) :
    ∃ (a : VJet d →L[ℝ] (ObsKey d → ℝ))
      (b : (ObsKey d → ℝ) →L[ℝ] VJet d),
      (∀ j, b (a j) = j) ∧
      ∀ v x, IsPotentialAt v x → ∀ l,
        a (VJet.taylor d v x) l = iteratedPartialDeriv l.word v x l.i := by
  obtain ⟨b, hb⟩ := (encode d).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr encode_inj)
  refine ⟨(encode d).toContinuousLinearMap, b.toContinuousLinearMap,
    fun j => LinearMap.congr_fun hb j, fun v x hv l => ?_⟩
  change iteratedPartialDeriv l.word (VJet.taylor d v x).eval 0 l.i = _
  rw [iteratedPartialDeriv_eq_iteratedFDeriv _ ((VJet.taylor d v x).pot_eval 0).contDiffAt,
    VJet.deriv_taylor d hv l.length_word_le, iteratedPartialDeriv_eq_iteratedFDeriv _ hv.contDiffAt]

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
