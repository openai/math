module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Scalar
import OAI.MathematicalPhysics.NewtonianGravity.NC.List

/-!
# Coordinate characterization and linear combinations

`RunsV` is equivalent to uniform evaluation at individual coordinates (`runsV_iff_coord`)
for spaces with good dimension bounds. To assemble the vector, pack the rounded
coordinates into a word (`dyadic_aux`). The rounding argument also gives a
controlled word format, useful for iteration. Now basic operations over the reals
follow coordinatewise.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter
open scoped Topology

universe u v

variable {α : Type u} {C : Ctx α} {m : Mode}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X]
variable {E : α → Type} [∀ a, NormedAddCommGroup (E a)]
  [∀ a, NormedSpace ℝ (E a)] [∀ a, Coord (E a)]

/-- Shape invariant for rounded vectors (for use in iterative computation). -/
def RWord.Dyadic (d D : ℕ) (w : RWord) : Prop :=
  w.length = d ∧ ∀ p ∈ w, p.2 = D

/-- Corresponding common denominator at a given precision. -/
def Ctx.denom (C : Ctx α) (k : ℕ) (a : α) : ℕ :=
  2 ^ ((C.n a + 2) ^ k)

theorem Ctx.cast_denom (C : Ctx α) (k : ℕ) (a : α) :
    (C.denom k a : ℝ) = C.mag k a := by
  rw [denom, Nat.cast_pow, Nat.cast_ofNat]
  rfl

theorem Runs.denom (k : ℕ) : Runs m C (C.denom k) :=
  (.const 2 : Runs m C (fun _ => (2 : ℕ))).pow
    ((Runs.n.add (.const 2)).pow (.const k) (.const _)) (.base k)

namespace Coord

section
variable (X)

abbrev forwardOp : ℝ := ‖(e X).toContinuousLinearMap‖
abbrev backwardOp : ℝ := ‖(e X).symm.toContinuousLinearMap‖

theorem forwardOp_nonneg : 0 ≤ forwardOp X := norm_nonneg _
theorem backwardOp_nonneg : 0 ≤ backwardOp X := norm_nonneg _

end

theorem unword_apply (w : RWord) (i : Fin (d X)) :
    e X (unword X w) i =
      let p := w[i.val]?.getD (0, 0)
      p.1 / (p.2 : ℝ) := by
  rw [unword, (e X).apply_symm_apply]

theorem forward_norm_le (x : X) (i : Fin (d X)) :
    ‖e X x i‖ ≤ forwardOp X * ‖x‖ :=
  (norm_le_pi_norm (e X x) i).trans ((e X).toContinuousLinearMap.le_opNorm x)

theorem backward_norm_le (x : X) :
    ‖x‖ ≤ backwardOp X * ‖e X x‖ := by
  simpa only [ContinuousLinearEquiv.coe_coe, (e X).symm_apply_apply] using
    (e X).symm.toContinuousLinearMap.le_opNorm (e X x)

theorem forward_dist_le {x y : X} {r : ℝ} (h : dist x y ≤ r) (i : Fin (d X)) :
    dist (e X x i) (e X y i) ≤ forwardOp X * r := by
  rw [dist_eq_norm, ← Pi.sub_apply, ← map_sub]
  exact (forward_norm_le (x-y) i).trans
    (mul_le_mul_of_nonneg_left (dist_eq_norm x y ▸ h) (norm_nonneg _))

theorem backward_dist_le {x y : X} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, dist (e X x i) (e X y i) ≤ r) :
    dist x y ≤ backwardOp X * r := by
  rw [dist_eq_norm]
  refine (backward_norm_le (x-y)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [map_sub, ← dist_eq_norm]
  exact (dist_pi_le_iff hr).mpr h

end Coord

theorem Moderate.mul_norm {Z : α → Type} [∀ a, NormedAddCommGroup (Z a)]
    {z : ∀ a, Z a} {f : α → ℝ} (hf : Moderate C f)
    (hz : Moderate C (fun a => ‖z a‖)) :
    Moderate C (fun a => f a * ‖z a‖) :=
  hf.mul hz (Eventually.of_forall fun _ => norm_nonneg _)

namespace RunsV

variable {x y : ∀ a, E a}

/-- Access one scalar coordinate. -/
@[nc] theorem coord (hx : RunsV m C x) (hE : GoodDim m C E)
    (i : ∀ a, Fin (Coord.d (E a))) (hi : Runs m C (fun a => (i a).val)) :
    RunsR m C (fun a => Coord.e (E a) (x a) (i a)) := by
  apply RunsR.of_approx
  intro k
  obtain ⟨j, hj⟩ := hE.forward.guard k
  obtain ⟨w, hw, ha⟩ := hx j
  refine ⟨_, (RunsQ.word_coord hw hi).runsR, (ha.and hj).mono fun a h => ?_⟩
  exact (Coord.unword_apply (w a) (i a)) ▸ (Coord.forward_dist_le h.1 (i a)).trans h.2

private theorem coords (hx : RunsV m C x) (hE : GoodDim m C E) :
    EachFinR m C (fun a => Coord.d (E a)) (fun a i => Coord.e (E a) (x a) i) :=
  fun _ _ _ he i hi => (hx.lift he).coord (hE.lift he) i hi.up

private theorem dyadic_aux (hE : GoodDim m C E)
    (h : EachFinR m C (fun a => Coord.d (E a)) (fun a i => Coord.e (E a) (x a) i))
    (k : ℕ) :
    ∃ w : α → RWord, Runs m C w ∧
      ∀ᶠ a in C.l, (w a).Dyadic (Coord.d (E a)) (C.denom k a) ∧
        dist (x a) (NC.unword (E a) (w a)) ≤
          Coord.backwardOp (E a) * C.eps k a := by
  obtain ⟨z, hz, ha⟩ := h.nat.dyadic hE.runs.small k
  refine ⟨fun a => (List.range (Coord.d (E a))).map (fun i => (z a i, C.denom k a)),
    hE.runs.list hE.poly (fun he _ hi hil =>
      (hz he hi hil).pair ((Runs.denom k).lift he)), ha.mono fun a ha => ?_⟩
  constructor
  · exact ⟨by rw [List.length_map, List.length_range], fun p hp => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl⟩
  refine Coord.backward_dist_le (C.eps_pos k a).le fun i => ?_
  have hi := ha i.val i.isLt
  rw [dite_eq_left i.isLt] at hi
  rw [Coord.unword_apply, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [List.length_range]; exact i.isLt),
    List.getElem_range, Option.map_some, Option.getD_some]
  dsimp only
  rw [C.cast_denom, div_eq_mul_inv]
  exact hi

/-- Round at a specified grid; precision loss bounded by the coordinate op norm. -/
theorem dyadic_word (hx : RunsV m C x) (hE : GoodDim m C E) (k : ℕ) :
    ∃ w : α → RWord, Runs m C w ∧
      ∀ᶠ a in C.l, (w a).Dyadic (Coord.d (E a)) (C.denom k a) ∧
        dist (x a) (NC.unword (E a) (w a)) ≤
          Coord.backwardOp (E a) * C.eps k a :=
  dyadic_aux hE (hx.coords hE) k

theorem of_coord (hE : GoodDim m C E)
    (h : EachFinR m C (fun a => Coord.d (E a)) (fun a i => Coord.e (E a) (x a) i)) :
    RunsV m C x := by
  intro k
  obtain ⟨j, hj⟩ := hE.backward.guard k
  obtain ⟨w, hw, ha⟩ := dyadic_aux hE h j
  exact ⟨w, hw, (ha.and hj).mono fun _ h => h.1.2.trans h.2⟩

theorem moderate (hx : RunsV m C x) (hE : GoodDim m C E) :
    Moderate C (fun a => ‖x a‖) := by
  have h : Moderate C (fun a => ‖Coord.e (E a) (x a)‖) := by
    obtain ⟨k, hk⟩ := ((EachR.iff_over hE.runs.small).mp (hx.coords hE).nat).moderate_abs
    refine ⟨k, (C.eventually_over.mp hk).mono fun a ha =>
      (pi_norm_le_iff_of_nonneg (C.mag_pos k a).le).mpr fun i => ?_⟩
    have hi := ha i.val i.isLt
    dsimp only at hi
    rwa [dite_eq_left i.isLt] at hi
  exact (hE.backward.mul_norm h).mono
    (Eventually.of_forall fun _ => Coord.backward_norm_le _)

@[nc] theorem zero : RunsV m C (fun a => (0 : E a)) := by
  refine (unword (E := E) (Runs.const [])).congr (Eventually.of_forall fun a => ?_)
  apply (Coord.e (E a)).injective
  ext i
  rw [Coord.unword_apply, map_zero, List.getElem?_nil, Option.getD_none]
  simp only [Int.cast_zero, zero_div, Pi.zero_apply]

@[nc] theorem add (hx : RunsV m C x) (hy : RunsV m C y) (hE : GoodDim m C E) :
    RunsV m C (fun a => x a + y a) := by
  refine of_coord hE ?_
  intro _ _ _ he i hi
  simp only [map_add, Pi.add_apply]
  exact (hx.coords hE he i hi).real_add (hy.coords hE he i hi)

@[nc] theorem neg (hx : RunsV m C x) (hE : GoodDim m C E) :
    RunsV m C (fun a => -x a) := by
  refine of_coord hE ?_
  intro _ _ _ he i hi
  simp only [map_neg, Pi.neg_apply]
  exact (hx.coords hE he i hi).real_neg

@[nc] theorem sub (hx : RunsV m C x) (hy : RunsV m C y) (hE : GoodDim m C E) :
    RunsV m C (fun a => x a - y a) :=
  (hx.add (hy.neg hE) hE).congr (Eventually.of_forall fun _ => (sub_eq_add_neg ..).symm)

@[nc] theorem smul {c : α → ℝ} (hc : RunsR m C c) (hx : RunsV m C x) (hE : GoodDim m C E) :
    RunsV m C (fun a => c a • x a) := by
  refine of_coord hE ?_
  intro _ _ _ he i hi
  simp only [map_smul, Pi.smul_apply]
  exact (hc.lift he).real_mul (hx.coords hE he i hi)

@[nc] theorem nsmul {c : α → ℕ} (hc : Runs m C c) (hx : RunsV m C x) (hE : GoodDim m C E) :
    RunsV m C (fun a => c a • x a) :=
  (smul (RunsR.real_natCast hc) hx hE).congr
    (Eventually.of_forall fun _ => Nat.cast_smul_eq_nsmul ℝ _ _)

@[nc] theorem zsmul {c : α → ℤ} (hc : Runs m C c) (hx : RunsV m C x) (hE : GoodDim m C E) :
    RunsV m C (fun a => c a • x a) :=
  (smul (RunsR.real_intCast hc) hx hE).congr
    (Eventually.of_forall fun _ => Int.cast_smul_eq_zsmul ℝ _ _)

/-- Fixed finite sum. -/
@[nc 1100] theorem sum {ι : Type v} {s : Finset ι} {x : ∀ a, ι → E a}
    (hx : ∀ i ∈ s, RunsV m C (fun a => x a i)) (hE : GoodDim m C E) :
    RunsV m C (fun a => ∑ i ∈ s, x a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hx i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hx j (Finset.mem_insert_of_mem hj)) hE

@[nc] theorem sum_range {n : α → ℕ} {x : ∀ a, ℕ → E a}
    (hn : Runs m C n) (hp : C.Poly n) (hx : EachV m C n x) (hE : GoodDim m C E) :
    RunsV m C (fun a => ∑ i ∈ Finset.range (n a), x a i) := by
  refine of_coord hE ?_
  intro _ _ _ he i hi
  simp only [map_sum, Finset.sum_apply]
  refine RunsR.real_sum_range (hn.lift he) (he.poly hp) ?_
  intro _ _ q he' j hj hj'
  exact (hx (he.trans he') hj hj').coord (hE.lift (he.trans he'))
    (fun c => i (q c)) (hi.lift he').up

@[nc] theorem sum_fin {n : α → ℕ} {x : ∀ a, Fin (n a) → E a}
    (hn : Runs m C n) (hp : C.Poly n) (hx : EachFinV m C n x) (hE : GoodDim m C E) :
    RunsV m C (fun a => ∑ i, x a i) := by
  simp only [Finset.sum_fin_eq_sum_range]
  exact sum_range hn hp hx.nat hE

end RunsV

namespace RunsR

variable {x y : α → X}

theorem moderate (hx : RunsR m C x) :
    Moderate C (fun a => ‖x a‖) :=
  RunsV.moderate hx (.const _)

theorem zero : RunsR m C (fun _ => (0 : X)) :=
  RunsV.zero

theorem add (hx : RunsR m C x) (hy : RunsR m C y) :
    RunsR m C (fun a => x a + y a) :=
  RunsV.add hx hy (.const _)

theorem neg (hx : RunsR m C x) :
    RunsR m C (fun a => -x a) :=
  RunsV.neg hx (.const _)

theorem sub (hx : RunsR m C x) (hy : RunsR m C y) :
    RunsR m C (fun a => x a - y a) :=
  RunsV.sub hx hy (.const _)

theorem smul {c : α → ℝ} (hc : RunsR m C c) (hx : RunsR m C x) :
    RunsR m C (fun a => c a • x a) :=
  RunsV.smul hc hx (.const _)

theorem nsmul {c : α → ℕ} (hc : Runs m C c) (hx : RunsR m C x) :
    RunsR m C (fun a => c a • x a) :=
  RunsV.nsmul hc hx (.const _)

theorem zsmul {c : α → ℤ} (hc : Runs m C c) (hx : RunsR m C x) :
    RunsR m C (fun a => c a • x a) :=
  RunsV.zsmul hc hx (.const _)

theorem sum {ι : Type v} {s : Finset ι} {x : α → ι → X}
    (hx : ∀ i ∈ s, RunsR m C (fun a => x a i)) :
    RunsR m C (fun a => ∑ i ∈ s, x a i) :=
  RunsV.sum hx (.const _)

theorem sum_range {n : α → ℕ} {x : α → ℕ → X}
    (hn : Runs m C n) (hp : C.Poly n) (hx : EachR m C n x) :
    RunsR m C (fun a => ∑ i ∈ Finset.range (n a), x a i) :=
  RunsV.sum_range hn hp hx.v (.const _)

theorem sum_fin {n : α → ℕ} {x : ∀ a, Fin (n a) → X}
    (hn : Runs m C n) (hp : C.Poly n) (hx : EachFinR m C n x) :
    RunsR m C (fun a => ∑ i, x a i) :=
  RunsV.sum_fin hn hp hx.v (.const _)

theorem coord (hx : RunsR m C x) (i : Fin (Coord.d X)) :
    RunsR m C (fun a => Coord.e X (x a) i) :=
  hx.v.coord (.const _) (fun _ => i) (.const _)

theorem of_coord
    (h : ∀ i : Fin (Coord.d X), RunsR m C (fun a => Coord.e X (x a) i)) :
    RunsR m C x := by
  refine RunsV.of_coord (.const _) ?_
  intro _ _ p he i hi
  exact switch (x := fun b => Coord.e X (x (p b))) (fun j => (h j).lift he)
    (i := i) hi.up

end RunsR

theorem runsR_iff_coord {x : α → X} :
    RunsR m C x ↔ ∀ i, RunsR m C (fun a => Coord.e X (x a) i) :=
  ⟨fun hx => hx.coord, RunsR.of_coord⟩

/-! ### Coordinate transport -/

variable {F : α → Type} [∀ a, NormedAddCommGroup (F a)]
  [∀ a, NormedSpace ℝ (F a)]

theorem GoodDim.ofEquiv (f : ∀ a, F a ≃L[ℝ] E a)
    (hE : GoodDim m C E)
    (hf : Moderate C (fun a => ‖(f a).toContinuousLinearMap‖))
    (hf' : Moderate C (fun a => ‖(f a).symm.toContinuousLinearMap‖)) :
    letI := fun a => Coord.ofEquiv (f a)
    GoodDim m C F := by
  let := fun a => Coord.ofEquiv (f a)
  exact ⟨hE.runs, hE.poly,
    (hE.forward.mul_norm hf).mono (Eventually.of_forall fun a =>
      (Coord.e (E a)).toContinuousLinearMap.opNorm_comp_le (f a).toContinuousLinearMap),
    (hf'.mul_norm hE.backward).mono (Eventually.of_forall fun a =>
      (f a).symm.toContinuousLinearMap.opNorm_comp_le
        (Coord.e (E a)).symm.toContinuousLinearMap)⟩

theorem runsV_iff_coord {x : ∀ a, E a} (hE : GoodDim m C E) :
    RunsV m C x ↔
      EachFinR m C (fun a => Coord.d (E a)) (fun a i => Coord.e (E a) (x a) i) :=
  ⟨fun hx => hx.coords hE, RunsV.of_coord hE⟩

theorem runsV_ofEquiv (f : ∀ a, F a ≃L[ℝ] E a) {x : ∀ a, F a}
    (hE : GoodDim m C E) :
    letI := fun a => Coord.ofEquiv (f a)
    GoodDim m C F → (RunsV m C x ↔ RunsV m C (fun a => f a (x a))) := by
  let := fun a => Coord.ofEquiv (f a)
  intro hF
  rw [runsV_iff_coord hF, runsV_iff_coord hE]
  rfl

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- When coordinates are defined via `Coord.ofEquiv f`. -/
theorem runsR_ofEquiv (f : Y ≃L[ℝ] X) {x : α → Y} :
    letI := Coord.ofEquiv f
    RunsR m C x ↔ RunsR m C (fun a => f (x a)) := by
  let := Coord.ofEquiv f
  exact runsV_ofEquiv (fun _ => f) (.const _) (.const _)

/-- Simultaneous magnitude bound. -/
theorem EachV.moderate {n : α → ℕ} {x : ∀ a, ℕ → E a}
    (hx : EachV m C n x) (hn : C.Small n) (hE : GoodDim m C E) :
    ∃ k, ∀ᶠ a in C.l, ∀ i < n a, ‖x a i‖ ≤ C.mag k a := by
  obtain ⟨k, hk⟩ := ((iff_over hn).mp hx).moderate (hE.lift (.over hn))
  exact ⟨k, C.eventually_over.mp hk⟩

theorem EachR.moderate {n : α → ℕ} {x : α → ℕ → X}
    (hx : EachR m C n x) (hn : C.Small n) :
    ∃ k, ∀ᶠ a in C.l, ∀ i < n a, ‖x a i‖ ≤ C.mag k a :=
  hx.v.moderate hn (.const _)

end OAI.MathematicalPhysics.NewtonianGravity.NC
