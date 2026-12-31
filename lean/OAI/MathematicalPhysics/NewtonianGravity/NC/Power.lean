module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisIterate
import OAI.MathematicalPhysics.NewtonianGravity.NC.Int

/-!
# Matrix products, polynomial-length linear iteration and scalar products

Polynomial-length application of linear maps can be encoded as a single
matrix to a power-of-two exponent (block shift down the chain of maps, with
the first block preserved). Repeated squaring takes logarithmically many steps.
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

variable {n : α → ℕ}

namespace RunsV

section
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
open Metric

private theorem stable_sq {R : Type} [SeminormedRing R] {x y : R} {M : ℝ}
    (hx : ‖x‖ ≤ M) (hy : dist y x ≤ 1) :
    dist (y*y) (x*x) ≤ (1 + M + M) * dist y x := by
  have hb : ‖y‖ ≤ 1 + M := by
    rw [← dist_zero_right]
    exact (dist_triangle y x 0).trans (add_le_add hy ((dist_zero_right x).trans_le hx))
  rw [add_mul]
  refine (dist_triangle _ (y*x) _).trans (add_le_add ?_ ?_)
  · rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  · rw [dist_eq_norm, dist_eq_norm, ← sub_mul, mul_comm M]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))

private theorem repeated {A : ∀ a, E a →L[ℝ] E a}
    (hA : RunsV m C A) (hn : Runs m C n) (hp : C.Poly n) (hE : GoodDim m C E) :
    RunsV m C (fun a => A a ^ (2^(n a).size : ℕ)) := by
  have hd := hE.clm hE
  have poly : C.Poly (fun a => 2^(n a).size) :=
    ((IsPoly.const 2).mul hp).succ.mono (Eventually.of_forall fun _ => two_pow_size_le _)
  let M a := max ‖A a‖ 1 ^ (2^(n a).size : ℕ)
  have hM : Moderate C M := ((hA.moderate hd).max (.const 1)).pow poly
    (Eventually.of_forall fun _ => zero_le_one.trans (le_max_right ..))
  let x a (i : ℕ) := A a ^ (2^i : ℕ)
  have b a i (hi : i ≤ (n a).size) : ‖x a i‖ ≤ M a :=
    (norm_pow_le' _ (by positivity)).trans
      ((pow_le_pow_left₀ (norm_nonneg _) (le_max_left ..) _).trans
        (pow_le_pow_right₀ (le_max_right ..) (Nat.pow_le_pow_right (by decide) hi)))
  refine iter_aux x (fun _ _ y => y*y) hd hn.size hp.size_polylog ?_ ?_
    (.const zero_lt_one) (((Moderate.const 1).add hM).add hM) ?_ hE.runs ?_
  · simpa only [x, pow_zero, pow_one] using hA
  · obtain ⟨k, hk⟩ := hM
    exact ⟨k, hk.mono fun a h i hi => (b a i hi).trans h⟩
  · refine Eventually.of_forall fun a i hi y hy => ?_
    have hx : x a (i+1) = x a i * x a i := by
      dsimp only [x]
      rw [pow_succ, pow_mul, pow_two]
    rw [hx]
    exact stable_sq (b a i hi.le) (mem_ball.mp hy).le
  · intro β D p e d i _ _ y hy _
    have h := hE.lift e
    exact hy.clm_mul hy ⟨d, h.poly, h.forward, h.backward⟩

private def pred {n : ℕ} (i : Fin (n+1)) : Fin (n+1) :=
  ⟨i.val-1, (Nat.sub_le ..).trans_lt i.isLt⟩

private def coeff (A : ℕ → X →L[ℝ] X) (i : ℕ) : X →L[ℝ] X :=
  if i = 0 then 1 else A (i-1)

private def shift (A : ℕ → X →L[ℝ] X) (n : ℕ) :
    (Fin (n+1) → X) →L[ℝ] (Fin (n+1) → X) :=
  ContinuousLinearMap.pi fun i =>
    (coeff A i.val).comp (ContinuousLinearMap.proj (pred i))

omit [Coord X] in
private theorem shift_pow {x : ℕ → X} {A : ℕ → X →L[ℝ] X} {n : ℕ}
    (h : ∀ i < n, x (i+1) = A i (x i)) (k : ℕ)
    (i : Fin (n+1)) (hi : i.val ≤ k) :
    ((shift A n)^k) (fun _ => x 0) i = x i.val := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, Nat.eq_zero_of_le_zero hi]; rfl
  | succ k ih =>
    rw [pow_succ']
    change (coeff A i.val) (((shift A n)^k) (fun _ => x 0) (pred i)) = _
    rw [ih _ (Nat.sub_le_iff_le_add.mpr hi), coeff]
    dsimp only [pred]
    generalize hil : i.val = j
    have hj := hil ▸ i.isLt
    cases j with
    | zero => rw [ite_eq_left rfl]; rfl
    | succ j =>
      rw [ite_eq_right (Nat.succ_ne_zero _)]
      exact (h j (Nat.lt_of_succ_lt_succ hj)).symm

private theorem shift_runs {A : ∀ a, ℕ → E a →L[ℝ] E a}
    (hE : GoodDim m C E) (hn : Runs m C n) (hp : C.Poly n)
    (hA : EachV m C n A) :
    RunsV m C (fun a => shift (A a) (n a)) := by
  have hd := hE.piFin hn.succ hp.succ
  refine clm hd hd ?_
  intro β D p e v hv
  refine piFin (hn.succ.lift e) (e.poly hp.succ) ?_ (hE.lift e)
  intro γ F q e' i hi
  have g := e.trans e'
  have dim := hE.lift g
  have hj := hi.sub (.const 1)
  have hv' := (hv.lift e').applyFin (hn.succ.lift g) (g.poly hp.succ)
    (fun c => pred (i c)) hj.up dim
  suffices hc : RunsV m F (fun c => coeff (A (p (q c))) (i c).val) from
    hc.clm_apply hv' dim dim
  refine cases (hi.eq (.const 0)).up ?_ ?_
  · exact ((clm_one dim).on _).congr (F.mem_on.mono fun _ h => (ite_eq_left h).symm)
  · refine (hA (g.trans (.on _ _)) (hj.on _) ?_).congr
      (F.mem_on.mono fun _ h => (ite_eq_right h).symm)
    refine F.mem_on.mono fun c h => ?_
    change (i c).val ≠ 0 at h
    exact (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos).trans_le
      (Nat.lt_succ_iff.mp (i c).isLt)

end

theorem iter_linear (x : ∀ a, ℕ → E a) {A : ∀ a, ℕ → E a →L[ℝ] E a}
    (hE : GoodDim m C E) (hn : Runs m C n) (hp : C.Poly n)
    (hx : RunsV m C (fun a => x a 0))
    (hA : EachV m C n A)
    (h : ∀ᶠ a in C.l, ∀ i < n a, x a (i+1) = A a i (x a i)) :
    RunsV m C (fun a => x a (n a)) := by
  have hd := hE.piFin hn.succ hp.succ
  have hv : RunsV m C (fun a (_ : Fin (n a+1)) => x a 0) :=
    piFin hn.succ hp.succ (by intro _ _ _ e _ _; exact hx.lift e) hE
  have hy := (shift_runs hE hn hp hA).repeated hn hp hd
  have hz := (hy.clm_apply hv hd hd).applyFin hn.succ hp.succ
    (fun a => Fin.last _) hn hE
  exact hz.congr (h.mono fun a ha => shift_pow ha _ (Fin.last _) (Nat.lt_size_self _).le)

theorem iter_affine (x : ∀ a, ℕ → E a)
    {A : ∀ a, ℕ → E a →L[ℝ] E a} {v : ∀ a, ℕ → E a}
    (hE : GoodDim m C E) (hn : Runs m C n) (hp : C.Poly n)
    (hx : RunsV m C (fun a => x a 0))
    (hA : EachV m C n A) (hv : EachV m C n v)
    (h : ∀ᶠ a in C.l, ∀ i < n a, x a (i+1) = A a i (x a i) + v a i) :
    RunsV m C (fun a => x a (n a)) := by
  let B a i :=
    let L := ContinuousLinearMap.fst ℝ (E a) ℝ
    let R := ContinuousLinearMap.snd ℝ (E a) ℝ
    (((A a i).comp L) + R.smulRight (v a i)).prod R
  have hB : EachV m C n B := by
    intro β D p e i hi hin
    have d := hE.lift e
    have r : GoodDim m D (fun _ => ℝ) := .const _
    have t := d.prod r
    have u := (hA e hi hin).clm_comp (clm_fst d r) t d d
    have w := (clm_snd d r).clm_smulRight (hv e hi hin) t d
    exact (u.add w (t.clm d)).clm_prod (clm_snd d r) t d r
  refine (iter_linear (fun a i => (x a i, (1 : ℝ))) (hE.prod (.const _)) hn hp
    (hx.pair RunsR.one hE (.const _)) hB ?_).fst hE (.const _)
  refine h.mono fun a ha i hi => ?_
  change _ = (A a i (x a i) + (1 : ℝ) • v a i, 1)
  rw [one_smul, ha i hi]

@[nc] theorem clm_pow {A : ∀ a, E a →L[ℝ] E a}
    (hA : RunsV m C A) (hn : Runs m C n) (hp : C.Poly n) (hE : GoodDim m C E) :
    RunsV m C (fun a => A a ^ n a) := by
  refine clm hE hE ?_
  intro β D p e x hx
  refine iter_linear (fun b i => (A (p b)^i) (x b)) (A := fun b _ => A (p b))
    (hE.lift e) (hn.lift e) (e.poly hp) ?_ ?_ ?_
  · simp only [pow_zero]
    exact hx
  · intro _ _ _ f _ _ _
    exact hA.lift (e.trans f)
  · refine Eventually.of_forall fun _ i _ => ?_
    rw [pow_succ']; rfl

end RunsV

namespace RunsR

theorem iter_linear (x : α → ℕ → X) {A : α → ℕ → X →L[ℝ] X}
    (hn : Runs m C n) (hp : C.Poly n)
    (hx : RunsR m C (fun a => x a 0))
    (hA : EachR m C n A)
    (h : ∀ᶠ a in C.l, ∀ i < n a, x a (i+1) = A a i (x a i)) :
    RunsR m C (fun a => x a (n a)) :=
  RunsV.iter_linear x (.const _) hn hp hx hA.v h

theorem iter_affine (x : α → ℕ → X)
    {A : α → ℕ → X →L[ℝ] X} {v : α → ℕ → X}
    (hn : Runs m C n) (hp : C.Poly n)
    (hx : RunsR m C (fun a => x a 0))
    (hA : EachR m C n A) (hv : EachR m C n v)
    (h : ∀ᶠ a in C.l, ∀ i < n a, x a (i+1) = A a i (x a i) + v a i) :
    RunsR m C (fun a => x a (n a)) :=
  RunsV.iter_affine x (.const _) hn hp hx hA.v hv.v h

theorem clm_pow {A : α → X →L[ℝ] X}
    (hA : RunsR m C A) (hn : Runs m C n) (hp : C.Poly n) :
    RunsR m C (fun a => A a ^ n a) :=
  RunsV.clm_pow hA hn hp (.const _)

variable {K : Type} [RCLike K] [Coord K] [NCRCLike K]

@[nc 1100] theorem prod {ι : Type v} {s : Finset ι} {x : α → ι → K}
    (hx : ∀ i ∈ s, RunsR m C (fun a => x a i)) :
    RunsR m C (fun a => ∏ i ∈ s, x a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact one
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hx i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => hx j (Finset.mem_insert_of_mem hj))

@[nc] theorem prod_range {x : α → ℕ → K}
    (hn : Runs m C n) (hp : C.Poly n) (hx : EachR m C n x) :
    RunsR m C (fun a => ∏ i ∈ Finset.range (n a), x a i) := by
  let A a i : K →L[ℝ] K := x a i • (1 : K →L[ℝ] K)
  have hA : EachR m C n A := by
    intro β D p e i hi hin
    exact clm fun _ hv => (hx e hi hin).mul hv
  refine iter_linear (fun a k => ∏ i ∈ Finset.range k, x a i) hn hp ?_ hA ?_
  · simp only [Finset.prod_range_zero]
    exact one
  · exact Eventually.of_forall fun a i _ =>
      (Finset.prod_range_succ (x a) i).trans (mul_comm ..)

@[nc] theorem prod_fin {x : ∀ a, Fin (n a) → K}
    (hn : Runs m C n) (hp : C.Poly n) (hx : EachFinR m C n x) :
    RunsR m C (fun a => ∏ i, x a i) := by
  refine (prod_range hn hp hx.nat).congr (Eventually.of_forall fun a => ?_)
  dsimp only
  rw [← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ => dite_eq_left i.isLt

@[nc] theorem pow_nat {x : α → K}
    (hx : RunsR m C x) (hn : Runs m C n) (hp : C.Poly n) :
    RunsR m C (fun a => x a ^ n a) := by
  have h : EachR m C n (fun a _ => x a) := by
    intro _ _ _ e _ _ _
    exact hx.lift e
  simpa only [Finset.prod_const, Finset.card_range] using prod_range hn hp h

@[nc] theorem zpow {x : α → K} {n : α → ℤ}
    (hx : RunsR m C x) (hn : Runs m C n) (hp : C.Poly (fun a => (n a).natAbs))
    (hg : Guarded C (fun a => ‖x a‖)) :
    RunsR m C (fun a => x a ^ n a) := by
  have h := ite (hn.intLT (.const 0)) (hx.inv hg) hx
  refine (h.pow_nat hn.intNatAbs hp).congr (Eventually.of_forall fun a => ?_)
  dsimp only
  cases n a with
  | ofNat i =>
    rw [ite_eq_right (Int.not_lt.mpr (show 0 ≤ Int.ofNat i from Int.natCast_nonneg i))]
    exact (zpow_natCast _ i).symm
  | negSucc i =>
    rw [ite_eq_left (Int.negSucc_lt_zero _), zpow_negSucc]
    exact inv_pow ..

end RunsR
end OAI.MathematicalPhysics.NewtonianGravity.NC
