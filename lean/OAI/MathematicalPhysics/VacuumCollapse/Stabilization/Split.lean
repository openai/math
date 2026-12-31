module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.SplitArmed
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.EastBase
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.MetricSpace.Contracting
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Split

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Splitting: prescribing linear and quadratic return coefficients

Apply the finite-dimensional shaping lemma using the square on
the big group. Apply the nesting lemma to identify the new
frame, hence also the square by change of projection.

* `plane`: find a smaller plane, disjoint from its square image.
* `retract`: retractions realizing any square there, depending smoothly
  on the square of the big group.
* `shape`: fixed point to simultaneously prescribe the linear action
  and change the projection within the group.
* `nested`: splitting lemma at each station realizing the block action.
* `realize`: assembly.
-/

set_option autoImplicit false
noncomputable section
open SmoothBranching
open Stabilization.Branching

/-!
## Finding a plane

Finite-dimensional part of IV, "Splitting the center". From injectivity
on Sym² of a 4d²-plane, select d independent vectors whose symmetric
products through Q are linearly independent even modulo their span.
-/
section

open Module

/-- A small dimension count. If |B| blocks are jointly linearly independent,
and U has dimension < |B|, one block is linearly independent modulo U. -/
theorem some_block {B J : Type} [Fintype B] [Fintype J]
    {n : ℕ} {z : B → J → V n}
    (hz : LinearIndependent ℝ (fun p : B × J => z p.1 p.2)) {U : Submodule ℝ (V n)}
    (hU : finrank ℝ U < Fintype.card B) :
    ∃ b : B, LinearIndependent ℝ (U.mkQ ∘ z b) := by
  by_contra! h
  simp only [Fintype.not_linearIndependent_iff, Function.comp_apply, ← map_smul, ← map_sum] at h
  choose c hc using h
  let v (b : B) : U := ⟨∑ p, c b p • z b p, (Submodule.Quotient.mk_eq_zero U).mp (hc b).1⟩
  have hv : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha b
    apply_fun U.subtype at ha
    simp only [map_sum, map_smul, v, Submodule.coe_subtype, Finset.smul_sum,
      smul_smul, map_zero] at ha
    obtain ⟨p, hp⟩ := (hc b).2
    have : a b * c b p = 0 :=
      Fintype.linearIndependent_iff.mp hz (fun i => a i.1 * c i.1 i.2)
        (by rw [Fintype.sum_prod_type]; exact ha) (b, p)
    exact (mul_eq_zero.mp this).resolve_right hp
  exact hU.not_ge hv.fintype_card_le_finrank

/-- Biorthogonal test suffices. -/
theorem li_test {I : Type} [Fintype I] {n : ℕ} {v : I → V n}
    (h : ∀ i, ∃ L : V n →ₗ[ℝ] ℝ, L (v i) ≠ 0 ∧ ∀ j, i ≠ j → L (v j) = 0) :
    LinearIndependent ℝ v := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  obtain ⟨L, hi, hj⟩ := h i
  apply_fun L at ha
  rw [map_sum, Finset.sum_eq_single i, map_zero, map_smul, smul_eq_mul] at ha
  · exact (mul_eq_zero.mp ha).resolve_right hi
  · intro j _ hji
    rw [map_smul, hj j (Ne.symm hji), smul_zero]
  · simp

theorem exists_test {I : Type} [DecidableEq I] {n : ℕ} {v : I → V n}
    (h : LinearIndependent ℝ v) (i : I) :
    ∃ L : V n →ₗ[ℝ] ℝ, ∀ j, L (v j) = if j = i then 1 else 0 := by
  obtain ⟨T, hT⟩ := LinearMap.exists_leftInverse_of_injective _
    (linearIndependent_iff_ker.mp h)
  refine ⟨Finsupp.lapply i ∘ₗ T, fun j => ?_⟩
  have := DFunLike.congr_fun hT (Finsupp.single j 1)
  simp only [LinearMap.comp_apply, Finsupp.linearCombination_single,
    one_smul, LinearMap.id_apply] at this
  rw [LinearMap.comp_apply, this]
  exact Finsupp.single_apply

variable {d k n : ℕ}
variable (Q : V n →L[ℝ] V n →L[ℝ] V n)

def cols (u : Fin k → V n) (p : pairs k) := Q (u p.1.1) (u p.1.2)

theorem exists_cross (symm : ∀ x y, Q x y = Q y x) {u : Fin k → V n}
    (h : LinearIndependent ℝ (cols Q u)) (i j : Fin k) :
    ∃ L : V n →ₗ[ℝ] ℝ, ∀ r s, L (Q (u r) (u s)) =
      if (r = i ∧ s = j) ∨ (r = j ∧ s = i) then 1 else 0 := by
  let p (r s : Fin k) : pairs k := ⟨(min r s, max r s), min_le_max⟩
  have hp (r s : Fin k) : Q (u r) (u s) = cols Q u (p r s) := by
    change _ = Q (u (min r s)) (u (max r s))
    rcases le_total r s with e | e
    · rw [min_eq_left e, max_eq_right e]
    · rw [min_eq_right e, max_eq_left e, symm]
  obtain ⟨L, hL⟩ := exists_test h (p i j)
  refine ⟨L, fun r s => ?_⟩
  rw [hp, hL]
  simp only [p, Subtype.mk.injEq, Prod.mk.injEq]
  congr 1
  apply propext
  simp only [min_def, max_def]
  split <;> split <;> omega

/- Off-diagonal blocks detect the new planes. -/

abbrev edges (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}

def graph {m : ℕ} (j : Fin m × Fin d ↪ Fin k) (u : Fin k → V n)
    (b : edges m) (r : Fin d) :=
  u (j (b.1.1, r)) + u (j (b.1.2, r))

theorem graph_li {m : ℕ} (j : Fin m × Fin d ↪ Fin k)
    (symm : ∀ x y, Q x y = Q y x) {u : Fin k → V n}
    (h : LinearIndependent ℝ (cols Q u)) :
    LinearIndependent ℝ
      (fun p : edges m × pairs d => cols Q (graph j u p.1) p.2) := by
  apply li_test
  rintro ⟨⟨⟨a, b⟩, hab⟩, ⟨⟨r, s⟩, hrs⟩⟩
  change a < b at hab
  change r ≤ s at hrs
  obtain ⟨L, hL⟩ := exists_cross Q symm h (j (a, r)) (j (b, s))
  refine ⟨L, ?_, ?_⟩
  · simp only [cols, graph, map_add, add_apply,
      hL, j.injective.eq_iff, Prod.mk.injEq, hab.ne, hab.ne', and_self,
      and_false, false_and, true_and, or_false, false_or, ite_true, ite_false,
      add_zero, zero_add]
    split <;> norm_num

  · rintro ⟨⟨⟨a', b'⟩, h'ab⟩, ⟨⟨r', s'⟩, h'rs⟩⟩ hn
    change a' < b' at h'ab
    change r' ≤ s' at h'rs
    simp only [Ne, Prod.mk.injEq, Subtype.mk.injEq] at hn
    simp only [cols, graph, map_add, add_apply,
      hL, j.injective.eq_iff, Prod.mk.injEq]
    have Z {x y : ℝ} (hx : x = 0) (hy : y = 0) : x + y = 0 := by rw [hx, hy, add_zero]
    refine Z (Z (ite_eq_right ?_) (ite_eq_right ?_)) (Z (ite_eq_right ?_) (ite_eq_right ?_)) <;> omega

theorem enough (hd : 0 < d) : width d < Fintype.card (edges (4 * d)) := by
  let n := 4 * d
  let f : Fin n ⊕ (edges n ⊕ edges n) → Fin n × Fin n :=
    Sum.elim (fun i => (i,i)) (Sum.elim (·.1) (·.1.swap))
  have hf : Function.Surjective f := by
    rintro ⟨i,j⟩
    rcases lt_trichotomy i j with h | rfl | h
    · exact ⟨.inr (.inl ⟨_,h⟩), rfl⟩
    · exact ⟨.inl _,rfl⟩
    · exact ⟨.inr (.inr ⟨(j,i),h⟩), rfl⟩
  have := Fintype.card_le_of_surjective f hf
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, n] at this
  unfold width
  nlinarith

theorem exists_free {U : Submodule ℝ (V n)} (hd : 0 < d)
    (x : Fin d → V n) (hx : ∀ i, x i ∈ U)
    (hy : LinearIndependent ℝ (U.mkQ ∘ cols Q x)) :
    LinearIndependent ℝ (Sum.elim x (cols Q x)) := by
  let a : Fin d := ⟨0, hd⟩
  have hv : LinearIndependent ℝ (fun i => (⟨x i,hx i⟩ : U)) := by
    apply LinearIndependent.of_comp (U.mkQ ∘ₗ (Q (x a)).toLinearMap ∘ₗ U.subtype)
    exact hy.comp (fun i => ⟨(a,i),Nat.zero_le _⟩) (by simp [Function.Injective])
  exact hv.sumElim_of_quotient _ hy

theorem plane (hd : 0 < d)
    (symm : ∀ x y, Q x y = Q y x) (h : Armed (width d) Q) :
    ∃ x : Fin d → V n,
      LinearIndependent ℝ (Sum.elim x (fun p : pairs d => Q (x p.1.1) (x p.1.2))) := by
  obtain ⟨u, hu⟩ := h
  let j : Fin (4 * d) × Fin d ↪ Fin (width d) :=
    (Fintype.equivOfCardEq (by simp [width, sq, mul_assoc])).toEmbedding
  let U := Submodule.span ℝ (Set.range u)
  have : finrank ℝ U ≤ Fintype.card (Fin (width d)) := finrank_range_le_card u
  rw [Fintype.card_fin] at this
  obtain ⟨b, hb⟩ := some_block (U := U) (z := fun b => cols Q (graph j u b))
    (graph_li Q j symm hu) (this.trans_lt (enough hd))
  refine ⟨graph j u b, exists_free (U := U) Q hd (graph j u b) (fun i => ?_) hb⟩
  exact U.add_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)

end

/-!
## Shaping the return coefficients at a center collision

Given a large center with a square rank property, and a disk prescribed by
its action on that center, we shrink to a small center realizing prescribed
action and quadratic term. This section is the finite-dimensional side: it
constructs the path of matrices and checks the coefficients relative to
an explicit splitting by projections. To identify those projections using
the dynamical decomposition will then be a fixed-system argument.

Cf. IV Ha7.2 and Hp2.2. The only regularity used for the full-center
quadratic coefficient as a function of disk matrix is local Lipschitz; the
implicit step can be a small fixed point problem.
-/
section

open Set Filter
open scoped NNReal Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup Z]

def Lip (f : X → Y) (x : X) : Prop :=
  ∃ K, ∃ S ∈ 𝓝 x, LipschitzOnWith K f S

lemma Lip.cont {f : X → Y} {x : X} (h : Lip f x) : ContinuousAt f x := by
  obtain ⟨_, _, hs, hl⟩ := h
  exact hl.continuousOn.continuousAt hs

lemma Lip.comp {f : X → Y} {x : X} {g : Y → Z} (hg : Lip g (f x)) (hf : Lip f x) :
    Lip (g ∘ f) x := by
  have hc := hf.cont
  obtain ⟨_, _, hs, hf⟩ := hf
  obtain ⟨_, _, ht, hg⟩ := hg
  exact ⟨_, _, inter_mem hs (hc ht),
    hg.comp (hf.mono inter_subset_left) (fun _ h => h.2)⟩

lemma implicit [NormedSpace ℝ X] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : Y → (X →L[ℝ] Y)} {b : Y} (h : Lip f b) :
    ∃ s : X → Y, Lip s 0 ∧ ∀ᶠ x in 𝓝 0, s x = b + f (s x) x := by
  classical
  let D : ℝ≥0 := ‖f b‖₊ + 1
  have hn : ‖f b‖ < D := by simp [D]
  have hn' : ∀ᶠ y in 𝓝 b, ‖f y‖ < D := h.cont.norm.eventually (gt_mem_nhds hn)
  obtain ⟨K, U, hu, h⟩ := h
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hu hn')
  let B := Metric.closedBall b r
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty B := ⟨⟨b, Metric.mem_closedBall_self hr.le⟩⟩
  let A : Set X := {x | D * ‖x‖ < r ∧ K * ‖x‖ < (1 / 2 : ℝ)}
  have ha : A ∈ 𝓝 0 := inter_mem
    ((continuous_const.mul continuous_norm).continuousAt.preimage_mem_nhds
      (gt_mem_nhds (by simpa)))
    ((continuous_const.mul continuous_norm).continuousAt.preimage_mem_nhds
      (gt_mem_nhds (by simp)))
  have bound (y : B) : ‖f y‖ ≤ D := le_of_lt (hb y.property).2
  let g (x : A) (y : B) : B := ⟨b + f y x, by
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm, add_sub_cancel_left]
    exact ((f y).le_of_opNorm_le (bound y) _).trans x.property.1.le⟩
  have hg (x : A) : ContractingWith (1 / 2) (g x) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y z => ?_⟩
    simp only [g, Subtype.dist_eq, dist_add_left, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    rw [dist_eq_norm, ← sub_apply]
    have h1 := h.dist_le_mul _ (hb y.property).1 _ (hb z.property).1
    rw [dist_eq_norm] at h1
    refine ((f y - f z).le_of_opNorm_le h1 _).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right x.property.2.le dist_nonneg
  let t (x : A) := (hg x).fixedPoint
  let s (x : X) : Y := if h : x ∈ A then t ⟨x, h⟩ else b
  refine ⟨s, ⟨2 * D, A, ha, LipschitzOnWith.of_dist_le_mul fun x hx x' hx' => ?_⟩, ?_⟩
  · simp only [s, dite_eq_left hx, dite_eq_left hx', ← Subtype.dist_eq]
    refine ((hg _).fixedPoint_lipschitz_in_map (hg _) (C := D * dist x x') (fun y => ?_)).trans ?_
    · simp only [g, Subtype.dist_eq, dist_add_left]
      rw [dist_eq_norm, ← map_sub, dist_eq_norm]
      exact (f y).le_of_opNorm_le (bound y) _
    · push_cast
      exact le_of_eq (by ring)
  · filter_upwards [ha] with x hx
    simp only [s, dite_eq_left hx]
    exact congrArg Subtype.val (hg _).fixedPoint_isFixedPt.symm

local notation "Lin" n => V n →L[ℝ] V n
local notation "Sq" n => V n →L[ℝ] V n →L[ℝ] V n

variable {n d : ℕ}

/-- Smooth interpolation on still-independent columns, by moving the domain. -/
lemma interpolate {I : Type} [Fintype I] {v : I → V n} (hv : LinearIndependent ℝ v)
    (w : I → V d) :
    ∃ g : (I → V n) → V n →L[ℝ] V d, ContDiffAt ℝ 1 g v ∧
      ∀ᶠ x in 𝓝 v, ∀ i, g x (x i) = w i := by
  classical
  have : ∀ i, ∃ T : V n →L[ℝ] ℝ, ∀ j, T (v j) = if j = i then 1 else 0 := by
    intro i
    obtain ⟨T, h⟩ := exists_test hv i
    exact ⟨T.toContinuousLinearMap, h⟩
  choose T hT using this
  let P := ∑ i, (T i).smulRight (w i)
  have hP (i : I) : P (v i) = w i := by simp [P, hT]
  let F (x : I → V n) : Lin n :=
    1 + ∑ i, ContinuousLinearMap.smulRightL ℝ _ _ (T i) (x i - v i)
  have hF : ContDiffAt ℝ 1 F v := by unfold F; fun_prop
  have h1 : F v = 1 := by simp [F]
  have hi : ContDiffAt ℝ 1 Ring.inverse (F v) := by
    rw [h1]; exact contDiffAt_ringInverse ℝ (R := (Lin n)) 1

  refine ⟨fun x => P.comp (Ring.inverse (F x)),
    contDiffAt_const.clm_comp (hi.comp v hF), ?_⟩
  have hu : ∀ᶠ x in 𝓝 v, IsUnit (F x) :=
    hF.continuousAt.eventually (Units.isOpen.mem_nhds (by change IsUnit _; simp [h1]))
  filter_upwards [hu] with x hx i
  have e : F x (v i) = x i := by simp [F, hT]
  rw [← e, ContinuousLinearMap.comp_apply]
  change P ((Ring.inverse (F x) * F x) (v i)) = _
  rw [Ring.inverse_mul_cancel _ hx]
  exact hP i

/-- Retractions fitting the square constraint, from room at the collision. -/
lemma retract (hd : 0 < d)
    (q : Sq d) (hq : ∀ x y, q x y = q y x)
    {Q₀ : Sq n} (h₀ : ∀ x y, Q₀ x y = Q₀ y x)
    (ha : Armed (width d) Q₀) :
    ∃ i : V d →L[ℝ] V n, ∃ p : (Sq n) → V n →L[ℝ] V d,
      ContDiffAt ℝ 1 p Q₀ ∧
      ∀ᶠ Q in 𝓝 Q₀, (∀ x, p Q (i x) = x) ∧
        ((∀ x y, Q x y = Q y x) → ∀ x y, p Q (Q (i x) (i y)) = q x y) := by
  obtain ⟨v, hv⟩ := plane Q₀ hd h₀ ha
  let i : V d →L[ℝ] V n := ∑ j, (ContinuousLinearMap.proj j).smulRight (v j)
  let e (j : Fin d) : V d := Pi.single j 1
  have he (x : V d) : ∑ j, x j • e j = x := by ext; simp [e, Pi.single_apply]
  have hie (j : Fin d) : i (e j) = v j := by simp [i, e, Pi.single_apply]
  let w : Fin d ⊕ pairs d → V d := Sum.elim e (fun p => q (e p.1.1) (e p.1.2))
  obtain ⟨g, hg, hg'⟩ := interpolate hv w
  let z (Q : Sq n) : Fin d ⊕ pairs d → V n :=
    Sum.elim v (fun p => Q (v p.1.1) (v p.1.2))

  have hz : ContDiffAt ℝ 1 z Q₀ := by
    refine contDiffAt_pi.mpr ?_
    rintro (j | p)
    · exact contDiffAt_const
    · simp only [z, Sum.elim_inr]
      fun_prop
  change ContDiffAt ℝ 1 g (z Q₀) at hg
  refine ⟨i, g ∘ z, hg.comp Q₀ hz, ?_⟩
  filter_upwards [hz.continuousAt.eventually hg'] with Q h
  set p := g (z Q)
  constructor
  · intro x
    have h1 (j) : p (i (e j)) = e j := by
      rw [hie]; exact h (.inl j)
    change p (i x) = _
    rw [← he x]
    simp only [map_sum, map_smul, h1]
  · intro hQ x y
    have h1 (a b) : p (Q (i (e a)) (i (e b))) = q (e a) (e b) := by
      rw [hie, hie]
      rcases le_total a b with h' | h'
      · exact h (.inr ⟨(a, b), h'⟩)
      · rw [hQ, hq]; exact h (.inr ⟨(b, a), h'⟩)
    change p _ = _
    rw [← he x, ← he y]
    simp only [map_sum, map_smul, sum_apply, smul_apply, h1]

theorem shape (hd : 0 < d)
    (A : Lin d)
    (q : Sq d) (hq : ∀ x y, q x y = q y x)
    (Q : (Lin n) → (Sq n))
    (hs : ∀ᶠ M in 𝓝 (1 : Lin n), ∀ x y, Q M x y = Q M y x)
    (hl : ∃ K, ∃ S ∈ 𝓝 1, LipschitzOnWith K Q S)
    (ha : Armed (width d) (Q 1))
    (D : (Lin n) → Prop) (hD : ∀ᶠ M in 𝓝 (1 : Lin n), D M) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∃ i : V d →L[ℝ] V n, ∃ p : ℝ → V n →L[ℝ] V d,
      ∃ m : ℝ → (Lin n), (∃ K, ∃ S ∈ 𝓝 0, LipschitzOnWith K m S) ∧
        ∀ᶠ σ in 𝓝 0, D (m σ) ∧
          (∀ x, p σ (i x) = x) ∧
          (∀ x y, p σ (Q (m σ) (i x) (i y)) = q x y) ∧
          m σ =
            i.comp ((1 + σ • A).comp (p σ)) + (1 - ε) • (1 - i.comp (p σ)) := by
  obtain ⟨i, p, hp, hp'⟩ := retract hd q hq hs.self_of_nhds ha
  have hQ : Lip Q 1 := hl
  -- m = 1 + ε * (i ∘ p - 1) + σ * (i ∘ A ∘ p)

  let F (q' : Sq n) : ℝ × ℝ →L[ℝ] (Lin n) :=
    ContinuousLinearMap.smulRightL ℝ _ _ (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (i.comp (p q') - 1) +
    ContinuousLinearMap.smulRightL ℝ _ _ (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (i.comp (A.comp (p q')))
  have hF : ContDiffAt ℝ 1 F (Q 1) := by unfold F; fun_prop
  obtain ⟨m, hm, hm'⟩ := implicit (Lip.comp hF.exists_lipschitzOnWith hQ)
  have hm0 : m 0 = 1 := by
    have h := hm'.self_of_nhds
    rwa [map_zero, add_zero] at h
  have hmC : Tendsto m (𝓝 0) (𝓝 1) := hm0 ▸ hm.cont
  have hp'' := hmC.eventually (hQ.cont.eventually hp')
  have hmLip : ∀ᶠ x in 𝓝 0, Lip m x := by
    obtain ⟨K, S, hS, hk⟩ := hm
    filter_upwards [eventually_eventually_nhds.mpr hS] with x hx using ⟨K, S, hx, hk⟩
  have h := hmLip.and (((hmC.eventually hD).and (hmC.eventually hs)).and (hp''.and hm'))
  rw [show (0 : ℝ × ℝ) = (0, 0) from rfl, nhds_prod_eq] at h

  filter_upwards [h.curry] with ε hε
  refine ⟨i, fun σ => p (Q (m (ε, σ))), m ∘ Prod.mk ε,
    Lip.comp (f := Prod.mk ε) (x := (0 : ℝ)) hε.self_of_nhds.1
      (ContDiffAt.exists_lipschitzOnWith (𝕂 := ℝ) (by fun_prop)), ?_⟩
  filter_upwards [hε] with σ hσ
  obtain ⟨-, ⟨hmD, hmS⟩, ⟨hp1, hp2⟩, hmF⟩ := hσ
  refine ⟨hmD, hp1, hp2 hmS, hmF.trans ?_⟩
  ext x : 1
  let H := p (Q (m (ε, σ)))
  change x + (ε • (i (H x) - x) + σ • i (A (H x))) =
    i (H x + σ • A (H x)) + (1 - ε) • (x - i (H x))
  rw [map_add, map_smul, sub_smul, one_smul, smul_sub, smul_sub]
  abel

end

/-!
## Nested spectral cuts

Inside a continuing framed group suppose the action is prescribed in
two blocks, strictly separated by a second cut. The faster block then
gives the frame at the second cut. We use only weighted bounds and the
availability of the splitting at gaps; no regularity of this assignment.
-/
section

open Set Filter Real SmoothBranching.Green
open scoped Topology SmoothBranching.FastInstances

section

lemma vanish (a w : ℕ → ℝ) (C : ℝ) (hC : ∀ i, a i ≤ C * w i)
    (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1)
    (h : ∀ i D, a (i+1) ≤ D * w (i+1) → a i ≤ r * D * w i) :
    a 0 ≤ 0 := by
  have hs (n : ℕ) (i : ℕ) : a i ≤ r^n * C * w i := by
    induction n generalizing i with
    | zero => simpa using hC i
    | succ n ih =>
      rw [pow_succ', mul_assoc r _ C]
      exact h i _ (ih _)
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.1 hr.2).mul_const C).mul_const (w 0)
  simpa using ge_of_tendsto' ht (fun n => hs n 0)

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} {A : Module.End ℝ E} {v : E} {s : ℝ}
    {F : Type} [NormedAddCommGroup F] {z : E → F}

lemma past (hp : p.Valid) (bound : (p.op Gauge.ofNorm).mem z)
    {r} (hr : 0 ≤ r) (low : r < exp s)
    (step : ∀ u, p.mem u → ‖z (A u)‖ ≤ r * ‖z u‖)
    (hv : v ∈ Past p A s) :
    z v = 0 := by
  obtain ⟨K, _, hK⟩ := bound
  obtain ⟨x, ⟨C, _, hC⟩, e, rfl⟩ := (mem_past hp).mp hv
  let w := fun i : ℕ => weight s (-i)
  have hc (i : ℕ) := hC (-i) (neg_nonpos.mpr (Int.natCast_nonneg _))
  have bound (i : ℕ) : ‖z (x (-i))‖ ≤ K * C * w i := by
    rw [mul_assoc]; exact hK (hc i)
  have h := vanish (fun i => ‖z (x (-i))‖) w _ bound (r / exp s)
    ⟨div_nonneg hr (exp_pos _).le, (div_lt_one (exp_pos _)).mpr low⟩
  suffices ‖z (x (-(0 : ℕ)))‖ ≤ 0 by simpa using this
  apply h
  intro i D hi
  have f : -(i : ℤ) = -(↑(i+1 : ℕ) : ℤ) + 1 := by omega
  have g : w i = w (i+1) * exp s := by
    conv_lhs => unfold w; rw [f, w_add]
    simp only [w, weight, Int.cast_one, one_mul]
  rw [f, homogeneous_iff.mp e, g]
  refine (step _ ⟨_, hc (i+1)⟩).trans ((mul_le_mul_of_nonneg_left hi hr).trans ?_)
  rw [div_mul_eq_mul_div, mul_comm (w _) (exp s), ← mul_assoc, ← mul_assoc,
    div_mul_cancel₀ _ (exp_pos _).ne']

lemma stable (hp : p.Valid) (bound : (p.op Gauge.ofNorm).mem z)
    {r} (high : exp s < r)
    (step : ∀ u, p.mem u → r * ‖z u‖ ≤ ‖z (A u)‖)
    (hv : v ∈ Stable p A s) :
    z v = 0 := by
  obtain ⟨K, _, hK⟩ := bound
  obtain ⟨C, hC⟩ := (mem_stable hp).mp hv
  let w := fun i : ℕ => weight s i
  have hr := (exp_pos s).trans high
  have bound (i : ℕ) : ‖z ((A^i) v)‖ ≤ K * C * w i := by
    rw [mul_assoc]; exact hK (hC i)
  suffices ‖z ((A^(0 : ℕ)) v)‖ ≤ 0 by simpa using this
  apply vanish (fun i => ‖z ((A^i) v)‖) w _ bound (exp s / r)
    ⟨(div_pos (exp_pos _) hr).le, (div_lt_one hr).mpr high⟩
  intro i D hi
  rw [pow_succ'] at hi
  have h := (step _ ⟨_, hC i⟩).trans hi
  have g : w (i+1) = w i * exp s := by
    conv_lhs => unfold w; rw [Nat.cast_succ, w_add]
    simp only [w, weight, Int.cast_one, one_mul]
  apply le_of_mul_le_mul_left _ hr
  apply h.trans
  rw [g, ← mul_assoc r, ← mul_assoc r, mul_div_cancel₀ _ hr.ne']
  apply le_of_eq; ac_rfl

end

lemma post {E F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {p : Gauge E} {f : E → F}
    (g : F →L[ℝ] G) (h : (p.op Gauge.ofNorm).mem f) :
    (p.op Gauge.ofNorm).mem (g ∘ f) := by
  obtain ⟨M,h⟩ := h
  have g' : Gauge.ofNorm.op Gauge.ofNorm g ‖g‖ :=
    ⟨norm_nonneg _, fun _ _ h => g.le_opNorm_of_le h⟩
  exact ⟨_, Gauge.op_comp g' h⟩

open SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Micro Stabilization.Branching.Micro

variable {I : Type} [Fintype I] (x : Return I)
    {n d : ℕ} (R : Phase (I → ℝ) →ₗ[ℝ] V n)

lemma intertwine {s : ℝ} (g : x.AtGap s) (h : x.Reads R)
    {v} (hv : (x.X 32).mem v) :
    x.get R (x.A v) = x.action R (x.get R v) := by
  obtain ⟨_, hs⟩ := g.split
  change R (x.proj (x.A v)) = R (x.A (x.emb R (R (x.proj v))))
  rw [hs.comm hv, h.emb_read (hs.projects.mem v)]

/-- Restrict to a faster block with a subdominant scalar complementary block.
The smaller frame is read using any fixed extension of the coordinates on that
faster block. -/
theorem nested [DecidableEq I] [Return.API] {s : ℝ}
    (g : x.AtGap s) (h : x.Reads R)
    (β : ℝ) (icy : ({x with β := β} : Return I).Frozen s) (grow : x.β ≤ β)
    (i : V d →L[ℝ] V n) (q q' : V n →L[ℝ] V d)
    (qi : ∀ z, q (i z) = z) (qi' : ∀ z, q' (i z) = z)
    (A : V d →L[ℝ] V d) (c : ℝ)
    (act : x.action R = i.comp (A.comp q) + c • (1 - i.comp q))
    (lo : |c| < exp (β * x.P))
    (hi : ∃ r, exp (β * x.P) < r ∧ ∀ z, r * ‖z‖ ≤ ‖A z‖) :
    let y := {x with β := β}
    let S := q'.toLinearMap ∘ₗ R
    y.gap ∧ y.Reads S ∧ y.action S = A ∧
      (∀ z, y.emb S z = x.emb R (i z)) ∧
      (∀ v, (x.X 32).mem v → y.get S v = q (x.get R v)) := by
  intro y S
  obtain ⟨r,hr,hA⟩ := hi
  have hp : (x.X 32).Valid := Shop.state_valid
  have grow' : x.rate ≤ y.rate :=
    mul_le_mul_of_nonneg_right grow icy.toBase.pos.le
  let t := 1 - i.comp q
  have cost : ((x.X 32).op Gauge.ofNorm).mem (x.get R) :=
    let ⟨_,b⟩ := (g.frame h).bound
    ⟨_,b.get⟩
  have act' (z) : x.action R z = i (A (q z)) + c • (z - i (q z)) := by rw [act]; rfl
  have qa (z) : q (x.action R z) = A (q z) := by
    rw [act', map_add, map_smul, map_sub, qi, qi, sub_self, smul_zero, add_zero]
  have ta (z) : t (x.action R z) = c • t z := by
    change x.action R z - i (q (x.action R z)) = _
    rw [qa, act', add_sub_cancel_left]
    rfl

  have old : y.past ≤ x.past := past_anti hp grow'
  have read {v} (hv : v ∈ y.past) : x.get R v = R v := by
    obtain ⟨_, hs⟩ := g.split
    exact congrArg R (hs.projects.fixes (old hv))
  have restrict {v} (hv : v ∈ y.past) : R v = i (q (x.get R v)) := by
    rw [← read hv]
    apply sub_eq_zero.mp
    refine past (A := x.A) (v := v) (z := t ∘ x.get R) hp (post t cost) (abs_nonneg c) lo ?_ hv
    intro u hu
    change ‖t (x.get R (x.A u))‖ ≤ |c| * ‖t (x.get R u)‖
    rw [intertwine x R g h hu, ta, norm_smul, Real.norm_eq_abs]
  have annihilate {v} (hv : v ∈ y.stable) : q (x.get R v) = 0 := by
    refine stable (A := x.A) (v := v) (z := q ∘ x.get R) hp (post q cost) hr ?_ hv
    intro u hu
    change r * ‖q (x.get R u)‖ ≤ ‖q (x.get R (x.A u))‖
    rw [intertwine x R g h hu, qa]
    exact hA _

  have gap : y.gap := Submodule.disjoint_def.mpr fun v hp hs => by
    have e := h.emb_read (old hp)
    rw [restrict hp, annihilate hs, map_zero, map_zero] at e
    exact e.symm
  obtain ⟨_, hs⟩ := (icy.spectral.atGap gap).split
  have S_eq {v} (hv : v ∈ y.past) : S v = q (x.get R v) := by
    change q' (R v) = _
    rw [restrict hv, qi']
  have span {v} (hv : v ∈ y.past) : x.emb R (i (S v)) = v := by
    rw [S_eq hv, ← restrict hv, h.emb_read (old hv)]
  have get v (hv : (x.X 32).mem v) : y.get S v = q (x.get R v) := by
    have z := annihilate (hs.stable hv)
    rw [map_sub, map_sub, sub_eq_zero] at z
    exact (S_eq (hs.projects.mem v)).trans z.symm
  have reads : y.Reads S := by
    refine ⟨post q' h.bound, mapsTo_univ .., fun v hv w hw e => ?_, ?_⟩
    · have z := span hv
      rw [e, span hw] at z
      exact z.symm
    · intro z _
      refine ⟨_, hs.projects.mem (x.emb R (i z)), ?_⟩
      change y.get S (x.emb R (i z)) = z
      exact (get _ (past_mem hp (h.emb_mem _))).trans
        ((congrArg q ((g.frame h).frames.left (i z))).trans (qi z))

  have emb z : y.emb S z = x.emb R (i z) := by
    have e := span (reads.emb_mem z)
    rw [reads.read_emb] at e
    exact e.symm
  refine ⟨gap, reads, ?_, emb, get⟩
  ext z : 1
  change q' (R (x.A (y.emb S z))) = _
  rw [emb]
  change q' (x.action R (i z)) = _
  rw [act', qi, sub_self, smul_zero, add_zero, qi']

end

/-! ## Assembly -/
section

open Filter Set Real SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.East
open scoped Topology SmoothBranching.FastInstances

local notation "End" d:arg => V d →L[ℝ] V d

variable {d n : ℕ}

lemma high (A : End d) {b : ℝ} (hb : b < 1) :
    ∀ᶠ σ : ℝ in 𝓝 0, ∃ r, b < r ∧ ∀ z, r * ‖z‖ ≤ ‖(1 + σ • A) z‖ := by
  have hc : Continuous (fun σ : ℝ => 1 - ‖σ • A‖) := by fun_prop
  have hl : b < 1 - ‖(0 : ℝ) • A‖ := by simpa using hb
  refine (hc.continuousAt.eventually (Ioi_mem_nhds hl)).mono ?_
  intro σ h
  refine ⟨1 - ‖σ • A‖, h, fun z => ?_⟩
  rw [sub_mul, one_mul]
  refine sub_le_iff_le_add.mpr ?_
  have he : ‖z‖ ≤ ‖(1 + σ • A) z‖ + ‖(σ • A) z‖ := by
    simpa using norm_sub_le ((1 + σ • A) z) ((σ • A) z)
  exact he.trans (by gcongr; exact (σ • A).le_opNorm z)

lemma cut {ε P β : ℝ} (he : ε ∈ Ioo (0 : ℝ) 1) (hβ : β < 0) :
    ∃ b ∈ Ioo β 0, |1 - ε| < exp (b * P) := by
  have hc : Continuous (fun b => exp (b * P)) := by fun_prop
  have hl : |1 - ε| < exp (0 * P) := by
    rw [abs_of_pos (sub_pos.mpr he.2), zero_mul, exp_zero]
    exact sub_lt_self _ he.1
  have ev : ∀ᶠ b in 𝓝[<] 0, b ∈ Ioo β 0 ∧ |1 - ε| < exp (b * P) :=
    Eventually.and (Ioo_mem_nhdsLT hβ)
      (nhdsWithin_le_nhds (hc.continuousAt.eventually (Ioi_mem_nhds hl)))
  exact ev.exists

/-- Starting with a neutral group with a rich quadratic part, and control
of its linear action by perturbations of the station, realize a prescribed
action (near identity) and quadratic on a smaller group by moving all
complementary directions strictly inside. Cf. IV Hp2.2.
-/
public theorem realize [Return.API] [BaseAPI] [Square.API]
    (hd : 0 < d) (A : End d) (Q : V d →L[ℝ] End d)
    (symm : ∀ x y, Q x y = Q y x)
    {θ γ P k} (s : (End n) → Setup) (u : (End n) → Ground (Ten ℝ))
    {β} (hβ : β < (0 : ℝ)) {R : Reader n}
    (disk : ∀ᶠ M in 𝓝 1, Frame θ γ P k (s M) (u M) β R ∧
      (ret γ P β (s M) (u M)).action R = M)
    (armed : Armed (width d) ((cell (s 1) (u 1)).square γ P β R))
    (lip : ∃ K, ∃ S ∈ 𝓝 1, LipschitzOnWith K (fun M =>
      (cell (s M) (u M)).square γ P β R) S)
    {D : (End n) → Prop} (hD : ∀ᶠ M in 𝓝 1, D M) :
    ∃ β' ∈ Set.Ioo β 0, ∃ R' : Reader d, ∃ m : ℝ → End n,
      (∃ K, ∃ S ∈ 𝓝 0, LipschitzOnWith K m S) ∧
      ∀ᶠ σ in 𝓝 0,
        D (m σ) ∧
        Frame θ γ P k (s (m σ)) (u (m σ)) β' R' ∧
        (ret γ P β' (s (m σ)) (u (m σ))).action R' = 1 + σ • A ∧
        (cell (s (m σ)) (u (m σ))).square γ P β' R' = Q := by
  let W := fun M : End n => (cell (s M) (u M)).square γ P β R
  have ws : ∀ᶠ M in 𝓝 1, ∀ x y, W M x y = W M y x :=
    disk.mono fun _ h => h.1.packet.facts.symm
  have hP : 0 < P := zero_lt_one.trans_le disk.self_of_nhds.1.one
  have shaped := shape hd A Q symm W ws lip armed _ (hD.and disk)
  have evε : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨ε,he,i,q,m,ml,ev⟩ := (evε.and (shaped.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨b,hb,hlo⟩ := cut (P := P) he hβ
  have qi' : ∀ z, q 0 (i z) = z := ev.self_of_nhds.2.1
  let S := (q 0).toLinearMap ∘ₗ R
  refine ⟨b,hb,S,m,ml,?_⟩

  have e : exp (b * P) < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hb.2 hP)
  filter_upwards [ev, high A e] with σ h hi
  obtain ⟨⟨dσ,r,act⟩,qi,w,step⟩ := h
  have rate := r.rate.trans hb.1.le
  obtain ⟨gap, reads, action, emb, get⟩ := nested _ R r.atGap r.reads b
    (r.toBase.frozen_ret rate) hb.1.le i (q σ) (q 0) qi qi'
    _ _ (act.trans step) hlo hi
  have r' : Frame θ γ P k (s (m σ)) (u (m σ)) b S := ⟨r.toStable, rate, gap, reads⟩
  refine ⟨dσ,r',action,?_⟩
  ext x y : 2
  have h := r.packet.facts
  have eq := w x y
  dsimp only [W] at eq
  rw [h.square] at eq
  rw [r'.packet.facts.square]
  -- Here the recoil for the smaller frame is evaluated at old mode data
  change ∀ z, ((cell (s (m σ)) (u (m σ))).ret γ P b).emb S z =
    ((cell (s (m σ)) (u (m σ))).ret γ P β).emb R (i z) at emb
  rw [emb, emb]
  have level : (32 : ℝ) ≤ k - 200 :=
    le_sub_iff_add_le.mpr ((by norm_num : (32 : ℝ)+200 ≤ (600000 : ℕ)).trans
      (Nat.cast_le.mpr r.low))
  exact (get _ (Shop.state_mem_of_le (h.recoil_mem (i x) (i y)) level)).trans eq

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Split
