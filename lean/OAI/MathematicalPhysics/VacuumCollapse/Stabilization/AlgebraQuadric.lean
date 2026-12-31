module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Projective zero sets

Real projective subsets are specified on nonzero representatives.
An isomorphism of Veronese type will be given explicitly: a homogeneous
polynomial tuple nonvanishing away from zero, with inverse locally given by
linear tuples.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

set_option autoImplicit false

public section
noncomputable section

open SmoothBranching

variable {m d : ℕ}

@[expose] def quadraticLocus (Q : V d →L[ℝ] V d →L[ℝ] V d) : Set (V d) :=
  {x | x ≠ 0 ∧ Q x x = 0}

/-- Intersection of an arbitrary family of real quadrics. -/
@[expose] def QuadricIntersection (s : Set (V d)) : Prop :=
  ∃ S : Set (V d →L[ℝ] V d →L[ℝ] ℝ),
    s = {x | x ≠ 0 ∧ ∀ B ∈ S, B x x = 0}

/-- Real projective algebraic set (set-theoretic). -/
@[expose] def ProjectiveAlgebraic (s : Set (V m)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin m) ℝ), (∀ p ∈ S, ∃ n, p.IsHomogeneous n) ∧
    s = {x | x ≠ 0 ∧ ∀ p ∈ S, MvPolynomial.eval x p = 0}

@[expose] def veronese {D : ℕ} (e : Fin d ≃ (Fin D → Fin m)) (x : V m) : V d :=
  fun j => ∏ i, x (e j i)

/-- The projective set `t` is real-algebraically isomorphic to `s` via
the Veronese map (in full tensor coordinates), with local linear inverses:
each `P` works up to scaling on the Zariski-open where `P` is nonzero. -/
@[expose] def ViaVeronese (s : Set (V m)) (t : Set (V d)) : Prop :=
  ∃ (D : ℕ) (e : Fin d ≃ (Fin D → Fin m)), 0 < D ∧
    t = {y | ∃ x ∈ s, ∃ c : ℝ, c ≠ 0 ∧ y = c • veronese e x} ∧
    (∀ x : V m, x ≠ 0 → veronese e x ≠ 0) ∧
    ∀ y ∈ t, ∃ P : V d →L[ℝ] V m, P y ≠ 0 ∧
      ∀ x, ∃ c : ℝ, P (veronese e x) = c • x

section compression
open Set Module

variable {n : ℕ}

-- If n > d we can lower target dimension, choosing as kernel a line
-- avoiding the quadratic image (the union with its negative still has
-- Hausdorff dimension ≤ d).

private theorem avoid (h : d < n) (B : V d →L[ℝ] V d →L[ℝ] V n) :
    ∃ v : V n, v ≠ 0 ∧ ∀ x, B x x ∈ ℝ ∙ v → B x x = 0 := by
  let q := fun x => B x x
  have hd : ContDiff ℝ 1 q := B.contDiff.clm_apply contDiff_id
  have hsmall : range q ∪ range (fun x => -q x) ≠ univ := by
    intro he
    have hb := max_le hd.differentiable_one.dimH_range_le hd.neg.differentiable_one.dimH_range_le
    rw [← dimH_union, he, Real.dimH_univ_pi_fin, finrank_fin_fun] at hb
    exact (not_le.mpr h) (by exact_mod_cast hb)
  obtain ⟨v, hv⟩ := Set.nonempty_compl.mpr hsmall
  refine ⟨v, fun he => hv (.inl ⟨0, by simp [he, q]⟩), ?_⟩
  intro x hx
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
  by_cases h0 : c = 0
  · rw [← hc, h0, zero_smul]
  have he (a : ℝ) (ha : 0 ≤ a) : q (√a • x) = (a * c) • v := by
    simp only [q, map_smul, smul_apply, ← hc, smul_smul,
      ← mul_assoc, Real.mul_self_sqrt ha]
  exfalso
  apply hv
  rcases le_total 0 c⁻¹ with hc' | hc'
  · exact .inl ⟨_, by rw [he _ hc', inv_mul_cancel₀ h0, one_smul]⟩
  · exact .inr ⟨_, by dsimp only; rw [he _ (neg_nonneg.mpr hc')]; simp [h0]⟩

private theorem drop_line (v : V (n + 1)) (hv : v ≠ 0) :
    ∃ T : V (n + 1) →L[ℝ] V n, ∀ y, T y = 0 → y ∈ ℝ ∙ v := by
  let e : ((V (n + 1)) ⧸ (ℝ ∙ v)) ≃ₗ[ℝ] V n := LinearEquiv.ofFinrankEq _ _ (by
    rw [Submodule.finrank_quotient, finrank_fin_fun, finrank_fin_fun,
        finrank_span_singleton hv, Nat.add_sub_cancel])
  refine ⟨(e.toLinearMap.comp (ℝ ∙ v).mkQ).toContinuousLinearMap, fun y h => ?_⟩
  exact (Submodule.Quotient.mk_eq_zero _).mp ((map_eq_zero_iff _ e.injective).mp h)

private theorem compress (hn : d ≤ n) (B : V d →L[ℝ] V d →L[ℝ] V n) :
    ∃ C : V d →L[ℝ] V d →L[ℝ] V d, ∀ x, C x x = 0 ↔ B x x = 0 := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨B, fun _ => .rfl⟩
  | succ n hn ih =>
    obtain ⟨v, hv, h⟩ := avoid (Nat.lt_succ_of_le hn) B
    obtain ⟨T, ht⟩ := drop_line v hv
    obtain ⟨C, hc⟩ := ih ((ContinuousLinearMap.compL ℝ _ _ _ T).comp B)
    refine ⟨C, fun x => (hc x).trans ?_⟩
    change T (B x x) = 0 ↔ _
    exact ⟨fun hx => h _ (ht _ hx), fun hx => by rw [hx, map_zero]⟩

private theorem padded {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (S : Set E) (d : ℕ) :
    ∃ n ≥ d, ∃ b : Fin n → E, ∀ K : Submodule ℝ E, (∀ i, b i ∈ K) ↔ S ⊆ K := by
  obtain ⟨m, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (Submodule.span ℝ S))
  refine ⟨m + d, Nat.le_add_left _ _, Fin.append a (fun _ => 0), fun K => ?_⟩
  rw [← Submodule.span_le, ← ha, Submodule.span_le, range_subset_iff]
  constructor
  · exact fun h i => by simpa using h (i.castAdd d)
  · intro h i
    cases i using Fin.addCases with
    | left j => simpa using h j
    | right j => simp

open ContinuousLinearMap

private theorem realize (S : Set (V d →L[ℝ] V d →L[ℝ] ℝ)) :
    ∃ C : V d →L[ℝ] V d →L[ℝ] V d, ∀ x, C x x = 0 ↔ ∀ B ∈ S, B x x = 0 := by
  obtain ⟨n, hn, b, hb⟩ := padded S d
  let A : V d →L[ℝ] V d →L[ℝ] V n :=
    (piEquivL ℝ _ _).toContinuousLinearMap.comp (ContinuousLinearMap.pi b)
  obtain ⟨C, hc⟩ := compress hn A
  refine ⟨C, fun x => (hc x).trans (funext_iff.trans ?_)⟩
  exact hb (((apply ℝ ℝ x).comp (apply ℝ _ x)).ker)

/-- Real projective zero sets of d quadratic equations in d variables
are exactly arbitrary intersections of quadrics. -/
theorem quadric_iff (s : Set (V d)) :
    QuadricIntersection s ↔
      ∃ Q : V d →L[ℝ] V d →L[ℝ] V d, (∀ x y, Q x y = Q y x) ∧
        s = quadraticLocus Q := by
  constructor
  · rintro ⟨S, rfl⟩
    obtain ⟨C, hc⟩ := realize S
    refine ⟨C + C.flip, fun x y => add_comm (C x y) (C y x), Set.ext fun x => ?_⟩
    change (_ ∧ _) ↔ _ ∧ C x x + C x x = 0
    rw [← two_smul ℝ, smul_eq_zero_iff_right (by norm_num), hc]
  · rintro ⟨Q, -, rfl⟩
    let B : Fin d → V d →L[ℝ] V d →L[ℝ] ℝ :=
      fun i => (compL ℝ _ _ _ (proj i)).comp Q
    refine ⟨range B, Set.ext fun x => and_congr_right (fun _ => ?_)⟩
    rw [Set.forall_mem_range]
    exact funext_iff

end compression

section veronese
open Function hiding eval
open ContinuousLinearMap
variable {D : ℕ} (e : Fin d ≃ (Fin D → Fin m))

private def Hull (s : Set (V m)) (y : V d) : Prop :=
  ∀ B : V d →L[ℝ] V d →L[ℝ] ℝ, (∀ x ∈ s, B (veronese e x) (veronese e x) = 0) → B y y = 0

private theorem ver_nonzero (x : V m) (hx : x ≠ 0) : veronese e x ≠ 0 := by
  obtain ⟨j, hj : x _ ≠ 0⟩ := not_forall.mp (funext_iff.not.mp hx)
  intro h
  simpa [veronese, hj] using congrFun h (e.symm (fun _ => j))

-- Columns give local projective inverses.

private def Projects (P : V d →L[ℝ] V m) : Prop :=
  ∀ x, ∃ c : ℝ, P (veronese e x) = c • x

private def column (a : Fin D → Fin m) (i : Fin D) : V d →L[ℝ] V m :=
  ContinuousLinearMap.pi fun j => proj (e.symm (update a i j))

private theorem column_proj (a : Fin D → Fin m) (i : Fin D) :
    Projects e (column e a i) := by
  intro x
  refine ⟨∏ k ∈ Finset.univ.erase i, x (a k), funext fun j => ?_⟩
  change veronese e x (e.symm (update a i j)) = _ * x j
  rw [veronese, Equiv.apply_symm_apply,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self]
  congr 1
  exact Finset.prod_congr rfl (fun k hk => by rw [update_of_ne (Finset.mem_erase.mp hk).1])

private theorem patch (hD : 0 < D) (y : V d) (hy : y ≠ 0) :
    ∃ P, Projects e P ∧ ∃ l, P y l = 1 := by
  obtain ⟨j, hj : y _ ≠ 0⟩ := not_forall.mp (funext_iff.not.mp hy)
  let i : Fin D := ⟨0, hD⟩
  refine ⟨(y j)⁻¹ • column e (e j) i, fun x => ?_, e j i, ?_⟩
  · obtain ⟨c, hc⟩ := column_proj e (e j) i x
    rw [smul_apply, hc, smul_smul]
    exact ⟨_, rfl⟩
  · change _ * y (e.symm (update (e j) i (e j i))) = _
    rw [update_eq_self, Equiv.symm_apply_apply, inv_mul_cancel₀ hj]

variable {e} {s : Set (V m)} {y : V d}

private theorem minor (h : Hull e s y)
    {P Q : V d →L[ℝ] V m} (hp : Projects e P) (hq : Projects e Q) (i j : Fin m) :
    P y i * Q y j = P y j * Q y i := by
  apply sub_eq_zero.mp
  apply h (((proj i).comp P).smulRight ((proj j).comp Q) -
    ((proj j).comp P).smulRight ((proj i).comp Q))
  intro x _
  change P (veronese e x) i * Q (veronese e x) j -
    P (veronese e x) j * Q (veronese e x) i = _
  obtain ⟨c, hc⟩ := hp x
  obtain ⟨d', hd⟩ := hq x
  simp only [hc, hd, Pi.smul_apply, smul_eq_mul]
  exact sub_eq_zero.mpr (by ac_rfl)

-- All columns lie on one line. Repeatedly use this to reconstruct
-- any entry from a diagonal entry.

private theorem recover (h : Hull e s y)
    {P : V d →L[ℝ] V m} (hp : Projects e P) {l : Fin m} (hl : P y l = 1) :
    ∃ c : ℝ, y = c • veronese e (P y) := by
  let c := y (e.symm fun _ => l)
  suffices ∀ (I : Finset (Fin D)) (a : Fin D → Fin m), (∀ i ∉ I, a i = l) →
      y (e.symm a) = c * ∏ i ∈ I, P y (a i) by
    refine ⟨c, funext fun j => ?_⟩
    change _ = c * ∏ i, P y (e j i)
    simpa only [Equiv.symm_apply_apply] using this Finset.univ (e j) (by simp)
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro a ha
    rw [show a = fun _ => l from funext fun i => ha i (by simp),
        Finset.prod_empty, mul_one]
  | @insert i I hi ih =>
    intro a ha
    have hm := minor h hp (column_proj e a i) l (a i)
    change _ * y (e.symm (update a i (a i))) = _ * y (e.symm (update a i l)) at hm
    rw [update_eq_self, hl, one_mul] at hm
    rw [hm, ih, Finset.prod_insert hi, mul_left_comm]
    · congr 2
      apply Finset.prod_congr rfl
      intro j hj
      rw [update_of_ne (show j ≠ i from fun e' => hi (e' ▸ hj))]
    · intro j hj
      by_cases e' : j = i
      · rw [e', update_self]
      rw [update_of_ne e', ha j (by simp [e', hj])]

open MvPolynomial

private theorem to_linear (e : Fin d ≃ (Fin D → Fin m))
    {p : MvPolynomial (Fin m) ℝ} (hp : p.IsHomogeneous D) :
    ∃ L : V d →L[ℝ] ℝ, ∀ x, L (veronese e x) = eval x p := by
  change p ∈ homogeneousSubmodule (Fin m) ℝ D at hp
  rw [← homogeneousSubmodule_one_pow, homogeneousSubmodule_one_eq_span_X,
      Submodule.span_pow] at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨f, hf, rfl⟩ := Set.mem_pow_iff_prod.mp hp
    choose a ha using hf
    refine ⟨proj (e.symm a), fun x => ?_⟩
    change veronese e x _ = _
    rw [veronese, Equiv.apply_symm_apply, map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [← ha i, eval_X]
  | zero => exact ⟨0, fun x => (map_zero _).symm⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨L, hL⟩ := h₁
    obtain ⟨K, hK⟩ := h₂
    exact ⟨L + K, fun x => by rw [map_add, ← hL, ← hK]; rfl⟩
  | smul a p _ ih =>
    obtain ⟨L, hL⟩ := ih
    exact ⟨a • L, fun x => by rw [smul_apply, hL, smul_eq_C_mul, map_mul, eval_C]; rfl⟩

private theorem single_degree (hs : ProjectiveAlgebraic s) :
    (∀ x ∈ s, x ≠ 0) ∧
    ∃ D : ℕ, 0 < D ∧ ∀ v : V m, v ≠ 0 →
      (∀ p : MvPolynomial (Fin m) ℝ, p.IsHomogeneous D →
        (∀ x ∈ s, eval x p = 0) → eval v p = 0) → v ∈ s := by
  obtain ⟨S, hS, rfl⟩ := hs
  obtain ⟨T, hsub, hspan⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial (Fin m) ℝ) S).mp
      (IsNoetherian.noetherian _)
  choose n hn using fun p : T => hS _ (hsub p.property)
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  refine ⟨fun _ hx => hx.1, N + 1, Nat.succ_pos _, fun v hv h => ⟨hv, ?_⟩⟩
  obtain ⟨j, hj : v _ ≠ 0⟩ := not_forall.mp (funext_iff.not.mp hv)
  change S ⊆ (RingHom.ker (eval v) : Set _)
  rw [← Submodule.span_le, hspan, Submodule.span_le]
  intro p hp
  let k := N + 1 - n ⟨p, hp⟩
  have hle : n ⟨p, hp⟩ ≤ N + 1 := (hN (Set.mem_range_self _)).trans (Nat.le_succ _)
  have hom := (isHomogeneous_X_pow j k).mul (hn ⟨p, hp⟩)
  rw [show k + _ = _ from Nat.sub_add_cancel hle] at hom
  have hz := h _ hom (fun x hx => by rw [map_mul, hx.2 p (hsub hp), mul_zero])
  rw [map_mul, map_pow, eval_X] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero k hj)

-- If a homogeneous polynomial of degree D vanishes on s,
-- square its linearization for an additional quadric.

private theorem hull_root (h : Hull e s y) {c : ℝ} {v : V m} (hc : c ≠ 0)
    (hv : y = c • veronese e v)
    (p : MvPolynomial (Fin m) ℝ) (hp : p.IsHomogeneous D)
    (hz : ∀ x ∈ s, eval x p = 0) :
    eval v p = 0 := by
  obtain ⟨L, hL⟩ := to_linear e hp
  have hm : L y * L y = 0 := by
    apply h (L.smulRight L)
    intro x hx
    change L _ * L _ = 0
    rw [hL, hz x hx, zero_mul]
  rw [mul_self_eq_zero, hv, map_smul, hL] at hm
  exact (smul_eq_zero_iff_right hc).mp hm

end veronese

/-- Every real projective algebraic set is real-algebraically isomorphic
to an intersection of quadrics; explicit Veronese type isomorphism. -/
theorem projective_quadric (hm : 0 < m) (s : Set (V m)) (hs : ProjectiveAlgebraic s) :
    ∃ (d : ℕ) (t : Set (V d)), 0 < d ∧ QuadricIntersection t ∧ ViaVeronese s t := by
  obtain ⟨hs0, D, hD, h⟩ := single_degree hs
  let d := Fintype.card (Fin D → Fin m)
  let e : Fin d ≃ (Fin D → Fin m) := (Fintype.equivFin _).symm
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨d, {y | y ≠ 0 ∧ Hull e s y}, Fintype.card_pos, ?_,
    D, e, hD, Set.ext (fun y => ?_), ver_nonzero e, fun y hy => ?_⟩
  · exact ⟨{B | ∀ x ∈ s, B (veronese e x) (veronese e x) = 0}, rfl⟩
  · constructor
    · rintro ⟨hy, hy'⟩
      obtain ⟨P, hp, l, hl⟩ := patch e hD y hy
      obtain ⟨c, hr⟩ := recover hy' hp hl
      have hc : c ≠ 0 := fun he => hy (hr.trans (by rw [he, zero_smul]))
      have hn : P y ≠ 0 := fun he => by simp [he] at hl
      exact ⟨P y, h _ hn (hull_root hy' hc hr), c, hc, hr⟩
    · rintro ⟨x, hx, c, hc, rfl⟩
      refine ⟨smul_ne_zero hc (ver_nonzero e x (hs0 x hx)), fun B hB => ?_⟩
      rw [map_smul, map_smul, smul_apply, hB x hx, smul_zero, smul_zero]
  · obtain ⟨P, hp, l, hl⟩ := patch e hD y hy.1
    exact ⟨P, fun he => by simp [he] at hl, hp⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
