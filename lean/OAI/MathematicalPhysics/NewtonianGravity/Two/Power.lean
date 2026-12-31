module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Ops
import OAI.MathematicalPhysics.NewtonianGravity.Two.Calculus
import Mathlib.Analysis.Calculus.Deriv.Comp

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two
variable {d : ℕ}

@[expose] public section
/-! ## Word budgets -/

/-- One fixed budget on length and times. -/
structure Modest (B : ℕ) (w : Word d) : Prop where
  length : w.length ≤ B
  times : ∀ a ∈ w, |a.2| ≤ B

namespace Modest

variable {B C : ℕ} {v w : Word d}

theorem nil : Modest B ([] : Word d) :=
  ⟨Nat.zero_le _, fun _ h => (List.not_mem_nil h).elim⟩

theorem mono (h : Modest B w) (hb : B ≤ C) : Modest C w :=
  ⟨h.length.trans hb, fun a ha => (h.times a ha).trans (Nat.cast_le.mpr hb)⟩

theorem append (h : Modest B v) (k : Modest C w) : Modest (B + C) (v ++ w) where
  length := by rw [List.length_append]; exact Nat.add_le_add h.length k.length
  times := List.forall_mem_append.mpr
    ⟨(h.mono (Nat.le_add_right ..)).times, (k.mono (Nat.le_add_left ..)).times⟩

theorem of_prefix (h : Modest B w) (hv : v <+: w) : Modest B v :=
  ⟨hv.length_le.trans h.length, fun _ ha => h.times _ (hv.subset ha)⟩

theorem rev (h : Modest B w) : Modest B w.rev where
  length := by rw [Word.length_rev]; exact h.length
  times := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact (abs_neg _).le.trans (h.times _ (List.mem_reverse.mp hb))

theorem exists_bound (w : Word d) : ∃ B, Modest B w := by
  obtain ⟨t, ht⟩ := (w.finite_toSet.image (fun a => |a.2|)).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt t
  refine ⟨max w.length n, le_max_left .., fun a ha => ?_⟩
  exact (ht (Set.mem_image_of_mem _ ha)).trans (hn.le.trans (Nat.cast_le.mpr (le_max_right ..)))

theorem sing (hb : 1 ≤ B) (g : Gen d) {t : ℝ} (ht : |t| ≤ B) :
    Modest B [(g, t)] :=
  ⟨hb, fun _ h => List.mem_singleton.mp h ▸ ht⟩

theorem budget (R : ℝ) (g : Gen d) :
    ∃ B, ∀ t, |t| ≤ R → Modest B [(g, t)] := by
  obtain ⟨B, hB⟩ := exists_nat_gt (max R 0)
  have hb : 0 < B := Nat.cast_pos.mp ((le_max_right ..).trans_lt hB)
  exact ⟨B, fun _ ht => sing hb g (ht.trans ((le_max_left ..).trans hB.le))⟩

end Modest

end

namespace Word

/-! ## Two-position algebra -/

namespace Surgery

variable (i j : Fin d) (A B C D : ℝ → ℝ → ℝ)

/-- Subtract momenta in pairs i,j according to functions of their positions. -/
def kick (z : PC d) : PC d :=
  z - A (z.1 i) (z.1 j) • eP i - B (z.1 i) (z.1 j) • eP j

theorem kick_add (z : PC d) :
    kick i j C D (kick i j A B z) =
      kick i j (fun x y => A x y + C x y) (fun x y => B x y + D x y) z := by
  have h : (kick i j A B z).1 = z.1 := by
    simp only [kick, Prod.fst_sub, eP, Prod.smul_mk, smul_zero, sub_zero]
  rw [kick, h, kick, kick, add_smul, add_smul]
  abel

theorem kick_mix (t : ℝ) (z : PC d) :
    (Gen.mix i j).step t z =
      kick i j (fun _ y => t * y) (fun x _ => t * x) z := by
  rw [Gen.step, Gen.X, smul_neg, smul_add, smul_smul, smul_smul, add_comm (_ • eP j),
    ← sub_eq_add_neg, sub_add_eq_sub_sub, kick]

theorem kick_qc (t : ℝ) (z : PC d) :
    (Gen.qc j).step t z =
      kick i j (fun _ _ => 0) (fun _ y => t * y ^ 2) z := by
  rw [Gen.step, Gen.X, smul_neg, smul_smul, ← sub_eq_add_neg, kick, zero_smul, sub_zero]

theorem kick_flip (z : PC d) :
    kick i j A B z = kick j i (fun x y => B y x) (fun x y => A y x) z := by
  rw [kick, kick, sub_right_comm]

variable (u v : ℝ → ℝ)

/-- Triangular map; for distinct i,j and v = u', this is a cotangent lift. -/
def tri (z : PC d) : PC d :=
  z + u (z.1 i) • eQ j - (v (z.1 i) * z.2 j) • eP i

variable {i j}

theorem kick_tri (h : i ≠ j) (z : PC d) :
    kick i j A B (tri i j u v z) =
      tri i j u v
        (kick i j (fun x y => A x (y + u x) + v x * B x (y + u x))
          (fun x y => B x (y + u x)) z) := by
  have k₁ (A B : ℝ → ℝ → ℝ) : (kick i j A B z).1 = z.1 := by
    simp only [kick, Prod.fst_sub, Prod.smul_fst, eP, smul_zero, sub_zero]
  have k₂ (A B : ℝ → ℝ → ℝ) : (kick i j A B z).2 j = z.2 j - B (z.1 i) (z.1 j) := by
    simp only [kick, Prod.snd_sub, Prod.smul_snd, eP, Pi.sub_apply, Pi.smul_apply,
      Pi.single_eq_of_ne h.symm, mul_zero, sub_zero, Pi.single_eq_same, smul_eq_mul, mul_one]
  have t : (tri i j u v z).1 = z.1 + Pi.single j (u (z.1 i)) := by
    simp only [tri, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, eP, eQ, smul_zero, sub_zero,
      ← Pi.single_smul, smul_eq_mul, mul_one]
  conv_rhs => rw [tri, k₁, k₂, kick, mul_sub, add_smul, sub_smul]
  rw [kick, t, Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne h, add_zero,
    Pi.single_eq_same, tri]
  abel

theorem kick_turn (h : i ≠ j) (z : PC d) :
    kick i j (fun x y => v x * y) (fun x _ => u x) ((turn j 1).act z) =
      (turn j 1).act (tri i j u v z) := by
  have a : OnPair j (turn j 1) (fun z => (z.2, -z.1)) (fun z => -(z.1 * z.2)) := by
    simpa only [inv_one, one_mul] using onPair_turn j one_ne_zero
  have ai : ((turn j 1).act z).1 i = z.1 i := congrArg Prod.fst (a.there h z)
  have aj : ((turn j 1).act z).1 j = z.2 j := congrArg Prod.fst (a.here z)
  rw [kick, ai, aj, tri]
  have pair_sub (k : Fin d) (z w : PC d) :
      pcPair k (z - w) = pcPair k z - pcPair k w := rfl
  apply pcPair_ext
  intro k
  rw [pair_sub, pair_sub, pcPair_smul, pcPair_smul]
  by_cases e : k = j
  · subst k
    rw [a.here, a.here, pair_sub, pcPair_add, pcPair_smul, pcPair_smul]
    simp only [pcPair, eP, eQ, Pi.zero_apply, Pi.single_eq_of_ne h.symm, Pi.single_eq_same,
      Prod.smul_mk, mul_zero, smul_eq_mul, mul_one, Prod.mk_add_mk, Prod.neg_mk,
      add_zero, neg_zero, neg_add, sub_eq_add_neg]
  rw [a.there e, a.there e, pair_sub, pcPair_add, pcPair_smul, pcPair_smul]
  have hp : pcPair k (eP j) = 0 := Prod.ext rfl (Pi.single_eq_of_ne e _)
  have hq : pcPair k (eQ j) = 0 := Prod.ext (Pi.single_eq_of_ne e _) rfl
  rw [hp, hq, smul_zero, add_zero, sub_zero]

end Surgery

namespace ExactPower

open Surgery

private theorem conj_eval {v w : Word d} {z z' : PC d}
    (h : w.act (v.act z) = v.act z') :
    act (v ++ w ++ v.rev) z = z' := by
  rw [act_append, act_append, h, rev_act_act]

/-! ## Coordinate powers -/

section
variable (i j : Fin d)

/-- Availability of an entire shear flow. -/
def Has (A B : ℝ → ℝ → ℝ) : Prop :=
  ∀ (R : ℝ), ∃ N, ∀ t, |t| ≤ R → ∃ w : Word d, Modest N w ∧
    ∀ z, w.act z = kick i j (fun x y => t * A x y) (fun x y => t * B x y) z

namespace Has
variable {i j} {A B C D : ℝ → ℝ → ℝ}

theorem congr (h : Has i j A B) (ha : ∀ x y, A x y = C x y) (hb : ∀ x y, B x y = D x y) :
    Has i j C D := by
  rw [← funext (fun x => funext (ha x)), ← funext (fun x => funext (hb x))]
  exact h

theorem smul (h : Has i j A B) (c : ℝ) :
    Has i j (fun x y => c * A x y) (fun x y => c * B x y) := by
  intro R
  obtain ⟨N, hN⟩ := h (R * |c|)
  refine ⟨N, fun t ht => ?_⟩
  simpa only [← mul_assoc] using
    hN (t * c) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right ht (abs_nonneg _))

theorem add (h : Has i j A B) (h' : Has i j C D) :
    Has i j (fun x y => A x y + C x y) (fun x y => B x y + D x y) := by
  intro R
  obtain ⟨N, hN⟩ := h R
  obtain ⟨M, hM⟩ := h' R
  refine ⟨N + M, fun t ht => ?_⟩
  obtain ⟨v, hv, fv⟩ := hN t ht
  obtain ⟨w, hw, fw⟩ := hM t ht
  refine ⟨_, hv.append hw, fun z => ?_⟩
  rw [act_append, fw, fv, kick_add]
  simp only [mul_add]

theorem sub (h : Has i j A B) (h' : Has i j C D) :
    Has i j (fun x y => A x y - C x y) (fun x y => B x y - D x y) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add (h'.smul (-1))

theorem flip (h : Has i j A B) : Has j i (fun x y => B y x) (fun x y => A y x) := by
  intro R
  obtain ⟨N, hN⟩ := h R
  refine ⟨N, fun t ht => ?_⟩
  obtain ⟨v, hv, fv⟩ := hN t ht
  exact ⟨v, hv, fun z => (fv z).trans (kick_flip ..)⟩

/-- Substitute in the Hamiltonian, with a triangular shear generated via `hs`. -/
theorem shear (h : Has i j A B) (hne : i ≠ j) (u v : ℝ → ℝ)
    (hs : Has i j (fun x y => v x * y) (fun x _ => u x)) (a : ℝ) :
    Has i j (fun x y => A x (y + a * u x) + a * v x * B x (y + a * u x))
      (fun x y => B x (y + a * u x)) := by
  obtain ⟨_, h₀⟩ := hs |a|
  obtain ⟨w, -, hw⟩ := h₀ a le_rfl
  let p := turn j 1 ++ w ++ (turn j 1).rev
  have fp z : act p z = tri i j (fun x => a * u x) (fun x => a * v x) z := by
    apply conj_eval
    rw [hw, ← kick_turn _ _ hne]
    simp only [mul_assoc]
  obtain ⟨K, hp⟩ := Modest.exists_bound p
  intro R
  obtain ⟨N, hN⟩ := h R
  refine ⟨K + N + K, fun t ht => ?_⟩
  obtain ⟨q, hq, fq⟩ := hN t ht
  refine ⟨_, (hp.append hq).append hp.rev, fun z => conj_eval ?_⟩
  rw [fq, fp, kick_tri _ _ _ _ hne, fp]
  simp only [mul_add, mul_left_comm _ t]

theorem qc : Has i j (fun _ _ => 0) (fun _ y => y ^ 2) := by
  intro R
  obtain ⟨N, hN⟩ := Modest.budget R (.qc j)
  refine ⟨N, fun t ht => ⟨_, hN t ht, fun z => ?_⟩⟩
  simp only [act_cons, act_nil, kick_qc i j, mul_zero]

theorem mix : Has i j (fun _ y => 1 * y) (fun x _ => x) := by
  intro R
  obtain ⟨N, hN⟩ := Modest.budget R (.mix i j)
  refine ⟨N, fun t ht => ⟨_, hN t ht, fun z => ?_⟩⟩
  simp only [act_cons, act_nil, kick_mix, one_mul]

theorem shear_one (h : Has i j A B) (hne : i ≠ j) (a : ℝ) :
    Has i j (fun x y => A x (y + a * x) + a * B x (y + a * x)) (fun x y => B x (y + a * x)) := by
  simpa only [mul_one] using h.shear hne (fun x => x) (fun _ => 1) mix a

/-- `xy²/2` by polarization. -/
theorem mixed_cubic (hne : i ≠ j) : Has i j (fun _ y => y ^ 2 / 2) (fun x y => x * y) := by
  have a := qc.shear_one hne 1
  have b := qc.shear_one hne (-1)
  have c := (qc (i := j) (j := i)).flip
  apply ((a.sub b).smul (1 / 4) |>.sub (c.smul (1 / 2))).congr <;> intro x y <;> ring

/-- `x^(n+1)y` recursively. Take half the difference of the pullbacks of `xy²/2`
by substitutions `y ↦ y ± x^(n+1)` in the inductive step. -/
theorem mixed (hne : i ≠ j) (n : ℕ) :
    Has i j (fun x y => (n + 1) * x ^ n * y) (fun x _ => x ^ (n + 1)) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, pow_one]
    exact mix
  | succ n ih =>
    have addToY := (mixed_cubic hne).shear hne (fun x => x ^ (n + 1))
      (fun x => (n + 1) * x ^ n) ih
    apply (((addToY 1).sub (addToY (-1))).smul (1 / 2)).congr
    · intro x y
      rw [Nat.cast_succ]
      ring
    · intro x y
      ring

/-- Pure coordinate power by differencing the mixed Hamiltonian: `y ↦ y+x`. -/
theorem axis (hne : i ≠ j) (n : ℕ) : Has i j (fun x _ => x ^ n) (fun _ _ => 0) := by
  cases n with
  | zero =>
    intro R
    obtain ⟨N, hN⟩ := Modest.budget R (.q i)
    refine ⟨N, fun t ht => ⟨_, hN t ht, fun z => ?_⟩⟩
    simp only [act_cons, act_nil, Gen.step, Gen.X, smul_neg, ← sub_eq_add_neg, kick, pow_zero,
      mul_one, mul_zero, zero_smul, sub_zero]
  | succ n =>
    have h := mixed hne n
    have p : (n : ℝ) + 2 ≠ 0 := by positivity
    apply (((h.shear_one hne 1).sub h).smul ((n : ℝ) + 2)⁻¹).congr
    · intro x y
      rw [inv_mul_eq_iff_eq_mul₀ p]
      ring
    · intro x y
      rw [sub_self, mul_zero]

end Has
end

/-! ## Linear words

We show alignment by lower shears and quarter turns. For a nonzero fixed
first component x we can send (x,y) to (x,y') by mixed quadratic shears
alone. All transformations here come with locally bounded cost.
-/

open Filter Topology

/-- Homogeneity, hence linearity by differentiating at zero. -/
def Homogeneous (w : Word d) : Prop :=
  ∀ (t : ℝ) z, w.act (t • z) = t • w.act z

namespace Homogeneous

variable {v w : Word d}

theorem append (hv : Homogeneous v) (hw : Homogeneous w) : Homogeneous (v ++ w) := by
  intro t z
  rw [act_append, hv, hw, act_append]

theorem rev (h : Homogeneous w) : Homogeneous w.rev := by
  intro t z
  apply w.act_injective
  rw [act_rev_act, h, act_rev_act]

theorem linear (h : Homogeneous w) (z : PC d) :
    w.act z = fderiv ℝ w.act 0 z := by
  have g (v : PC d) : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    let l := (ContinuousLinearMap.id ℝ ℝ).smulRight v
    change HasDerivAt l v 0
    rw [show v = l 1 from (one_smul ℝ _).symm]
    exact l.hasFDerivAt.hasDerivAt
  apply (g (w.act z)).unique
  rw [← funext (fun t => h t z)]
  refine HasFDerivAt.comp_hasDerivAt (l := w.act) (l' := fderiv ℝ w.act 0) _ ?_ (g z)
  rw [zero_smul]
  exact (w.contDiff_act.differentiable (by simp) 0).hasFDerivAt

theorem add (h : Homogeneous w) (x y : PC d) : w.act (x + y) = w.act x + w.act y := by
  rw [h.linear, map_add, ← h.linear, ← h.linear]

theorem symp (h : Homogeneous w) (x y : PC d) : std d (w.act x) (w.act y) = std d x y := by
  rw [h.linear, h.linear]
  exact w.preserves 0 x y

theorem mix (i j : Fin d) (a : ℝ) : Homogeneous [(.mix i j, a)] := by
  intro t z
  simp only [act_cons, act_nil, kick_mix, kick, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
    smul_sub, smul_smul, mul_left_comm a t]

end Homogeneous

section
variable {α : Type*}

/-- Can send v to u by homogeneous words with bounded cost along a filter. -/
def Align (l : Filter α) (v u : α → PC d) : Prop :=
  ∃ B, ∀ᶠ a in l, ∃ w : Word d, Modest B w ∧ Homogeneous w ∧ w.act (v a) = u a

namespace Align

variable {l : Filter α} {v u r : α → PC d}

theorem trans (h : Align l v u) (h' : Align l u r) : Align l v r := by
  obtain ⟨B, h⟩ := h
  obtain ⟨C, h'⟩ := h'
  refine ⟨B + C, (h.and h').mono ?_⟩
  rintro a ⟨⟨_, h₁, h₂, h₃⟩, ⟨_, h₄, h₅, h₆⟩⟩
  exact ⟨_, h₁.append h₄, h₂.append h₅, by rw [act_append, h₃, h₆]⟩

theorem rotate (x y : α → Rn d) :
    Align l (fun a => (x a, y a)) (fun a => (y a, -x a)) := by
  let w := turnAll (fun _ : Fin d => 1)
  have hw (z) : act w z = (z.2, -z.1) := by
    simpa only [inv_one, one_mul] using!
      act_turnAll (a := fun _ => 1) (fun _ => one_ne_zero) z
  have hom : Homogeneous w := by
    intro t z
    rw [hw, hw, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_neg]
  obtain ⟨B, h⟩ := Modest.exists_bound w
  exact ⟨B, Eventually.of_forall fun _ => ⟨w, h, hom, hw _⟩⟩

theorem mix {t : α → ℝ} {c : ℝ} (ht : Tendsto t l (𝓝 c)) (i j : Fin d)
    (h : ∀ᶠ a in l, (Gen.mix i j).step (t a) (v a) = u a) :
    Align l v u := by
  obtain ⟨R, hR⟩ := exists_gt |c|
  have hb := ht.abs.eventually (gt_mem_nhds hR)
  obtain ⟨B, hB⟩ := Modest.budget R (.mix i j)
  exact ⟨B, (hb.and h).mono fun a ha => ⟨_, hB _ ha.1.le, Homogeneous.mix _ _ _, ha.2⟩⟩

/-- Shift the momentum, by a mixed shear and a compensating diagonal one. -/
private theorem single {x : α → Rn d} {x₀ : Rn d}
    (hx : Tendsto x l (𝓝 x₀)) {i} (hi : x₀ i ≠ 0) {t : α → ℝ} {c : ℝ}
    (ht : Tendsto t l (𝓝 c)) (j : Fin d) (y : α → Rn d) :
    Align l (fun a => (x a, y a)) (fun a => (x a, y a - Pi.single j (t a))) := by
  have hi' := tendsto_pi_nhds.mp hx i
  let s a := t a / x a i
  let b a := s a * x a j
  have hs : Tendsto s l (𝓝 _) := ht.div hi' hi
  have hb : Tendsto b l (𝓝 _) := hs.mul (tendsto_pi_nhds.mp hx j)
  have hn := hi'.eventually (eventually_ne_nhds hi)
  apply trans (u := fun a => (x a, y a - (Pi.single i (b a) + Pi.single j (t a))))
  · apply mix hs i j
    exact hn.mono fun a ha => by simp only [Gen.step_mix, s, b, div_mul_cancel₀ _ ha]
  · apply mix ((hb.neg.div_const 2).div hi' hi) i i
    refine hn.mono fun a ha => ?_
    simp only [Gen.step_mix, Pi.div_apply, div_mul_cancel₀ _ ha, ← Pi.single_add,
      add_halves, Pi.single_neg]
    rw [sub_neg_eq_add, add_comm (Pi.single i _), sub_add_eq_sub_sub, sub_add_cancel]

private theorem lower {x y z : α → Rn d} {x₀ y₀ z₀ : Rn d} (hx : Tendsto x l (𝓝 x₀))
    (hne : x₀ ≠ 0) (hy : Tendsto y l (𝓝 y₀)) (hz : Tendsto z l (𝓝 z₀)) :
    Align l (fun a => (x a, y a)) (fun a => (x a, z a)) := by
  obtain ⟨i, hi⟩ := not_forall.mp (fun h => hne (funext h))
  let e := y - z
  suffices h : ∀ (s : Finset (Fin d)) (p : α → Rn d), Align l (fun a => (x a, p a))
      (fun a => (x a, p a - ∑ j ∈ s, Pi.single j (e a j))) by
    have h₁ (a) : y a - e a = z a := sub_sub_cancel _ _
    simpa only [Finset.univ_sum_single, h₁] using h Finset.univ y
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro p
    simp only [Finset.sum_empty, sub_zero]
    exact ⟨0, Eventually.of_forall fun _ => ⟨_, Modest.nil, fun _ _ => rfl, rfl⟩⟩
  | @insert j s hj ih =>
    intro p
    simp only [Finset.sum_insert hj, sub_add_eq_sub_sub]
    exact (single hx hi (tendsto_pi_nhds.mp (hy.sub hz) j) j p).trans (ih _)

theorem align (i : Fin d) {v₀ : PC d}
    (hv : Tendsto v l (𝓝 v₀)) (hne : v₀ ≠ 0) :
    Align l v (fun _ => -eP i) := by
  let e : Rn d := Pi.single i 1
  have he : e ≠ 0 := fun h => one_ne_zero ((Pi.single_eq_same ..).symm.trans (congrFun h i))
  have he' : Tendsto (fun _ => e) l (𝓝 e) := tendsto_const_nhds
  have aux {x y} {x₀ y₀ : Rn d} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
      (h : x₀ ≠ 0) : Align l (fun a => (x a, y a)) (fun _ => -eP i) := by
    refine (lower hx h hy he').trans ((rotate ..).trans ?_)
    have h0 : Tendsto (fun _ => 0) l (𝓝 (0 : Rn d)) := tendsto_const_nhds
    simp only [eP, Prod.neg_mk, neg_zero]
    exact (lower he' he hx.neg h0).trans (rotate ..)
  by_cases h : v₀.1 = 0
  · exact (rotate (fun a => (v a).1) (fun a => (v a).2)).trans
      (aux hv.snd_nhds hv.fst_nhds.neg fun hy => hne (Prod.ext h hy))
  exact aux hv.fst_nhds hv.snd_nhds h

end Align
end

open Set

/-- Uniform alignment to a *scaled* axis; compactness is applied on the unit sphere. -/
theorem uniform_align (i : Fin d) :
    ∃ B, ∀ v : PC d, ∃ w, Modest B w ∧ Homogeneous w ∧ w.act v = ‖v‖ • (-eP i) := by
  let U B := interior {x : PC d | ∃ w, Modest B w ∧ Homogeneous w ∧ w.act x = -eP i}
  have hmono : Monotone U := by
    intro _ _ hle
    apply interior_mono
    rintro x ⟨_, hw, hw'⟩
    exact ⟨_, hw.mono hle, hw'⟩
  have hcov : Metric.sphere 0 1 ⊆ ⋃ B, U B := by
    intro x hx
    have h : x ≠ 0 := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hx).symm ▸ one_ne_zero)
    obtain ⟨B, hB⟩ := Align.align i tendsto_id h
    exact mem_iUnion.mpr ⟨B, mem_interior_iff_mem_nhds.mpr hB⟩
  obtain ⟨B, hB⟩ := (isCompact_sphere 0 1).elim_directed_cover U (fun _ => isOpen_interior)
    hcov hmono.directed_le
  refine ⟨B, fun v => ?_⟩
  by_cases hv : v = 0
  · rw [hv, norm_zero, zero_smul]
    exact ⟨_, Modest.nil, fun _ _ => rfl, rfl⟩
  have h₁ : ‖v‖⁻¹ • v ∈ Metric.sphere 0 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hv)
  obtain ⟨w, hw, hw', e⟩ := interior_subset (hB h₁)
  refine ⟨w, hw, hw', ?_⟩
  rw [← e, ← hw', smul_inv_smul₀ (norm_ne_zero_iff.mpr hv)]

end ExactPower

open ExactPower

private theorem axis_pair (i : Fin d) (s : ℝ) (z : PC d) :
    std d (s • -eP i) z = s * z.1 i := by
  rw [std_apply, eP, Prod.neg_mk, neg_zero, Prod.smul_mk, smul_zero]
  simp only [zero_dotProduct, dotProduct_smul, dotProduct_neg, dotProduct_single, mul_one,
    smul_eq_mul, mul_neg, zero_sub, neg_neg]

/-- Linear words act transitively off zero. -/
public theorem exists_linear_word {v u : PC d} (hv : v ≠ 0) (hu : u ≠ 0) :
    ∃ w : Word d, w.act v = u ∧ ∃ L : PC d →L[ℝ] PC d, w.act = ⇑L := by
  cases isEmpty_or_nonempty (Fin d) with
  | inl _ => exact (hv (Subsingleton.elim ..)).elim
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨_, h₁⟩ := Align.align i Filter.tendsto_id hv
    obtain ⟨_, h₂⟩ := Align.align i Filter.tendsto_id hu
    obtain ⟨p, -, hp, ep⟩ := h₁.self_of_nhds
    obtain ⟨q, -, hq, eq⟩ := h₂.self_of_nhds
    refine ⟨p ++ q.rev, ?_, _, funext (hp.append hq.rev).linear⟩
    simp only [id_eq] at ep eq
    rw [act_append, ep, ← eq, rev_act_act]

/-- Uniform exact implementation of the time t shear associated to
`(std d v)^(n+1)/(n+1)`. -/
public theorem exists_power_uniform (hd : 2 ≤ d) (n : ℕ) (R : ℝ) :
    ∃ B : ℕ, ∀ v : PC d, ‖v‖ ≤ R → ∀ t : ℝ, |t| ≤ R →
      ∃ w : Word d, w.length ≤ B ∧ (∀ a ∈ w, |a.2| ≤ B) ∧
        ∀ z, w.act z = z + (t * (std d v z) ^ n) • v := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨i, j, hne⟩ := exists_pair_ne (Fin d)
  obtain ⟨K, hK⟩ := uniform_align i
  obtain ⟨N, hN⟩ := Has.axis hne n (R * R ^ (n + 1))
  refine ⟨K + N + K, fun v hv t ht => ?_⟩
  -- Align v with a scaled coordinate vector, perform a power shear and unalign.
  obtain ⟨p, cp, hp, ep⟩ := hK v
  have hpow := pow_le_pow_left₀ (norm_nonneg v) hv (n + 1)
  obtain ⟨q, cq, eq⟩ := hN (t * ‖v‖ ^ (n + 1)) (by
    rw [abs_mul, abs_pow, abs_norm]
    exact mul_le_mul ht hpow (pow_nonneg (norm_nonneg v) _) ((abs_nonneg _).trans ht))
  have c := (cp.append cq).append cp.rev
  refine ⟨_, c.1, c.2, fun z => conj_eval ?_⟩
  rw [eq, Surgery.kick, hp.add, hp, ← hp.symp, ep]
  simp only [mul_zero, zero_smul, sub_zero]
  rw [axis_pair, smul_smul, smul_neg, ← sub_eq_add_neg, mul_pow, pow_succ', mul_right_comm _ _ ‖v‖]
  simp only [mul_assoc]

public theorem exists_power (hd : 2 ≤ d) (v : PC d) (n : ℕ) (t : ℝ) :
    ∃ w : Word d, ∀ z, w.act z = z + (t * (std d v z) ^ n) • v := by
  obtain ⟨_, h⟩ := exists_power_uniform hd n (max ‖v‖ |t|)
  obtain ⟨w, -, -, hw⟩ := h v (le_max_left ..) t (le_max_right ..)
  exact ⟨w, hw⟩

end Word
end OAI.MathematicalPhysics.NewtonianGravity.Two
