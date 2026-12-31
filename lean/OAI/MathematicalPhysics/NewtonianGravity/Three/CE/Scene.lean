module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Fast
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Factor
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Drift
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Layout
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CK.SeatBounds
import OAI.MathematicalPhysics.NewtonianGravity.NC.PairsNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac
import OAI.MathematicalPhysics.NewtonianGravity.Three.JobNC
import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Bridge

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Amp

open Filter NC Two Final
open scoped FastNormed FastCore

variable {d : ℕ} {D : Dim} {α : Type} {C : Ctx α} {m : NC.Mode}

@[expose] public section

abbrev Mat (d : ℕ) := Param →L[ℝ] Pairs d ℝ

/-- The sum to realize. -/
def mix (n : ℕ) (B : ℕ → Mat d) (M : ℕ → Sp d ℝ) : Mat d :=
  ∑ i ∈ Finset.range n, (M i).clm.comp (B i)

theorem mix_apply (n : ℕ) (B : ℕ → Mat d) (M : ℕ → Sp d ℝ) (p : Param) :
    mix n B M p = ∑ i ∈ Finset.range n, M i (B i p) := by
  rw [mix, sum_apply]
  rfl

structure Input (axes : Fin 3 → Axis d) (n : ℕ) (B : ℕ → Mat d) (X : ℝ) : Prop where
  min : 3 ≤ n
  length : n ≤ X
  small (i : ℕ) : i < n → ‖B i‖ ≤ X
  sense (p : Param) : ‖p‖ ≤ X * ‖fun j => B j.val p (axes j)‖

structure Output (n : ℕ) (B : ℕ → Mat D.d) (M : ℕ → Sp D.d ℝ)
    (r : Response D) (Y : ℝ) : Prop where
  small (i : ℕ) : i < n → ‖(M i).clm‖ ≤ Y
  realizes (p : Param) : r.V p = pairsPC _ (mix n B M p)
  good : r.Good Y

/-- From `Input` (sufficiently large controlling parameter `X`) to
`Output` with parameter `X^k`. Computational input: we can sum
`Mᵢ Bᵢ` for computable `M` (possibly paying extra to sum -- `m'`
tracks this cost). -/
def Amplifies (D : Dim) (L : ℝ) (k : ℕ) : Prop :=
  ∀ {α : Type} {C : Ctx α} {m m' : NC.Mode} {n : α → ℕ} (pn : C.Small n)
    {X : α → ℝ} (axes : Fin 3 → Axis D.d) (B : α × ℕ → Mat D.d),
    Below m m' →
    RunsR m C X →
    (∀ᶠ a in C.l, L ≤ X a ∧ Input axes (n a) (fun i => B (a, i)) (X a)) →
    (∀ M, RunsSp m (C.over n pn) M →
      RunsR m' C (fun a => mix (n a) (fun i => B (a, i)) (fun i => M (a, i)))) →
    ∃ M, ∃ r : α → Response D,
      RunsSp m' (C.over n pn) M ∧ RunsR m' C (fun a => (r a).V) ∧
      ∀ᶠ a in C.l, Output (n a) (fun i => B (a, i)) (fun i => M (a, i)) (r a) (X a ^ k)

end

/-! ### Pointwise estimates -/

theorem left_inv {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (S : E →L[ℝ] F) (P : F →L[ℝ] G)
    (dim : Module.finrank ℝ E = Module.finrank ℝ G)
    (hp : ∀ z, ‖P z‖ ≤ ‖z‖)
    (h : ∀ x, ‖x‖ ≤ ‖P (S x)‖) :
    ∃ L : F →L[ℝ] E, (∀ z, ‖L z‖ ≤ ‖z‖) ∧ ∀ x, L (S x) = x := by
  let f := (P.comp S).toLinearMap
  have inj : Function.Injective f := by
    intro x y e
    have hz : ‖x - y‖ ≤ ‖f (x - y)‖ := h _
    rw [map_sub, e, sub_self, norm_zero] at hz
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)
  let e := LinearEquiv.ofBijective f ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩
  refine ⟨e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp P, ?_,
    e.symm_apply_apply⟩
  intro z
  have hz : ‖e.symm (P z)‖ ≤ ‖e (e.symm (P z))‖ := h _
  rw [e.apply_symm_apply] at hz
  exact hz.trans (hp _)

abbrev Rows := Fin 3 → ℝ

theorem dim : Module.finrank ℝ Param = Module.finrank ℝ Rows := by
  simp only [Param, Module.finrank_prod, Module.finrank_self, Nat.reduceAdd, Rows,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

def cyclicProbe (i : ℕ) : Fin 3 := ⟨i % 3, Nat.mod_lt _ (by decide)⟩

theorem cyclicProbe_fin (j : Fin 3) : cyclicProbe j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)

abbrev Targets (d : ℕ) := Fin 3 ↪ Axis d

def proj (c : Targets d) : Pairs d ℝ →L[ℝ] Rows :=
  ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (c j).swap)

theorem proj_le (c : Targets d) (z : Pairs d ℝ) : ‖proj c z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr (fun _ => norm_le_pi_norm z _)

/-- Shear to add X⁵ times the chosen coordinate into its partner, on probes only. -/
def boost (c : Targets d) (X : ℝ) (i : ℕ) : Sp d ℝ :=
  let a := c (cyclicProbe i)
  (Root.long a).sp ((if i < 3 then X ^ 5 else 0) * a.sign)

theorem boost_le (c : Targets d) {X : ℝ} (hx : 2 ≤ X) (i : ℕ) :
    ‖(boost c X i).clm‖ ≤ X ^ 6 := by
  unfold boost
  apply (Root.norm_clm_sp_le ..).trans
  have h1 := one_le_two.trans hx
  have hp := one_le_pow₀ h1 (n := 5)
  rw [pow_succ X 5]
  split
  · rw [norm_mul, Axis.norm_sign, mul_one, Real.norm_of_nonneg (zero_le_one.trans hp)]
    est [hx, hp]
  · rw [zero_mul, norm_zero]
    est [hx, hp]

theorem boost_row (c : Targets d) (X : ℝ) (i : ℕ) (z : Pairs d ℝ) (j : Fin 3) :
    boost c X i z (c j).swap =
      z (c j).swap + if i = j.val then X ^ 5 * z (c j) else 0 := by
  have swap : Function.Injective (Sum.swap : Axis d → Axis d) :=
    Function.LeftInverse.injective Sum.swap_swap
  simp only [boost, Reduction.long_root, swap.eq_iff, c.injective.eq_iff]
  by_cases hi : i < 3
  · rw [ite_eq_left hi]
    have e : j = cyclicProbe i ↔ i = j.val := by
      rw [Fin.ext_iff, show (cyclicProbe i).val = i from Nat.mod_eq_of_lt hi, eq_comm]
    simp only [← e]
    split
    · subst j
      rfl
    · rfl
  · have h : i ≠ j.val := fun h => hi (h.trans_lt j.isLt)
    rw [ite_eq_right hi, zero_mul, ite_self, ite_eq_right h]

theorem proj_mix (c : Targets d) (X : ℝ) {n : ℕ} (hn : 3 ≤ n)
    (B : ℕ → Mat d) (p : Param) (A : ℕ → Sp d ℝ) :
    proj c (mix n B (fun i => boost c X i * A i) p) =
      proj c (mix n B A p) + (X ^ 5) • (fun j => A j.val (B j.val p) (c j)) := by
  funext j
  change mix _ _ _ _ (c j).swap = mix _ _ _ _ (c j).swap + X ^ 5 * A j.val (B j.val p) (c j)
  rw [mix_apply, mix_apply, Finset.sum_apply, Finset.sum_apply]
  simp only [Sp.mul_apply, boost_row, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr (j.isLt.trans_le hn))]

theorem dominant {X x y z : ℝ} (hx : 2 ≤ X)
    (x0 : 0 ≤ x) (hy : x ≤ X * y) (hz : X ^ 5 * y ≤ z + X ^ 3 * x) : x ≤ z := by
  have h₁ := one_le_two.trans hx
  have h₃ : 1 ≤ X ^ 3 := one_le_pow₀ h₁
  have h : 1 + X ^ 3 ≤ X ^ 4 := by
    rw [pow_succ X 3]
    est [hx, h₃]
  apply le_of_add_le_add_right (a := X ^ 3 * x)
  calc
    _ = (1 + X ^ 3) * x := (one_add_mul ..).symm
    _ ≤ X ^ 4 * (X * y) := mul_le_mul h hy x0 (zero_le_one.trans (one_le_pow₀ h₁))
    _ ≤ _ := by rw [← mul_assoc, ← pow_succ]; exact hz

theorem mix_le {axes : Fin 3 → Axis d} {n : ℕ} {B : ℕ → Mat d}
    {A : ℕ → Sp d ℝ} {X : ℝ}
    (hx : 2 ≤ X) (h : Input axes n B X) (e : ℕ) (ha : ∀ i < n, ‖(A i).clm‖ ≤ X ^ e) :
    ‖mix n B A‖ ≤ X ^ (e + 2) := by
  have x0 := zero_le_one.trans (one_le_two.trans hx)
  unfold mix
  refine (norm_sum_le_of_le _ (n := fun _ => X ^ e * X) ?_).trans ?_
  · intro i hi
    have hi := Finset.mem_range.mp hi
    exact ((A i).clm.opNorm_comp_le _).trans (mul_le_mul (ha _ hi) (h.small _ hi)
      (norm_nonneg _) (pow_nonneg x0 _))
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← pow_succ, pow_succ' X (e + 1)]
    exact mul_le_mul_of_nonneg_right h.length (pow_nonneg x0 _)

/-- Invariants before the global basis change. -/
structure Amplified (n : ℕ) (B : ℕ → Mat d) (M : ℕ → Sp d ℝ) (X : ℝ) : Prop where
  big : 2 ≤ X
  small (i : ℕ) : i < n → ‖(M i).clm‖ ≤ X ^ 7
  sum_small : ‖mix n B M‖ ≤ X ^ 9
  left : ∃ L : Pairs d ℝ →L[ℝ] Param, (∀ z, ‖L z‖ ≤ ‖z‖) ∧ ∀ p, L (mix n B M p) = p

theorem amplify (c : Targets d) {axes : Fin 3 → Axis d} {n : ℕ} {B : ℕ → Mat d}
    {A : ℕ → Sp d ℝ} {X : ℝ}
    (hx : 2 ≤ X) (h : Input axes n B X)
    (ha : ∀ i < n, ‖(A i).clm‖ ≤ X)
    (row : ∀ j : Fin 3, ∀ z, A j.val z (c j) = z (axes j)) :
    Amplified n B (fun i => boost c X i * A i) X := by
  have x0 := zero_le_one.trans (one_le_two.trans hx)
  let M i := boost c X i * A i
  have hm (i) (hi : i < n) : ‖(M i).clm‖ ≤ X ^ 7 := by
    rw [pow_succ X 6]
    exact (Sp.norm_clm_mul_le ..).trans (mul_le_mul (boost_le c hx i) (ha i hi)
      (norm_nonneg _) (pow_nonneg x0 _))
  refine ⟨hx, hm, mix_le hx h 7 hm, left_inv (mix n B M) (proj c) dim (proj_le c) ?_⟩
  intro p
  have e : proj c (mix n B M p) =
      proj c (mix n B A p) + (X ^ 5) • (fun j => B j.val p (axes j)) := by
    simpa only [row] using proj_mix c X h.min B p A
  have h₃ : ‖mix n B A‖ ≤ X ^ 3 :=
    mix_le hx h 1 (fun i hi => (ha i hi).trans (pow_one _).ge)
  apply dominant hx (norm_nonneg _) (h.sense p)
  have ht := norm_sub_le (proj c (mix n B M p)) (proj c (mix n B A p))
  rw [sub_eq_iff_eq_add'.mpr e, norm_smul, Real.norm_of_nonneg (pow_nonneg x0 _)] at ht
  exact ht.trans (add_le_add le_rfl ((proj_le ..).trans
    ((ContinuousLinearMap.le_opNorm ..).trans
      (mul_le_mul_of_nonneg_right h₃ (norm_nonneg _)))))

theorem norm_ej : ‖ej‖ = 1 := by
  rw [ej, Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one]

theorem Amplified.spin {n : ℕ} {B : ℕ → Mat d} {M : ℕ → Sp d ℝ} {X : ℝ}
    (h : Amplified n B M X) : 1 ≤ ‖mix n B M ej‖ ∧ ‖mix n B M ej‖ ≤ X ^ 9 := by
  obtain ⟨L, hb, hL⟩ := h.left
  have low := hb (mix n B M ej)
  rw [hL, norm_ej] at low
  refine ⟨low, ((mix n B M).le_opNorm ej).trans ?_⟩
  rw [norm_ej, mul_one]
  exact h.sum_small

def leftOf (S : Mat d) : Pairs d ℝ →L[ℝ] Param :=
  Classical.epsilon (fun L => (∀ z, ‖L z‖ ≤ ‖z‖) ∧ ∀ p, L (S p) = p)

def response (D : Dim) (S : Mat D.d) (Q : Sp D.d ℝ) : Response D where
  V := (pairsPC D.d).toContinuousLinearEquiv.toContinuousLinearMap.comp (Q.clm.comp S)
  left := (leftOf S).comp ((Q⁻¹).clm.comp
    (pairsPC D.d).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem to_first (D : Dim) : pairsPC D.d (Axis.vec (.inr 0)) = first D := by
  simp only [first, Prod.ext_iff, fst_pairsPC, Axis.vec_apply, Sum.swap_inr,
    Sum.inl.injEq, Axis.sign, funext_iff, Pi.single_apply, implies_true, snd_pairsPC,
    reduceCtorEq, ↓reduceIte, Pi.zero_apply, and_self]

theorem Amplified.finish {n : ℕ} {B : ℕ → Mat D.d} {M : ℕ → Sp D.d ℝ} {X Y : ℝ}
    (h : Amplified n B M X) (hd : 2 * D.d ≤ X)
    {Q : Sp D.d ℝ} (hq : ‖Q.clm‖ ≤ Y) (hq' : Q (mix n B M ej) = Axis.vec (.inr 0)) :
    Output n B (fun i => Q * M i) (response D (mix n B M) Q) (Y * X ^ 9) := by
  let S := mix n B M
  have hl : (∀ z, ‖leftOf S z‖ ≤ ‖z‖) ∧ ∀ p, leftOf S (S p) = p := Classical.epsilon_spec h.left
  have x1 := one_le_two.trans h.big
  have x0 := zero_le_one.trans x1
  have y0 := (norm_nonneg _).trans hq
  have p0 := mul_nonneg y0 (pow_nonneg x0 9)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    apply (Sp.norm_clm_mul_le ..).trans
    refine mul_le_mul hq ((h.small i hi).trans ?_) (norm_nonneg _) y0
    exact pow_le_pow_right₀ x1 (by decide)
  · intro p
    change pairsPC D.d (Q (mix n B M p)) = _
    rw [mix_apply, mix_apply, map_sum]
    rfl
  · refine ContinuousLinearMap.opNorm_le_bound _ p0 fun p => ?_
    change ‖pairsPC D.d (Q (S p))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map, mul_assoc]
    exact (Q.norm_apply_le _).trans (mul_le_mul hq
      ((S.le_opNorm p).trans (mul_le_mul_of_nonneg_right h.sum_small (norm_nonneg _)))
      (norm_nonneg _) y0)
  · refine ContinuousLinearMap.opNorm_le_bound _ p0 fun z => ?_
    change ‖leftOf S (Q⁻¹ ((pairsPC D.d).symm z))‖ ≤ _
    apply ((hl.1 _).trans (Sp.norm_apply_le ..)).trans
    rw [LinearIsometryEquiv.norm_map, mul_comm Y]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Q.norm_clm_inv_le.trans
    exact mul_le_mul (hd.trans (le_self_pow₀ x1 (by decide))) hq
      (norm_nonneg _) (pow_nonneg x0 _)
  · intro p
    change leftOf S (Q⁻¹ ((pairsPC D.d).symm (pairsPC D.d (Q (S p))))) = p
    rw [LinearIsometryEquiv.symm_apply_apply, Q.inv_apply_apply, hl.2]
  · exact (congrArg (pairsPC D.d) hq').trans (to_first D)

/-! ### Computation -/

theorem runs_response {S : α → Mat D.d} {Q : α → Sp D.d ℝ}
    (hs : RunsR m C S) (hq : RunsSp m C Q) :
    RunsR m C (fun a => (response D (S a) (Q a)).V) :=
  RunsR.clm fun _ hx => (hq.apply (hs.clm_apply hx)).pairsPC

theorem runs_cyclicProbe {i : α → ℕ} (hi : Runs m C i) :
    Runs m C (fun a => cyclicProbe (i a)) := by unfold cyclicProbe; nc

theorem runs_boost (c : Targets d) {i : α → ℕ} {X : α → ℝ}
    (hx : RunsR m C X) (hi : Runs m C i) :
    RunsSp m C (fun a => boost c (X a) (i a)) := by
  have := (runs_cyclicProbe hi).finite c
  unfold boost
  nc

/-- Realign given rows into given targets, with size bounded by a fixed constant. -/
theorem alignAxes (j : Fin d) {k : ℕ} (h : Reduction.Normalizes j k)
    {b c : α → Axis d} (hb : Runs m C b) (hc : Runs m C c) :
    ∃ A : α → Sp d ℝ, RunsSp m C A ∧ ∀ᶠ a in C.l,
      ‖(A a).clm‖ ≤ 2 * d * 2 ^ k * 2 ^ k ∧ ∀ z, A a z (c a) = z (b a) := by
  have size (i : Axis d) : 1 ≤ ‖(i.vec : Pairs d ℝ)‖ ∧ ‖(i.vec : Pairs d ℝ)‖ ≤ 2 := by
    rw [Axis.norm_vec]
    exact ⟨le_rfl, one_le_two⟩
  have two : ∀ᶠ _a in C.l, 2 ≤ (2 : ℝ) := Eventually.of_forall fun _ => le_rfl
  obtain ⟨P, rp, hp⟩ := h two (Axis.runs_vec hb) (Eventually.of_forall fun _ => size _)
  obtain ⟨Q, rq, hq⟩ := h two (Axis.runs_vec hc) (Eventually.of_forall fun _ => size _)
  let A a := (Q a)⁻¹ * P a
  refine ⟨A, rq.inv.mul rp, ?_⟩
  filter_upwards [hp, hq] with a h1 h2
  constructor
  · have hi : ‖((Q a)⁻¹).clm‖ ≤ 2 * d * 2 ^ k := ((Q a).norm_clm_inv_le).trans
      (mul_le_mul_of_nonneg_left h2.1 (mul_nonneg zero_le_two (Nat.cast_nonneg _)))
    exact (Sp.norm_clm_mul_le ..).trans
      (mul_le_mul hi h1.1 (norm_nonneg _) ((norm_nonneg _).trans hi))
  · have e : A a (b a).vec = (c a).vec := by
      unfold A
      rw [Sp.mul_apply, h1.2, ← h2.2, Sp.inv_apply_apply]
    intro z
    rw [← Pairs.bracket_vec_left (c a) (A a z), ← e, Sp.bracket_apply, Pairs.bracket_vec_left]

/-- Effective quantitative amplification and normalization. -/
public theorem amplification (D : Dim) : ∃ L k, Amplifies D L k := by
  obtain ⟨c⟩ : Nonempty (Targets D.d) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin]
    have := D.two_le
    omega
  obtain ⟨k, h⟩ := Reduction.normalize (0 : Fin D.d)
  let K : ℝ := 2 * D.d * 2 ^ k * 2 ^ k
  let L := max K (max 2 (2 * D.d))
  refine ⟨L, 9 * k + 9, ?_⟩
  intro α C m m' n pn X axes B below rx inp oracle
  let W := C.over n pn
  have e : Ext C W Prod.fst := Ext.over pn
  have ri : Runs m W Prod.snd := Runs.index pn
  obtain ⟨A, ra, hA⟩ := alignAxes _ h ((runs_cyclicProbe ri).finite axes) ((runs_cyclicProbe ri).finite c)
  let M (w : α × ℕ) := boost c (X w.1) w.2 * A w
  have rm : RunsSp m W M := (runs_boost c (rx.lift e) ri).mul ra
  let S a := mix (n a) (fun i => B (a, i)) (fun i => M (a, i))
  have rs : RunsR m' C S := oracle M rm
  have amp : ∀ᶠ a in C.l, Amplified (n a) (fun i => B (a, i)) (fun i => M (a, i)) (X a) := by
    filter_upwards [inp, C.eventually_over.mp hA] with a hx ha
    have ⟨hx, hin⟩ := hx
    have ⟨hK, h₂⟩ := max_le_iff.mp hx
    dsimp only [M]
    refine amplify c (A := fun i => A (a, i)) (max_le_iff.mp h₂).1 hin
      (fun i hi => (ha i hi).1.trans hK) ?_
    intro j
    simpa only [cyclicProbe_fin] using (ha j.val (j.isLt.trans_le hin.min)).2
  -- Normalize spin column.
  have big : ∀ᶠ a in C.l, 2 ≤ X a ^ 9 := amp.mono fun _ ha =>
    ha.big.trans (le_self_pow₀ (one_le_two.trans ha.big) (by decide))
  have rj : RunsR m' C (fun a => S a ej) := rs.clm_apply (x := fun _ => ej) (.pair .one .zero)
  obtain ⟨Q, rq, hq⟩ := h big rj (amp.mono fun _ ha => ha.spin)
  refine ⟨fun w => Q w.1 * M w, fun a => response D (S a) (Q a),
    (rq.lift e).mul (rm.mono below), runs_response rs rq, ?_⟩
  filter_upwards [inp, amp, hq] with a hx ha hq
  have hd := (max_le_iff.mp (max_le_iff.mp hx.1).2).2
  rw [pow_add, pow_mul]
  exact Amplified.finish (D := D) (Q := Q a) ha hd hq.1 hq.2

end OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Amp

/-!
## The fixed data and budgets of a calibration

Reduce the calibration contract to solving a single "scene".
This collects all choices through to the candidate placements for calls,
and fixes relationships between parameters (order of choices).

`Scene.Here`: readiness of a particular size index and private input,
before any deck condition.
-/

@[expose] public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE

open Filter NC Two Final
open scoped FastNormed FastCore

/-- Number of Picard rounds. -/
abbrev rounds (k : Knobs) := k.ord 28700

/-- All fixed data at one calibration. -/
structure Scene (D : Dim) where
  A : CB.Alphabet D.d
  E : CB.Engine A
  spec : E.Spec

  -- Linear algebra (polynomial exponents and root template)
  ampThreshold : ℝ
  ampK : ℕ
  amp : Amp.Amplifies D ampThreshold ampK
  m : ℕ
  roots : Fin m → Root D.d
  factorK : ℕ
  factor : Reduction.Factors roots factorK

  -- Budgets
  k : Knobs
  strong : k.Strong
  timeOK : E.K * k.ν < k.lo 31900
  ampOK : k.lo 30400 * ampK ≤ k.lo 30300
  factorOK : k.lo 30290 * factorK ≤ k.lo 30250
  rootsOK : k.lo 30240 * 2 * m ≤ k.lo 30230
  stepsOK : 3 * k.hi 28600 ≤ k.A * rounds k
  rateOK : k.ey * rounds k ≤ k.lo 33500

  -- Transfer, programming
  seats : CK.Seats E k
  linear : Linear E roots k

  -- Calibration problem
  S : Setup D
  l : Lab E
  good : l.Good k
  ref_eq : l.ref.2 = S.w.1
  u : Use

  -- Choices contingent on the lab
  C : ℝ
  axes : Fin 3 → Axis D.d
  bounds : ∀ᶠ n in atTop, l.Bounds k C axes n
  δ : ℝ
  posδ : 0 < δ
  bridge : ∀ᶠ n in atTop, Bridge.Transfers l k δ n

  -- Candidate placements for all calls
  options : PrivIndex D → Bool → Centers D.d
  placements : Placements l k S (Layout.loop k) (Layout.requests k u) options

attribute [instance] Scene.strong

/-- Reduce to solving one scene, taking care of order of choices. -/
theorem of_solver
    (solve : ∀ {D} (x : Scene D), ∃ P : ResetPlan x.E, P.Spec x.S x.l x.k x.u)
    (lin : LinearTheorem) (gate : GatewayTheorem) :
    CalibrationTheorem := by
  intro D A E bands spec
  obtain ⟨τ, K, amp⟩ := Amp.amplification D
  obtain ⟨m, roots, M, factor⟩ := Reduction.factor D.d
  have budgets : ∀ᶠ k : Knobs in hierarchy,
      E.K * k.ν < k.lo 31900 ∧ k.lo 30400 * K ≤ k.lo 30300 ∧
      k.lo 30290 * M ≤ k.lo 30250 ∧ k.lo 30240 * 2 * m ≤ k.lo 30230 ∧
      3 * k.hi 28600 ≤ k.A * rounds k ∧ k.ey * rounds k ≤ k.lo 33500 := by
    unfold rounds; knobs
  filter_upwards [Knobs.eventually_strong, budgets, CK.eventually_seats spec,
    lin E bands spec roots, gate E bands spec]
  rintro k strong ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ seats linear gateways S l good eq u
  obtain ⟨z, place⟩ := gateways l S good eq _ _ (Layout.easy k u)
  obtain ⟨δ, pos, transfer⟩ := Bridge.transfers spec good
  obtain ⟨C, axes, _, bounds⟩ := good.bounds
  exact solve (D := D)
    ⟨A, E, spec, τ, K, amp, m, roots, M, factor, k, strong, h₁, h₂, h₃, h₄, h₅, h₆,
      seats, linear, S, l, good, eq, u, C, axes, bounds, δ, pos, transfer, z, place⟩

namespace Scene
variable {D : Dim}

abbrev P (p : Priv D) (v : ℝ) := scaleL p.n ^ v

variable (x : Scene D)

abbrev b (p : Priv D) (i : ℕ) := P p (x.k.lo i)
abbrev r (p : Priv D) (i : ℕ) := P p (-x.k.lo i)

abbrev fwd := x.u.fwd
abbrev loop := Layout.loop x.k
abbrev count := Layout.count x.k
abbrev who := Layout.who x.u

/-- Private context. -/
abbrev W := Priv.ctx x.S x.k

/-- With row index. -/
abbrev J := x.loop.priv x.S x.k

/-- Rounded parameter. -/
def a (p : Priv D) : Param := reference x.l.j x.k p

abbrev origin (p : Priv D) : Loc D.d := (x.a p, 0)
abbrev g (p : Priv D) := x.l.g p.n
abbrev track (p : Priv D) := x.l.track x.fwd p.n

def time (n : ℕ) := x.E.time (x.k.width n)

/-- Slot count on one side of a row. -/
def halfLen (n : ℕ) := 2 * (x.k.stripLen n * x.time n)

/-- Both sides. -/
def both (n : ℕ) := x.halfLen n + x.halfLen n

/-- Slots in a row. -/
def stride (n : ℕ) := x.both n + 1

/-- Through-slot count for tuning (including through instructions outside). -/
def total (n : ℕ) := x.u.total x.k n * x.time n

/-- Through slots outside the reset. -/
def outside (n : ℕ) := (x.u.total x.k n - Layout.amount x.k n) * x.time n

/-- Readiness of a private input. -/
structure Here (p : Priv D) : Prop where
  good : p.Good x.S x.k
  hb : PowBase (scaleL p.n) (x.k.lo 60000)
  room : Layout.amount x.k p.n ≤ span x.k p.n / 16
  count : (x.count p.n : ℝ) ≤ P p (3 * x.k.ey)
  time : (x.time p.n : ℝ) ≤ x.b p 31900

  bounds : x.l.Bounds x.k x.C x.axes p.n
  calm : Calm x.l x.k p.n
  seats : CK.SeatBounds x.E x.k p.n
  bridge : Bridge.Transfers x.l x.k x.δ p.n
  fits (i) : i < x.count p.n → Fits x.l x.k p (x.who i)
    (Layout.bitsAt x.k p.n (Layout.stage x.k p.n i)) (x.options (p, i))

  dim : (D.d : ℝ) ≤ x.b p 55000
  rad : x.r p 55000 ≤ x.l.rad
  δ : x.r p 55000 ≤ x.δ
  amp : x.ampThreshold ≤ x.b p 30400
  j : ‖x.l.j‖ ≤ x.b p 55000

theorem time_bound :
    ∀ᶠ n in atTop, (x.time n : ℝ) ≤ scaleL n ^ x.k.lo 31900 := by
  have h := (x.k.rate_width.nsmul x.E.K).size_two_pow.eventually_lt_exp tendsto_id x.timeOK
  filter_upwards [h, x.k.tendsto_width.eventually (eventually_ge_atTop x.E.min)] with n ht hw
  exact (Nat.cast_le.mpr (x.spec.time_le _ hw)).trans ht.le

theorem here : ∀ᶠ p in x.W.l, x.Here p := by
  let e := x.k.lo_pos 55000
  let N := Priv.tendsto x.S x.k
  have tiny {c : ℝ} (hc : 0 < c) : ∀ᶠ p in x.W.l, x.r p 55000 ≤ c := by
    filter_upwards [N.eventually (Layout.eventually_scale c⁻¹ e)] with p h
    rw [r, P, Real.rpow_neg (by positivity)]
    exact (inv_le_comm₀ (by positivity) hc).mpr h
  filter_upwards [
    Priv.good x.S x.k,
    N.eventually (Layout.eventually_base x.k),
    N.eventually (Layout.eventually_room x.k),
    N.eventually (Layout.eventually_count x.k),
    N.eventually x.time_bound,
    N.eventually x.bounds, N.eventually x.good.calm, N.eventually x.seats,
    N.eventually x.bridge,
    Loop.eventually_priv.mp x.placements.fits,
    N.eventually (Layout.eventually_scale D.d e), tiny x.good.rad, tiny x.posδ,
    N.eventually (Layout.eventually_scale x.ampThreshold (x.k.lo_pos 30400)),
    N.eventually (Layout.eventually_scale ‖x.l.j‖ e)]
  exact fun _ g b r c t h l s u f d r' δ a j => ⟨g, b, r, c, t, h, l, s, u, f, d, r', δ, a, j⟩

theorem stride_pos (n) : 0 < x.stride n := Nat.succ_pos _

namespace Here
variable {x} {p : Priv D} (h : x.Here p)
include h

theorem dist_a : dist (x.a p) x.l.ref ≤ P p (-1.0399 * x.k.A) := by
  rw [a, reference, Prod.dist_eq, x.ref_eq]
  exact max_le (by rw [Lab.j, dist_self]; positivity) h.good.setting.mass

theorem inner : dist (x.a p) x.l.ref ≤ x.l.rad / 4 := by
  refine h.dist_a.trans ?_
  power_bound h.hb [] [h.rad]
  · positivity
  · cost

theorem total_eq : x.total p.n = x.outside p.n + x.count p.n * x.both p.n := by
  have le := (Layout.room x.u h.room).1
  have e : x.count p.n * x.both p.n = Layout.amount x.k p.n * x.time p.n := by
    rw [Layout.amount, mul_assoc, Layout.block, both, halfLen, ← add_mul, mul_assoc]
  rw [e, outside, ← add_mul, Nat.sub_add_cancel le]
  rfl

theorem total : (x.total p.n : ℝ) ≤ x.b p 31800 := by
  have le := (Layout.room x.u h.room).2.1
  rw [Scene.total, Nat.cast_mul]
  power_bound h.hb [(Nat.cast_le.mpr le).trans (Layout.span_hi ..), h.time]
  · positivity
  · positivity
  · cost

theorem both : (x.both p.n : ℝ) ≤ x.b p 31800 := by
  apply le_trans _ h.total
  rw [h.total_eq, Nat.cast_le]
  have pos : 0 < x.count p.n := Nat.lt_of_lt_of_le (by decide) (Layout.count_ge ..)
  exact (Nat.le_mul_of_pos_left _ pos).trans (Nat.le_add_left ..)

theorem halfLen : (x.halfLen p.n : ℝ) ≤ x.b p 31800 :=
  (Nat.cast_le.mpr (Nat.le_add_left ..)).trans h.both

theorem length : ((x.count p.n * x.stride p.n : ℕ) : ℝ) ≤ x.b p 31500 := by
  rw [stride, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  power_bound h.hb [h.count, h.both]
  · positivity
  · positivity
  · cost

end Here

theorem extW : Ext x.W x.J Prod.fst := x.loop.ext_priv x.S x.k

theorem idx : Runs .nc x.J Prod.snd := (x.loop.runs_priv x.S x.k).snd

theorem valid : ∀ᶠ y in x.J.l, x.Here y.1 ∧ y.2 < x.count y.1.n :=
  (x.extW.tendsto.eventually x.here).and (x.loop.lt_priv x.S x.k)

theorem runs_a : RunsR .nc x.W x.a := by
  obtain ⟨q, e⟩ := x.good.j_rat
  unfold a reference
  simp only [e]
  have hs := Priv.runs_s (Priv.runs_self (m := .nc) x.S x.k)
  exact RunsR.pair (by nc) (RunsR.pair
    (Setting.runsQ_mass_fst x.k hs Runs.n IsPoly.self).runsR
    (Setting.runsQ_mass_snd x.k hs Runs.n IsPoly.self).runsR)

section
variable {α : Type} {ctx : Ctx α} {mode : NC.Mode} {n : α → ℕ}
   (h : Runs mode ctx n) (b : ctx.Poly n)
include h b

@[nc] theorem runs_time : Runs mode ctx (fun a => x.time (n a)) :=
  x.spec.runs_time (by nc) (by nc)

@[nc] theorem runs_halfLen : Runs mode ctx (fun a => x.halfLen (n a)) := by
  unfold halfLen
  nc

@[nc] theorem runs_both : Runs mode ctx (fun a => x.both (n a)) := by
  unfold both
  nc

@[nc] theorem runs_stride : Runs mode ctx (fun a => x.stride (n a)) := by
  unfold stride
  nc

@[nc] theorem runs_total : Runs mode ctx (fun a => x.total (n a)) := by
  unfold total
  nc

end

end Scene
end OAI.MathematicalPhysics.NewtonianGravity.Three.CE
