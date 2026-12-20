module

public import OAI.NumberTheory.BSD.C09.Center.Properties
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Basic bounds for centered volumes

* Width shrinking and discrepancy costs: elementary tools, including
  `V_le_charge` directly from the definition of `V`.
* Assuming the centering limit, quantitative bound `V_compare` on
  the change in `V` (pay for a change in widths by the ordinary
  width modulus, off-diagonal changes by mismatch in the infimum).
* Assuming the same, basic rules `centerBasic` for center volume.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C09.Numerics

open Filter Topology Function Real
open Sum
open scoped Quaternion Matrix Matrix.Norms.Frobenius

variable (N : Numerics)
variable {ι : Type} [Fintype ι]

section Discrepancy

variable {α : Type} {l : Filter α}

theorem discrepancy_nonneg (p : WaveSum) (x : ℍ) : 0 ≤ N.discrepancy p x := by
  have := p.err_nonneg
  unfold discrepancy
  positivity

theorem discrepancy_zero (x : ℍ) :
    N.discrepancy 0 x = √(N.a) * ‖x‖ := by simp [discrepancy]

@[simp] theorem discrepancy_zero_zero : N.discrepancy 0 0 = 0 := by
  simp [discrepancy_zero]

theorem discrepancy_tendsto_add {p : α → WaveSum} {x : ℍ}
    (hq : Tendsto (fun n => (p n).q) l (𝓝 x))
    (he : Tendsto (fun n => (p n).err) l (𝓝 0))
    (b : WaveSum) (y : ℍ) :
    Tendsto (fun n => N.discrepancy (b + p n) y) l (𝓝 (N.discrepancy b (y - x))) := by
  have e : b.q - (y - x) = b.q + x - y := by abel
  unfold discrepancy
  simp only [WaveSum.q_add, WaveSum.err_add, e]
  refine (((hq.const_add b.q).sub_const y).norm.const_mul _).add (Tendsto.const_mul _ ?_)
  simpa using he.const_add b.err

theorem mismatch_nonneg (A : WGraph ι) (D : QHerm ι) : 0 ≤ N.mismatch A D := by
  unfold mismatch
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split
  · exact le_rfl
  · exact N.discrepancy_nonneg ..

theorem mismatch_zero_diagonal [DecidableEq ι] (d : ι → ℝ) :
    N.mismatch 0 (.diagonal d) = 0 := by
  unfold mismatch
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

@[simp] theorem mismatch_zero_zero : N.mismatch (0 : WGraph ι) 0 = 0 := by
  simp [mismatch]

theorem mismatch_zero (A : WGraph ι) :
    N.mismatch A 0 = ∑ i, ∑ j, N.discrepancy (A i j) 0 := by
  unfold mismatch
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [h]

theorem mismatch_bound (D : QHerm ι) :
    N.mismatch 0 D ≤ (Fintype.card ι : ℝ) ^ 2 * (√(N.a) * ‖D‖) := by
  calc
    _ ≤ ∑ _ : ι, ∑ _ : ι, √(N.a) * ‖D‖ := by
      unfold mismatch
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split
      · positivity
      · rw [Edges.zero_apply, N.discrepancy_zero]
        exact mul_le_mul_of_nonneg_left (D.m.norm_apply_le_frobenius j i) (sqrt_nonneg _)
    _ = _ := by simp [sq, mul_assoc]

variable {N} {ord : ι → ℕ} {A : α → WGraph ι} {k : α → ι → ℝ} {D : QHerm ι}

theorem Centering.mismatch_tendsto_add (h : N.Centering l ord A k D)
    (B : WGraph ι) (E : QHerm ι) :
    Tendsto (fun n => N.mismatch (B + A n) E) l (𝓝 (N.mismatch B (E - D))) := by
  unfold mismatch
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  by_cases hij : i = j
  · simp [hij, tendsto_const_nhds]
  · simp only [ite_eq_right hij]
    exact N.discrepancy_tendsto_add (h.q hij) (h.err i j) _ _

theorem Centering.mismatch_tendsto (h : N.Centering l ord A k D) (E : QHerm ι) :
    Tendsto (fun n => N.mismatch (A n) E) l (𝓝 (N.mismatch 0 (E - D))) := by
  simpa only [zero_add] using h.mismatch_tendsto_add 0 E

theorem Centering.mismatch_tendsto_zero (h : N.Centering l ord A k D) :
    Tendsto (fun n => N.mismatch (A n) D) l (𝓝 0) := by
  simpa using h.mismatch_tendsto D

end Discrepancy

theorem le_V (B : WGraph ι) (D : QHerm ι) {s : ℝ}
    (h : ∀ A : WGraph ι, s ≤ N.vol (B + A) (N.width D) +
      2 * (exp 1 * N.M D) * N.mismatch A D) :
    s ≤ N.V B D := by
  rw [V]; exact le_ciInf h

section
variable [N.Basic] (B : WGraph ι)

private theorem charge_nonneg (A : WGraph ι) (D : QHerm ι) :
    0 ≤ N.vol (B + A) (N.width D) + 2 * (exp 1 * N.M D) * N.mismatch A D :=
  add_nonneg (N.vol_nonneg ..) (mul_nonneg (by have := N.M_pos D; positivity)
    (N.mismatch_nonneg ..))

theorem V_le_charge (D : QHerm ι) (A : WGraph ι) :
    N.V B D ≤ N.vol (B + A) (N.width D) + 2 * (exp 1 * N.M D) * N.mismatch A D := by
  rw [V]
  refine ciInf_le ⟨0, ?_⟩ A
  rintro _ ⟨A, rfl⟩
  exact N.charge_nonneg ..

theorem vol_le_envelope (k : ι → ℝ) :
    N.vol B k ≤ envelope k :=
  (N.vol_le ..).trans (box_le_envelope _)

/-- Applying the exponential width modulus to the ordinary volumes,
uniformly in the edge data. -/
theorem vol_shrink {d k l : ι → ℝ} (hd : 0 ≤ d) (h : k - d ≤ l) :
    N.vol B k - N.vol B l ≤ (exp 1 * envelope k) * ∑ i, d i := by
  classical
  exact envelope_shrink (N.vol_mono B) (N.vol_convex B)
    (N.vol_nonneg B) (N.vol_le_envelope B) hd h

end

variable [N.Basic] [N.CenterLimit] (B : WGraph ι)

/-- A one-sided modulus of continuity for `V`. -/
theorem V_compare (D E : QHerm ι) {d : ι → ℝ}
    (hd : 0 ≤ d) (h : N.width D - d ≤ N.width E) :
    N.V B D - N.V B E ≤ (exp 1 * N.M D) * (∑ i, d i) +
      2 * (exp 1 * N.M D) * N.mismatch 0 (D - E) := by
  obtain ⟨ord, A, hA⟩ := N.exists_centering E
  refine le_of_tendsto_of_tendsto'
    (tendsto_const_nhds.sub (N.V_tendsto B hA))
    (tendsto_const_nhds.add (tendsto_const_nhds.mul (hA.mismatch_tendsto D))) ?_
  intro n
  cash only [N.V_le_charge B D (A n), N.vol_shrink (B + A n) hd h] unfold [M]

theorem V_lip_bound (D E : QHerm ι) {m : ℝ} (hm : N.M D ≤ m) :
    N.V B D - N.V B E ≤
    (exp 1 * m * ((Fintype.card ι : ℝ) * N.a + 2 * (Fintype.card ι : ℝ) ^ 2 * √(N.a))) *
      dist D E := by
  let d (_ : ι) : ℝ := N.a * ‖D - E‖
  have h : N.width D - d ≤ N.width E := by
    rw [sub_le_comm, ← width_sub]
    exact fun i => mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans ((D - E).abs_diag_le i)) N.a_pos.le
  apply (N.V_compare B D E (d := d) (fun i => by dsimp [d]; positivity) h).trans
  rw [dist_eq_norm_sub]
  simp only [d, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    _ ≤ exp 1 * m * (Fintype.card ι * (N.a * ‖D - E‖)) +
        2 * (exp 1 * m) * ((Fintype.card ι : ℝ) ^ 2 * (√(N.a) * ‖D - E‖)) := by
      have := (N.M_pos D).trans_le hm
      have := N.mismatch_nonneg 0 (D - E)
      gcongr
      exact N.mismatch_bound _
    _ = _ := by ring

private theorem V_lip : LocallyLipschitz (N.V B) := by
  intro D
  obtain ⟨m, hm⟩ := exists_gt (N.M D)
  have := (N.M_pos D).trans hm
  let c : ℝ := exp 1 * m * ((Fintype.card ι : ℝ) * N.a + 2 * (Fintype.card ι : ℝ) ^ 2 * √(N.a))
  refine ⟨⟨c, by unfold c; positivity⟩, {E | N.M E ≤ m},
    (N.continuous_M.tendsto D) (ge_mem_nhds hm),
    LipschitzOnWith.of_dist_le_mul ?_⟩
  intro X hX Y hY
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨N.V_lip_bound B X Y hX, by rw [dist_comm]; exact N.V_lip_bound B Y X hY⟩

section Absorb

private theorem curry_iff {α β X : Type} [TopologicalSpace X] [RegularSpace X]
    {l : Filter α} {m : Filter β} [m.NeBot] {f : α × β → X} {g : α → X} {x : X}
    (h : ∀ a, Tendsto (fun b => f (a, b)) m (𝓝 (g a))) :
    Tendsto f (l.curry m) (𝓝 x) ↔ Tendsto g l (𝓝 x) := by
  constructor
  · intro hf
    rw [(closed_nhds_basis x).tendsto_right_iff]
    rintro s ⟨hs, hc⟩
    filter_upwards [mem_curry_iff.mp (hf hs)] with a ha
    exact hc.mem_of_tendsto (h a) ha
  · intro hg
    rw [(nhds_basis_opens x).tendsto_right_iff]
    rintro s ⟨hs, ho⟩
    rw [eventually_curry_iff]
    filter_upwards [hg (ho.mem_nhds hs)] with a ha
    exact (h a) (ho.mem_nhds ha)

omit [N.Basic] in
private theorem absorb {α : Type} {l : Filter α} {ord : ι → ℕ}
    {A : α → WGraph ι} {D : QHerm ι} (h : N.Centering l ord A 0 D)
    {m : α → QHerm ι} {E : QHerm ι} (hm : Tendsto m l (𝓝 E)) :
    Tendsto (fun n => N.V (B + A n) (m n)) l (𝓝 (N.V B (D + E))) := by
  obtain ⟨o, ho, h⟩ := h.resolve
  -- Center each m ab.1 using a second limiting index. Taking both
  -- limits, these additions form a centering scheme to E.
  let P (ab : α × ℕ) := canon o (m ab.1) ab.2
  have hP (a : α) := N.canon_spec (m a) ho
  have hc : N.Centering (l.curry atTop) o P (fun ab => N.width (m ab.1)) E := by
    constructor
    · intro i
      rw [curry_iff (g := fun a => N.width (m a) i)]
      · exact tendsto_pi_nhds.mp ((N.continuous_width.tendsto E).comp hm) i
      · exact fun a => (hP a).width i
    · intro i j hij
      rw [curry_iff (g := fun a => m a j i)]
      · exact ((show Continuous (fun X : QHerm ι => X j i) by fun_prop).tendsto _).comp hm
      · exact fun a => (hP a).q hij
    · intro i j
      rw [curry_iff (g := fun _ => 0)]
      · exact tendsto_const_nhds
      · exact fun a => (hP a).err i j
    · intro i j hij
      rw [curry_iff (g := fun _ => 0)]
      · exact tendsto_const_nhds
      · exact fun a => (hP a).forward hij
  apply (curry_iff (f := fun ab => N.vol (B + A ab.1 + P ab) (N.width (m ab.1)))
    (fun a => N.V_tendsto (B + A a) (hP a))).mp
  simpa only [add_assoc, Pi.zero_apply, zero_add] using
    N.V_tendsto B ((h.comp (tendsto_fst.mono_left curry_le_prod)).add hc)

end Absorb

section Weight

omit [N.Basic] [N.CenterLimit] [Fintype ι] in
theorem Centering.weight {N : Numerics} {α : Type} {l : Filter α}
    {ord : ι → ℕ} {A : α → WGraph ι} {k : α → ι → ℝ} {D : QHerm ι}
    (h : N.Centering l ord A k D) (s : ι → ℝ) :
    N.Centering l ord (fun n => (A n).weight s) (fun n i => exp (s i) * k n i)
      (D.weight (fun i => exp (s i / 2))) where
  width i := by
    rw [N.width_weight]
    simpa only [sq, ← exp_add, add_halves] using (h.width i).const_mul (exp (s i))
  q {i j} hij := by
    simp only [Edges.weight_apply, WaveSum.q_weight, QHerm.weight_apply]
    rw [mul_comm, ← exp_add, ← add_div]
    exact tendsto_const_nhds.smul (h.q hij)
  err i j := by
    simpa using (h.err i j).const_mul (exp ((s i + s j) / 2))
  forward {i j} hij := by
    simpa using (h.forward hij).const_mul (exp (s i))

theorem V_scale_weight (D : QHerm ι) (s : ι → ℝ) :
    N.V (B.weight s) (D.weight (fun i => exp (s i / 2))) =
      (∏ i, exp (s i)) * N.V B D := by
  obtain ⟨ord, A, hA⟩ := N.exists_centering D
  apply tendsto_nhds_unique (N.V_tendsto _ (hA.weight s))
  simp only [← Edges.weight_add, N.vol_weight]
  exact (N.V_tendsto B hA).const_mul _

private theorem weight_inactive (D : QHerm ι) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (h : ∀ i j, w i ≠ 1 → B i j = 0) :
    N.V B (D.weight w) = (∏ i, w i ^ 2) * N.V B D := by
  let s (i : ι) := log (w i) + log (w i)
  have he (i : ι) : exp (s i) = w i ^ 2 := by
    rw [sq, ← exp_log (hw i)]
    exact exp_add ..
  have he' (i : ι) : exp (s i / 2) = w i := by
    rw [show s i / 2 = log (w i) by unfold s; ring, exp_log (hw i)]
  have hb : B.weight s = B := by
    ext i j
    by_cases hi : w i = 1
    · by_cases hj : w j = 1
      · simp [s, hi, hj]
      · have : B i j = 0 := by rw [← B.rev, h _ _ hj, star_zero]
        simp [this]
    · simp [h i j hi]
  simpa only [hb, he', he] using N.V_scale_weight B D s

end Weight

section Width

omit [N.Basic] in
private theorem diagonal [DecidableEq ι] (d : ι → ℝ) :
    N.V B (.diagonal d) = N.vol B (fun i => N.a * d i) := by
  apply tendsto_nhds_unique (N.V_tendsto B (Centering.diagonal (α := Unit)
    (l := pure ()) (ord := 0) d tendsto_const_nhds))
  simpa only [Pi.zero_apply, add_zero] using
    (tendsto_const_nhds (f := pure ()) (x := N.vol B (fun i => N.a * d i)))

private theorem box (D : QHerm ι) :
    N.V B D ∈ Set.Icc 0 (widthBox (N.width D)) := by
  obtain ⟨ord, A, hA⟩ := N.exists_centering D
  exact isClosed_Icc.mem_of_tendsto (N.V_tendsto B hA)
    (Eventually.of_forall fun n => ⟨N.vol_nonneg .., N.vol_le ..⟩)

private theorem shrink (D : QHerm ι) [DecidableEq ι] {d : ι → ℝ} (hd : 0 ≤ d) :
    N.V B D - N.V B (D - .diagonal d) ≤ (N.a * exp 1 * N.M D) * ∑ i, d i := by
  apply (N.V_compare B D (D - .diagonal d)
    (d := N.width (.diagonal d)) ?_ ?_).trans
  · rw [width_diagonal, sub_sub_cancel, mismatch_zero_diagonal,
      ← Finset.mul_sum]
    exact le_of_eq (by ring)
  · rw [width_diagonal]
    exact fun i => mul_nonneg N.a_pos.le (hd i)
  · rw [width_sub]

private theorem secant (D : QHerm ι) [DecidableEq ι] (i : ι) {s : ℝ} (hs : 0 ≤ s) :
    N.V B (D + .diagonal (Pi.single i (s / N.a))) - N.V B D ≤
      s * N.V (B.sub (Subtype.val : {j // j ≠ i} → ι)) (D.submatrix Subtype.val) := by
  obtain ⟨ord, A, hA⟩ := N.exists_centering D
  let E := D + QHerm.diagonal (Pi.single i (s / N.a))
  have hE := hA.reset E (by intro j j' hne; simp [E, hne])
  rw [show N.width E = N.width D + Pi.single i s by rw [width_add, width_single]] at hE
  apply le_of_tendsto_of_tendsto' ((N.V_tendsto B hE).sub (N.V_tendsto B hA))
    ((N.V_tendsto _ (hA.sub _ Subtype.val_injective)).const_mul s)
  intro n
  rw [← Edges.sub_add_edges]
  exact N.vol_secant_le _ _ i hs

end Width

/-- Basic centered-volume rules follow just from the basic ordinary-volume
rules and the centering limit. -/
theorem centerBasic : N.CenterBasic where
  V_continuous B := (N.V_lip B).continuous
  V_locallyLipschitz := N.V_lip
  V_nonneg B D := (N.box B D).1
  V_le B D := (N.box B D).2
  V_le_M B D := (N.box B D).2.trans (box_le_envelope _)
  V_eq_zero B _ _ h := le_antisymm
    ((N.box B _).2.trans (widthBox_eq_zero h).le) (N.box B _).1
  V_diagonal B d := N.diagonal B d
  V_zero_diagonal d := by rw [N.diagonal, N.vol_zero]
  V_add_diagonal B D d hd := by
    obtain ⟨ord, A, hA⟩ := N.exists_centering D
    apply le_of_tendsto_of_tendsto' (N.V_tendsto B hA) (N.V_tendsto B (hA.add_diagonal d))
    exact fun n => N.vol_mono _ (le_add_of_nonneg_right fun i => mul_nonneg N.a_pos.le (hd i))
  V_sub_diagonal_le B D := N.shrink B D
  V_secant_le B D i := N.secant B D i
  V_reindex B D e := by
    obtain ⟨ord, A, hA⟩ := N.exists_centering D
    apply tendsto_nhds_unique (N.V_tendsto _ (hA.sub _ e.injective))
    simp only [← Edges.sub_add_edges, N.vol_reindex]
    exact N.V_tendsto B hA
  V_join B C D E := by
    obtain ⟨_, _, hD⟩ := N.exists_centering D
    obtain ⟨_, _, hE⟩ := N.exists_centering E
    apply tendsto_nhds_unique (N.V_tendsto _ (hD.join hE))
    simp only [← Edges.join_add, N.vol_join]
    exact (N.V_tendsto B hD).mul (N.V_tendsto C hE)
  V_weight B D := N.weight_inactive B D
  V_absorb B h := N.absorb B h
  Rt_mono B D x := by
    obtain ⟨_, _, hD⟩ := N.exists_centering D
    intro s t h
    exact le_of_tendsto_of_tendsto' (N.loss_tendsto B (hD.plusProbe x s))
      (N.loss_tendsto B (hD.plusProbe x t)) fun _ => N.loss_mono _ _ _ h
  Rt_nonneg B D x t ht := by
    obtain ⟨_, _, hD⟩ := N.exists_centering D
    exact ge_of_tendsto' (N.loss_tendsto B (hD.plusProbe x t)) fun _ => N.loss_nonneg _ _ _ ht
  Rt_continuous B :=
    (continuous_snd.snd.mul ((N.V_lip B).continuous.comp continuous_fst)).sub
      ((N.V_lip (B.aug 0)).continuous.comp N.continuous_aug)

end OAI.NumberTheory.BSD.C09.Numerics
