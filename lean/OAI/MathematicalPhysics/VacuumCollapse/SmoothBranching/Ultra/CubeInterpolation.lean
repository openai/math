module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeRegularity

/-!
# Interpolation inequalities for affine cube bounds

`AxTop n` is an `AxBound` involving only cubes of the top dimension. It is the
natural homogeneous seminorm bound at order n.

* `aff_subdivide`: subdivision identity (in convex hull form).
* `AxTop.rescale`, `AxBound.rescale`: on a convex set, one may test just on tiny
  cubes: subdivision extends the bound to all sizes.
* `AxTop.interpolate`: from a bound at order n together with an amplitude
  bound, recover bounds at all intermediate orders on a slightly smaller set.
  No convexity, completeness or regularity hypotheses are needed for this result.
* `norm_iteratedFDeriv_on_ball` and `norm_iteratedFDeriv_one_sided`: derivative
  versions on a ball, resp. extrapolating along one segment out of the ball.
* `AxTop.interpolate_scale`, `AxBound.interpolate_rpow`: interpolation
  between arbitrary orders m and m+n, with choice of scale (for the
  homogeneous version), or the geometric-mean bound (inhomogeneous).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

@[expose] public section
noncomputable section

open Finset Metric

/-! ## Subdivision and amplification -/

section

variable {E F : Type*} [AddCommMonoid E] [AddCommGroup F] {s : Finset ℕ} {i : ℕ}

/-- Mixed difference along an affine cube. -/
def affDiff (s : Finset ℕ) (f : E → F) (z : E) (v : ℕ → E) : F :=
  cdif s (f (affCu z v))

@[simp] theorem affDiff_empty (f : E → F) (z : E) (v : ℕ → E) :
    affDiff ∅ f z v = f z := by
  rw [affDiff, cdif_empty]
  exact congrArg f (vertex_empty_affCu z v)

theorem affDiff_delta (f : E → F) (z a : E) (v : ℕ → E) :
    affDiff s (fun x => f (x + a) - f x) z v =
      affDiff s f (z + a) v - affDiff s f z v := by
  unfold affDiff
  rw [← cdif_sub]
  apply cdif_congr
  exact fun _ _ => congrArg (fun w => f w - _) (add_right_comm z _ a)

theorem affDiff_insert (hi : i ∉ s) (f : E → F) (z : E) (v : ℕ → E) :
    affDiff (insert i s) f z v = affDiff s (fun x => f (x + v i) - f x) z v := by
  rw [affDiff, cdif_insert' hi, affDiff]
  apply cdif_congr
  exact fun _ hj => congrArg (fun w => f w - _) (cshift_affCu hi z v hj)

variable [Module ℝ F] {T : Set F} {N : ℕ → ℕ}

/-- Subdivision: the mixed difference on the large cube, divided by the
number of little cells, is in any convex set containing the mixed differences
on the little cells. -/
theorem aff_subdivide (hN : ∀ i ∈ s, 0 < N i) (hT : Convex ℝ T)
    {f : E → F} {z : E} {v : ℕ → E}
    (h : ∀ j : ℕ → ℕ, (∀ i ∈ s, j i < N i) →
      affDiff s f (z + ∑ i ∈ s, j i • v i) v ∈ T) :
    (∏ i ∈ s, (N i : ℝ))⁻¹ • affDiff s f z (fun i => N i • v i) ∈ T := by
  induction s using Finset.induction_on generalizing z f with
  | empty =>
    simpa only [affDiff_empty, sum_empty, add_zero, prod_empty, inv_one, one_smul] using
      h (fun _ => 0) hN
  | @insert i s hi ih =>
    have hiN : 0 < (N i : ℝ) := Nat.cast_pos.mpr (hN i (mem_insert_self ..))
    let w k := N k • v k
    let a (m : ℕ) := z + m • v i
    let g x := f (x + v i) - f x
    have split : affDiff (insert i s) f z w = ∑ m ∈ range (N i), affDiff s g (a m) w := by
      have a0 : a 0 = z := by simp [a]
      rw [affDiff_insert hi, affDiff_delta]
      refine Eq.trans ?_ (Eq.trans (sum_range_sub (fun m => affDiff s f (a m) w) (N i)).symm ?_)
      · rw [a0]
      · apply sum_congr rfl
        intro m _
        have e : a (m+1) = a m + v i := by simp [a, add_smul, add_assoc]
        rw [e]
        exact (affDiff_delta ..).symm
    rw [prod_insert hi, mul_inv, split, mul_smul, smul_sum, smul_sum]
    refine hT.sum_mem (fun _ _ => inv_nonneg.mpr hiN.le) ?_ ?_
    · rw [sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀ hiN.ne']
    intro m hm
    apply ih (fun k hk => hN k (mem_insert_of_mem hk))
    intro j hj
    let l k := if k = i then m else j k
    have li : l i = m := ite_eq_left rfl
    have ls (k : ℕ) (hk : k ∈ s) : l k = j k := ite_eq_right (ne_of_mem_of_not_mem hk hi)
    have hl : ∀ k ∈ insert i s, l k < N k := by
      intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · rw [li]; exact mem_range.mp hm
      · rw [ls _ hk]; exact hj k hk
    have H := h l hl
    rw [affDiff_insert hi, sum_insert hi, li, ← add_assoc,
      sum_congr rfl (fun k hk => congrArg (· • v k) (ls k hk))] at H
    exact H

end

section

variable {E F : Type*} [AddCommMonoid E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
variable {s : Finset ℕ} {N : ℕ → ℕ} {f : E → F} {z : E} {v : ℕ → E} {A : ℝ}

theorem norm_aff_subdivide (hN : ∀ i ∈ s, 0 < N i)
    (h : ∀ j : ℕ → ℕ, (∀ i ∈ s, j i < N i) →
      ‖affDiff s f (z + ∑ i ∈ s, j i • v i) v‖ ≤ A) :
    ‖affDiff s f z (fun i => N i • v i)‖ ≤ A * (∏ i ∈ s, (N i : ℝ)) := by
  have hp : 0 < ∏ i ∈ s, (N i : ℝ) := prod_pos fun i hi => Nat.cast_pos.mpr (hN i hi)
  apply (div_le_iff₀ hp).mp
  rw [div_eq_inv_mul, ← norm_smul_of_nonneg (inv_nonneg.mpr hp.le), ← mem_closedBall_zero_iff]
  exact aff_subdivide hN (convex_closedBall ..)
    (fun j hj => mem_closedBall_zero_iff.mpr (h j hj))

/-- Amplification: to estimate one little cell, estimate the large cube
and bound how much the mixed difference can change when moving from that
cell to any other cell. -/
theorem norm_aff_amplify (hN : ∀ i ∈ s, 0 < N i)
    (h : ∀ j : ℕ → ℕ, (∀ i ∈ s, j i < N i) →
      ‖affDiff s f (z + ∑ i ∈ s, j i • v i) v - affDiff s f z v‖ ≤ A) :
    ‖affDiff s f z v‖ ≤
      ‖affDiff s f z (fun i => N i • v i)‖ / (∏ i ∈ s, (N i : ℝ)) + A := by
  have hp : 0 < ∏ i ∈ s, (N i : ℝ) := prod_pos fun i hi => Nat.cast_pos.mpr (hN i hi)
  rw [div_eq_inv_mul, ← norm_smul_of_nonneg (inv_nonneg.mpr hp.le)]
  refine (norm_le_norm_add_norm_sub ..).trans (add_le_add le_rfl ?_)
  rw [← dist_eq_norm, ← mem_closedBall]
  refine aff_subdivide hN (convex_closedBall ..) ?_
  intro j hj
  rw [mem_closedBall, dist_eq_norm]
  exact h j hj

end

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {s : Finset ℕ} {z : E} {v : ℕ → E} {S : Set E}

/-- Membership in the solid affine cube suffices. -/
theorem aff_mem (hS : Convex ℝ S) (h : OnCube s (affCu z v ∈ S))
    {t : ℕ → ℝ} (ht : ∀ i ∈ s, t i ∈ Set.Icc (0 : ℝ) 1) :
    z + ∑ i ∈ s, t i • v i ∈ S := by
  induction s using Finset.induction_on generalizing z with
  | empty =>
    have hz : vertex ∅ (affCu z v) ∈ S := h.vertex Subset.rfl
    rw [sum_empty, add_zero]
    rwa [vertex_empty_affCu] at hz
  | @insert i s hi ih =>
    obtain ⟨h₀, h₁⟩ := onCube_insert.mp h
    have h₁' : OnCube s (affCu (z + v i) v ∈ S) := by
      intro j hj
      have hc : cshift {i} (affCu z v) = affCu (z + v i) v :=
        (cshift_affCu hi z v hj).trans (add_right_comm z _ _)
      rw [← hc]
      exact h₁ hj
    have ht' : ∀ i ∈ s, t i ∈ Set.Icc (0 : ℝ) 1 :=
      fun k hk => ht k (mem_insert_of_mem hk)
    rw [sum_insert hi, add_comm (t i • _), ← add_assoc]
    refine hS.add_smul_mem (ih h₀ ht') ?_ (ht _ (mem_insert_self ..))
    rw [add_right_comm]
    exact ih h₁' ht'

theorem aff_cell_mem {N : ℕ → ℕ} (hS : Convex ℝ S)
    (h : OnCube s (affCu z (fun i => N i • v i) ∈ S))
    {j : ℕ → ℕ} (hj : ∀ i ∈ s, j i < N i) :
    OnCube s (affCu (z + ∑ i ∈ s, j i • v i) v ∈ S) := by
  intro b hb
  let k i := j i + if i ∈ bits then 1 else 0
  have hN (i) (hi : i ∈ s) : 0 < (N i : ℝ) :=
    Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (hj i hi))
  have eq : (∑ i ∈ bits, v i) = ∑ i ∈ s, if i ∈ bits then v i else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hb]
  rw [affCu, add_assoc, eq, ← sum_add_distrib]
  have e (i) (hi : i ∈ s) :
      j i • v i + (if i ∈ bits then v i else 0) =
      ((k i : ℝ) / N i) • (N i • v i) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ (N i), smul_smul, div_mul_cancel₀ _ (hN i hi).ne',
      Nat.cast_smul_eq_nsmul]
    simp [k, add_smul, ite_smul]
  rw [sum_congr rfl e]
  refine aff_mem hS h (fun i hi => ⟨div_nonneg (Nat.cast_nonneg _) (hN i hi).le,
    (div_le_one (hN i hi)).mpr (Nat.cast_le.mpr ?_)⟩)
  unfold k
  have := hj i hi
  split <;> omega

end

/-! ## Homogeneous bounds and rescaling -/

section

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- The `AxBound` test just at dimension exactly n. -/
def AxTop (n : ℕ) (S : Set E) (r η M : ℝ) (f : E → F) : Prop :=
  ∀ (b : Box), b.dim = n → b.mesh ≤ η →
    ∀ (x : Cu E), b.Aff r x → b.At (x ∈ S) →
      ‖cdif b.axes (f x)‖ ≤ M * b.step b.axes

variable {n k : ℕ} {S T : Set E} {r η η' M M' : ℝ} {f : E → F} {L : ℕ → ℝ}

theorem AxBound.top (hf : AxBound n S r η L f) (hk : k ≤ n) : AxTop k S r η (L k) f := by
  rintro b rfl
  exact hf b hk

theorem axBound_iff_top :
    AxBound n S r η L f ↔ ∀ k ≤ n, AxTop k S r η (L k) f :=
  ⟨fun h _ hk => h.top hk, fun h b hd => h _ hd b rfl⟩

namespace AxTop

theorem mono (hf : AxTop n S r η M f) (h : T ⊆ S) : AxTop n T r η M f :=
  fun b hd hm x hx hT => hf b hd hm x hx fun _ hj => h (hT hj)

theorem mono_M (hf : AxTop n S r η M f) (h : M ≤ M') : AxTop n S r η M' f :=
  fun b hd hm x hx hS => (hf b hd hm x hx hS).trans
    (mul_le_mul_of_nonneg_right h (b.step_nonneg _))

theorem of_aff (h : ∀ (b : Box), b.dim = n → b.mesh ≤ η →
    ∀ z v, (∀ i ∈ b.axes, ‖v i‖ ≤ r * b.len i) → b.At (affCu z v ∈ S) →
      ‖affDiff b.axes f z v‖ ≤ M * b.step b.axes) :
    AxTop n S r η M f := by
  rintro b hd hm x ⟨z, v, hv, hx⟩ hs
  have e : b.At (f x = f (affCu z v)) := fun _ hj => congrArg f (hx hj)
  rw [cdif_congr e]
  exact h b hd hm z v hv fun _ hj => (congrArg (· ∈ S) (hx hj)).mp (hs hj)

end AxTop

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

namespace AxTop

theorem aff_le (hf : AxTop n S r η M f) (hS : Convex ℝ S) (hη : 0 < η)
    {s : Finset ℕ} (hd : #s = n) {ℓ : ℕ → ℝ} (hℓ : ∀ i, 0 < ℓ i)
    {z : E} {v : ℕ → E} (hv : ∀ i ∈ s, ‖v i‖ ≤ r * ℓ i)
    (hs : OnCube s (affCu z v ∈ S)) :
    ‖affDiff s f z v‖ ≤ M * ∏ i ∈ s, ℓ i := by
  have hp := lt_min hη zero_lt_one
  choose N hN using fun i => exists_nat_gt (ℓ i / min η 1)
  have hn i : 0 < (N i : ℝ) := (div_pos (hℓ i) hp).trans (hN i)
  have hlen i : ℓ i / N i ≤ min η 1 :=
    ((div_lt_iff₀ (hn i)).mpr ((div_lt_iff₀' hp).mp (hN i))).le
  let b : Box := ⟨s, fun i => ℓ i / N i, fun i => div_pos (hℓ i) (hn i),
    fun i => (hlen i).trans (min_le_right _ _)⟩
  have hm : b.mesh ≤ η := b.mesh_le_iff.mpr ⟨hη.le,
    fun i _ => (hlen i).trans (min_le_left _ _)⟩
  let w i := (N i : ℝ)⁻¹ • v i
  have hw : ∀ i ∈ b.axes, ‖w i‖ ≤ r * b.len i := by
    intro i hi
    change ‖(N i : ℝ)⁻¹ • v i‖ ≤ r * (ℓ i / N i)
    rw [norm_smul_of_nonneg (inv_nonneg.mpr (hn i).le), ← mul_div_assoc, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hv i hi) (inv_nonneg.mpr (hn i).le)
  have e : v = fun i => N i • w i := by
    funext i
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact (smul_inv_smul₀ (hn i).ne' _).symm
  rw [e] at hs ⊢
  have e' : ∏ i ∈ s, ℓ i = b.step b.axes * ∏ i ∈ s, (N i : ℝ) := by
    change _ = (∏ i ∈ s, ℓ i / N i) * _
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => (div_mul_cancel₀ _ (hn i).ne').symm
  rw [e', ← mul_assoc]
  refine norm_aff_subdivide (fun i _ => Nat.cast_pos.mp (hn i)) ?_
  intro j hj
  exact hf b hd hm _ (Box.aff_affCu _ hw) (aff_cell_mem hS hs hj)

open Filter Topology in
theorem aff_le_norm (hf : AxTop n S r η M f) (hS : Convex ℝ S) (hr : 0 < r) (hη : 0 < η)
    {s : Finset ℕ} (hd : #s = n) {z : E} {v : ℕ → E}
    (hs : OnCube s (affCu z v ∈ S)) :
    ‖affDiff s f z v‖ ≤ M * ∏ i ∈ s, (‖v i‖ / r) := by
  have ht : Tendsto (fun ε => ∏ i ∈ s, (‖v i‖ / r + ε)) (𝓝[>] (0:ℝ))
      (𝓝 (∏ i ∈ s, (‖v i‖ / r))) := by
    refine tendsto_finsetProd _ fun i _ => ?_
    have hi : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [id_eq, add_zero] using hi.const_add (‖v i‖ / r)
  refine ge_of_tendsto (ht.const_mul M) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  refine hf.aff_le hS hη hd (fun i => add_pos_of_nonneg_of_pos
      (div_nonneg (norm_nonneg _) hr.le) he) ?_ hs
  exact fun _ _ => (div_le_iff₀' hr).mp (le_add_of_nonneg_right he.le)

theorem rescale (hf : AxTop n S r η M f) (hS : Convex ℝ S) (hη : 0 < η)
    {R : ℝ} (hR : 0 < R) :
    AxTop n S (r*R) η' (M*R^n) f := by
  apply of_aff
  intro b hd _ z v hv hs
  have hℓ i := mul_pos hR (b.pos i)
  refine (hf.aff_le hS hη hd hℓ (fun i hi => (hv i hi).trans_eq (mul_assoc ..)) hs).trans_eq ?_
  rw [prod_mul_distrib, prod_const, ← mul_assoc, ← hd]
  rfl

theorem all_mesh (hf : AxTop n S r η M f) (hS : Convex ℝ S) (hη : 0 < η) :
    AxTop n S r η' M f := by
  simpa only [one_pow, mul_one] using hf.rescale (η' := η') hS hη zero_lt_one

end AxTop

theorem AxBound.rescale (hf : AxBound n S r η L f) (hS : Convex ℝ S) (hη : 0 < η)
    {R : ℝ} (hR : 0 < R) :
    AxBound n S (r*R) η' (fun k => L k * R^k) f :=
  axBound_iff_top.mpr fun _ hk => (hf.top hk).rescale hS hη hR

theorem AxBound.all_mesh (hf : AxBound n S r η L f) (hS : Convex ℝ S) (hη : 0 < η) :
    AxBound n S r η' L f :=
  axBound_iff_top.mpr fun _ hk => (hf.top hk).all_mesh hS hη

end

/-! ## Interpolation -/

section

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
variable {A M r : ℝ} {k n : ℕ} {S T : Set E} {f : E → F}

theorem norm_cdif_le_of_vertex {s : Finset ℕ} {x : Cu E} (h : OnCube s (‖x‖ ≤ A)) :
    ‖cdif s x‖ ≤ 2 ^ #s * A := by
  have ht (t) (ht : t ∈ s.powerset) : ‖vertex t x‖ ≤ A :=
    h.vertex (mem_powerset.mp ht)
  have e : ∑ _t ∈ s.powerset, A = 2 ^ #s * A := by simp
  rw [← e]
  refine norm_sum_le_of_le _ fun t ht' => (norm_zsmul_le ..).trans ?_
  simpa using ht t ht'

private theorem amplified_vertices {s : Finset ℕ} {z : E} {v : ℕ → E} {N : ℕ → ℕ}
    (hN : ∀ i ∈ s, 0 < N i)
    (hs : ∀ j : ℕ → ℕ, (∀ i ∈ s, j i < N i) →
      OnCube s (affCu (z + ∑ i ∈ s, j i • v i) v ∈ S)) :
    OnCube s (affCu z (fun i => N i • v i) ∈ S) := by
  intro c hc
  let j i := if i ∈ bits then N i - 1 else 0
  have hj : ∀ i ∈ s, j i < N i := by
    intro i hi
    have := hN i hi
    unfold j
    split <;> omega
  have es : ∑ i ∈ bits, j i • v i = ∑ i ∈ s, j i • v i := by
    exact sum_subset hc fun i _ hi => by simp [j, hi]
  have e (i) (hi : i ∈ bits) : N i • v i = j i • v i + v i := by
    rw [← succ_nsmul, show j i = N i - 1 from ite_eq_left hi,
      Nat.sub_add_cancel (show 1 ≤ N i from hN i (hc hi))]
  change z + ∑ i ∈ bits, N i • v i ∈ S
  rw [sum_congr rfl e, sum_add_distrib, es, ← add_assoc]
  exact hs j hj hc

theorem axTop_succ_iff {η : ℝ} :
    AxTop (k+1) S r η M f ↔
      ∀ h : ℝ, 0 < h → h ≤ η → h ≤ 1 → ∀ a : E, ‖a‖ ≤ r * h →
        AxTop k {x | x ∈ S ∧ x + a ∈ S} r η (M*h) (fun x => f (x+a) - f x) := by
  constructor
  · intro hf h hp hη h1 a ha b hd hm x hx hs
    obtain ⟨i, hi⟩ := exists_notMem b.axes
    have hc := hf (b.extend i h hp h1) (by rw [Box.dim_extend hi, hd])
      (Box.mesh_extend_le hm hη) (cjoin i x (x+a)) (hx.extend_cjoin hi ha (fun _ _ => rfl))
      ((onCube_cjoin hi x (x+a) (· ∈ S)).mpr
        ⟨fun _ hj => (hs hj).1, fun _ hj => (hs hj).2⟩)
    rwa [Box.axes_extend, Box.step_extend hi, cdif_map_cjoin hi f x (x+a), ← mul_assoc] at hc
  · intro hf b hd hm x hx hs
    obtain ⟨i, hi⟩ : b.axes.Nonempty := card_pos.mp (hd.symm ▸ Nat.succ_pos _ : 0 < b.dim)
    obtain ⟨a, ha, he⟩ := hx.edge hi
    obtain ⟨h₀, h₁⟩ := (onCube_erase hi).mp hs
    have hmem : (b.erase i).At (x ∈ S ∧ x+a ∈ S) :=
      fun _ hj => ⟨h₀ hj, (congrArg (· ∈ S) (he hj)).mp (h₁ hj)⟩
    have cd : cdif b.axes (f x) = cdif (b.erase i).axes (f (x+a) - f x) := by
      rw [← insert_erase hi, cdif_insert' (notMem_erase _ _)]
      exact cdif_congr fun _ hj => congrArg (fun y => f y - f x) (he hj)
    rw [cd, Box.step_erase_axes hi, ← mul_assoc]
    exact hf _ (b.pos i) ((b.len_le_mesh hi).trans hm) (b.le_one i) a ha (b.erase i)
      (Nat.add_right_cancel ((Box.dim_erase_add_one hi).trans hd))
      ((b.mesh_erase_le i).trans hm) x (hx.erase i) hmem

theorem AxTop.delta (hf : AxTop (k+1) S r 1 M f) {a : E} (ha : ‖a‖ ≤ r) :
    AxTop k {x | x ∈ S ∧ x + a ∈ S} r 1 M (fun x => f (x + a) - f x) := by
  simpa only [mul_one] using
    axTop_succ_iff.mp hf 1 zero_lt_one le_rfl le_rfl a (by rwa [mul_one])

variable [NormedSpace ℝ F]

/-- Interpolation over one order. Enlarge each short side to length at
least `1/D`; the amplified vertices still lie in `S` due to the margin.
Changes in the mixed difference across this whole region cost one
additional difference with length at most 1, by adding a single (typically
skew) axis. -/
theorem AxTop.descend (hf : AxTop (k+1) S r 1 M f)
    (hr : 0 ≤ r) (hA : 0 ≤ A) (ha : ∀ x ∈ S, ‖f x‖ ≤ A)
    {t D : ℝ} (hD : 0 < D) (hl : k * (r/D) ≤ t) (ht : t ≤ r)
    (hTS : ∀ x ∈ T, closedBall x t ⊆ S) :
    AxTop k T r 1 ((2*D)^k * A + M) f := by
  apply of_aff
  intro b hd _ z v hv hs
  have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hr hD.le)).trans hl
  have hsub : T ⊆ S := fun x hx => hTS x hx (mem_closedBall_self ht0)
  let N i := ⌈D⁻¹ / b.len i⌉₊
  have hN (i) (_ : i ∈ b.axes) : 0 < N i := Nat.ceil_pos.mpr
    (div_pos (inv_pos.mpr hD) (b.pos i))
  let a (j : ℕ → ℕ) := ∑ i ∈ b.axes, j i • v i
  have small (j : ℕ → ℕ) (hj : ∀ i ∈ b.axes, j i < N i) : ‖a j‖ ≤ t := by
    have e : ∑ _i ∈ b.axes, r/D = k * (r/D) := by
      rw [sum_const, nsmul_eq_mul, ← hd]
    refine le_trans (norm_sum_le_of_le _ ?_) (e.le.trans hl)
    intro i hi
    have hi' : (j i : ℝ) * b.len i ≤ D⁻¹ :=
      (lt_div_iff₀ (b.pos i) |>.mp (Nat.lt_ceil.mp (hj i hi))).le
    calc
      ‖j i • v i‖ ≤ (j i : ℝ) * ‖v i‖ := norm_nsmul_le
      _ ≤ _ * (r * b.len i) := mul_le_mul_of_nonneg_left (hv i hi) (Nat.cast_nonneg _)
      _ = r * (j i * b.len i) := mul_left_comm ..
      _ ≤ r * D⁻¹ := mul_le_mul_of_nonneg_left hi' hr
      _ = r/D := (div_eq_mul_inv ..).symm
  have shift (j : ℕ → ℕ) (hj : ∀ i ∈ b.axes, j i < N i) :
      b.At (affCu z v + a j ∈ S) := by
    intro c hc
    apply hTS _ (hs hc)
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact small j hj
  have big : b.At (affCu z (fun i => N i • v i) ∈ S) := by
    refine amplified_vertices hN fun j hj c hc => ?_
    change z + a j + _ ∈ S
    rw [add_right_comm]
    exact shift j hj hc
  have amp := norm_aff_amplify (f := f) (z := z) (v := v) (A := M * b.step b.axes)
    hN (by
      intro j hj
      rw [← affDiff_delta]
      exact hf.delta ((small j hj).trans ht) b hd b.mesh_le_one _ (Box.aff_affCu z hv)
        (fun _ hc => ⟨hsub (hs hc), shift j hj hc⟩))
  have vol : (∏ i ∈ b.axes, (N i : ℝ))⁻¹ ≤ D ^ #b.axes * b.step b.axes := by
    rw [← prod_inv_distrib, Box.step, ← prod_const, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) fun i _ => ?_
    rw [← inv_inv (D * _)]
    refine (inv_anti₀ (inv_pos.mpr (mul_pos hD (b.pos i))) ?_)
    rw [mul_inv, ← div_eq_mul_inv]
    exact Nat.le_ceil _
  rw [add_mul]
  refine amp.trans (add_le_add ?_ le_rfl)
  rw [div_eq_mul_inv]
  have bound : ‖affDiff b.axes f z (fun i => N i • v i)‖ ≤ 2 ^ #b.axes * A :=
    norm_cdif_le_of_vertex fun _ hc => ha _ (big hc)
  refine (mul_le_mul bound vol
    (inv_nonneg.mpr (prod_nonneg fun _ _ => Nat.cast_nonneg _))
    (mul_nonneg (pow_nonneg (by norm_num) _) hA)).trans_eq ?_
  rw [mul_pow, ← show #b.axes = k from hd]
  ac_rfl

def interpC (n : ℕ) : ℝ := (n+1) * (2*(n+1 : ℝ)^2)^n

theorem interpC_pos (n : ℕ) : 0 < interpC n := by
  unfold interpC
  positivity

/-- From the amplitude and the highest differences to all lower differences.
The set need not be convex. -/
theorem AxTop.interpolate (hf : AxTop n S r 1 M f) (hr : 0 ≤ r)
    (hA : 0 ≤ A) (ha : ∀ x ∈ S, ‖f x‖ ≤ A)
    (hTS : ∀ x ∈ T, closedBall x (n * (r/(n+1))) ⊆ S) :
    AxBound n T r 1 (fun _ => interpC n * A + M) f := by
  let D := (n+1 : ℝ)^2
  have hn : 1 ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hD : 1 ≤ D := one_le_pow₀ hn
  have hD' : 0 < D := zero_lt_one.trans_le hD
  have hb : 1 ≤ 2*D := one_le_mul_of_one_le_of_one_le (by norm_num) hD
  let K := (2*D)^n * A
  have hK : 0 ≤ K := mul_nonneg (pow_nonneg (zero_le_one.trans hb) _) hA
  let t := r/(n+1)
  have ht : 0 ≤ t := div_nonneg hr (zero_le_one.trans hn)
  have htr : t ≤ r := div_le_self hr hn
  let d (k : ℕ) := (n : ℝ) - k
  let U k := {x | closedBall x (d k * t) ⊆ S}
  have sub (k) (hk : k ≤ n) : U k ⊆ S :=
    fun _ hx => hx (mem_closedBall_self (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hk)) ht))
  have descent (k) (hk : k ≤ n) : AxTop k (U k) r 1 (d k * K + M) f := by
    induction hk using Nat.decreasingInduction with
    | self =>
      rw [show d n = 0 from sub_self _, zero_mul, zero_add]
      exact hf.mono (sub n le_rfl)
    | of_succ k hk ih =>
      have shift : d k = d (k+1) + 1 := by
        simp only [d, Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub, sub_add_cancel]
      have margin (x) (hx : x ∈ U k) : closedBall x t ⊆ U (k+1) := by
        intro y hy
        have h : d (k+1) * t + dist y x ≤ d k * t := by
          rw [shift, add_mul, one_mul]
          exact add_le_add le_rfl (mem_closedBall.mp hy)
        exact (closedBall_subset_closedBall' h).trans hx
      have hl : k * (r/D) ≤ t := calc
        _ ≤ ((n:ℝ) + 1) * (r/D) := mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr hk.le).trans (le_add_of_nonneg_right zero_le_one))
          (div_nonneg hr hD'.le)
        _ = t := by
          dsimp only [D, t]
          have := (zero_lt_one.trans_le hn).ne'
          field_simp
      refine (ih.descend hr hA (fun x hx => ha x (sub _ hk hx)) hD' hl htr margin).mono_M ?_
      rw [← add_assoc, add_comm ((2*D)^k * A), shift, add_mul, one_mul]
      exact add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hk.le) hA)) le_rfl
  apply axBound_iff_top.mpr
  intro k hk
  have hd : d k ≤ n := sub_le_self _ (Nat.cast_nonneg _)
  have hTU : T ⊆ U k := fun x hx =>
    (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hd ht)).trans (hTS x hx)
  refine ((descent k hk).mono hTU).mono_M ?_
  rw [interpC, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (hd.trans (le_add_of_nonneg_right zero_le_one)) hK) le_rfl

theorem AxTop.interpolate_add {m : ℕ} (ha : AxTop m S r 1 A f)
    (hb : AxTop (m+n) S r 1 M f) (hr : 0 ≤ r) (hA : 0 ≤ A)
    (hTS : ∀ x ∈ T, closedBall x (n * (r/(n+1))) ⊆ S) (hk : k ≤ n) :
    AxTop (m+k) T r 1 (interpC n * A + M) f := by
  induction m generalizing f S T A M with
  | zero =>
    have low : AxBound 0 S r 1 (fun _ => A) f :=
      axBound_iff_top.mpr fun j hj => by rw [Nat.eq_zero_of_le_zero hj]; exact ha
    rw [Nat.zero_add] at hb ⊢
    exact (hb.interpolate hr hA (fun _ hx => low.norm_le zero_le_one hx) hTS).top hk
  | succ m ih =>
    rw [Nat.succ_add] at hb ⊢
    rw [axTop_succ_iff] at ha hb ⊢
    intro h hp hη h1 a hv
    rw [add_mul, mul_assoc]
    refine ih (ha h hp hη h1 a hv) (hb h hp hη h1 a hv) (mul_nonneg hA hp.le) ?_
    rintro x ⟨hx, hx'⟩ y hy
    refine ⟨hTS x hx hy, hTS _ hx' ?_⟩
    rw [mem_closedBall, dist_add_right]
    exact hy

end

/-! ## Derivative bounds -/

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n k : ℕ} {S : Set E} {f : E → F} {x y : E} {r A B L : ℝ}

theorem axTop_of_contDiffOn (hS : Convex ℝ S) (hu : UniqueDiffOn ℝ S)
    (hf : ContDiffOn ℝ n f S) (hb : ∀ z ∈ S, ‖iteratedFDerivWithin ℝ n f S z‖ ≤ B)
    (r η : ℝ) : AxTop n S r η (B * r^n) f := by
  rintro b rfl _ x hx hs
  exact hx.cdif_le hs hS hu hf hb

/-- From an amplitude bound and a bound on the highest derivative on a
ball to intermediate derivatives at the centre. -/
theorem norm_iteratedFDeriv_on_ball (hr : 0 < r)
    (ha : ∀ y ∈ ball x r, ‖f y‖ ≤ A)
    (hb : ∀ y ∈ ball x r, ‖iteratedFDeriv ℝ n f y‖ ≤ B)
    (hf : ContDiffOn ℝ n f (ball x r))
    (hk : k ≤ n) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ (interpC n * A + B * r^n) / r^k := by
  have top := axTop_of_contDiffOn (convex_ball x r) isOpen_ball.uniqueDiffOn hf
    (B := B) (fun y hy => by rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hy]; exact hb y hy)
    r 1
  let t := r/(n+1)
  have ht : 0 < t := div_pos hr (by positivity)
  have margin (z) (hz : z ∈ ball x t) : closedBall z (n*t) ⊆ ball x r := by
    apply closedBall_subset_ball'
    refine (add_lt_add_right (mem_ball.mp hz) _).trans_eq ?_
    rw [← add_one_mul]
    exact mul_div_cancel₀ _ (by positivity)
  have hA := (norm_nonneg _).trans (ha x (mem_ball_self hr))
  have ht' : t ≤ r := div_le_self hr.le (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have cds := (hf.mono (ball_subset_ball ht')).of_le (Nat.cast_le.mpr hk)
  rw [← iteratedFDerivWithin_of_isOpen k isOpen_ball (mem_ball_self (x := x) ht)]
  exact (top.interpolate hr.le hA ha margin).deriv_le_of_contDiffOn hr zero_lt_one
    (Or.inl isOpen_ball) cds hk (mem_ball_self ht)

/-- Propagate bounds from the centre to the end of one segment, assuming
bounds of top order along the segment. -/
theorem norm_iteratedFDerivWithin_propagate (hr : 0 < r)
    (hu : UniqueDiffOn ℝ S) (hsub : segment ℝ x y ⊆ S)
    (hx : ∀ j ≤ n, ‖iteratedFDerivWithin ℝ j f S x‖ ≤ A / r^j)
    (hL : 0 ≤ L) (hy : ‖y - x‖ ≤ L*r)
    (hseg : ∀ z ∈ segment ℝ x y, ContDiffWithinAt ℝ n f S z ∧
      ‖iteratedFDerivWithin ℝ n f S z‖ ≤ A / r^n)
    (hk : k ≤ n) :
    ‖iteratedFDerivWithin ℝ k f S y‖ ≤ (1+L)^(n-k) * (A / r^k) := by
  have hA : 0 ≤ A := by
    have := (norm_nonneg _).trans (hx 0 (Nat.zero_le n))
    rwa [pow_zero, div_one] at this
  suffices ∀ z ∈ segment ℝ x y,
      ‖iteratedFDerivWithin ℝ k f S z‖ ≤ (1+L)^(n-k) * (A / r^k) from
    this y (right_mem_segment ..)
  induction hk using Nat.decreasingInduction with
  | self =>
    rw [Nat.sub_self, pow_zero, one_mul]
    exact fun z hz => (hseg z hz).2
  | of_succ k hk ih =>
    let g := iteratedFDerivWithin ℝ k f S
    have deriv (z) (hz : z ∈ segment ℝ x y) :
        HasFDerivWithinAt g (fderivWithin ℝ g S z) (segment ℝ x y) z := by
      have diff : DifferentiableWithinAt ℝ g S z :=
        (hseg z hz).1.differentiableWithinAt_iteratedFDerivWithin (Nat.cast_lt.mpr hk)
          (by rwa [Set.insert_eq_of_mem (hsub hz)])
      exact diff.hasFDerivWithinAt.mono hsub
    let K := (1+L)^(n-(k+1))
    have bound (z) (hz : z ∈ segment ℝ x y) :
        ‖fderivWithin ℝ g S z‖ ≤ K * (A / r^(k+1)) := by
      unfold g
      rw [fderivWithin_iteratedFDerivWithin, Function.comp_apply, LinearIsometryEquiv.norm_map]
      exact ih z hz
    intro z hz
    have dist_le : ‖z - x‖ ≤ L*r := by
      rw [← dist_eq_norm]
      refine (mem_closedBall.mp (segment_subset_closedBall_left x y hz)).trans ?_
      rwa [dist_comm, dist_eq_norm]
    have mvt := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
      deriv bound (left_mem_segment ..) hz
    have hK : 1 ≤ K := one_le_pow₀ (le_add_of_nonneg_right hL)
    have hK' := zero_lt_one.trans_le hK
    rw [show n-k = (n-(k+1))+1 by omega, pow_succ', mul_assoc, add_mul, one_mul]
    refine (norm_le_norm_add_norm_sub' (g z) (g x)).trans (add_le_add ?_ ?_)
    · exact (hx k hk.le).trans (le_mul_of_one_le_left (by positivity) hK)
    · refine (mvt.trans (mul_le_mul_of_nonneg_left dist_le (by positivity))).trans_eq ?_
      change K * _ * _ = L * (K * _)
      rw [pow_succ, ← div_div, mul_comm L r, ← mul_assoc, mul_assoc K _ r,
        div_mul_cancel₀ _ hr.ne', mul_comm _ L]

theorem norm_iteratedFDerivWithin_one_sided (hr : 0 < r)
    (ha : ∀ z ∈ ball x r, ‖f z‖ ≤ A)
    (hb : ∀ z ∈ ball x r, ‖iteratedFDeriv ℝ n f z‖ ≤ B)
    (hf : ContDiffOn ℝ n f (ball x r))
    (hu : UniqueDiffOn ℝ S) (hsub : segment ℝ x y ⊆ S)
    (hL : 0 ≤ L) (hy : ‖y - x‖ ≤ L*r)
    (hseg : ∀ z ∈ segment ℝ x y, ContDiffWithinAt ℝ n f S z ∧
      ‖iteratedFDerivWithin ℝ n f S z‖ ≤ B)
    (hk : k ≤ n) :
    ‖iteratedFDerivWithin ℝ k f S y‖ ≤
      (1+L)^n * ((interpC n * A + B * r^n) / r^k) := by
  have hx : x ∈ S := hsub (left_mem_segment ..)
  have hx' := mem_ball_self (x := x) hr
  have hA := (norm_nonneg _).trans (ha x hx')
  have centre (j) (hj : j ≤ n) :
      ‖iteratedFDerivWithin ℝ j f S x‖ ≤ (interpC n * A + B * r^n) / r^j := by
    have cd := (hf.contDiffAt (isOpen_ball.mem_nhds hx')).of_le (Nat.cast_le.mpr hj)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hu cd hx]
    exact norm_iteratedFDeriv_on_ball hr ha hb hf hj
  have hB : B ≤ (interpC n * A + B * r^n) / r^n := (le_div_iff₀ (pow_pos hr _)).mpr
    (le_add_of_nonneg_left (mul_nonneg (interpC_pos n).le hA))
  exact (norm_iteratedFDerivWithin_propagate hr hu hsub centre hL hy
    (fun z hz => ⟨(hseg z hz).1, (hseg z hz).2.trans hB⟩) hk).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (le_add_of_nonneg_right hL) (Nat.sub_le ..))
      ((norm_nonneg _).trans (centre k hk)))

theorem norm_iteratedFDeriv_one_sided (hr : 0 < r)
    (ha : ∀ z ∈ ball x r, ‖f z‖ ≤ A)
    (hb : ∀ z ∈ ball x r, ‖iteratedFDeriv ℝ n f z‖ ≤ B)
    (hf : ContDiffOn ℝ n f (ball x r))
    (hL : 0 ≤ L) (hy : ‖y - x‖ ≤ L*r)
    (hseg : ∀ z ∈ segment ℝ x y, ContDiffAt ℝ n f z ∧ ‖iteratedFDeriv ℝ n f z‖ ≤ B)
    (hk : k ≤ n) :
    ‖iteratedFDeriv ℝ k f y‖ ≤ (1+L)^n * ((interpC n * A + B * r^n) / r^k) := by
  rw [← iteratedFDerivWithin_univ]
  apply norm_iteratedFDerivWithin_one_sided hr ha hb hf uniqueDiffOn_univ
    (Set.subset_univ _) hL hy _ hk
  simpa only [iteratedFDerivWithin_univ, contDiffWithinAt_univ] using hseg

end

/-! ## Optimized inequalities -/

section

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
variable [SeminormedAddCommGroup F] [NormedSpace ℝ F]
variable {A B r : ℝ} {k m n : ℕ} {S T : Set E} {f : E → F}

theorem AxTop.interpolate_scale (ha : AxTop m S r 1 A f) (hb : AxTop (m+n) S r 1 B f)
    (hr : 0 ≤ r) (hA : 0 ≤ A) {t : ℝ} (ht : 0 < t) (hS : Convex ℝ S) (hT : Convex ℝ T)
    (hTS : ∀ x ∈ T, closedBall x (n * (r*t/(n+1))) ⊆ S) (hk : k ≤ n) :
    AxTop (m+k) T r 1 ((interpC n * A + B*t^n) / t^k) f := by
  have lo := ha.rescale (η' := 1) hS zero_lt_one ht
  have hi := hb.rescale (η' := 1) hS zero_lt_one ht
  have mid := lo.interpolate_add hi (mul_nonneg hr ht.le)
    (mul_nonneg hA (pow_nonneg ht.le _)) hTS hk
  have res := mid.rescale (η' := 1) hT zero_lt_one (inv_pos.mpr ht)
  rwa [mul_inv_cancel_right₀ ht.ne', inv_pow, ← div_eq_mul_inv,
    pow_add t m n, mul_comm (t^m) (t^n), ← mul_assoc, ← mul_assoc, ← add_mul,
    pow_add, mul_comm (t^m) (t^k),
    mul_div_mul_right _ _ (pow_pos ht m).ne'] at res

theorem interp_le_geom {x θ : ℝ} (hθ : θ ∈ Set.Icc (0:ℝ) 1) (hx : 0 ≤ x)
    (ha : x ≤ A) (hb : x ≤ B) :
    x ≤ A^(1-θ) * B^θ := calc
  x = x^(1-θ) * x^θ := by
    rw [← Real.rpow_add_of_nonneg hx (sub_nonneg.mpr hθ.2) hθ.1,
      sub_add_cancel, Real.rpow_one]
  _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hx ha (sub_nonneg.mpr hθ.2))
    (Real.rpow_le_rpow hx hb hθ.1)
    (Real.rpow_nonneg hx _) (Real.rpow_nonneg (hx.trans ha) _)

theorem exists_interp_scale {θ : ℝ} (hn : 0 < n) (ha : 0 < A) (hab : A ≤ B)
    (hk : k ≤ (n : ℝ)*θ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ B*t^n = A ∧ A / t^k ≤ A^(1-θ) * B^θ := by
  have hb := ha.trans_le hab
  let t := (A/B)^((n : ℝ)⁻¹)
  have ht : 0 < t := Real.rpow_pos_of_pos (div_pos ha hb) _
  have ht1 : t ≤ 1 := Real.rpow_le_one (div_pos ha hb).le ((div_le_one hb).mpr hab)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  have e : t^n = A/B := Real.rpow_inv_natCast_pow (div_pos ha hb).le hn.ne'
  refine ⟨t, ht, ht1, by rw [e, mul_div_cancel₀ _ hb.ne'], ?_⟩
  calc
    A / t^k ≤ A / t^(n*θ) := by
      rw [← Real.rpow_natCast]
      exact div_le_div_of_nonneg_left ha.le (Real.rpow_pos_of_pos ht _)
        (Real.rpow_le_rpow_of_exponent_ge ht ht1 hk)
    _ = _ := by
      rw [Real.rpow_natCast_mul ht.le, e, Real.div_rpow ha.le hb.le,
        Real.rpow_sub ha, Real.rpow_one, div_div_eq_mul_div, ← div_mul_eq_mul_div]

theorem AxBound.interpolate_rpow
    (ha : AxBound m S r 1 (fun _ => A) f) (hb : AxBound (m+n) S r 1 (fun _ => B) f)
    (hr : 0 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B) (hS : Convex ℝ S) (hT : Convex ℝ T)
    (hTS : ∀ x ∈ T, closedBall x (n * (r/(n+1))) ⊆ S)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0:ℝ) 1) (hk : k ≤ (n : ℝ)*θ) :
    AxBound (m+k) T r 1 (fun _ => (interpC n + 1) * (A^(1-θ) * B^θ)) f := by
  have sub : T ⊆ S := fun x hx => hTS x hx (mem_closedBall_self (by positivity))
  have hkn : k ≤ n := Nat.cast_le.mp (hk.trans (mul_le_of_le_one_right
    (Nat.cast_nonneg _) hθ.2))
  have hC : 1 ≤ interpC n + 1 := le_add_of_nonneg_left (interpC_pos n).le
  have aux {x : ℝ} (hx : 0 ≤ x) (hxa : x ≤ A) (hxb : x ≤ B) :
      x ≤ (interpC n + 1) * (A^(1-θ) * B^θ) := by
    have h := interp_le_geom hθ hx hxa hxb
    exact h.trans (le_mul_of_one_le_left (hx.trans h) hC)
  apply axBound_iff_top.mpr
  intro j hj
  rcases le_total B A with hba|hab
  · exact ((hb.mono sub).top (by omega)).mono_M (aux hB hba le_rfl)
  rcases le_or_gt j m with hjm|hmj
  · exact ((ha.mono sub).top hjm).mono_M (aux hA le_rfl hab)
  rcases hA.eq_or_lt with rfl|hA'
  · refine AxTop.mono_M ?_ (aux le_rfl le_rfl hB)
    intro b _ _ x _ hs
    rw [zero_mul]
    exact (norm_cdif_le_of_vertex (fun _ hj => ha.norm_le zero_le_one (sub (hs hj)))).trans_eq
      (mul_zero _)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hmj.le
  have hi : i ≤ k := by omega
  obtain ⟨t, ht, ht1, eq, bound⟩ :=
    exists_interp_scale (by omega) hA' hab ((Nat.cast_le.mpr hi).trans hk)
  have margin (x) (hx : x ∈ T) : closedBall x (n * (r*t/(n+1))) ⊆ S := by
    refine (closedBall_subset_closedBall ?_).trans (hTS x hx)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hr ht1) (by positivity)) (Nat.cast_nonneg _)
  refine ((ha.top le_rfl).interpolate_scale (hb.top le_rfl) hr hA ht hS hT
    margin (hi.trans hkn)).mono_M ?_
  rw [eq, ← add_one_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left bound (zero_le_one.trans hC)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
