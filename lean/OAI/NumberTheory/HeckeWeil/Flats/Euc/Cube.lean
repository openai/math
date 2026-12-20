module
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Fill

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Euc

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Filter

variable {k : ℕ}

/-- Complete from finite to all Euclidean sites by Kirsz plus ultralimit. -/
lemma complete [Laws] {S : Type} [Finite S] [Nonempty S] (p : Price ℚ S)
    (f : S → Space k) (inj : Function.Injective f)
    (h : ∀ a b, p.d a b ≤ dist (f a) (f b)) :
    ∃ q : Price ℚ (Space k), Contract q ∧ ∀ a b, q.d (f a) (f b) = p.d a b := by
  classical
  have finite (t : Finset (Space k)) :
      ∃ q : Price ℚ (Space k), (∀ a b, q.d (f a) (f b) = p.d a b) ∧
        ∀ x ∈ t, ∀ y ∈ t, q.d x y ≤ dist x y := by
    let m := (t : Set (Space k)) ∪ Set.range f
    let g : S → m := fun a => ⟨f a, .inr ⟨a, rfl⟩⟩
    have := (t.finite_toSet.union (Set.finite_range f)).to_subtype
    obtain ⟨q, e, c⟩ := kirsz p Subtype.val g
      (fun _ _ eq => inj (congrArg Subtype.val eq)) h
    have := Nonempty.map g inferInstance
    obtain ⟨r, hr⟩ := Function.Injective.hasLeftInverse
      (show Function.Injective (Subtype.val : m → _) from Subtype.val_injective)
    refine ⟨q.pull r, fun a b => ?_, fun x hx y hy => ?_⟩
    · rw [Price.d_pull]
      exact (congrArg₂ _ (hr (g a)) (hr (g b))).trans (e a b)
    · rw [Price.d_pull]
      exact (congrArg₂ _ (hr ⟨x, .inl hx⟩) (hr ⟨y, .inl hy⟩)).trans_le (c ..)
  choose P e cap using finite
  let U := Ultrafilter.of (atTop (α := Finset (Space k)))
  have bound x y : ∀ᶠ t in U, (P t).d x y ≤ dist x y := by
    apply (Ultrafilter.of_le _)
    filter_upwards [eventually_finset_mem_atTop x, eventually_finset_mem_atTop y]
      with t hx hy
    exact cap t x hx y hy
  obtain ⟨q, lim⟩ := ultralimit U P (fun x y => ⟨_, bound x y⟩)
  exact ⟨q, fun x y => le_of_tendsto (lim ..) (bound x y), fun a b =>
    tendsto_nhds_unique (lim _ _) (by simp [e])⟩

/-- Centered unit cube corner with positive coordinates on `s`. -/
def corner (s : Finset (Fin k)) : Space k :=
  WithLp.toLp 2 fun i => if i ∈ s then 1 / 2 else -(1 / 2)

lemma corner_inj : Function.Injective (corner (k := k)) := by
  intro s t h; ext i
  have := congrArg (fun x : Space k => x i) h
  by_cases a : i ∈ s <;> by_cases b : i ∈ t <;> norm_num [corner, a, b] at *

lemma corner_neg (s : Finset (Fin k)) : corner sᶜ = - corner s := by
  ext i
  by_cases a : i ∈ s <;> simp [corner, a]

lemma corner_sq (s t : Finset (Fin k)) :
    dist (corner s) (corner t) ^ 2 = (symmDiff s t).card := by
  rw [EuclideanSpace.dist_sq_eq]
  have e : symmDiff s t = Finset.univ.filter (fun i => i ∈ symmDiff s t) := by simp
  rw [e, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases a : i ∈ s <;> by_cases b : i ∈ t <;>
    norm_num [corner, Real.dist_eq, Finset.mem_symmDiff, a, b]

/-- One k-cube forces a k-flat. -/
lemma cube [Laws] (p : Price ℚ (Finset (Fin k)))
    (e : ∀ s t, p.d s t = dist (corner s) (corner t)) :
    Flat k := by
  let M (n : ℕ) : ℝ := n + 1
  have pos n : 0 < M n := by unfold M; positivity
  have step n : ∃ q : Price ℚ (Space k), Contract q ∧
      ∀ s, q.d ((-M n) • corner s) (M n • corner s) = 2 * M n * ‖corner s‖ := by
    obtain ⟨q, c, d⟩ := complete (p.scale (M n) (pos n).le) (fun s => M n • corner s)
      ((smul_right_injective _ (pos n).ne').comp corner_inj)
      (fun s t => by rw [Price.d_scale, e, dist_smul₀, Real.norm_of_nonneg (pos n).le])
    refine ⟨q, c, fun s => ?_⟩
    rw [neg_smul, ← smul_neg, ← corner_neg, d, Price.d_scale, e, corner_neg,
      dist_comm, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul]
    norm_num
    ring
  choose P cap hit using step
  let U := Ultrafilter.of (atTop (α := ℕ))
  have tend : Tendsto M U atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).mono_left (Ultrafilter.of_le _)
  obtain ⟨q, lim⟩ := ultralimit U P (fun x y => ⟨_, .of_forall fun i => cap i x y⟩)
  have c : Contract q := fun x y => le_of_tendsto (lim ..) (.of_forall fun i => cap i x y)
  have a s : Exact q (corner s) :=
    c.exact (axis_limit lim tend tendsto_const_nhds
      (.of_forall fun i => by rw [hit, add_zero])
      (fun _ => .of_forall fun i => by rw [add_zero]; apply cap)
      (fun _ => .of_forall fun i => by rw [add_zero]; apply cap))
  refine ⟨q, c.fill (fun i => ?_)⟩
  have b : unit i = corner {i} + corner Finset.univ := by
    ext j
    by_cases e : j = i <;> norm_num [unit, corner, e]
  rw [b]
  exact c.add (a _) (a _)

end OAI.NumberTheory.HeckeWeil.Flats.Euc
