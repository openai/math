module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Program
public import OAI.MathematicalPhysics.NewtonianGravity.Complex
import OAI.MathematicalPhysics.NewtonianGravity.Nonlinear

/-!
# Analytic small-support lemma

Used for the step in CF where components of tick logs are projected onto
terms with few segments of support. Analytic interpolation of erasing
packets implies tiny projection error.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Mask

open Filter Topology

variable {K : ℕ} {E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Analytic interpolation of erasures, except for protected segments `U`.
`K` is the number of segments and `m` the width of each. `f` is a family
of functions, taking inputs a memory word and a continuous state in `E`.
`x` specifies centers in state space. `δ` is the small toggle scale
in interpolation variables. `W` is a bound up to constants.

As in `AEst`, the formulation using `near` means a uniform neighborhood
(of radius independent of indices of the family).
-/
def Erasures (l : Filter ι) (x : ι → E) (m : ι → ℕ) (f : ι → ℕ → E → F)
    (U : ι → Finset (Fin K)) (δ W : ι → ℝ) : Prop :=
  ∀ y : ι → ℕ, (∀ᶠ i in l, (y i).size ≤ K * m i) →
    ∃ g : ι → (Fin K → ℝ) × E → F,
      AEst l (fun i => (0, x i)) 1 g W ∧
      ∀ᶠ z in near l x 1, ∀ s, Disjoint (U z.1) s →
        f z.1 (retain (m z.1) sᶜ (y z.1)) z.2 =
          g z.1 (mute (δ z.1) s, z.2)

/-!
## Projection onto functions of few segments

To estimate a mixed difference in segments of memory, split the set of segments
into the protected ones and the remaining ones. For each choice in the protected
ones, we have analytic interpolation in all the remaining ones. Thus in the
difference we gain a power of the erasure scale for **each** remaining segment;
we prove this by induction and the composition difference estimate.

We can pass to an ultrafilter to fix the protected segments (finite choices).
The number of segments is fixed throughout; all constants in the analytic estimates
may depend on it.
-/

open Asymptotics
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {l : Filter ι} {x : ι → E} {δ W : ι → ℝ}

/-- One difference. -/
private theorem step_est {f : ι → E → F} (h : AEst l x 1 f W)
    (hδ : Tendsto δ l (𝓝 0)) {v : ι → E} (hv : v =O[l] δ) :
    AEst l x 1 (fun i y => f i y - f i (y + v i)) (fun i => W i * δ i) := by
  have hd : AEst l x 1 (fun i y => y + v i - y) δ := by
    simpa only [add_sub_cancel_left] using (AEst.const (x := x) h.pos hv)
  have hg := h.mov.comp_sub (a := fun i y => y + v i) (.id h.pos) hd
    ((isLittleO_one_iff ℝ).mpr hδ)
  simpa only [neg_sub, Pi.one_apply, div_one] using hg.neg

private theorem mute_insert (d : ℝ) {s : Finset (Fin K)} {i : Fin K} (hi : i ∉ s) :
    mute d (insert i s) = mute d s + Pi.single i d := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [mute, hi]
  · simp [mute, Set.indicator, hj]

/-- Gain one scale factor for each mixed difference in interpolation coordinates. -/
private theorem mixed {g : ι → (Fin K → ℝ) × E → F}
    (hδ : Tendsto δ l (𝓝 0))
    (hg : AEst l (fun i => (0, x i)) 1 g W) (s : Finset (Fin K)) :
    AEst l x 1
      (fun i z => mob s (fun t => g i (mute (δ i) (s \ t), z)))
      (fun i => W i * δ i ^ s.card) := by
  induction s using Finset.induction_on generalizing g W with
  | empty =>
    have h : AMov l x 1 (fun _ z => ((0 : Fin K → ℝ), z)) 1 :=
      (AMov.zero hg.pos).prodMk (.id hg.pos)
    simp [mute, mob_empty]
    exact hg.comp_mov h
  | @insert j s hj ih =>
    have hv : (fun i => (Pi.single j (δ i), (0 : E)) : ι → (Fin K → ℝ) × E) =O[l] δ := by
      refine isBigO_of_le l fun i => ?_
      rw [Prod.norm_mk, norm_zero]
      refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => ?_) (norm_nonneg _)
      rw [Pi.single_apply]
      split
      · exact le_rfl
      · exact norm_zero.trans_le (norm_nonneg _)
    simp only [Finset.card_insert_of_notMem hj, pow_succ', ← mul_assoc]
    refine (ih (step_est hg hδ hv)).congr (Eventually.of_forall ?_)
    intro p
    rw [mob_insert hj, ← mob_sub]
    refine mob_congr fun t ht => ?_
    have hjt : j ∉ t := fun h => hj (ht h)
    have hsd : j ∉ s \ t := fun h => hj (Finset.mem_sdiff.mp h).1
    rw [Finset.insert_sdiff_insert, Finset.sdiff_insert, Finset.erase_eq_of_notMem hsd,
        Finset.insert_sdiff_of_notMem _ hjt, mute_insert _ hsd, Prod.mk_add_mk, add_zero]

private theorem mob_est {p : ι → E → Finset (Fin K) → F} {s : Finset (Fin K)}
    (h : ∀ t ⊆ s, AEst l x 1 (fun i z => p i z t) W) :
    AEst l x 1 (fun i z => mob s (p i z)) W := by
  induction s using Finset.induction_on generalizing p with
  | empty =>
    simp only [mob_empty]
    exact h ∅ (Finset.empty_subset _)
  | insert i s hi ih =>
    simp only [mob_insert hi]
    apply AEst.sub
    · exact ih fun t ht => h _ (Finset.insert_subset_insert i ht)
    · exact ih fun t ht => h t (ht.trans (Finset.subset_insert ..))

private theorem double_retain (m y : ℕ) {u v t : Finset (Fin K)}
    (hu : Disjoint u v) (ht : t ⊆ v) :
    retain m (v \ t)ᶜ (retain m (u ∪ v) y) = retain m (u ∪ t) y := by
  refine Agrees.eq ?_ (size_retain ..) (size_retain ..)
  intro j hj _
  rw [testBit_retain hj, testBit_retain hj, testBit_retain hj]
  by_cases hv : seg hj ∈ v
  · have : seg hj ∉ u := fun h => Finset.disjoint_left.mp hu h hv
    simp [hv, this]
  · simp [hv, show seg hj ∉ t from fun h => hv (ht h)]

variable {m : ι → ℕ} {f : ι → ℕ → E → F} {U : ι → Finset (Fin K)}

/-- Estimate an interaction indexed by a disjoint union. Gain for segments in v;
they must stay out of U (on the current subfilter). -/
private theorem interaction (hi : Erasures l x m f U δ W)
    (hδ : Tendsto δ l (𝓝 0))
    {l' : Filter ι} (hl : l' ≤ l) {u v : Finset (Fin K)}
    (hu : Disjoint u v) (hv : ∀ᶠ i in l', Disjoint (U i) v) (y : ι → ℕ) :
    AEst l' x 1
      (fun i z => delta (m i) (fun a => f i a z) (u ∪ v) (y i))
      (fun i => W i * δ i ^ v.card) := by
  simp only [delta, mob_union hu]
  apply mob_est
  intro t ht
  -- Protected part retained on t. Interpolate erasures on v.
  obtain ⟨g, hg, he⟩ := hi (fun i => retain (m i) (t ∪ v) (y i))
    (Eventually.of_forall fun _ => size_retain ..)
  apply ((mixed hδ hg v).filter_mono hl).congr
  filter_upwards [he.filter_mono (near_mono hl), tendsto_fst_near.eventually hv] with z h hz
  refine mob_congr fun s hs => ?_
  rw [← h _ (hz.mono_right Finset.sdiff_subset), double_retain _ _ (hu.mono_left ht) hs]

private theorem bound_delta (hi : Erasures l x m f U δ W)
    (hδ : Tendsto δ l (𝓝 0)) {B : ℕ}
    (hU : ∀ᶠ i in l, (U i).card ≤ B) {s : Finset (Fin K)} {d : ℕ}
    (hd : d ≤ s.card - B) (y : ι → ℕ) :
    AEst l x 1
      (fun i z => delta (m i) (fun a => f i a z) s (y i))
      (fun i => W i * δ i ^ d) := by
  apply AEst.ultra
  intro u hu
  obtain ⟨t, ht⟩ := (Ultrafilter.eventually_exists_iff (f := u) (P := fun t i => U i = t)).mp
    (Eventually.of_forall fun _ => ⟨_, rfl⟩)
  obtain ⟨i, hi', hcard⟩ := (ht.and (hU.filter_mono hu)).exists
  rw [hi'] at hcard
  have hd' : d ≤ (s \ t).card := by
    have := Finset.card_sdiff_add_card_inter s t
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := s) (s₂ := t))
    omega
  have hv := interaction hi hδ hu (Finset.disjoint_sdiff_inter s t).symm
    (ht.mono fun _ h => by rw [h]; exact disjoint_sdiff_self_right) y
  rw [Finset.union_comm, Finset.sdiff_union_inter] at hv
  apply hv.mono
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [(hδ.mono_left hu).norm.eventually
    (ge_mem_nhds (norm_zero.trans_lt one_pos))] with i hi
  rw [one_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hi hd') (norm_nonneg _)

/-- Projection onto functions supported on at most `w` segments.
At most `B` segments are protected (not subject to erasure interpolation).
We gain at least `w+1-B` powers of `δ` in the error. -/
theorem Erasures.estimate {B : ℕ}
    (hi : Erasures l x m f U δ W)
    (hδ : Tendsto δ l (𝓝 0))
    (hU : ∀ᶠ i in l, (U i).card ≤ B)
    (w : ℕ) {y : ι → ℕ} (hy : ∀ᶠ i in l, (y i).size ≤ K * m i) :
    AEst l x 1
      (fun i => f i (y i) - project K (m i) w (f i) (y i))
      (fun i => W i * δ i ^ (w + 1 - B)) := by
  let S := Finset.univ.filter (fun s : Finset (Fin K) => w < s.card)
  -- Reassemble the high-order interactions.
  have h := AEst.sum (S := S)
    (f := fun s i z => delta (m i) (fun a => f i a z) s (y i))
    (Eventually.of_forall fun _ => one_pos)
    (fun _ hs => bound_delta hi hδ hU
      (Nat.sub_le_sub_right (Finset.mem_filter.mp hs).2 B) y)
  refine h.congr ((tendsto_fst_near.eventually hy).mono fun z hz => ?_)
  rw [sub_project w _ hz, Finset.sum_apply]
  simp only [S, delta, mob, Finset.sum_apply, Pi.smul_apply]

end OAI.MathematicalPhysics.NewtonianGravity.Three.Mask
