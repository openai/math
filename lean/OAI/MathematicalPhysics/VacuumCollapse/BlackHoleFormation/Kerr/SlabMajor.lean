module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GaugeMajor
import Mathlib.Analysis.PSeries

/-!
# Slabwise majorization

For an internal finite family indexed by slabs, an outer L² estimate for the summed
measure amounts to a generic estimate on an individual slab with a factor given by an
ℓ² amplitude. This lets us do local analysis with the slab fixed, while retaining
global control even on unlimited time horizons.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
noncomputable section

open scoped SmoothBranching.FilterAll

open MeasureTheory Filter SmoothBranching.Ultra SmoothBranching.Gauge

/-- Slabwise generic index and ℓ² amplitude. Use `majorize` as for `Major`. -/
public abbrev Often := Major (α := ℕ) Measure.count

variable {P : Hy ℕ → Hy ℝ → Prop}

public theorem count_sum_le {p : OneTwo} {f : ℕ → ℝ} {r : ℝ}
    (h : L p Measure.count f r) (s : Finset ℕ) :
    ∑ k ∈ s, p.pow ‖f k‖ ≤ p.pow r := by
  obtain ⟨_, g, hg, hle, hi⟩ := h
  rw [integral_countable hg] at hi
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul] at hi
  have hm := Measure.ae_count_iff.mp hle
  exact (Finset.sum_le_sum (s := s) (fun k _ => hm k)).trans <|
    (Summable.sum_le_tsum s (fun k _ => (p.pow_nonneg (norm_nonneg _)).trans (hm k))
      (summable_norm_iff.mp (integrable_count_iff.mp hg))).trans hi

/-- A generic estimate gives one at every slab with amplitude one. -/
public theorem often_one (h : Often P) (k : Hy ℕ) : P k 1 := by
  obtain ⟨s, w, hs, hw, h⟩ := h
  apply h _ _ (hs.mono fun hs => Measure.ae_count_iff.mp hs _) (.of_forall zero_le_one)
  apply Bound.of_at 1
  filter_upwards [hw] with i hi
  simpa using count_sum_le hi {k}

public theorem often_pos : Often fun _ A => Ev (0 < A) :=
  Major.pos (.of_forall inferInstance)

public theorem often_envelope (h : Often P) :
    ∃ a : Hy (ℕ → ℝ), Ev (∀ s : Finset ℕ, ∑ k ∈ s, a k ^ 2 ≤ 1) ∧
      (∀ k : Hy ℕ, Ev (0 < a k) ∧ P k (a k)) := by
  obtain ⟨s,w,hs,hw,h⟩ := often_pos.and h
  refine ⟨fun k => √‖w k‖, ?_, fun k =>
    h _ _ (hs.mono fun hs => Measure.ae_count_iff.mp hs _) (.of_forall (Real.sqrt_nonneg _))
      (.of_at 1 (.of_forall (by simp)))⟩
  filter_upwards [hw] with i hi s
  simp only [Real.sq_sqrt (norm_nonneg _)]
  exact count_sum_le hi s

public theorem often_atom (k₀ : Hy ℕ) :
    Often fun k A => Ev (k = k₀) → 1 ≲ A := by
  let f : Hy (ℕ → ℝ) := fun k => if k=k₀ then 1 else 0
  have hb : f ≲g[L2 Measure.count] 1 := by
    apply GBound.of_ball
    refine .of_forall ?_
    intro i
    have hi : Integrable f Measure.count :=
      integrable_count_iff.mpr (summable_of_ne_finset_zero (s := {k₀}) (by simp [f]))
    refine ⟨zero_le_one, f, hi, .of_forall (by simp [f]), ?_⟩
    simp [integral_countable hi, f, measureReal_def]
  majorize [hb.major] with k A h
  intro hk
  simp only [one_mul, Budget.bound_base] at h
  exact (Bound.of_at 1 (filter_all _i => by simp [f, ¡hk])).trans h

private theorem pull_count {w : ℕ → ℝ} (hw : L1 Measure.count w 1)
    {f : ℕ → ℕ} {u : Set ℕ} (hf : Set.InjOn f u) :
    L1 Measure.count (u.indicator (fun i => w (f i))) 1 := by
  have h : Measure.map f (Measure.count.restrict u) ≤ Measure.count := by
    rw [Measure.le_iff]
    intro s hs
    rw [Measure.map_apply (measurable_of_countable _) hs,
      Measure.restrict_apply ((measurable_of_countable _) hs),
      Measure.count_apply .of_discrete, Measure.count_apply hs,
      ← (hf.mono (Set.inter_subset_right (s := f ⁻¹' s))).encard_image]
    exact ENat.toENNReal_mono (Set.encard_mono (Set.image_subset_iff.mpr Set.inter_subset_left))
  exact (hw.lmap (measurable_of_countable _).aemeasurable h).lindicator .of_discrete

/-- Reindex by a partial injection, preserving the amplitude. -/
public theorem often_pull (h : Often P) {u : Hy (Set ℕ)} {f : Hy (ℕ → ℕ)}
    (hf : Ev (Set.InjOn f u)) :
    Often fun k A => Ev (k ∈ u) → P (f k) A := by
  obtain ⟨s, w, hs, hw, h⟩ := h
  have hweight := filter_all _i => pull_count ¡hw ¡hf
  majorize [Major.weight hweight, Major.nonneg] with k A hw hA
  intro hk
  apply h _ _ (hs.mono fun hs => Measure.ae_count_iff.mp hs _) hA
  exact (Bound.of_ev_eq (filter_all _i => (u.indicator_of_mem ¡hk (fun i => w (f i))).symm)).trans hw

public theorem often_next (h : Often P) : Often fun k A => P (k+1) A :=
  (often_pull h (u := Set.univ) (f := (·+1))
    (.of_forall fun _ _ _ e => Nat.succ_injective e)).mono fun _ _ hk => hk (.of_forall (Set.mem_univ _))

public theorem often_prev (h : Often P) :
    Often fun k A => Ev (0 < k) → P (k-1) A :=
  often_pull h (u := Set.Ioi 0) (f := (·-1))
    (.of_forall fun hi _ hj e => by rw [Set.mem_Ioi] at hi hj; dsimp at e; omega)

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]

private theorem representative {μ : Measure α} {f : α → E} {r : ℝ}
    (h : L2 μ f r) :
    ∃ g : α → ℝ, ∃ s : Set α, Measurable g ∧ MeasurableSet s ∧
      (∀ x ∈ s, ‖f x‖^2 ≤ g x) ∧ (∀ᵐ x ∂μ, x ∈ s) ∧
      Integrable g μ ∧ ∫ x, g x ∂μ ≤ r^2 := by
  obtain ⟨_, g, hgi, hle, hint⟩ := h
  let g' := hgi.aemeasurable.mk g
  have heq : g =ᵐ[μ] g' := hgi.aemeasurable.ae_eq_mk
  have hle' : ∀ᵐ x ∂μ, ‖f x‖^2 ≤ g' x :=
    (hle.and heq).mono fun _ h => h.1.trans_eq h.2
  obtain ⟨s, hsub, hs, hs0⟩ := exists_measurable_superset_of_null (ae_iff.mp hle')
  refine ⟨g', sᶜ, hgi.aemeasurable.measurable_mk, hs.compl,
    fun x hx => of_not_not fun he => hx (hsub he), ?_,
    hgi.congr heq, (integral_congr_ae heq.symm).le.trans hint⟩
  simpa [ae_iff] using hs0

private theorem combine {μ ν : Measure α} {f : α → E} {r s t : ℝ}
    (h : L2 μ f r) (h' : L2 ν f s) (ht : 0 ≤ t) (hle : r^2+s^2 ≤ t^2) :
    L2 (μ+ν) f t := by
  classical
  obtain ⟨g, u, mg, mu, gu, hu, gi, ig⟩ := representative h
  obtain ⟨k, v, mk, mv, kv, hv, ki, ik⟩ := representative h'
  let a x := if x ∈ u then if x ∈ v then min (g x) (k x) else g x else k x
  have ma : Measurable a := .ite mu (.ite mv (mg.min mk) mg) mk
  have hau : ∀ᵐ x ∂μ, ‖f x‖^2 ≤ a x ∧ a x ≤ g x := by
    filter_upwards [hu] with x hx
    by_cases hy : x ∈ v
    · simp [a, hx, hy, gu x hx, kv x hy]
    · simp [a, hx, hy, gu x hx]
  have hav : ∀ᵐ x ∂ν, ‖f x‖^2 ≤ a x ∧ a x ≤ k x := by
    filter_upwards [hv] with x hy
    by_cases hx : x ∈ u
    · simp [a, hx, hy, gu x hx, kv x hy]
    · simp [a, hx, kv x hy]
  have au := gi.mono' ma.aestronglyMeasurable (hau.mono fun _ h =>
    (Real.norm_of_nonneg ((sq_nonneg _).trans h.1)).le.trans h.2)
  have av := ki.mono' ma.aestronglyMeasurable (hav.mono fun _ h =>
    (Real.norm_of_nonneg ((sq_nonneg _).trans h.1)).le.trans h.2)
  refine ⟨ht, a, integrable_add_measure.mpr ⟨au, av⟩, ae_add_measure_iff.mpr
    ⟨hau.mono fun _ => And.left, hav.mono fun _ => And.left⟩, ?_⟩
  rw [integral_add_measure au av]
  exact (add_le_add
    ((integral_mono_ae au gi (hau.mono fun _ => And.right)).trans ig)
    ((integral_mono_ae av ki (hav.mono fun _ => And.right)).trans ik)).trans hle

private theorem upper (μ : ℕ → Measure α) (s : Finset ℕ) (f : α → E) (a : ℕ → ℝ)
    (h : ∀ k ∈ s, L2 (μ k) f (a k)) :
    L2 (∑ k ∈ s, μ k) f (Real.sqrt (∑ k ∈ s, (a k)^2)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Real.sqrt_zero]
    exact ⟨le_rfl, fun _ => 0, by simp, by simp, by simp⟩
  | @insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    refine combine (h k (by simp)) (ih (fun i hi => h i (by simp [hi]))) (by positivity) ?_
    have hs := Finset.sum_nonneg (s := s) (f := fun i => a i ^ 2) (fun _ _ => sq_nonneg _)
    rw [Real.sq_sqrt hs, Real.sq_sqrt (add_nonneg (sq_nonneg _) hs)]

private theorem lower (μ : ℕ → Measure α) (s : Finset ℕ) (f : α → E) (r : ℝ)
    (h : L2 (∑ k ∈ s, μ k) f r) :
    ∃ a : ℕ → ℝ, (∀ k ∈ s, L2 (μ k) f (a k)) ∧ L2 Measure.count a r := by
  obtain ⟨hr, g, hi, dle, hint⟩ := h
  let w k := if k ∈ s then ∫ x, g x ∂μ k else 0
  have hs (k) (hk : k ∈ s) : μ k ≤ ∑ i ∈ s, μ i :=
    Finset.single_le_sum (fun i _ => bot_le) hk
  have hh (k) (hk : k ∈ s) := hi.mono_measure (hs k hk)
  have hw (k) : 0 ≤ w k := by
    unfold w; split
    · next hk =>
        exact integral_nonneg_of_ae ((dle.filter_mono (ae_mono (hs k hk))).mono
          fun _ h => (sq_nonneg _).trans h)
    · exact le_rfl
  refine ⟨fun k => √(w k), fun k hk => ⟨Real.sqrt_nonneg _, g, hh k hk,
    dle.filter_mono (ae_mono (hs k hk)), ?_⟩, ?_⟩
  · change _ ≤ _^2
    rw [Real.sq_sqrt (hw k)]
    simp [w, hk]
  · have wi : Integrable w Measure.count :=
      integrable_count_iff.mpr (summable_of_ne_finset_zero (s := s)
        (fun k hk => by simp [w, hk]))
    refine ⟨hr, w, wi, .of_forall ?_, ?_⟩
    · intro k
      simp [Real.sq_sqrt (hw k)]
    rw [integral_finsetSum_measure hh] at hint
    rw [integral_countable wi]
    simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    rw [tsum_eq_sum (s := s) (fun k hk => ite_eq_right hk)]
    exact (Finset.sum_congr rfl (fun k hk => ite_eq_left hk)).trans_le hint

variable [NormedSpace ℝ E] {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [inst : GRel R b]
include inst

/-- Outer L² for the finite sum is the generic individual outer L²
with a slab amplitude. Works both for `≲g` and for `≺₀g`. -/
public theorem gbound_sum_iff {μ : Hy (ℕ → Measure α)} {s : Hy (Finset ℕ)}
    {f : Hy (α → E)} {a : Hy ℝ} :
    GBound R (L2 (∑ k ∈ s, μ k)) f a ↔
      Often fun k A => Ev (k ∈ s) → GBound R (L2 (μ k)) f (a * A) := by
  constructor
  · rintro ⟨r, h, hr⟩
    obtain ⟨g, hg⟩ := ev_exists.mp (filter_all _i => lower μ s f r ¡h)
    have hm : GBound R (L2 Measure.count) g a := ⟨_, hg.right, hr⟩
    majorize [hm.major] with k A hA
    intro hk
    refine ⟨g k, filter_all _i => (¡hg).1 k ¡hk, ?_⟩
    exact GRel.pre (b.of_bound (.of_at 1 (filter_all _i => by simp))) hA
  intro h
  have hm : Ev (∀ k ∈ s, (L2 (μ k)).mem f) :=
    ev_forall'.mpr fun k => ev_imp.mpr fun hk => (often_one h k hk).mem
  let g : Hy (ℕ → ℝ) := fun k => if k ∈ s then (L2 (μ k)).norm f else 0
  have hb : GBound R (L2 Measure.count) g a := by
    apply gbound_major_two.mpr
    majorize [h] with k A hA
    rcases ev_or.mp (show Ev (k ∈ s ∨ k ∉ s) from .of_forall (em _)) with hk | hk
    · apply GRel.pre _ (EvValid.norm (.of_forall L_valid) (hA hk))
      exact b.of_bound (.of_at 1 (filter_all _i => by simp [g, ¡hk]))
    · exact GRel.pre (b.of_bound (.of_at 1 (filter_all _i => by simp [g, ¡hk]))) GRel.zero
  obtain ⟨r, hg, hr⟩ := hb
  refine ⟨r, ?_, hr⟩
  filter_upwards [hm, hg] with i hm hg
  refine (upper μ s f g (fun k hk => ?_)).lmono ?_
  · simpa [g, hk] using L_valid.self (hm k hk)
  apply (Real.sqrt_le_iff).mpr
  exact ⟨hg.1, by simpa using count_sum_le hg s⟩

omit inst

/-- Generic localization to individual slabs. -/
public theorem often_of_major_sum {μ : Hy (ℕ → Measure α)} {s : Hy (Finset ℕ)}
    {Q : Hy α → Hy ℝ → Prop} (h : Major (∑ k ∈ s, μ k) Q) :
    Often fun k A => Ev (k ∈ s) → Major (μ k) fun x B => Q x (A*B) := by
  obtain ⟨p,w,hp,hw,h⟩ := h
  have hg : (fun x => √‖w x‖) ≲g[L2 (∑ k ∈ s, μ k)] 1 := by
    apply GBound.of_ball
    filter_upwards [hw] with i hi
    obtain ⟨_,f,fi,hf,fe⟩ := hi
    exact ⟨zero_le_one, f, fi, hf.mono fun x h => by simpa using h, by simpa using fe⟩
  majorize [gbound_sum_iff.mp hg, Major.nonneg] with k A hwk hA
  intro hk
  have hpk : Ev (∀ᵐ x ∂μ k, p x) := by
    filter_upwards [hk,hp] with i hk hp
    exact hp.filter_mono (ae_mono (Finset.single_le_sum (fun i _ => bot_le) hk))
  majorize [(hwk hk).major, Major.ae hpk, Major.nonneg] with x B hw hp hB
  apply h _ _ hp (filter_all _i => mul_nonneg ¡hA ¡hB)
  simp only [Budget.bound_base, one_mul] at hw
  exact (Bound.of_at 1 (.of_forall (by simp))).trans (hw.pow 2)

public theorem often_of_sq {f : Hy (ℕ → ℝ)} {C : ℝ}
    (hf : Ev (∀ s : Finset ℕ, ∑ k ∈ s, f k ^ 2 ≤ C)) :
    Often fun k A => f k ≲ A := by
  have hg : f ≲g[L2 Measure.count] 1 := by
    refine ⟨√C, ?_, Budget.bound_base.mpr (Bound.const _)⟩
    filter_upwards [hf] with i hf
    have hs := summable_of_sum_le (fun _ => sq_nonneg _) hf
    have hi : Integrable (fun k => f k ^ 2) Measure.count :=
      integrable_count_iff.mpr (summable_norm_iff.mpr hs)
    refine ⟨Real.sqrt_nonneg _, _, hi, .of_forall (by simp), ?_⟩
    simpa [integral_countable hi, measureReal_def] using
      (hs.tsum_le_of_sum_le hf).trans (Real.sq_sqrt (show 0 ≤ C by simpa using hf ∅) |>.ge)
  majorize [hg.major] with k A h
  simp only [Budget.bound_base, one_mul] at h
  exact (Bound.of_at 1 (.of_forall (by simp))).trans h

public theorem often_summable {f : ℕ → ℝ} (hf : Summable fun k => f k ^ 2) :
    Often fun k A => f k ≲ A :=
  often_of_sq (.of_forall (fun s => hf.sum_le_tsum s (fun _ _ => sq_nonneg _)))
public theorem often_rpow {β : ℝ} (hb : β < -1/2) :
    Often fun k A => ((k:ℝ)+1)^β ≲ A := by
  apply often_summable (f := fun k => ((k:ℝ)+1)^β)
  have h := Real.summable_nat_rpow.mpr (show β*↑(2:ℕ) < -1 by push_cast; linarith)
  simpa (disch := positivity) only [Real.rpow_mul_natCast, Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr h

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
