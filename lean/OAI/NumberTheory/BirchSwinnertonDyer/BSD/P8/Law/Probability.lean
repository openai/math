module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Finite averages of shifts
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law

open MeasureTheory Set Function

variable {X I : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

section Shift

variable [Finite I] [Nonempty I]
variable {s t : Set X} (hst : MeasurableSet (s ∩ t))
variable (shift : I → X → X)
  (hp : ∀ i, MeasurePreserving (shift i) μ μ)
  (hin : ∀ i x, shift i x ∈ s ↔ x ∈ s)

include hst hp hin

omit [Nonempty I] in
private theorem double_count :
    let hits (x : X) : ℝ := Nat.card {i // shift i x ∈ t}
    Integrable (s.indicator hits) μ ∧
      ∫ x, s.indicator hits x ∂μ = Nat.card I * μ.real (s ∩ t) := by
  classical
  intro hits
  let := Fintype.ofFinite I
  let a i := shift i ⁻¹' (s ∩ t)
  have ha i : MeasurableSet (a i) := (hp i).measurable hst
  have hval : s.indicator hits = fun x => ∑ i, (a i).indicator (fun _ => (1 : ℝ)) x := by
    ext x
    by_cases hx : x ∈ s
    · simp [hx, hits, a, Set.indicator, hin, Nat.card_eq_fintype_card, Fintype.card_subtype]
    · simp [hx, a, Set.indicator, hin]
  rw [hval]
  have hint i : Integrable ((a i).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const _).indicator (ha i)
  refine ⟨integrable_finsetSum _ fun i _ => hint i, ?_⟩
  rw [integral_finsetSum _ (fun i _ => hint i)]
  have hai i : μ.real (a i) = μ.real (s ∩ t) :=
    (hp i).measureReal_preimage hst.nullMeasurableSet
  simp [integral_indicator (ha _), hai, Nat.card_eq_fintype_card]

theorem shift_eq (hs : MeasurableSet s) (r : ℝ)
    (h : ∀ x ∈ s, (Nat.card {i // shift i x ∈ t} : ℝ) / Nat.card I = r) :
    μ.real (s ∩ t) = μ.real s * r := by
  have hi : (Nat.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  obtain ⟨-,eq⟩ := double_count μ hst shift hp hin
  rw [indicator_congr (g := fun _ => r * Nat.card I)
    (fun x hx => (div_eq_iff hi).mp (h x hx)), integral_indicator hs, setIntegral_const,
    smul_eq_mul, ← mul_assoc, mul_comm _ (Nat.card I : ℝ)] at eq
  exact mul_left_cancel₀ hi eq.symm

theorem shift_le (hs : MeasurableSet s) (r : ℝ)
    (h : ∀ x ∈ s, r ≤ (Nat.card {i // shift i x ∈ t} : ℝ) / Nat.card I) :
    μ.real s * r ≤ μ.real (s ∩ t) := by
  have hi : (0 : ℝ) < Nat.card I := Nat.cast_pos.mpr Nat.card_pos
  obtain ⟨hint,eq⟩ := double_count μ hst shift hp hin
  have hle := integral_mono ((integrable_const (r * Nat.card I)).indicator hs) hint (by
    intro x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      exact (le_div_iff₀ hi).mp (h x hx)
    · simp [hx])
  rw [eq, integral_indicator hs, setIntegral_const, smul_eq_mul, ← mul_assoc,
    mul_comm _ (Nat.card I : ℝ)] at hle
  exact le_of_mul_le_mul_left hle hi

end Shift

section Slice

variable [TopologicalSpace X] [OpensMeasurableSpace X]

private theorem slice_eq' {Y : Type*} [Fintype I] {s t : Set X}
    (hst : MeasurableSet (s ∩ t)) (f : X → Y) (hf : IsLocallyConstant f)
    (e : I ↪ Y) (he : ∀ x ∈ s, f x ∈ range e) :
    μ.real (s ∩ t) = ∑ i, μ.real ((s ∩ {x | f x = e i}) ∩ t) := by
  let a i := s ∩ {x | f x = e i} ∩ t
  have ha i : MeasurableSet (a i) := by
    rw [show a i = (s ∩ t) ∩ {x | f x = e i} by unfold a; exact inter_right_comm ..]
    exact hst.inter (hf.isClopen_fiber (e i)).2.measurableSet
  have hun : ⋃ i, a i = s ∩ t := by
    ext x
    simp only [mem_iUnion,a,mem_inter_iff, _root_.Set.mem_ofPred]
    exact ⟨fun ⟨_,⟨h,_⟩,h'⟩ => ⟨h,h'⟩,
      fun ⟨h,h'⟩ => by obtain ⟨_,h''⟩ := he x h; exact ⟨_,⟨h,h''.symm⟩,h'⟩⟩
  rw [← hun]
  exact measureReal_iUnion_fintype
    (fun i j h => Set.disjoint_left.mpr fun _ hx hy =>
      h (e.injective <| (show f _ = e i from hx.1.2).symm.trans hy.1.2)) ha

theorem slice_eq [Fintype I] {s t : Set X} (hst : MeasurableSet (s ∩ t))
    (f : X → I) (hf : IsLocallyConstant f) :
    μ.real (s ∩ t) = ∑ i, μ.real ((s ∩ {x | f x = i}) ∩ t) :=
  slice_eq' μ hst f hf (.refl _) fun _ _ => ⟨_,rfl⟩

theorem slice_ratio [Finite I] {s t u : Set X} (hst : MeasurableSet (s ∩ t))
    (hsu : MeasurableSet (s ∩ u)) (f : X → I) (hf : IsLocallyConstant f) (r : ℝ)
    (h : ∀ x ∈ s, let a := s ∩ {y | f y = f x}; μ.real (a ∩ t) = μ.real (a ∩ u) * r) :
    μ.real (s ∩ t) = μ.real (s ∩ u) * r := by
  let := Fintype.ofFinite I
  rw [slice_eq μ hst f hf, slice_eq μ hsu f hf, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (s ∩ {y | f y = i}).eq_empty_or_nonempty with he | ⟨x,hx,hxi⟩
  · simp [he]
  · obtain rfl : f x = i := hxi
    exact h x hx

theorem slice_by [Finite I] {s t : Set X} (hst : MeasurableSet (s ∩ t))
    (hs : MeasurableSet s) (f : X → I) (hf : IsLocallyConstant f) (r : ℝ)
    (h : ∀ x ∈ s, let a := s ∩ {y | f y = f x}; μ.real (a ∩ t) = μ.real a * r) :
    μ.real (s ∩ t) = μ.real s * r := by
  simpa using slice_ratio μ hst (hs.inter MeasurableSet.univ) f hf r (by simpa)

end Slice

theorem clopen_iff_lc {Y : Type*} [TopologicalSpace Y] (s : Set Y) :
    IsClopen s ↔ IsLocallyConstant (fun x => x ∈ s) := by
  refine ⟨fun h => (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_,
    fun h => by simpa using h.isClopen_fiber True⟩
  by_cases hx : x ∈ s
  · filter_upwards [h.2.mem_nhds hx] with _ hy using by simp [hx, hy]
  · filter_upwards [h.1.isOpen_compl.mem_nhds hx] with y hy using
      by simp [hx, show y ∉ s from hy]

theorem clopen_of_lc {Y : Type*} [TopologicalSpace Y] {f : Y → I}
    (hf : IsLocallyConstant f) (P : I → Prop) : IsClopen {x | P (f x)} :=
  (clopen_iff_lc _).mpr (hf.comp P)

section Group
variable [TopologicalSpace X] [OpensMeasurableSpace X] [Group X] [MeasurableMul X]
variable [μ.IsMulLeftInvariant] [Group I] (H : Subgroup X)
variable (hs : MeasurableSet (H : Set X)) (f : X →* I) (hf : IsLocallyConstant f)
include hs hf

theorem subgroup_map [Finite (H.map f)] (P : I → Prop) :
    μ.real ((H : Set X) ∩ {x | P (f x)}) =
      μ.real H * ((Nat.card {i : H.map f // P i.val} : ℝ) / Nat.card (H.map f)) := by
  choose g hg hf' using (show ∀ i : H.map f, ∃ g ∈ H, f g = i from fun i => i.prop)
  apply shift_eq μ (hs.inter (clopen_of_lc hf P).2.measurableSet) (fun i x => g i * x)
    (fun _ => measurePreserving_mul_left ..) _ hs
  · intro x hx
    congr 2
    exact Nat.card_congr <| Equiv.subtypeEquiv
      (Equiv.mulRight (⟨_, x,hx,rfl⟩ : H.map f)) (fun i => by simp [hf'])
  · exact fun i x => H.mul_mem_cancel_left (hg i)

theorem slice_average {t : Set X} (hst : MeasurableSet ((H : Set X) ∩ t))
    [Fintype (H.map f)] (r : H.map f → ℝ)
    (h : ∀ i : H.map f, let a := (H : Set X) ∩ {y | f y = i.val};
      μ.real (a ∩ t) = μ.real a * r i) :
    μ.real ((H : Set X) ∩ t) =
      μ.real H * ((∑ i, r i) / Nat.card (H.map f)) := by
  rw [slice_eq' μ hst f hf (Function.Embedding.subtype (· ∈ H.map f))
        (fun x hx => ⟨⟨_,x,hx,rfl⟩,rfl⟩),
      Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (h i).trans ?_
  rw [subgroup_map μ H hs f hf (· = i.val)]
  let α := {j : H.map f // j.val = i.val}
  have : Nonempty α := ⟨⟨_,rfl⟩⟩
  have : Subsingleton α := ⟨fun x y =>
    Subtype.ext (Subtype.ext (x.prop.trans y.prop.symm))⟩
  rw [Nat.card_unique (α := α)]
  push_cast
  ring

end Group

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law
