module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Plan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pool
import Mathlib.Order.Interval.Set.Union

/-!
# A shade for a coset

In particular for a decomposition coset, lifted to the working field.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot

open P2 P2.Count P2.Primary Model
variable {F : Level}

private lemma shade_coset (H : Subgroup F.G) (g : F.G) :
    ∃ s : Shade F, ∀ k : F.G, k ∈ s.colors ↔ k * g⁻¹ ∈ H := by
  let E := IntermediateField.fixedField H
  have h : E.fixingSubgroup = H := IntermediateField.fixingSubgroup_fixedField _
  let K := E.map F.toIntermediateField.val
  have hf : K ≤ F.toIntermediateField :=
    IntermediateField.map_le_iff_le_comap.mpr (fun x _ => x.property)
  let s : Shade F := ⟨K,hf,g⁻¹.toAlgHom.comp (IntermediateField.inclusion hf)⟩
  refine ⟨s,fun k => ?_⟩
  rw [s.mem_colors,← h,E.mem_fixingSubgroup_iff]
  change (∀ x : K, k⁻¹ (s.incl x) = g⁻¹ (s.incl x)) ↔ ∀ y ∈ E, k (g⁻¹ y) = y
  constructor
  · intro e y hy
    have hc : k⁻¹ y = g⁻¹ y := e ⟨_,(E.mem_map).mpr ⟨y,hy,rfl⟩⟩
    rw [← hc]
    exact k.apply_symm_apply y
  · rintro e ⟨x,hx⟩
    obtain ⟨y,hy,rfl⟩ := E.mem_map.mp hx
    apply k.injective
    exact (k.apply_symm_apply y).trans (e y hy).symm

private lemma shade_group {a : Route} (ok : a.tint.Good F) :
    ∃ s : Shade F, ∀ σ : GQ, F.res σ ∈ s.colors ↔ σ ∈ a.group := by
  cases a with
  | whole p =>
    exact ⟨.ofTint .all trivial,fun _ => by
      rw [Shade.colors_ofTint]
      exact iff_of_true (Tint.mem_fiber_all _) trivial⟩
  | single E v g =>
    change E ≤ F at ok
    obtain ⟨g',rfl⟩ := Level.surjective_restr ok g
    obtain ⟨s,h⟩ := shade_coset
      ((MulAction.stabilizer E.G (Level.restr ok g' • v)).comap (Level.restr ok)) g'
    exact ⟨s,fun σ => by simp [h,MulAction.mem_stabilizer_iff,mul_smul,Route.group]⟩

/-- A period partition and simultaneous color request.
The covering condition is used via its codimension consequence. -/
structure Flotilla (F : Level) (a : Route) (x t : ℝ) where
  n : ℕ
  box : Fin n → FreqBox
  s : Shade F
  group (σ : GQ) : F.res σ ∈ s.colors ↔ σ ∈ a.group
  bands : ⋃ i, (box i).band = Set.Ico x (x + logPeriod a.prime)
  apart : Pairwise (fun i j => Disjoint (box i).band (box j).band)
  depth (i) : (box i).h * logPeriod a.prime = t

namespace Flotilla
variable {a : Route} {x t : ℝ}

lemma exists_partition (x) (ok : a.tint.Good F) (ht : 0 < t) : Nonempty (Flotilla F a x t) := by
  obtain ⟨s,hs⟩ := shade_group ok
  let l := logPeriod a.prime
  have hl : 0 < l := logPeriod_pos _
  obtain ⟨n,hn⟩ := exists_nat_gt (l / 0.54)
  have hn' : (0:ℝ) < n := lt_trans (by positivity) hn
  let f (i : ℕ) := x + i * (l / n)
  have fm : StrictMono f := fun _ _ h => (add_lt_add_iff_left x).mpr
    (mul_lt_mul_of_pos_right (by exact_mod_cast h) (by positivity))
  let B (i : Fin n) : FreqBox := ⟨f i,f (i+1),t/l,fm (Nat.lt_succ_self _),by
    simpa [f,add_mul] using (div_le_iff₀' hn').mpr ((div_lt_iff₀ (by norm_num)).mp hn).le,
    div_pos ht hl⟩
  refine ⟨⟨n,B,s,hs,?_,?_,fun i => div_mul_cancel₀ _ hl.ne'⟩⟩
  · rw [show Set.Ico x (x + logPeriod _) = Set.Ico (f 0) (f n) by
      simp [f,mul_div_cancel₀ _ hn'.ne',l]]
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun i => Set.Ico_subset_Ico (fm.monotone (Nat.zero_le _))
        (fm.monotone i.isLt)
    · refine (Ico_subset_biUnion_Ico n f).trans (Set.iUnion₂_subset fun i hi =>
        Set.subset_iUnion (fun j => (B j).band) (⟨i,Finset.mem_range.mp hi⟩ : Fin n))
  · intro i j h
    rw [FreqBox.band_disjoint]
    exact (lt_or_gt_of_ne h).imp (fun e => fm.monotone e) (fun e => fm.monotone e)

variable (f : Flotilla F a x t)

lemma band (i) : (f.box i).band ⊆ Set.Ico x (x+logPeriod a.prime) := by
  rw [← f.bands]
  exact Set.subset_iUnion (fun i => (f.box i).band) i

private lemma ht (i) : (f.box i).h = t * (logPeriod a.prime)⁻¹ :=
  (eq_mul_inv_iff_mul_eq₀ (logPeriod_pos _).ne').mpr (f.depth i)

lemma tile_le (i) {g : F.G} (hg : g ∈ f.s.colors) :
    (f.box i).pole (.single F g) ≤ t • a.pool x := by
  rintro (y|z)
  · simp [a.pool_isAnchor x y]
  rw [FreqBox.pole_single_inr]
  split
  · rename_i h
    have hz : z.g ∈ a.group := (f.group _).mp (h.2 ▸ hg)
    rw [Pole.smul_apply,a.pool_inr,_root_.ite_eq_left ⟨f.band i h.1,hz⟩,f.ht]
  · rw [Pole.smul_apply,a.pool_inr]
    split
    · rw [← f.ht i]; exact (f.box i).pos.le
    · simp

lemma units {σ : Scale} (c : Coords σ) :
    cap F c * (t • a.pool x).width ≤ ∑ i, f.s.units c * (f.box i).μ := by
  have h : t • a.pool x ≤ ∑ i, ∑ g ∈ f.s.colors, (f.box i).pole (.single F g) := by
    rintro (y|z)
    · simp [a.pool_isAnchor x y]
    simp only [Pole.sum_apply,Pole.smul_apply,a.pool_inr]
    have hp i g : 0 ≤ (f.box i).pole (.single F g) (.inr z) := (f.box i).pole_nonneg _ _
    split
    · rename_i hz
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (f.bands.symm ▸ hz.1)
      refine le_trans ?_ (Finset.single_le_sum
        (fun i _ => Finset.sum_nonneg (fun g _ => hp i g)) (Finset.mem_univ i))
      refine le_trans ?_ (Finset.single_le_sum (fun g _ => hp i g) ((f.group _).mpr hz.2))
      rw [FreqBox.pole_single_inr,_root_.ite_eq_left ⟨hi,rfl⟩,f.ht]
    · rw [mul_zero]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun g _ => hp i g
  refine (mul_le_mul_of_nonneg_left (Pole.width_le_width h) (mul_nonneg c.volume_nonneg
    (Nat.cast_nonneg _))).trans_eq ?_
  rw [Pole.width_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [FreqBox.width_pole_single,Shade.units_eq]
  have : 0 < (F.degree : ℝ) := Nat.cast_pos.mpr F.degree_pos
  field_simp

end Flotilla
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot
