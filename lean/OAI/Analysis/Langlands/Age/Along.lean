module

public import OAI.Analysis.Langlands.AgeBasic
public import OAI.NumberTheory.Langlands.TimeGroup.LogTail
import OAI.NumberTheory.Langlands.LieAlg.LieExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import OAI.NumberTheory.Langlands.LieAlg.UniformPathBound

/-!
# Exponential Lipschitz bound from path modulus

Trotter interpolation, then finite dimensionality.
-/

public section
noncomputable section

open Filter Topology

namespace OAI.Analysis.Langlands.Age

open NumberTheory.Langlands

open TimeGroup _root_.MeasureTheory Multiplicative
section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Mean absolute signal change. -/
@[expose] def changeRight (f : Age G) (z : TimeGroup G) : ℝ :=
  ∫ x, |f.sig (x * z) - f.sig x| ∂kappa G

theorem int_changeRight (f : Age G) (z : TimeGroup G) :
    Integrable (fun x => |f.sig (x * z) - f.sig x|) (kappa G) :=
  (((measurePreserving_mul_right _ z).integrable_comp_of_integrable f.regular.integrable).sub
    f.regular.integrable).abs

@[simp] theorem changeRight_one (f : Age G) : f.changeRight 1 = 0 := by simp [changeRight]

theorem changeRight_mul (f : Age G) (y z : TimeGroup G) :
    f.changeRight (y * z) ≤ f.changeRight y + f.changeRight z := by
  have h := (measurePreserving_mul_right _ y).integrable_comp_of_integrable (f.int_changeRight z)
  simp only [Function.comp_def] at h
  rw [add_comm]
  unfold changeRight
  rw [← integral_mul_right_eq_self (fun x => |f.sig (x * z) - f.sig x|) y,
    ← integral_add h (f.int_changeRight y)]
  refine integral_mono (f.int_changeRight _) (h.add (f.int_changeRight _)) (fun x => ?_)
  simp only [← mul_assoc]
  exact abs_sub_le _ _ _

variable [FirstCountableTopology G]

theorem continuous_changeRight_label (f : Age G) :
    Continuous (fun l => f.changeRight (1,l)) := by
  obtain ⟨C, -, hc⟩ := f.regular.bound
  refine continuous_iff_continuousAt.mpr fun l =>
    continuousAt_of_dominated
      (.of_forall fun y => (f.int_changeRight _).aestronglyMeasurable)
      (.of_forall fun y => ae_of_all _ fun x => ?_)
      ((integrable_exp one_pos).const_mul (C+C)) ?_
  · rw [Real.norm_eq_abs, abs_abs, add_mul, neg_one_mul]
    refine (abs_sub ..).trans (add_le_add ?_ (hc x))
    specialize hc (x * (1,y))
    rwa [show (x * ((1,y) : TimeGroup G)).1 = x.1 from mul_one _] at hc
  · filter_upwards [(measurePreserving_mul_right (kappa G) (1,l)).quasiMeasurePreserving.ae
      f.regular.ae_cont] with x hx
    exact ((hx.comp (f := fun a => x * (1,a)) (by fun_prop)).sub continuousAt_const).abs


end

variable {G : Type} [Group G] [TopologicalSpace G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

theorem uniform_changeRight [IsMatrixLie G] {ι : Type*} (f : ι → Age G)
    (h : ∀ P, ∃ B, ∀ i, Modulus (f i).sig P B) :
    ∃ B, 0 ≤ B ∧ ∀ i, ∀ r : ℝ, r ≤ 1 → ∀ z ∈ expBox r, (f i).changeRight z ≤ B * r := by
  have b (P : Path G) : ∃ B, 0 ≤ B ∧ ∀ i, ∀ t : ℝ, |t| ≤ 1 →
      (f i).changeRight (P (ofAdd t)) ≤ B * |t| := by
    obtain ⟨B,hB⟩ := h P
    refine ⟨_, le_max_right B 0, fun i t ht => ?_⟩
    simpa only [changeRight, shift, one_mul, inv_one, mul_one, ↓reduceIte, Real.norm_eq_abs] using
      (hB i).mono (le_max_left B 0) t 1 true ht
  let p : Path G :=
    { toFun := fun t => (t,1)
      map_one' := rfl
      map_mul' := fun _ _ => Prod.ext rfl (one_mul _).symm
      continuous_toFun := by fun_prop }
  let q (X : LieAlg G) : Path G := {
    toFun := fun t => (1, X.expParam t)
    map_one' := Prod.ext rfl (map_one X.expParam)
    map_mul' := fun x y => Prod.ext (one_mul _).symm (map_mul X.expParam x y)
    continuous_toFun := by fun_prop }
  obtain ⟨C,nc,hc⟩ := LieAlg.bound_exp_of_paths
    (d := fun i l => (f i).changeRight (1,l)) (fun i => changeRight_one _)
    (fun i x y => by
      rw [show ((1,x*y) : TimeGroup G) = (1,x) * (1,y) from Prod.ext (one_mul _).symm rfl]
      exact changeRight_mul ..)
    (fun i => continuous_changeRight_label _) (fun X => b (q X))
  obtain ⟨B,nb,hb⟩ := b p
  refine ⟨_, add_nonneg nb nc, fun i r hr z hz => ?_⟩
  obtain ⟨ht,X,hX,e⟩ := hz
  rw [add_mul, show z = p (ofAdd z.1.toAdd) * (1,X.exp) by
    rw [e]; exact Prod.ext (mul_one _).symm (one_mul _).symm]
  exact (changeRight_mul ..).trans (add_le_add
    ((hb i _ (ht.trans hr)).trans (by gcongr))
    ((hc i _).trans (by gcongr)))

end OAI.Analysis.Langlands.Age

