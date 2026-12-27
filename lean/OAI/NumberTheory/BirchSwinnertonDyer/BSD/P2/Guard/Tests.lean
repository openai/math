module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Similarity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic

/-!
# Local tests

Evaluation algebra, reductions by orbit/chart symmetry.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set
open scoped ENNReal

namespace BSD.P2

namespace Guard

variable {F : Level} {P Q : Rx} {r : ℝ} {c : ℝ≥0∞} {p q : Profile} {A : Pole}
open Rx

section Depth

variable (v : Place F)

@[simp] lemma depth_none : depth v P none = P.x.down F v := rfl

@[simp] lemma depth_some (x) : depth v P (some x) = P.seam.down F x := rfl

@[simp] lemma depth_zero (x) : depth v 0 x = 0 := by cases x <;> simp

@[simp] lemma depth_add (x) :
    depth v (P+Q) x = depth v P x + depth v Q x := by cases x <;> simp

@[simp] lemma depth_smul (x) : depth v (r • P) x = r * depth v P x := by cases x <;> simp

lemma depth_mono (h : P ≤ Q) (x) : depth v P x ≤ depth v Q x := by
  cases x with
  | none => exact Pole.down_mono P.x Q.x F v h.2.1
  | some x => exact Profile.down_mono F h.1 x

lemma depth_nonneg (hp : 0 ≤ P) (x) : 0 ≤ depth v P x := by simpa using depth_mono v hp x

@[simp] lemma depth_inf (x) :
    depth v (P ⊓ Q) x = min (depth v P x) (depth v Q x) := by cases x <;> simp

lemma ne_of_depth_pos (h : P ⊓ Q = 0) {x y}
    (hx : 0 < depth v P x) (hy : 0 < depth v Q y) : x ≠ y := by
  rintro rfl
  have := lt_min hx hy
  rw [← depth_inf, h, depth_zero] at this
  exact lt_irrefl _ this

end Depth

section Finite

variable (w : FPlace F)

variable (v : Place F) (O : Set F.Time)

@[simp] lemma weight_none : weight w v P none =
    index w * ENNReal.ofReal (P.x.down F v) / ENNReal.ofReal (period w) := rfl

@[simp] lemma weight_some (x) :
    weight w v P (some x) = ENNReal.ofReal (P.seam.down F x) := rfl

lemma weight_mono (h : P ≤ Q) (x) : weight w v P x ≤ weight w v Q x := by
  have hh := depth_mono v h x
  cases x with
  | none =>
    simp only [depth] at hh
    rw [weight, weight]
    gcongr (_ * ENNReal.ofReal ?_ / _)
  | some x => exact ENNReal.ofReal_le_ofReal hh

lemma weight_pos (x) : 0 < weight w v P x ↔ 0 < depth v P x := by
  cases x <;> simp [ENNReal.div_pos_iff, index_ne_zero]

lemma weight_zero (x) : weight w v 0 x = 0 := by cases x <;> simp

lemma weight_add (hp : 0 ≤ P) (hq : 0 ≤ Q) (x) :
    weight w v (P+Q) x = weight w v P x + weight w v Q x := by
  have h := ENNReal.ofReal_add (depth_nonneg v hp x) (depth_nonneg v hq x)
  cases x <;> simp only [depth] at h <;> simp [h, mul_add, ENNReal.add_div]

lemma weight_smul (hr : 0 ≤ r) (x) :
    weight w v (r • P) x = ENNReal.ofReal r * weight w v P x := by
  cases x <;> simp [ENNReal.ofReal_mul hr, div_eq_mul_inv]
  ac_rfl

lemma finiteSum_mono (h : P ≤ Q) (x y) : finiteSum w v O P x y ≤ finiteSum w v O Q x y :=
  ENNReal.tsum_le_tsum fun _ => mul_le_mul_left (weight_mono w v h _) _

lemma finiteSum_comm (x y) : finiteSum w v O P x y = finiteSum w v O P y x :=
  tsum_congr fun _ => by rw [min_M_comm]

lemma finiteSum_zero (x y) : finiteSum w v O 0 x y = 0 := by
  simp [finiteSum, weight_zero]

lemma finiteSum_add (hp : 0 ≤ P) (hq : 0 ≤ Q) (x y) :
    finiteSum w v O (P+Q) x y = finiteSum w v O P x y + finiteSum w v O Q x y := by
  simp [finiteSum, weight_add w v hp hq, add_mul, ENNReal.tsum_add]

lemma finiteSum_smul (hr : 0 ≤ r) (x y) :
    finiteSum w v O (r • P) x y = ENNReal.ofReal r * finiteSum w v O P x y := by
  simp [finiteSum, weight_smul w v hr, mul_assoc, ENNReal.tsum_mul_left]

lemma finiteSum_pos {z} (hz : z ∈ points O) (h : 0 < depth v P z) (x y) :
    0 < finiteSum w v O P x y := by
  unfold finiteSum
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum (⟨z,hz⟩ : points O))
  exact ENNReal.mul_pos ((weight_pos w v z).mpr h).ne' (lt_min (M_pos ..) (M_pos ..)).ne'

lemma cost_fin_le :
    cost F (.finite w) P Q ≤ c ↔
      ∀ b : F.Time, ∀ x ∈ points (orbit w b), ∀ y ∈ points (orbit w b),
        0 < depth (b.g • Place.finite w) P x →
        0 < depth (b.g • Place.finite w) Q y →
        finiteSum w (b.g • Place.finite w) (orbit w b) (P+Q) x y ≤ c := by
  simp only [cost, finiteCost, iSup_le_iff]

lemma finiteSum_le_cost (b : F.Time) {x y}
    (hx : x ∈ points (orbit w b)) (hy : y ∈ points (orbit w b))
    (hp : 0 < depth (b.g • Place.finite w) P x) (hq : 0 < depth (b.g • Place.finite w) Q y) :
    finiteSum w (b.g • Place.finite w) (orbit w b) (P+Q) x y ≤ cost F (.finite w) P Q :=
  (cost_fin_le w).mp le_rfl b x hx y hy hp hq

lemma finite_rebase (b x : F.Time) (hx : some x ∈ points (orbit w b)) :
    orbit w b = orbit w x ∧ b.g • Place.finite w = x.g • Place.finite w := by
  rw [some_mem_points, mem_orbit] at hx
  exact ⟨hx.orbit_eq, hx.place'⟩

lemma cost_fin_seams_le
    (h : ∀ x y, SameOrbit w x y → 0 < p.down F x → 0 < q.down F y →
      finiteSum w (x.g • Place.finite w) (orbit w x) (ofSeam p + ofSeam q) (some x) (some y) ≤ c) :
    cost F (.finite w) (ofSeam p) (ofSeam q) ≤ c := by
  rw [cost_fin_le]
  rintro b (_|x) hx y hy hp hq
  · simp at hp
  rcases y with _|y
  · simp at hq
  obtain ⟨e,e'⟩ := finite_rebase w b x hx
  rw [e,e']
  rw [e, some_mem_points] at hy
  exact h x y hy hp hq

lemma cost_fin_pin_le
    (h : ∀ x, 0 < p.down F x → 0 < A.down F (x.g • Place.finite w) →
      finiteSum w (x.g • Place.finite w) (orbit w x) (ofSeam p + ofX A) (some x) none ≤ c) :
    cost F (.finite w) (ofSeam p) (ofX A) ≤ c := by
  rw [cost_fin_le]
  rintro b (_|x) hx y hy hp hq
  · simp at hp
  obtain ⟨e,e'⟩ := finite_rebase w b x hx
  rw [e,e']
  rw [e'] at hq
  cases y with
  | none => exact h x hp hq
  | some => simp at hq

end Finite

section Arch

variable (w : IPlace F) (g : F.G)

@[fun_prop] lemma measurable_ray (z) : Measurable (ray g P z) := by
  have : Measurable (fun t => P.seam.down F ⟨t,g⟩) :=
    (P.seam.measurable_down F).comp (by fun_prop : Measurable (fun t => (⟨t,g⟩ : F.Time)))
  unfold ray
  fun_prop

lemma ray_mono (h : P ≤ Q) (z) : ray g P z ≤ ray g Q z := by
  intro t
  unfold ray
  exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal
    (Profile.down_mono F (show P.seam ≤ Q.seam from h.1) _)) _

lemma ray_zero (z t) : ray g 0 z t = 0 := by simp [ray]

lemma ray_add (hp : 0 ≤ P) (hq : 0 ≤ Q) (z t) :
    ray g (P+Q) z t = ray g P z t + ray g Q z t := by
  rw [ray, ray, ray, seam_add, Profile.down_add,
    ENNReal.ofReal_add, ENNReal.add_div]
  · exact Profile.down_mono F (show 0 ≤ P.seam from hp.1) _
  · exact Profile.down_mono F (show 0 ≤ Q.seam from hq.1) _

lemma ray_smul (hr : 0 ≤ r) (z t) :
    ray g (r • P) z t = ENNReal.ofReal r * ray g P z t := by
  simp [ray, ENNReal.ofReal_mul hr, div_eq_mul_inv, mul_assoc]

lemma archEval_mono (h : P ≤ Q) (z) : archEval w g P z ≤ archEval w g Q z := by
  unfold archEval
  refine add_le_add (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal
    (Pole.down_mono P.x Q.x _ _ h.2.1)) _) ?_
  exact ENNReal.div_le_div_right (add_le_add (lintegral_mono (ray_mono _ h _))
    (lintegral_mono (ray_mono _ h _))) _

lemma archEval_zero (z) : archEval w g 0 z = 0 := by simp [archEval, ray_zero]

lemma archEval_add (hp : 0 ≤ P) (hq : 0 ≤ Q) (z) :
    archEval w g (P+Q) z = archEval w g P z + archEval w g Q z := by
  unfold archEval
  rw [x_add, Pole.down_add, ENNReal.ofReal_add]
  · simp only [ray_add _ hp hq, lintegral_add_left (measurable_ray _ _), ENNReal.add_div]
    ac_rfl
  · exact depth_nonneg _ hp none
  · exact depth_nonneg _ hq none

lemma archEval_smul (hr : 0 ≤ r) (z) :
    archEval w g (r • P) z = ENNReal.ofReal r * archEval w g P z := by
  simp only [archEval, ray_smul _ hr, x_smul, Pole.down_smul, ENNReal.ofReal_mul hr,
    lintegral_const_mul _ (measurable_ray _ _), div_eq_mul_inv]
  ring

lemma archEval_flip (z) :
    archEval w (g * w.conjOver ℚ) P z = archEval w g P (-z) := by
  have h : (g * w.conjOver ℚ) • Place.infinite w = g • Place.infinite w :=
    congrArg Place.infinite (mul_conj_smul w g)
  rw [archEval, archEval, h, abs_neg, mul_conj_mul_conj, neg_neg, add_comm (∫⁻ _, _)]

/-- Inner infimum in `archCost`. -/
def archTest (P : Rx) (x y : Point F) : ℝ≥0∞ :=
  ⨅ z ∈ uIoo (coord g x) (coord g y), archEval w g P z

lemma archTest_le {x y z} (hz : z ∈ uIoo (coord g x) (coord g y))
    (h : archEval w g P z ≤ c) : archTest w g P x y ≤ c :=
  iInf₂_le_of_le z hz h

lemma exists_separator {x y} (h : archTest w g P x y < c) :
    ∃ z ∈ uIoo (coord g x) (coord g y), archEval w g P z < c := by
  simpa [archTest, iInf_lt_iff] using h

lemma archTest_mono (h : P ≤ Q) (x y) : archTest w g P x y ≤ archTest w g Q x y :=
  iInf₂_mono fun _ _ => archEval_mono w g h _

lemma archTest_comm (x y) : archTest w g P x y = archTest w g P y x := by
  rw [archTest, archTest, uIoo_comm]

lemma archTest_smul (hr : 0 < r) (x y) :
    archTest w g (r • P) x y = ENNReal.ofReal r * archTest w g P x y := by
  simp only [archTest, archEval_smul w g hr.le,
    ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top]

lemma archTest_flip {x y} (hx : x ∈ points (chart w g)) (hy : y ∈ points (chart w g)) :
    archTest w (g * w.conjOver ℚ) P x y = archTest w g P x y := by
  simp only [archTest, coord_mul_conj w g hx, coord_mul_conj w g hy, archEval_flip]
  refine le_antisymm (le_iInf₂ fun z hz => iInf₂_le_of_le (-z) ?_ (by simp))
    (le_iInf₂ fun z hz => iInf₂_le _ ?_)
  all_goals
    rw [uIoo, mem_Ioo] at hz ⊢
    grind

lemma arch_rebase (x : F.Time) (hx : some x ∈ points (chart w g)) :
    chart w g = chart w x.g ∧ g • Place.infinite w = x.g • Place.infinite w := by
  rcases some_mem_points.mp hx with e|e
  · simp [e]
  · rw [e, chart_mul_conj]
    exact ⟨rfl, congrArg Place.infinite (mul_conj_smul w g).symm⟩

lemma archTest_rebase (x : F.Time) (hx : some x ∈ points (chart w g))
    {y} (hy : y ∈ points (chart w g)) :
    archTest w g P (some x) y = archTest w x.g P (some x) y := by
  rcases some_mem_points.mp hx with e|e
  · rw [e]
  · rw [e, archTest_flip w g hx hy]

lemma archCost_eq :
    archCost w P Q = ⨆ g : F.G, ⨆ x ∈ points (chart w g), ⨆ y ∈ points (chart w g),
      ⨆ (_ : 0 < depth (g • Place.infinite w) P x)
        (_ : 0 < depth (g • Place.infinite w) Q y), archTest w g (P+Q) x y := rfl

lemma cost_arch_le :
    cost F (.infinite w) P Q ≤ c ↔
      ∀ g : F.G, ∀ x ∈ points (chart w g), ∀ y ∈ points (chart w g),
        0 < depth (g • Place.infinite w) P x →
        0 < depth (g • Place.infinite w) Q y →
        archTest w g (P+Q) x y ≤ c := by
  simp only [cost, archCost_eq, iSup_le_iff]

lemma archTest_le_cost {x y}
    (hx : x ∈ points (chart w g)) (hy : y ∈ points (chart w g))
    (hp : 0 < depth (g • Place.infinite w) P x) (hq : 0 < depth (g • Place.infinite w) Q y) :
    archTest w g (P+Q) x y ≤ cost F (.infinite w) P Q :=
  (cost_arch_le w).mp le_rfl g x hx y hy hp hq

lemma cost_arch_seams_le
    (h : ∀ x y : F.Time, y ∈ chart w x.g → 0 < p.down F x → 0 < q.down F y →
      archTest w x.g (ofSeam p + ofSeam q) (some x) (some y) ≤ c) :
    cost F (.infinite w) (ofSeam p) (ofSeam q) ≤ c := by
  rw [cost_arch_le]
  rintro g (_|x) hx y hy hp hq
  · simp at hp
  rcases y with _|y
  · simp at hq
  rw [archTest_rebase w g x hx hy]
  rw [(arch_rebase w g x hx).1, some_mem_points] at hy
  exact h x y hy hp hq

lemma cost_arch_pin_le
    (h : ∀ x : F.Time, 0 < p.down F x → 0 < A.down F (x.g • Place.infinite w) →
      archTest w x.g (ofSeam p + ofX A) (some x) none ≤ c) :
    cost F (.infinite w) (ofSeam p) (ofX A) ≤ c := by
  rw [cost_arch_le]
  rintro g (_|x) hx y hy hp hq
  · simp at hp
  rw [archTest_rebase w g x hx hy]
  rw [(arch_rebase w g x hx).2] at hq
  cases y with
  | none => exact h x hp hq
  | some => simp at hq

end Arch

end Guard
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
