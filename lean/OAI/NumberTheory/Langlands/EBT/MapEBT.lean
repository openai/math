module

public import OAI.NumberTheory.Langlands.EBT.Cell.CellEBT

/-! Lipschitz bounds on maps of cells via shifted gap comparisons. -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace OAI.NumberTheory.Langlands.EBT

variable {X Y Z : Type*}
  [Lattice X] [EMetricSpace X] [EBT X]
  [Lattice Y] [EMetricSpace Y] [EBT Y]
  [Lattice Z] [EMetricSpace Z] [EBT Z]
  {K : ℝ≥0} {f : X → Y} {g : X → Y → Z}
  {x x' : X} {y y' : Y}

/-- Directed shifted gap estimate for unary operation. -/
def Lip (K : ℝ≥0) (f : X → Y) : Prop :=
  ∀ x x' t, egap (f x) (eshift (f x') t) ≤ K * egap x (eshift x' t)

/-- Binary contraction estimate, same shift. -/
def LipPair (g : X → Y → Z) : Prop :=
  ∀ x x' y y' t, egap (g x y) (eshift (g x' y') t) ≤
    egap x (eshift x' t) + egap y (eshift y' t)

theorem Lip.edist (h : Lip K f) : edist (f x) (f x') ≤ K * edist x x' := by
  rw [edist_eq, edist_eq, mul_add]
  simpa using add_le_add (h x x' 0) (h x' x 0)

theorem Lip.cost (h : Lip K f) : cost (f x) (f x') ≤ K * cost x x' := by
  rw [EBT.cost, EBT.cost, ← lintegral_const_mul _ (meas ..)]
  exact lintegral_mono (h x x')

theorem Lip.action (h : Lip K f) : action (f x) (f x') ≤ K * action x x' := by
  unfold EBT.action
  rw [mul_left_comm (K : ℝ≥0∞) 2, mul_add (K : ℝ≥0∞)]
  exact mul_le_mul_right (add_le_add h.cost h.cost) _

theorem Lip.same (h : Lip K f) (hx : Same x x') : Same (f x) (f x') :=
  action_finite.mp (h.action.trans_lt (ENNReal.mul_lt_top (by simp) (action_finite.mpr hx)))

theorem Lip.dist_sq (h : Lip K f) {u v : Cell x} {a b : Cell y}
    (ha : a.val = f u.val) (hb : b.val = f v.val) :
    dist a b ^ 2 ≤ K * dist u v ^ 2 := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_coe_nnreal, ← Cell.action_val, ← Cell.action_val, ha, hb]
  exact h.action

theorem Lip.dist (h : Lip K f) {u v : Cell x} {a b : Cell y}
    (ha : a.val = f u.val) (hb : b.val = f v.val) :
    dist a b ≤ √K * dist u v := by
  rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt K.coe_nonneg]
  exact h.dist_sq ha hb

theorem LipPair.edist (h : LipPair g) :
    edist (g x y) (g x' y') ≤ edist x x' + edist y y' := by
  simp only [edist_eq]
  rw [add_add_add_comm (egap x x')]
  simpa using add_le_add (h x x' y y' 0) (h x' x y' y 0)

theorem LipPair.cost (h : LipPair g) :
    cost (g x y) (g x' y') ≤ cost x x' + cost y y' := by
  unfold EBT.cost
  rw [← lintegral_add_left (meas ..)]
  exact lintegral_mono (h _ _ _ _)

theorem LipPair.action (h : LipPair g) :
    action (g x y) (g x' y') ≤ action x x' + action y y' := by
  unfold EBT.action
  rw [← mul_add, add_add_add_comm (EBT.cost x x')]
  gcongr <;> exact h.cost

theorem LipPair.same (h : LipPair g) (hx : Same x x') (hy : Same y y') :
    Same (g x y) (g x' y') :=
  action_finite.mp (h.action.trans_lt
    (ENNReal.add_lt_top.mpr ⟨action_finite.mpr hx, action_finite.mpr hy⟩))

theorem LipPair.dist_sq (h : LipPair g) {z : Z} {u v : Cell x} {w t : Cell y} {a b : Cell z}
    (ha : a.val = g u.val w.val) (hb : b.val = g v.val t.val) :
    dist a b ^ 2 ≤ dist u v ^ 2 + dist w t ^ 2 := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ← Cell.action_val, ← Cell.action_val, ← Cell.action_val, ha, hb]
  exact h.action

theorem LipPair.dist (h : LipPair g) {z : Z} {u v : Cell x} {w t : Cell y} {a b : Cell z}
    (ha : a.val = g u.val w.val) (hb : b.val = g v.val t.val) :
    dist a b ≤ dist u v + dist w t := by
  rw [← sq_le_sq₀ dist_nonneg (by positivity), add_sq]
  exact (h.dist_sq ha hb).trans (by gcongr; exact le_add_of_nonneg_right (by positivity))

theorem uniform_separate {H : ℝ≥0} (hx : ∀ y, Lip K (fun x ↦ g x y)) (hy : ∀ x, Lip H (g x)) :
    UniformContinuous₂ g := by
  refine LipschitzWith.uniformContinuous (K := K + H) (fun (x,y) (x',y') ↦ ?_)
  rw [ENNReal.coe_add, add_mul]
  refine (edist_triangle (g x y) (g x' y) (g x' y')).trans ?_
  refine (add_le_add ((hx y).edist (x := x) (x' := x')) (hy x').edist).trans ?_
  exact add_le_add (mul_le_mul_right le_sup_left _) (mul_le_mul_right le_sup_right _)

theorem same_separate {H : ℝ≥0} (hl : ∀ y, Lip K (fun x ↦ g x y)) (hr : ∀ x, Lip H (g x))
    (hx : Same x x') (hy : Same y y') : Same (g x y) (g x' y') :=
  ((hl y).same hx).trans ((hr x').same hy)

theorem dist_separate {H : ℝ≥0} (hl : ∀ y, Lip K (fun x ↦ g x y)) (hr : ∀ x, Lip H (g x))
    {z : Z} {u v : Cell x} {w t : Cell y} {a b : Cell z}
    (ha : a.val = g u.val w.val) (hb : b.val = g v.val t.val) :
    dist a b ≤ √K * dist u v + √H * dist w t := by
  have h := a.same
  rw [ha] at h
  let c : Cell z := ⟨_, ((hl _).same (v.same_val u)).trans h⟩
  exact (dist_triangle a c b).trans (add_le_add ((hl _).dist ha rfl) ((hr _).dist rfl hb))

end OAI.NumberTheory.Langlands.EBT
