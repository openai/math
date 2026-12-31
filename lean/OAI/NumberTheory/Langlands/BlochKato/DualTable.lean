module

public import OAI.NumberTheory.Langlands.BTMetric

/-!
# Paired lattice trajectories

The lattice-stable family of window trajectories has labels in two
opposite BT lattices. We saturate for shifts: two points are related
if they admit trajectories after every sufficiently large common
cut (thus not requiring control of degrees of shifting a single
specific trajectory). This relation supports all gap calculations,
yielding a similarity on its domain.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Filter Topology

variable {X Y : Type}
  [Lattice X] [Ranked X] [BT X]
  [Lattice Y] [Ranked Y] [BT Y]
variable {R : X → Y → Prop} {c : ℝ} {x x' : X} {y y' : Y}

structure OppTable (c : ℝ) (R : X → Y → Prop) : Prop where
  pos : 0 < c
  mass : BT.mass X = BT.mass Y
  length {x : X} {y : Y} : R x y → rk y = -(c * rk x)
  inf {x x' : X} {y y' : Y} : R x y → R x' y' → R (x ⊓ x') (y ⊔ y')
  sup {x x' : X} {y y' : Y} : R x y → R x' y' → R (x ⊔ x') (y ⊓ y')

structure DualTable (c : ℝ) (R : X → Y → Prop) : Prop extends OppTable c R where
  slide {x : X} {y : Y} : R x y → ∀ t, R (shift x t) (shift y (-(c*t)))

def tableHull (c : ℝ) (R : X → Y → Prop) (x : X) (y : Y) : Prop :=
  ∀ᶠ t in atTop, R (shift x (-t)) (shift y (c*t))

theorem OppTable.hull (h : OppTable c R) : DualTable c (tableHull c R) where
  pos := h.pos
  mass := h.mass
  length p := by
    obtain ⟨_,z⟩ := p.exists
    have e := h.length z
    rw [rk_shift, rk_shift, h.mass] at e
    linear_combination e
  inf p q := by
    filter_upwards [p,q] with t pt qt
    rw [shift_inf, shift_sup]
    exact h.inf pt qt
  sup p q := by
    filter_upwards [p,q] with t pt qt
    rw [shift_sup, shift_inf]
    exact h.sup pt qt
  slide p t := by
    have ht : Tendsto (fun s => s-t) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
    filter_upwards [ht.eventually p] with s hs
    rw [shift_shift, shift_shift, show t + -s = -(s-t) by ring,
      show -(c*t) + c*s = c*(s-t) by ring]
    exact hs

theorem OppTable.gap_dual (h : OppTable c R) (p : R x y) (q : R x' y') :
    gap y y' = c * gap x' x := by
  rw [gap_eq, h.length (h.inf p q), h.length q, gap]
  rw [inf_comm]; ring

namespace DualTable

variable (h : DualTable c R)
include h

theorem sqGap_dual (p : R x y) (q : R x' y') :
    sqGap y y' = c^2 * sqGap x' x := by
  have a (t) : gap y (shift y' (c*t)) = c * gap x' (shift x t) := by
    have e := h.gap_dual p (h.slide q (-t))
    rw [mul_neg, neg_neg, ← gap_shift_shift (shift x' (-t)) x t] at e
    simpa using e
  have e := sqGap_div y y' h.pos
  simp_rw [a] at e
  rw [MeasureTheory.integral_const_mul, div_eq_iff h.pos.ne'] at e
  rw [e, sqGap]; ring

variable [MetricSpace X] [BTMetric X] [MetricSpace Y] [BTMetric Y]

theorem similarity (p : R x y) (q : R x' y') : dist y y' = c * dist x x' := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg h.pos.le dist_nonneg)).mp
  rw [mul_pow, BTMetric.dist_sq, BTMetric.dist_sq, h.sqGap_dual p q, h.sqGap_dual q p]
  ring

theorem eq_iff (p : R x y) (q : R x' y') : y = y' ↔ x = x' := by
  rw [← dist_eq_zero, h.similarity p q, mul_eq_zero, or_iff_right h.pos.ne', dist_eq_zero]

end DualTable

def relClose {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : X → Y → Prop) (x : X) (y : Y) : Prop :=
  (x,y) ∈ closure {p | R p.1 p.2}

theorem relClose_of {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : X → Y → Prop} {x : X} {y : Y} (h : R x y) : relClose R x y := subset_closure h

variable [MetricSpace X] [BTMetric X] [MetricSpace Y] [BTMetric Y]

theorem DualTable.close (h : DualTable c R) : DualTable c (relClose R) := by
  have := BTMetric.topologicalLattice X
  have := BTMetric.topologicalLattice Y
  refine ⟨⟨h.pos, h.mass, ?_, ?_, ?_⟩, ?_⟩
  · intro x y p
    refine closure_minimal (t := {p : X × Y | rk p.2 = -(c * rk p.1)}) (fun _ r => h.length r) ?_ p
    exact isClosed_eq (BTMetric.continuous_rk.comp continuous_snd)
      (continuous_const.mul (BTMetric.continuous_rk.comp continuous_fst)).neg
  · intro x x' y y' p q
    refine map_mem_closure₂ (f := fun p q : X × Y => (p.1 ⊓ q.1, p.2 ⊔ q.2)) ?_ p q ?_
    · unfold Function.uncurry; fun_prop
    · exact fun _ a _ b => h.inf a b
  · intro x x' y y' p q
    refine map_mem_closure₂ (f := fun p q : X × Y => (p.1 ⊔ q.1, p.2 ⊓ q.2)) ?_ p q ?_
    · unfold Function.uncurry; fun_prop
    · exact fun _ a _ b => h.sup a b
  · intro x y p t
    refine map_mem_closure (f := fun p : X × Y => (shift p.1 t, shift p.2 (-(c*t)))) ?_ p ?_
    · exact ((BTMetric.isometry_shift _).continuous.comp continuous_fst).prodMk
        ((BTMetric.isometry_shift _).continuous.comp continuous_snd)
    · exact fun _ a => h.slide a _

end OAI.NumberTheory.Langlands.BlochKato
