module

public import OAI.NumberTheory.BirchSwinnertonDyer.Cone
public import OAI.NumberTheory.BirchSwinnertonDyer.Splitter
import Mathlib.Tactic.Linarith

/-!
# Some direction and splitting helpers for H2

Transport flows under maps/relations preserving interpolation, intertwine
splitting translations, convenience for splitting translations on cones.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT
open _root_.Filter Filter Set Topology

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

namespace Direction

variable [Busemann X] [Busemann Y] [Busemann Z]
  (D : Direction X) (E : Direction Y) (F : Direction Z)


theorem map_flow (f : X → Y) (hf : Continuous f)
    (hm : ∀ t x y, f (mix t x y) = mix t (f x) (f y))
    (o : X) (h : ∀ t ≥ 0, f (D.flow o t) = E.flow (f o) t)
    (x : X) (t : ℝ) : f (D.flow x t) = E.flow (f x) t := by
  rw [← D.flow_max, ← E.flow_max]
  apply tendsto_nhds_unique (((hf.tendsto _).comp (D.project x o (le_max_right ..))))
  refine (E.project _ (f o) (le_max_right ..)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  rw [Function.comp_apply, hm, h s hs]

theorem map₂_flow (f : X → Y → Z) (hf : Continuous (fun p : X × Y => f p.1 p.2))
    (hm : ∀ t a b c d, f (mix t a b) (mix t c d) = mix t (f a c) (f b d))
    (o : X) (p : Y) (h : ∀ t ≥ 0, f (D.flow o t) (E.flow p t) = F.flow (f o p) t)
    (x : X) (y : Y) (t : ℝ) : f (D.flow x t) (E.flow y t) = F.flow (f x y) t := by
  rw [← D.flow_max, ← E.flow_max, ← F.flow_max]
  apply tendsto_nhds_unique ((hf.tendsto _).comp
    ((D.project x o (le_max_right ..)).prodMk_nhds (E.project y p (le_max_right ..))))
  refine (F.project _ (f o p) (le_max_right ..)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  dsimp only [Function.comp_apply]
  rw [hm, h s hs]


theorem flow_mem {s : Set X} (closed : IsClosed s)
    (hm : ∀ t {a b}, a ∈ s → b ∈ s → mix t a b ∈ s)
    (o : X) (h : ∀ t ≥ 0, D.flow o t ∈ s)
    {x : X} (hx : x ∈ s) (t : ℝ) : D.flow x t ∈ s := by
  rw [← D.flow_max]
  apply closed.mem_of_tendsto (D.project x o (le_max_right ..))
  exact (eventually_ge_atTop _).mono (fun t ht => hm _ hx (h t ht))

theorem flow_rel {r : X → Y → Prop} (closed : IsClosed {p : X × Y | r p.1 p.2})
    (hm : ∀ t {a b c d}, r a c → r b d → r (mix t a b) (mix t c d))
    (o : X) (p : Y) (h : ∀ t ≥ 0, r (D.flow o t) (E.flow p t))
    {x : X} {y : Y} (hxy : r x y) (t : ℝ) : r (D.flow x t) (E.flow y t) := by
  rw [← D.flow_max, ← E.flow_max]
  exact closed.mem_of_tendsto
    ((D.project x o (le_max_right ..)).prodMk_nhds (E.project y p (le_max_right ..)))
    ((eventually_ge_atTop _).mono fun t ht => hm _ hxy (h t ht))

end Direction

namespace Splitter
variable (D : Splitter X) (E : Splitter Y) (F : Splitter Z)

section
variable [Busemann X] [Busemann Y] [Busemann Z]


theorem map_shift (f : X → Y) (hf : Continuous f)
    (hm : ∀ t x y, f (mix t x y) = mix t (f x) (f y))
    (o : X) (h : ∀ t, f (D.shift t o) = E.shift t (f o))
    (x : X) (t : ℝ) : f (D.shift t x) = E.shift t (f x) := by
  rcases le_total 0 t with ht | ht
  · rw [← dir_flow _ _ ht, ← dir_flow _ _ ht]
    exact Direction.map_flow _ _ _ hf hm o (fun _ _ => h _) x t
  simpa [dir_flow _ _ (neg_nonneg.mpr ht)] using
    D.rev.dir.map_flow E.rev.dir f hf hm o (fun _ _ => h _) x (-t)

theorem map₂_shift (f : X → Y → Z) (hf : Continuous (fun p : X × Y => f p.1 p.2))
    (hm : ∀ t a b c d, f (mix t a b) (mix t c d) = mix t (f a c) (f b d))
    (o : X) (p : Y) (h : ∀ t, f (D.shift t o) (E.shift t p) = F.shift t (f o p))
    (x : X) (y : Y) (t : ℝ) : f (D.shift t x) (E.shift t y) = F.shift t (f x y) := by
  rcases le_total 0 t with ht | ht
  · simp only [← dir_flow _ _ ht]
    exact Direction.map₂_flow _ _ _ _ hf hm o p (fun _ _ => h _) x y t
  simpa [dir_flow _ _ (neg_nonneg.mpr ht)] using
    D.rev.dir.map₂_flow E.rev.dir F.rev.dir f hf hm o p (fun _ _ => h _) x y (-t)


theorem shift_mem {s : Set X} (closed : IsClosed s)
    (hm : ∀ t {a b}, a ∈ s → b ∈ s → mix t a b ∈ s)
    (o : X) (h : ∀ t, D.shift t o ∈ s)
    {x : X} (hx : x ∈ s) (t : ℝ) : D.shift t x ∈ s := by
  rcases le_total 0 t with ht | ht
  · rw [← dir_flow _ _ ht]
    exact Direction.flow_mem _ closed hm o (fun _ _ => h _) hx t
  simpa [dir_flow _ _ (neg_nonneg.mpr ht)] using
    D.rev.dir.flow_mem closed hm o (fun _ _ => h _) hx (-t)

end

/-- Restrict the splitter to an invariant subset. -/
def restrict (s : Set X) (h : ∀ t {x}, x ∈ s → D.shift t x ∈ s) : Splitter s where
  shift t x := ⟨D.shift t x, h _ x.2⟩
  speed := D.speed
  shift_zero _ := Subtype.ext (D.shift_zero _)
  line _ := D.line _
  short _ _ := D.short _ _

@[simp] theorem restrict_speed (s : Set X) (h) : (D.restrict s h).speed = D.speed := rfl

@[simp] theorem coe_restrict_shift (s : Set X) (h) (x : s) (t : ℝ) :
    ((D.restrict s h).shift t x : X) = D.shift t x := rfl

variable [CAT0 X] [CAT0 Y]


private theorem const_slope {d b : ℝ} (h : ∀ t : ℝ, t * d ≤ b) : d = 0 := by
  by_contra e
  have := h ((b+1)/d)
  rw [div_mul_cancel₀ _ e] at this
  linarith

section
variable (f : X → Y) (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (hs : D.speed = E.speed)
    (o : X) (h : ∀ t, f (D.shift t o) = E.shift t (f o))

include hf hs h

theorem coord_map_of_short (x y : X) :
    E.coord (f x) (f y) = D.coord x y := by
  have g (z : X) : E.coord (f z) (f o) = D.coord z o := by
    apply sub_eq_zero.mp
    apply const_slope (b := (dist z o ^ 2 - dist (f z) (f o) ^ 2) / 2)
    intro t
    have h' := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hf z (D.shift t o))
    rw [h, dist_shift_sq, dist_shift_sq, hs] at h'
    linarith only [h']
  rw [← E.coord_sub (f o), coord_swap, g y, E.coord_swap, g x]
  linarith only [D.coord_add x y o]

theorem map_shift_of_short (x : X) (t : ℝ) :
    f (D.shift t x) = E.shift t (f x) := by
  have h' := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hf (D.shift t x) x)
  apply dist_eq_zero.mp
  suffices dist (f (D.shift t x)) (E.shift t (f x)) ^ 2 ≤ 0 by nlinarith only [this]
  rw [dist_shift_sq, D.coord_map_of_short E f hf hs o h, ← hs]

  have h'' := D.dist_shift_sq (D.shift t x) x t
  rw [dist_self] at h''
  linarith only [h', h'']

end


theorem coord_eq_of_dist_shift (x y : X) (t : ℝ) :
    2 * t * D.coord x y =
      dist x (D.shift t y)^2 - dist x y^2 - t^2 * D.speed^2 := by
  rw [dist_shift_sq]
  ring

theorem coord_eq_of_dist_pair {p a b : X}
    (hd : dist p a = dist p b)
    (hd' : dist (D.shift 1 p) a = dist (D.shift 1 p) b) :
    D.coord p a = D.coord p b := by
  have ha := D.dist_shift_sq a p 1
  have hb := D.dist_shift_sq b p 1
  rw [dist_comm a, hd', dist_comm a, hd, coord_swap] at ha
  rw [dist_comm b, dist_comm b, coord_swap] at hb
  linarith only [ha, hb]

section
variable [Zero X]

theorem pair_shift_zero (t : ℝ) (x : X) : pair x (D.shift t 0) = t * D.coord 0 x := by
  rw [pair, dist_shift_sq, dist_shift_sq, coord_self, coord_swap,
    dist_self, dist_comm x 0]
  ring

theorem pair_shift (t : ℝ) (x y : X) :
    pair x (D.shift t y) = pair x y + t * D.coord 0 x := by
  rw [pair, pair, dist_shift_sq, dist_shift_sq, ← coord_sub _ 0 y x]
  ring

variable [IsCone X]

theorem plus_shift_zero (x : X) (t : ℝ) :
    plus x (D.shift t 0) = D.shift t x := by
  rcases le_total 0 t with ht | ht
  · rw [← dir_flow _ _ ht, ← dir_flow _ _ ht,
      Direction.flow_eq_plus, plus_zero_left, Direction.flow_eq_plus]

  have h : plus x (D.rev.dir.flow 0 (-t)) = D.rev.dir.flow x (-t) := by
    rw [Direction.flow_eq_plus, plus_zero_left, Direction.flow_eq_plus]
  simpa [dir_flow _ _ (neg_nonneg.mpr ht)] using h

theorem scale_shift_zero {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    scale s (D.shift t 0) = D.shift (s*t) 0 := by
  have h : Ray (fun r => D.shift (r*t) 0) (|t| * D.speed) := by
    intro u v _ _
    rw [line, ← sub_mul, abs_mul, mul_assoc]
  simpa using (h.eq_scale (by simp) hs).symm

theorem scale_shift {s : ℝ} (hs : 0 ≤ s) (x : X) (t : ℝ) :
    scale s (D.shift t x) = D.shift (s*t) (scale s x) := by
  rw [← plus_shift_zero, scale_plus, scale_shift_zero _ hs, plus_shift_zero]


theorem plus_shift (x y : X) (a b : ℝ) :
    plus (D.shift a x) (D.shift b y) = D.shift (a + b) (plus x y) := by
  have hm : (1/2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  rw [plus, plus, mid, mix_shift _ hm, scale_shift _ (by norm_num)]
  congr 1
  ring

end

end Splitter
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT
