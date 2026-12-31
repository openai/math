module

public import OAI.NumberTheory.Langlands.BlochKato.MarkerBridge.Yard
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PrizeLaw
public import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.Geometry.Langlands.BTDilations
public import OAI.NumberTheory.Langlands.BlochKato.RayPocket
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Ray
import OAI.NumberTheory.Langlands.Tits

/-!
# Negative Busemann identity on centered arithmetic reference space
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.MarkerBridge

open Geometry.Langlands

open ArithmeticIntersections Packet Mega Mark

open _root_.Filter _root_.Topology

section
variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

private theorem buse_pull (c : ℝ) (x : X) (y : Y) (f : X → Y)
    (d : ∀ a b, dist a b = c * dist (f a) (f b))
    (ξ : Tits X) (η : Tits Y)
    (map : ∀ t, 0 ≤ t → f (ξ.ray x t) = η.ray y t) (z : X) :
    ξ.busemann x z = c ^ 2 * η.busemann y (f z) := by
  have e : f x = y := by simpa using map 0 le_rfl
  have r : dist ξ 0 = c * dist η 0 := by
    simpa [ξ.dist_ray_base _ zero_le_one, map 1 zero_le_one, e, η.dist_ray_base _ zero_le_one]
      using d (ξ.ray x 1) x
  refine tendsto_nhds_unique (ξ.tendsto_Q x z)
    (((η.tendsto_Q y (f z)).const_mul _).congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp only [Tits.Q]
  rw [d z, map t ht, r]
  ring

end

variable {R : Arith} {W : Wires R} {M : Mega W} {r : Regs finiteKit.groupoid R}
variable (m : MarkerBridge r M)
variable [M.Quality] [LMS.CompletionTheory.{0}]
variable {v : M.S.Place} (s : Arith.Specialization v) [s.Good]
variable (c : PosReal) (p : M.space.pred Mat.one)

def vapor (t : ℝ) : m.Yard s c :=
  Yard.mk _ (Ref.centered_sun M s p t)

def gust : Tits (m.Yard s c) := titsEnd (m.vapor s c p)

theorem ref_vapor (t : ℝ) :
    (m.vapor s c p t).ref = shift (M.sun s p t) (-rk (M.sun s p t)) := rfl

omit [s.Good] in
private theorem dist_scaled (x y : m.Yard s c) :
    dist x y = c * dist x.ref.pt y.ref.pt := by
  rw [Yard.dist_eq, Cell.dist_pt]

variable [LMS.JTheory.{0}]

private theorem pt_vapor {t} (ht : 0 ≤ t) :
    (m.vapor s c p t).ref.pt =
      (s.solar.dir (shift (M.sunBase p) (-rk (M.sunBase p)))).ray 0 t := by
  rw [s.solar.laws.dir_ray, dilate_shift _ ht, s.solar.map_shift,
    ref_vapor, Cell.pt_shift, ← Cell.rk_pt, pt_sun, sunPt_app]
  change shift (s.solar _) (-rk (s.solar _)) = _
  have r := rk_dilate (M.sunBase p) ht
  simp at r
  rw [s.solar.laws.rank, r, mul_neg]

theorem gust_ray {t} (ht : 0 ≤ t) :
    (m.gust s c p).ray 0 t = m.vapor s c p t := by
  have r : IsGeoRay (m.vapor s c p) := by
    intro a b ha hb
    rw [dist_scaled, pt_vapor _ _ _ _ ha, pt_vapor _ _ _ _ hb,
      Tits.isGeoRay _ _ ha hb, dist_scaled _ _ _ (m.vapor s c p 1),
      pt_vapor _ _ _ _ zero_le_one, pt_vapor _ _ _ _ le_rfl]
    ring

  have e : m.vapor s c p 0 = 0 := by
    apply Yard.ext
    apply Cell.ext
    rw [pt_vapor _ _ _ _ le_rfl]
    simp
  simpa only [gust, e] using r.titsEnd_ray ht

theorem gust_busemann (k) (z : m.Yard s c) :
    (m.gust s c p).busemann 0 z =
      -(c:ℝ)^2 * M.margin s z.ref.pt (.place (.single k) p) := by
  have hz : rk z.ref.pt = 0 := LMS.Centered.rk_eq z.centered
  rw [buse_pull c 0 0 (fun x => x.ref.pt) (dist_scaled m s c) _
    (s.solar.dir (shift (M.sunBase p) (-rk (M.sunBase p))))
    (fun t ht => by rw [gust_ray _ _ _ _ ht, pt_vapor _ _ _ _ ht])]
  rw [margin_eq, hz, neg_zero, shift_zero, prize_single, s.returnJ_eq, dim_hub, one_mul]
  change _ = -(c:ℝ)^2 * s.solar.J (M.sunBase p) _
  rw [neg_mul, ← mul_neg]
  congr 1
  rw [← neg_eq_iff_eq_neg, ← s.solar.laws.J_eq, s.solar.laws.J_shift_left, hz, mul_zero, add_zero]

def goodwill (z : m.Yard s c) :=
  M.margin s z.ref.pt (.place (.single 0) p)

private theorem gust_buse (z : m.Yard s c) :
    (m.gust s c p).busemann 0 z = (-(c:ℝ)^2) * m.goodwill s c p z :=
  m.gust_busemann s c p 0 z

theorem concave_goodwill : GeoConcaveOn Set.univ (m.goodwill s c p) := by
  refine ⟨geoConvex_univ, ?_⟩
  intro x _ y _ t ht ht'
  have u := (m.gust s c p).busemann_interp_le 0 x y ht ht'
  simp only [gust_buse] at u
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos c.2)).mp
  linarith

variable {S : Set (m.Yard s c)}

def Refracts (S : Set (m.Yard s c)) : Prop :=
  ∀ t, 0 ≤ t → m.vapor s c p t ∈ S

private theorem ray_mem (i : m.Refracts s c p S) (t) (ht : 0 ≤ t) :
    (m.gust s c p).ray 0 t ∈ S := by
  rw [gust_ray _ _ _ _ ht]
  exact i t ht

theorem improves_goodwill (i : m.Refracts s c p S) {x}
    (h : IsGeoProj S x (geoProj S x)) :
    m.goodwill s c p x ≤ m.goodwill s c p (geoProj S x) := by
  have u := proj_buse h (ray_mem _ _ _ _ i)
  simp only [gust_buse] at u
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos c.2)).mp
  linarith

theorem refracts_pair (co : GeoConvex S) (cl : IsClosed S) (o : 0 ∈ S)
    {q r} (iq : m.Refracts s c q S) (ir : m.Refracts s c r S) (L : ℝ)
    (low : ∀ z, m.goodwill s c q z + m.goodwill s c r z ≤ m.goodwill s c p z + L)
    (high : ∀ t, 0 ≤ t → m.goodwill s c p (m.vapor s c p t) ≤
      m.goodwill s c q (m.vapor s c p t) + m.goodwill s c r (m.vapor s c p t)) :
    m.Refracts s c p S := by
  intro t ht
  rw [← gust_ray _ _ _ _ ht]
  refine inside_pair co cl.isComplete o ((c:ℝ)^2 * L)
    (ray_mem _ _ _ _ iq) (ray_mem _ _ _ _ ir) ?_ ?_ _ ht
  · intro z _
    simp only [gust_buse]
    linarith [mul_le_mul_of_nonneg_left (low z) (sq_nonneg (c:ℝ))]
  · intro u hu
    rw [gust_ray _ _ _ _ hu]
    simp only [gust_buse]
    linarith [mul_le_mul_of_nonneg_left (high u hu) (sq_nonneg (c:ℝ))]

end OAI.NumberTheory.Langlands.BlochKato.MarkerBridge
