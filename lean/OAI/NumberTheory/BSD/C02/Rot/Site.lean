module
public import OAI.NumberTheory.EllipticRank.Star.Hub

/-!
# Plane with seven independent tripod coordinates

We fit this to the `OAI.NumberTheory.RankCircuits.Scene` architecture, with the first coordinate
of the plane the horizontal coordinate. The apartments are parametrized by
choosing a pair of distinct rays in each tripod (one for positive, one for negative)
and then restricting to any linear subspace of the combined *transverse*
Euclidean space.

Use `rho` for the distance (rather than `dist`, which has a different meaning
on a binary product!). The plane embedding is `loc`; translations and orthogonal
maps in the plane act on sites via `shift` and `rot`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02

open RankCircuits EllipticRank.Star

abbrev Base := FloorSpace ℝ

namespace Site

theorem dist_prod₂ {X Y : Type} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x y : WithLp 2 (X × Y)) :
    dist x y = √(dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2) := by
  rw [WithLp.prod_dist_eq_add (by norm_num), Real.sqrt_eq_rpow]
  norm_num

theorem dist_pi₂ {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, PseudoMetricSpace (X i)]
    (x y : PiLp 2 X) :
    dist x y = √(∑ i, dist (x i) (y i) ^ 2) := by
  rw [PiLp.dist_eq_sum (by norm_num), Real.sqrt_eq_rpow]
  norm_num

abbrev Ax := Fin 7
abbrev Rays := PiLp 2 (fun _ : Ax => Tripod)
abbrev Transv := FloorSpace Rays
abbrev Strip := FloorSpace (EuclideanSpace ℝ Ax)

instance : Zero Rays := ⟨WithLp.toLp _ 0⟩
instance : Zero Transv := ⟨WithLp.toLp _ 0⟩

/-- Positive and negative ray on each axis. -/
structure Chart where
  pos : Ax → Ray
  neg : Ax → Ray
  ne : ∀ i, pos i ≠ neg i

instance : Inhabited Chart := ⟨⟨fun _ => 0, fun _ => 1, fun _ => by decide⟩⟩

namespace Chart

def y (c : Chart) (x : Strip) : Transv :=
  Scene.xy x.fst <| WithLp.toLp _ fun i => Hub.line (c.pos i) (c.neg i) (x.snd i)

@[simp] theorem y_xy_zero (c : Chart) (t : ℝ) :
    c.y (Scene.xy t 0) = Scene.xy t 0 := by
  simp [y, Scene.xy]
  rfl

@[simp] theorem y_zero (c : Chart) : c.y 0 = 0 := y_xy_zero _ _

theorem y_smul (c : Chart) {t : ℝ} (ht : 0 ≤ t) (x : Strip) :
    c.y (t • x) = t • c.y x := by
  simp [y, Scene.xy, ← WithLp.toLp_smul, ← Hub.smul_line ht]
  rfl

theorem dist_y (c : Chart) (x x' : Strip) : dist (c.y x) (c.y x') = dist x x' := by
  rw [dist_prod₂, dist_prod₂ x, dist_pi₂, dist_pi₂]
  simp [y, Scene.xy, (Hub.isometry_line (c.ne _)).dist_eq]

theorem pair (z z' : Transv) : ∃ (c : Chart) (x x' : Strip), c.y x = z ∧ c.y x' = z' := by
  choose r s h g k using fun i => Hub.pair_line (z.snd i) (z'.snd i)
  choose v hv using g
  choose w hw using k
  refine ⟨⟨r,s,h⟩, Scene.xy z.fst (WithLp.toLp _ v), Scene.xy z'.fst (WithLp.toLp _ w), ?_⟩
  simp [y, Scene.xy, hv, hw]
  exact ⟨rfl, rfl⟩

end Chart

/-- Vertical line in any chart. -/
def vertical : ℝ →ₗᵢ[ℝ] Strip where
  toFun t := Scene.xy t 0
  map_add' _ _ := by simp [Scene.xy, ← WithLp.toLp_add]
  map_smul' _ _ := by simp [Scene.xy, ← WithLp.toLp_smul]
  norm_map' _ := by simp [Scene.xy]

theorem vertical_apply (t : ℝ) : vertical t = Scene.xy t 0 := rfl

private theorem lineCover (x : Strip) : ∃ (f : ℝ →ₗᵢ[ℝ] Strip) (t : ℝ), f t = x := by
  by_cases h : x = 0
  · exact ⟨vertical, 0, (map_zero _).trans h.symm⟩
  have p : 0 < ‖x‖ := norm_pos_iff.mpr h
  have q : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr p), inv_mul_cancel₀ p.ne']
  exact ⟨LinearIsometry.toSpanSingleton ℝ _ q, ‖x‖, by
    rw [LinearIsometry.toSpanSingleton_apply, smul_smul, mul_inv_cancel₀ p.ne', one_smul]⟩

end Site

open Site

abbrev scene : Scene where
  Y := Transv
  IsApt {E} _ _ _ y := ∃ (c : Site.Chart) (f : E →ₗᵢ[ℝ] Strip), y = c.y ∘ f
  map_zero := by rintro _ _ _ _ _ ⟨c, f, rfl⟩; simp
  map_smul := by
    rintro _ _ _ _ _ ⟨c, f, rfl⟩ t ht v
    simp [c.y_smul ht]
  sub := by
    rintro _ _ _ _ _ _ _ _ _ ⟨c, f, rfl⟩ g
    exact ⟨c, f.comp g, rfl⟩
  cover z := by
    obtain ⟨c, x, _, rfl, -⟩ := Site.Chart.pair z z
    obtain ⟨f, t, rfl⟩ := lineCover x
    exact ⟨_, ⟨c, f, rfl⟩, t, rfl⟩

abbrev Site := scene.Site

def Site.Chart.apt (c : Site.Chart) : scene.Apt Strip :=
  ⟨c.y, c, LinearIsometry.id, rfl⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem Site.exists_sub (a : scene.Apt E) :
    ∃ (c : Site.Chart) (f : E →ₗᵢ[ℝ] Strip), a = c.apt.sub f := by
  rcases a with ⟨_, c, f, rfl⟩
  exact ⟨c, f, rfl⟩

theorem Site.pair_chart (x y : Site) :
    ∃ (c : Site.Chart) (p q : FloorSpace Strip),
      c.apt.site p = x ∧ c.apt.site q = y := by
  obtain ⟨c, v, w, hv, hw⟩ := Site.Chart.pair x.2 y.2
  exact ⟨c, Scene.xy x.1 v, Scene.xy y.1 w, Prod.ext rfl hv, Prod.ext rfl hw⟩

/-- Distance between sites (Euclidean product metric). -/
def rho (x y : Site) : ℝ := dist (WithLp.toLp 2 x) (WithLp.toLp 2 y)

theorem rho_nonneg (x y : Site) : 0 ≤ rho x y := dist_nonneg

@[simp] theorem rho_self (x : Site) : rho x x = 0 := dist_self _

theorem rho_comm (x y : Site) : rho x y = rho y x := dist_comm _ _

theorem rho_triangle (x y z : Site) : rho x z ≤ rho x y + rho y z :=
  dist_triangle _ _ _

@[simp] theorem rho_eq_zero {x y : Site} : rho x y = 0 ↔ x = y := by simp [rho]

theorem dist_transv (a : scene.Apt E) (p q : E) : dist (a.y p) (a.y q) = dist p q := by
  obtain ⟨c, f, rfl⟩ := Site.exists_sub a
  exact (c.dist_y _ _).trans (f.dist_map p q)

theorem rho_apt (a : scene.Apt E) (p q : FloorSpace E) :
    rho (a.site p) (a.site q) = dist p q := by
  rw [rho, dist_prod₂, dist_prod₂ p, ← dist_transv a p.snd q.snd]
  rfl

theorem step_rho (x y : Site) : Scene.Step x y (rho x y) := by
  obtain ⟨c, p, q, rfl, rfl⟩ := Site.pair_chart x y
  rw [rho_apt]
  exact .apt _ _ _

theorem step_iff_rho {x y : Site} {r : ℝ} : Scene.Step x y r ↔ rho x y = r := by
  refine ⟨fun h => ?_, ?_⟩
  · cases h; exact rho_apt ..
  · rintro rfl; exact step_rho _ _

theorem rho_smul {t : ℝ} (ht : 0 ≤ t) (x y : Site) :
    rho (t • x) (t • y) = t * rho x y := by
  obtain ⟨c, p, q, rfl, rfl⟩ := Site.pair_chart x y
  rw [← c.apt.site_smul ht, ← c.apt.site_smul ht, rho_apt, rho_apt,
    dist_smul₀, Real.norm_of_nonneg ht]

namespace Site

/-- Base component. -/
def base (x : Site) : Base := Scene.xy x.1 x.2.fst

/-- Off-base component. -/
def rays (x : Site) : Rays := x.2.snd

/-- Assemble base and off-base. -/
def assemble (b : Base) (w : Rays) : Site := (b.fst, Scene.xy b.snd w)

@[simp] theorem base_assemble (b : Base) (w : Rays) : (assemble b w).base = b := rfl
@[simp] theorem rays_assemble (b : Base) (w : Rays) : (assemble b w).rays = w := rfl
@[simp] theorem assemble_eta (x : Site) : assemble x.base x.rays = x := rfl

theorem ext {x y : Site} (h : x.base = y.base) (g : x.rays = y.rays) : x = y :=
  congrArg₂ assemble h g

@[simp] theorem base_zero : base 0 = 0 := rfl
@[simp] theorem rays_zero : rays 0 = 0 := rfl
@[simp] theorem base_smul (t : ℝ) (x : Site) : base (t • x) = t • base x := rfl
@[simp] theorem rays_smul (t : ℝ) (x : Site) : rays (t • x) = t • rays x := rfl

end Site

theorem rho_eq (x y : Site) :
    rho x y = √(dist x.base y.base ^ 2 + dist x.rays y.rays ^ 2) := by
  rw [rho, dist_prod₂, dist_prod₂, dist_prod₂ x.base,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), add_assoc]
  rfl

/-- The distinguished base apartment. -/
def baseApt : scene.Apt ℝ :=
  ⟨fun t => Scene.xy t 0, default, vertical,
    funext fun t => (Site.Chart.y_xy_zero _ t).symm⟩

theorem Site.Chart.sub_vertical (c : Site.Chart) : c.apt.sub vertical = baseApt := by
  have h : c.apt.y ∘ vertical = fun t => Scene.xy t 0 :=
    funext fun t => c.y_xy_zero t
  simp [Scene.Apt.sub, baseApt, h]

/-- The standard plane placement. -/
def loc : Base → Site := baseApt.site

@[simp] theorem base_loc (u : Base) : (loc u).base = u := rfl

@[simp] theorem rays_loc (u : Base) : (loc u).rays = 0 := rfl

@[simp] theorem loc_zero : loc 0 = 0 := rfl

@[simp] theorem loc_xy_zero (t : ℝ) : loc (Scene.xy t 0) = scene.core t := rfl

@[simp] theorem rho_loc (u v : Base) : rho (loc u) (loc v) = dist u v := rho_apt _ _ _

theorem loc_smul (t : ℝ) (u : Base) : loc (t • u) = t • loc u := by
  refine Site.ext rfl ?_
  apply WithLp.ofLp_injective
  funext i
  exact (Hub.smul_zero t).symm

theorem loc_injective : Function.Injective loc :=
  Function.LeftInverse.injective base_loc

/-- Translation by a base vector, added on the right as in `Scene.shift`. -/
def shift (v : Base) (x : Site) : Site := assemble (x.base + v) x.rays

@[simp] theorem base_shift (v : Base) (x : Site) : (shift v x).base = x.base + v := rfl

@[simp] theorem rays_shift (v : Base) (x : Site) : (shift v x).rays = x.rays := rfl

@[simp] theorem shift_zero (v : Base) : shift v 0 = loc v := Site.ext (zero_add v) rfl

@[simp] theorem zero_shift (x : Site) : shift 0 x = x := Site.ext (add_zero _) rfl

@[simp] theorem shift_loc (v w : Base) : shift v (loc w) = loc (w + v) := rfl

theorem shift_shift (v w : Base) (x : Site) : shift w (shift v x) = shift (v + w) x :=
  Site.ext (add_assoc x.base v w) rfl

theorem smul_shift (t : ℝ) (v : Base) (x : Site) :
    t • shift v x = shift (t • v) (t • x) :=
  Site.ext (smul_add t x.base v) rfl

theorem shift_xy_zero (t : ℝ) (x : Site) : shift (Scene.xy t 0) x = Scene.shift t x :=
  Prod.ext rfl (congrArg (fun r => Scene.xy r x.rays) (add_zero x.2.fst))

@[simp] theorem rho_shift (v : Base) (x y : Site) :
    rho (shift v x) (shift v y) = rho x y := by simp [rho_eq]

theorem rho_shift_same (x : Site) (u v : Base) :
    rho (shift u x) (shift v x) = dist u v := by
  simp [rho_eq, Real.sqrt_sq dist_nonneg]

section

variable (R : Base ≃ₗᵢ[ℝ] Base)

/-- Orthogonal group action. -/
def rot (x : Site) : Site := assemble (R x.base) x.rays

@[simp] theorem base_rot (x : Site) : (rot R x).base = R x.base := rfl

@[simp] theorem rays_rot (x : Site) : (rot R x).rays = x.rays := rfl

@[simp] theorem rot_zero : rot R 0 = 0 := Site.ext (map_zero R) rfl

@[simp] theorem rot_loc (v : Base) : rot R (loc v) = loc (R v) := rfl

theorem rot_shift (v : Base) (x : Site) : rot R (shift v x) = shift (R v) (rot R x) :=
  Site.ext (map_add R x.base v) rfl

theorem rot_smul (t : ℝ) (x : Site) : rot R (t • x) = t • rot R x :=
  Site.ext (map_smul R t x.base) rfl

@[simp] theorem rot_symm_rot (x : Site) : rot R.symm (rot R x) = x :=
  Site.ext (R.symm_apply_apply x.base) rfl

@[simp] theorem rot_rot_symm (x : Site) : rot R (rot R.symm x) = x :=
  Site.ext (R.apply_symm_apply x.base) rfl

@[simp] theorem rho_rot (x y : Site) : rho (rot R x) (rot R y) = rho x y := by
  simp [rho_eq]

end

namespace Site

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

def lift (f : E →ₗᵢ[ℝ] F) : FloorSpace E →ₗᵢ[ℝ] FloorSpace F where
  toFun x := Scene.xy x.fst (f x.snd)
  map_add' _ _ := by simp [Scene.xy, ← WithLp.toLp_add]
  map_smul' _ _ := by simp [Scene.xy, ← WithLp.toLp_smul]
  norm_map' _ := by simp [Scene.xy, WithLp.prod_norm_eq_of_L2]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem lift_apply (f : E →ₗᵢ[ℝ] F) (x : FloorSpace E) :
    lift f x = Scene.xy x.fst (f x.snd) := rfl

theorem site_sub (a : scene.Apt F) (f : E →ₗᵢ[ℝ] F) (x : FloorSpace E) :
    (a.sub f).site x = a.site (lift f x) := rfl

/-- Plane inside the chart. -/
def carpet : Base →ₗᵢ[ℝ] FloorSpace Strip := lift vertical

theorem Chart.site_carpet (c : Chart) (u : Base) :
    c.apt.site (carpet u) = loc u := by
  rw [carpet, ← site_sub, c.sub_vertical]; rfl

theorem Chart.site_shift (c : Chart) (x : FloorSpace Strip) (u : Base) :
    c.apt.site (x + carpet u) = shift u (c.apt.site x) := by
  refine Site.ext rfl ?_
  simp [rays, Scene.Apt.site, apt, y, shift, assemble, carpet, lift_apply, vertical_apply,
    Scene.xy]

def carpetRot (R : Base ≃ₗᵢ[ℝ] Base) :
    FloorSpace Strip ≃ₗᵢ[ℝ] FloorSpace Strip :=
  let a := LinearIsometryEquiv.withLpProdAssoc 2 ℝ ℝ ℝ (EuclideanSpace ℝ Ax)
  a.symm.trans ((R.withLpProdCongr 2 (.refl _ _)).trans a)

theorem Chart.site_rot (c : Chart) (R : Base ≃ₗᵢ[ℝ] Base) (x : FloorSpace Strip) :
    c.apt.site (carpetRot R x) = rot R (c.apt.site x) := rfl

theorem carpetRot_carpet (R : Base ≃ₗᵢ[ℝ] Base) (u : Base) :
    carpetRot R (carpet u) = carpet (R u) := rfl

end Site

end OAI.NumberTheory.BSD.C02
