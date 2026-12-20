module
public import OAI.NumberTheory.BSD.C11.B.Mix
public import OAI.NumberTheory.BSD.C09.Quaternion.Basic
public import OAI.NumberTheory.BSD.C10.Variation.Sampler
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import OAI.NumberTheory.BSD.C10.Variation.SamplerExists
import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Set Topology

namespace OAI.NumberTheory.BSD.C10.Sampler

variable {X I : Type*}

section
variable [TopologicalSpace X]

/-- Supports eventually within every neighborhood of a point. -/
def Shrinks (μ : I → Sampler X) (l : Filter I) (a : X) : Prop :=
  ∀ ⦃s : Set X⦄, s ∈ 𝓝 a → ∀ᶠ i in l, (μ i).supp ⊆ s

variable {μ : I → Sampler X} {l : Filter I} {a : X}

lemma Shrinks.eventually (h : Shrinks μ l a)
    {p : I → X → Prop} (hp : ∀ᶠ z in l ×ˢ 𝓝 a, p z.1 z.2) :
    ∀ᶠ i in l, ∀ x ∈ (μ i).supp, p i x := by
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp hp
  filter_upwards [hs, h ht] with i hi hμ x hx
  exact hst (show (i,x) ∈ _ from ⟨hi,hμ hx⟩)

private lemma of_Icc {f : I → ℝ} {b : ℝ}
    (h : ∀ c < b, ∀ d > b, ∀ᶠ i in l, f i ∈ Icc c d) :
    Tendsto f l (𝓝 b) := by
  refine tendsto_order.2 ⟨fun x hx => ?_,fun y hy => ?_⟩
  · obtain ⟨c,hxc,hcb⟩ := exists_between hx
    obtain ⟨d,hbd⟩ := exists_gt b
    exact (h c hcb d hbd).mono fun _ hi => hxc.trans_le hi.1
  · obtain ⟨d,hbd,hdy⟩ := exists_between hy
    obtain ⟨c,hcb⟩ := exists_lt b
    exact (h c hcb d hbd).mono fun _ hi => hi.2.trans_lt hdy

lemma Shrinks.tendsto (h : Shrinks μ l a) {f : I → X → ℝ} {b : ℝ}
    (hf : Tendsto (fun z => f z.1 z.2) (l ×ˢ 𝓝 a) (𝓝 b)) :
    Tendsto (fun i => (μ i).mean (f i)) l (𝓝 b) := by
  refine of_Icc fun c hc d hd => ?_
  filter_upwards [h.eventually (p := fun i x => f i x ∈ Icc c d)
    (hf.eventually (Icc_mem_nhds hc hd))] with i hi
  exact (μ i).range_bound hi

lemma Shrinks.tendsto_const (h : Shrinks μ l a) {f : X → ℝ} (hf : ContinuousAt f a) :
    Tendsto (fun i => (μ i).mean f) l (𝓝 (f a)) :=
  h.tendsto (hf.tendsto.comp tendsto_snd)

lemma Shrinks.comp {J : Type*} {g : J → I} {l' : Filter J} (h : Shrinks μ l a)
    (hg : Tendsto g l' l) : Shrinks (μ ∘ g) l' a := fun _ hs => hg.eventually (h hs)

lemma Shrinks.prod {Y : Type*} [TopologicalSpace Y] {ν : I → Sampler Y} {b : Y}
    (h : Shrinks μ l a) (g : Shrinks ν l b) :
    Shrinks (fun i => (μ i).prod (ν i)) l (a,b) := by
  intro s hs
  rw [nhds_prod_eq] at hs
  obtain ⟨u,hu,v,hv,huv⟩ := mem_prod_iff.mp hs
  filter_upwards [h hu, g hv] with i hi gi z hz
  exact huv ⟨hi hz.1,gi hz.2⟩

lemma Shrinks.push {Y : Type*} [TopologicalSpace Y] {f : X → Y}
    (h : Shrinks μ l a) (hf : Continuous f) :
    Shrinks (fun i => (μ i).push f hf) l (f a) := by
  intro s hs
  filter_upwards [h (hf.continuousAt.preimage_mem_nhds hs)] with i hi
  exact image_subset_iff.mpr hi

end

variable [NormedAddCommGroup X] {μ : I → Sampler X} {l : Filter I} {a : X}

lemma Shrinks.conv {ν : I → Sampler X} {b : X} (h : Shrinks μ l a) (g : Shrinks ν l b) :
    Shrinks (fun i => (μ i).conv (ν i)) l (a+b) :=
  (h.prod g).push (continuous_fst.add continuous_snd)

variable [NormedSpace ℝ X]

/-- Uniform convergence of secant slopes in one direction near a point. -/
def StrictSlope (f : X → ℝ) (a v : X) (b : ℝ) : Prop :=
  Tendsto (fun z : X × ℝ => (f (z.1 + z.2 • v) - f z.1)/z.2) (𝓝 a ×ˢ 𝓝[≠] 0) (𝓝 b)

lemma Shrinks.tendsto_D {v : X} {f : X → ℝ} {b : ℝ}
    (h : Shrinks μ l a) (hv : ∀ᶠ i in l, (μ i).Derivable v)
    (hf : Continuous f) (hs : StrictSlope f a v b) :
    Tendsto (fun i => (μ i).D v f) l (𝓝 b) := by
  refine of_Icc fun c hc d hd => ?_
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp (hs (Icc_mem_nhds hc hd))
  filter_upwards [h hs, hv] with i hi hv
  apply isClosed_Icc.mem_of_tendsto (hasDerivAt_iff_tendsto_slope_zero.mp (hv.deriv hf))
  filter_upwards [ht] with r hr
  have G := (μ i).range_bound (f := fun x => (f (x + r • v) - f x)/r) (a := c) (b := d)
    (fun x hx => hst (show (x,r) ∈ _ from ⟨hi hx,hr⟩))
  simpa [SFunc.div_const, SFunc.sub, div_eq_inv_mul, SFunc.const_mul] using G

end OAI.NumberTheory.BSD.C10.Sampler

namespace OAI.NumberTheory.BSD.C11.Slope

open C10

/--
Strict radial derivative for the homogeneous extension at a fixed strike.
In the application `r` scales the probe, `t` shifts pressure width.
-/
lemma radial_strictSlope (p : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (z : ℝ) {K : NNReal}
    (hf : LipschitzWith K f)
    (hp : ∀ r : ℝ, 0 < r → ∀ t : ℝ, p (r,t) = r^2 * f ((z-t) / r^2)) :
    Sampler.StrictSlope p (1,0) (1,-2*z) (2 * p (1,0)) := by
  let L := 𝓝 ((1:ℝ),(0:ℝ)) ×ˢ 𝓝[≠] (0:ℝ)
  let k (x : (ℝ × ℝ) × ℝ) := (z-x.1.2) / x.1.1^2
  have hr : Tendsto (fun x => x.1.1) L (𝓝 1) := continuous_fst.continuousAt.tendsto.comp tendsto_fst
  have ht : Tendsto (fun x => x.1.2) L (𝓝 0) := continuous_snd.continuousAt.tendsto.comp tendsto_fst
  have hh : Tendsto (fun x => x.2) L (𝓝 0) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hk : Tendsto k L (𝓝 z) := by
    simpa using! (ht.const_sub z).div (hr.pow 2) (by simp)
  have hc : Tendsto (fun x => 2*x.1.1 + x.2) L (𝓝 2) := by
    simpa using (hr.const_mul 2).add hh
  have main : Tendsto (fun x => (2*x.1.1 + x.2) * f (k x)) L (𝓝 (2*p (1,0))) := by
    rw [hp 1 one_pos, one_pow, sub_zero, div_one, one_mul]
    exact hc.mul (hf.continuous.continuousAt.tendsto.comp hk)
  have err : Tendsto (fun x => (K:ℝ) * |2*z - (2*x.1.1 + x.2) * k x|) L (𝓝 0) := by
    simpa using ((hc.mul hk).const_sub (2*z)).abs.const_mul (K:ℝ)
  refine main.congr_dist ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ err
  have eh : ∀ᶠ x in L, x.2 ≠ 0 := tendsto_snd.eventually self_mem_nhdsWithin
  filter_upwards [hr.eventually (lt_mem_nhds one_pos),
    (hr.add hh).eventually (lt_mem_nhds (show (0:ℝ) < 1+0 by simp)), eh]
  rintro ⟨⟨r,t⟩,h⟩ rr ru hn
  rw [dist_comm, Real.dist_eq]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, k]
  rw [hp _ ru, hp _ rr]
  dsimp only at rr ru hn ⊢
  let k' := (z-(t+h*(-2*z))) / (r+h)^2
  let k := (z-t)/r^2
  have diff : (r+h)^2 * (k'-k) = h * (2*z-(2*r+h)*k) := by
    have e' : k' * (r+h)^2 = _ := div_mul_cancel₀ _ (pow_ne_zero _ ru.ne')
    have e : k * r^2 = _ := div_mul_cancel₀ _ (pow_ne_zero _ rr.ne')
    linear_combination e' - e
  rw [div_sub' hn, abs_div, div_le_iff₀ (abs_pos.mpr hn)]
  calc
    _ = |(r+h)^2 * (f k'-f k)| := by congr 1; dsimp only [k,k']; ring
    _ ≤ (K:ℝ) * |(r+h)^2 * (k'-k)| := by
      rw [abs_mul, abs_mul, mul_left_comm (K:ℝ)]
      exact mul_le_mul_of_nonneg_left (hf.dist_le_mul k' k) (abs_nonneg _)
    _ = _ := by rw [diff, abs_mul, mul_comm |h|, ← mul_assoc]

/-! ## Constructing the collapsing sampler -/

private lemma fresh {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (a : X) :
    ∃ μ : ℕ → Sampler X, Sampler.Shrinks μ atTop a ∧ ∀ i v, (μ i).Derivable v := by
  choose μ hs hd using fun n : ℕ =>
    Sampler.exists_derivable (Metric.ball_mem_nhds a
      (show 0 < 1 / (n + 1 : ℝ) by positivity))
  refine ⟨μ, ?_, hd⟩
  intro s hs'
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hs'
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)]
    with n hn using (hs n).trans ((Metric.ball_subset_ball hn.le).trans hb)

private lemma serial {A B : Type*} {l : Filter A} {r : Filter B} {f : A × B → ℝ}
    {g : A → ℝ} {b : ℝ}
    (hg : Tendsto g l (𝓝 b)) (hf : ∀ a, Tendsto (fun i => f (a,i)) r (𝓝 (g a))) :
    Tendsto f (l.curry r) (𝓝 b) := by
  rw [tendsto_nhds]
  intro s hs hb
  change ∀ᶠ a in l, ∀ᶠ i in r, f (a,i) ∈ s
  exact (hg.eventually (hs.mem_nhds hb)).mono fun a ha =>
    (hf a).eventually (hs.mem_nhds ha)

private lemma curryNeBot {A B : Type*} (l : Filter A) (r : Filter B)
    [l.NeBot] [r.NeBot] : (l.curry r).NeBot := by
  refine ⟨fun h => ?_⟩
  have e : ∀ᶠ _ in l.curry r, False := by simp [h]
  change ∀ᶠ _ in l, ∀ᶠ _ in r, False at e
  obtain ⟨_,hr⟩ := e.exists
  exact hr.exists.choose_spec

def scales : Filter (ℕ × ℕ) := atTop.curry atTop
instance : scales.NeBot := curryNeBot _ _

abbrev Step := (ℕ × ℕ) × ℝ
def steps : Filter Step := scales.curry atTop
instance : steps.NeBot := curryNeBot _ _

/-- Inner parameter is sweep-radius `N`. -/
lemma tendsto_N : Tendsto Prod.snd steps atTop :=
  tendsto_snd.mono_left curry_le_prod

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def plane (x : X) (p : ℝ × ℝ) : X × ℝ := (p.1 • x,p.2)

structure Collapse (x : X) where
  μ : ℕ × ℕ → Sampler (X × ℝ)
  deriv (i v) : (μ i).Derivable v
  small : Sampler.Shrinks μ scales (x,0)
  plane_limit {f : X × ℝ → ℝ} {v b} (hf : Continuous f)
    (hs : Sampler.StrictSlope (f ∘ plane x) (1,0) v b) :
    Tendsto (fun i => (μ i).D (plane x v) f) scales (𝓝 b)

namespace Collapse

theorem nonempty [FiniteDimensional ℝ X] (x : X) : Nonempty (Collapse x) := by
  obtain ⟨p,hp,dp⟩ := fresh ((1:ℝ),(0:ℝ))
  obtain ⟨t,ht,dt⟩ := fresh (0 : X × ℝ)
  have cp : Continuous (plane x) := by unfold plane; fun_prop
  let s i := (p i).push _ cp
  refine ⟨⟨fun i => (t i.2).conv (s i.1), fun i v => (dt _ v).conv_left _, ?_, ?_⟩⟩
  · have h := (ht.comp (show Tendsto Prod.snd scales atTop from
      tendsto_snd.mono_left curry_le_prod)).conv ((hp.push cp).comp
      (tendsto_fst.mono_left curry_le_prod))
    rwa [zero_add, show plane x (1, 0) = (x, 0) by simp [plane]] at h
  · intro f v b hf hs
    refine serial (hp.tendsto_D (.of_forall fun i => dp i v) (hf.comp cp) hs) (fun i => ?_)
    let G z := (s i).D (plane x v) (fun y => f (z+y))
    have c : Continuous G := ((s i).bound_D _).continuous (s i).compact (by fun_prop)
    have shift (z) (r : ℝ) : plane x (z + r • v) = plane x z + r • plane x v := by
      simp [plane, add_smul, smul_smul]
    have e : G 0 = (p i).D v (f ∘ plane x) := by
      simp only [G, zero_add]
      exact (dp i v).push_D cp shift hf
    rw [← e]
    refine (ht.tendsto_const (c.continuousAt (x := 0))).congr (fun j => ?_)
    exact (((dp i v).push cp shift).conv_right_D _ hf).symm

end Collapse

section Joint
variable {Y : Type*} [TopologicalSpace Y]

def Joint (F : ℝ → Y → ℝ) (f : Y → ℝ) : Prop :=
  ∀ y, Tendsto (fun p => F p.1 p.2) (atTop ×ˢ 𝓝 y) (𝓝 (f y))

variable {F : ℝ → Y → ℝ} {f : Y → ℝ}

lemma Joint.pointwise (h : Joint F f) (y : Y) :
    Tendsto (fun N => F N y) atTop (𝓝 (f y)) :=
  (h y).comp (tendsto_id.prodMk tendsto_const_nhds)

lemma Joint.continuous (h : Joint F f) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  refine fun s hs => ?_
  obtain ⟨t,ht,ct,ts⟩ := exists_mem_nhds_isClosed_subset hs
  obtain ⟨a,ha,b,hb,ab⟩ := mem_prod_iff.mp (h y ht)
  change f ⁻¹' s ∈ 𝓝 y
  filter_upwards [hb] with z hz
  refine ts (ct.mem_of_tendsto (h.pointwise z) ?_)
  filter_upwards [ha] with N hN using ab (show (N,z) ∈ _ from ⟨hN,hz⟩)

lemma Joint.uniform (h : Joint F f) {s : Set Y} (hs : IsCompact s) :
    TendstoUniformlyOn F f atTop s :=
  SFunc.uniform hs h.continuous.continuousOn (fun y _ =>
    (h y).mono_left (prod_mono le_rfl nhdsWithin_le_nhds))
end Joint

namespace Collapse
variable {x : X} (C : Collapse x) {F : ℝ → X × ℝ → ℝ} {f : X × ℝ → ℝ}
  {v : X × ℝ} {b : ℝ}

lemma mean (h : Joint F f) :
    Tendsto (fun j => (C.μ j.1).mean (F j.2)) steps (𝓝 (f (x,0))) :=
  serial (C.small.tendsto_const h.continuous.continuousAt)
    (fun i => (C.μ i).bound.tendsto (h.uniform (C.μ i).compact))

lemma mean_const (h : Continuous f) :
    Tendsto (fun j => (C.μ j.1).mean f) steps (𝓝 (f (x,0))) :=
  C.mean (F := fun _ => f) (f := f) (fun _ => h.continuousAt.tendsto.comp tendsto_snd)

lemma D (h : Joint F f)
    (hf : Tendsto (fun i => (C.μ i).D v f) scales (𝓝 b)) :
    Tendsto (fun j => (C.μ j.1).D v (F j.2)) steps (𝓝 b) :=
  serial hf (fun i => ((C.μ i).bound_D _).tendsto (h.uniform (C.μ i).compact))

lemma D_zero (v : X × ℝ) (h : Joint F (fun _ => 0)) :
    Tendsto (fun j => (C.μ j.1).D v (F j.2)) steps (𝓝 0) :=
  C.D h (by simp)

lemma D_const (hf : Continuous f) (hs : Sampler.StrictSlope f (x,0) v b) :
    Tendsto (fun j => (C.μ j.1).D v f) steps (𝓝 b) :=
  (C.small.tendsto_D (.of_forall fun i => C.deriv i v) hf hs).comp
    (tendsto_fst.mono_left curry_le_prod)

lemma D_radial (h : Joint F f) (z : ℝ) (g : ℝ → ℝ) {K : NNReal}
    (hg : LipschitzWith K g)
    (hp : ∀ r : ℝ, 0 < r → ∀ t : ℝ, f (r • x,t) = r^2 * g ((z-t)/r^2)) :
    Tendsto (fun j => (C.μ j.1).D (x,-2*z) (F j.2)) steps (𝓝 (2*f (x,0))) := by
  apply C.D h
  have hs := radial_strictSlope (f ∘ plane x) g z hg hp
  simpa only [Function.comp_apply, plane, one_smul] using C.plane_limit h.continuous hs

end Collapse
end OAI.NumberTheory.BSD.C11.Slope

namespace OAI.NumberTheory.BSD.C11.Slope

open QHerm C10
open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace

variable {ι : Type} [Fintype ι]

/-- A definite test and probe, with its dual vector and radius. -/
structure Ray (a : ℝ) (X : QHerm ι) (x : QCol ι) where
  ha : 0 < a
  pd : X.PD
  y : QCol ι
  r : ℝ
  r_pos : 0 < r
  xy : xᴴ * y = 1
  Xy : X.m * y = r • x

namespace Ray

variable {a : ℝ} {X : QHerm ι} {x : QCol ι}

lemma nonempty (ha : 0 < a) (hX : X.PD) (hx : x ≠ 0) : Nonempty (Ray a X x) := by
  classical
  let r := ((X⁻¹).eval x)⁻¹
  refine ⟨⟨ha,hX,r • ((X⁻¹).m * x),r,inv_pos.mpr (hX.inv x hx), ?_, ?_⟩⟩
  · rw [Matrix.mul_smul, ← Matrix.mul_assoc]
    ext ⟨⟩ ⟨⟩ : 1
    rw [Matrix.smul_apply, ← coe_eval]
    ext <;> simp [r, (hX.inv x hx).ne']
  · rw [Matrix.mul_smul, ← Matrix.mul_assoc, hX.mul_inv, Matrix.one_mul]

variable (R : Ray a X x) (g : QHerm ι)

lemma inner_xy : ⟪x, R.y⟫ = 1 := by
  simp [Matrix.inner_eq_qtr', R.xy, Matrix.qtr_sum_diag]

lemma eval_y : X.eval R.y = R.r := by
  rw [eval, R.Xy, real_inner_smul_right, real_inner_comm, R.inner_xy, mul_one]

lemma le_r {t : ℝ} (h : t • rankOne x ≤ X) : t ≤ R.r := by
  have e := h R.y
  rw [R.eval_y, eval_smul, eval_rankOne, R.xy] at e
  simp [Matrix.frobenius_norm_sq] at e
  exact e

def split : QCol ι := g.m * x - g.eval x • R.y

lemma recombine : R.split g + g.eval x • R.y = g.m * x :=
  sub_add_cancel ..

lemma orthogonal : ⟪R.split g, X.m * R.y⟫ = 0 := by
  rw [R.Xy, real_inner_smul_right, real_inner_comm]
  simp [split, inner_sub_right, real_inner_smul_right, R.inner_xy, eval]

lemma eval_split (z : ℝ) :
    X.eval (R.split g + z • R.y) = X.eval (R.split g) + R.r * z^2 := by
  rw [eval_add_vec, eval_smul_vec, R.eval_y, Matrix.mul_smul,
    real_inner_smul_right, R.orthogonal]
  ring

/-- Weight of horizontal energy. -/
def w : ℝ := R.r * a⁻¹

lemma w_pos : 0 < R.w := mul_pos R.r_pos (inv_pos.mpr R.ha)

/-- Orthogonal bonus per unit mass (`K_I/m`). -/
def K : ℝ := a⁻¹ * X.eval (R.split g)

lemma K_nonneg : 0 ≤ R.K g :=
  mul_nonneg (inv_pos.mpr R.ha).le (nonneg_iff.mp R.pd.nonneg _)

lemma bonus :
    R.K g + R.w * (g.eval x)^2 = a⁻¹ * X.eval (g.m * x) := by
  rw [← R.recombine, R.eval_split, K, w]
  ring

lemma mixed_le {z : QCol ι} (h : rankOne z ≤ X) :
    a⁻¹ * ‖g.mix z x‖^2 ≤ R.K g + R.w * (g.eval x)^2 := by
  rw [R.bonus, norm_mix, Matrix.mul_assoc, ← eval_rankOne]
  exact mul_le_mul_of_nonneg_left (h _) (inv_pos.mpr R.ha).le

/-- Step vector for the dual inequality. -/
def v (z : ℝ) : QCol ι :=
  a⁻¹ • (R.split g + z • R.y)

/-- Drift direction at score z. -/
def T (z : ℝ) : QCol ι × ℝ :=
  (X.m * R.v g z, -a * X.eval (R.v g z))

lemma T_fst (z : ℝ) :
    (R.T g z).1 = a⁻¹ • (X.m * R.split g) + (R.w * z) • x := by
  simp only [T, v, Matrix.mul_smul, Matrix.mul_add, R.Xy, smul_add, smul_smul, w]
  congr 2
  ring

lemma T_snd (z : ℝ) :
    (R.T g z).2 = -R.K g - R.w * z^2 := by
  simp only [T, v, eval_smul_vec, R.eval_split, K, w]
  have := R.ha.ne'
  field_simp
  ring

/-- Directional derivative of the baseline difference, per unit mass. -/
lemma T_zero :
    2 * ⟪(R.T g 0).1, g.m * x⟫ + (R.T g 0).2 = R.K g := by
  have e : ⟪X.m * R.split g, g.m * x⟫ = X.eval (R.split g) := by
    rw [← R.recombine, inner_add_right, real_inner_smul_right, real_inner_comm R.y,
      X.inner_symm, R.orthogonal, mul_zero, add_zero, real_inner_comm, ← eval_eq_inner]
  rw [R.T_fst, mul_zero, zero_smul, add_zero, real_inner_smul_left, e, R.T_snd, K]
  ring

/-- Discrete jump of the derivative direction. -/
lemma T_sub (z z' : ℝ) :
    R.T g z - R.T g z' = (R.w * (z - z')) • (x, -(z + z')) := by
  apply Prod.ext
  · rw [Prod.fst_sub, Prod.smul_fst, R.T_fst, R.T_fst, add_sub_add_left_eq_sub, ← sub_smul,
      ← mul_sub]
  · rw [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, R.T_snd, R.T_snd]
    ring

/-- Strict slope of the baseline difference. -/
lemma strictSlope (m : ℝ) :
    Sampler.StrictSlope (fun w => m * (g.eval w.1 + w.2)) (x,0) (R.T g 0) (m * R.K g) := by
  let v := R.T g 0
  let G (z : (QCol ι × ℝ) × ℝ) := m * (2 * ⟪v.1,g.m * z.1.1⟫ + v.2 + z.2 * g.eval v.1)
  rw [← R.T_zero, show m * _ = G ((x,0),0) by simp [G,v]]
  have c : Continuous G := by unfold G; fun_prop
  refine (c.continuousAt.tendsto.mono_left
    (by conv_rhs => rw [nhds_prod_eq]
        exact Filter.prod_mono le_rfl nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin]
  rintro ⟨⟨y,s⟩,t⟩ (ht : t ≠ 0)
  simp only [G, v, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [eq_div_iff ht, add_comm y, eval_add_vec, eval_smul_vec, real_inner_smul_left]
  ring

end Ray
end OAI.NumberTheory.BSD.C11.Slope
