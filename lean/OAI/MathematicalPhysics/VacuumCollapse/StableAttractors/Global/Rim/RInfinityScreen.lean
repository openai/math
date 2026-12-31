module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRInfinityComparison
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Extensions.Filter.Tendsto

/-!
# Transport of the screen form (V.R4.2)

`Turn.affine`: given a local comparison, the relative conformal scale `a` is
constant along generators.

We work with parallel fields as a substitute for variations of generator labels.
To handle limited regularity we shift a generator path `x` in the standard
boundary to `x + s E` by a parallel edge-tangent vector E. In the competing
boundary the energy (using a C¹ extension of the metric trace) of the
transition's difference quotient has time derivative o(1). This uses transport
of the screen metric (= tangential Hessian condition); importantly, a potentially
singular term in the covariant derivative of that difference quotient, from lack
of regularity of `a`, is purely normal and pairs to o(1) with the quotient itself.
Thus in the limit the quadratic form on df E is constant, forcing `a` constant
too by conformality.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Rim

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped Accelerate

open Coord NullBoundary

namespace Screen
open Extensions

variable {R R' : Rim} {x : X 4} {I : Set ℝ} {s t : ℝ}

private lemma steady (hI : I.OrdConnected) {M : ℝ → ℝ → ℝ}
    (lim : ∀ t ∈ I, Tendsto (fun s => M s t) (𝓝[>] 0) (𝓝 (M 0 t)))
    (small : ∀ t ∈ I, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ z in 𝓝[I] t ×ˢ 𝓝[>] 0,
        ∃ d, HasDerivWithinAt (M z.2) d I z.1 ∧ ‖d‖ ≤ ε)
    {u} (ht : t ∈ I) (hu : u ∈ I) :
    M 0 u = M 0 t := by
  have deriv x (hx : x ∈ I) : HasDerivWithinAt (M 0) 0 I x := by
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨A, hA, B, hB, h⟩ := mem_prod_iff.mp (small x hx ε hε)
    obtain ⟨r, hr, sub⟩ := Metric.mem_nhdsWithin_iff.mp hA
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr)] with y hy hyr
    rw [smul_zero, sub_zero]
    apply le_of_tendsto ((lim y hy).sub (lim x hx)).norm
    filter_upwards [hB] with s hs
    choose! d hd hb using fun v (hv : v ∈ Metric.ball x r ∩ I) =>
      h (show (v, s) ∈ A ×ˢ B from ⟨sub hv, hs⟩)
    exact ((convex_ball _ _).inter hI.convex).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv => (hd v hv).mono inter_subset_right) hb ⟨Metric.mem_ball_self hr, hx⟩ ⟨hyr, hy⟩
  simpa [sub_eq_zero] using hI.convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    deriv (C := 0) (by simp) ht hu

/-- A reparametrized generator. -/
public structure Arc (R : Rim) (X₀ : ℝ → X 4) (b : ℝ → ℝ) (I : Set ℝ) : Prop where
  full : R.Full
  flat : R.Flat
  interval : I.OrdConnected
  edge : MapsTo X₀ I R.edge
  cont : ContinuousOn b I
  deriv : ∀ t ∈ I, HasDerivWithinAt X₀ (b t • R.N (X₀ t)) I t

variable {X₀ E : ℝ → X 4} {b : ℝ → ℝ}
  {f : X 4 → X 4} {a : X 4 → ℝ}

def Along (R : Rim) (X₀ : ℝ → X 4) (b : ℝ → ℝ) (E : ℝ → X 4) (I : Set ℝ) : Prop :=
  Parallel R.h X₀ (fun t => b t • R.N (X₀ t)) E I ∧
  ∀ t ∈ I, (R.h (X₀ t)).bil (R.N (X₀ t)) (E t) = 0

namespace Arc
variable (γ : Arc R X₀ b I)
include γ

lemma cx : ContinuousOn X₀ I := fun _ h => (γ.deriv _ h).continuousWithinAt

lemma metric (t) (ht : t ∈ I) : MetricAt 1 R.h (X₀ t) := γ.full _ (γ.edge ht).1

lemma exists_along (ht : t ∈ I) {v} (hv : (R.h (X₀ t)).bil (R.N (X₀ t)) v = 0) :
    ∃ E, Along R X₀ b E I ∧ E t = v := by
  have cn : ContinuousOn (R.N ∘ X₀) I := fun u hu =>
    (N_reg γ.full (γ.edge hu).1).continuousAt.tendsto.comp (γ.cx u hu)
  obtain ⟨E, p, rfl⟩ := exists_parallel γ.metric γ.cx (γ.cont.smul cn) γ.interval ht v
  have n : Parallel R.h X₀ (fun t => b t • R.N (X₀ t)) (R.N ∘ X₀) I := by
    intro u hu
    simpa [γ.flat _ (γ.edge hu)] using
      Conf.grad_cov (γ.metric u hu) (R.smooth _ (γ.edge hu).1) (γ.deriv u hu)
  exact ⟨E, ⟨p, fun _ hu => (n.bil p γ.metric γ.deriv γ.interval ht hu).trans hv⟩, rfl⟩

end Arc

lemma normal_cov (full : R.Full) (flat : R.Flat) (hx : x ∈ R.edge) {v} {c : ℝ} :
    CovAt R.h x (c • R.N x) E v I t ↔
    HasDerivWithinAt E (v + c • fderiv ℝ R.N x (E t)) I t := by
  have eq := Conf.fderiv_grad (full _ hx.1) (R.smooth _ hx.1) (E t)
  rw [CovAt, conn_smul, Mat.smul_mv, conn_symm (full _ hx.1), eq, flat _ hx]
  simp [N, sub_eq_add_neg]

section
variable (R)

/-- Error in direction of the shifted path, after extracting the shift factor s
and generator multiplier b. -/
def kick (x e : X 4) (s : ℝ) : X 4 :=
  fderiv ℝ R.N x e - slopeAt R.N x e s

/-- Second difference quotient of Ω. -/
def bend (x v : X 4) (s : ℝ) : ℝ :=
  slopeAt (fun z => slopeAt R.omega z.1 z.2.1 z.2.2)
    (x, v, (0:ℝ)) (0, 0, 1) s

end

lemma bend_cont (hx : x ∈ R.D) (v : X 4) :
    ContinuousAt (fun z => bend R z.1 z.2.1 z.2.2) (x,v,(0:ℝ)) := by
  have h : CAt 1 (fun z => slopeAt R.omega z.1 z.2.1 z.2.2) (x,v,0) :=
    contDiffAt_slopeAt contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd (R.smooth _ hx)
      (by simpa using! R.smooth _ hx)
  suffices CAt 0 (fun z => bend R z.1 z.2.1 z.2.2) (x,v,(0:ℝ)) from this.continuousAt
  exact contDiffAt_slopeAt (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk contDiffAt_const))
    contDiffAt_const contDiffAt_snd.snd h (by simpa)

lemma edge_taylor (hs : s ≠ 0) (hx : x ∈ R.edge) {v : X 4} (hv : x+s•v ∈ R.edge) :
    fderiv ℝ R.omega x v = -(s * bend R x v s) := by
  have h0 : slopeAt R.omega x v s = 0 := by simp [slopeAt, hs, hv.2, hx.2]
  rw [bend, ← smul_eq_mul, smul_slopeAt]
  simp [h0, slopeAt_zero]

abbrev Shade (R : Rim) := Shadow R.edge R.h R.omega

-- We will be explicit in R' to avoid inference issues.

variable (R R') (sh : Shade R')

local notation "n" => gradVec sh.g R'.omega

lemma shade_normal {y} (hy : y ∈ R'.edge) : R'.N y = n y := by
  rw [N, gradVec, gradVec, sh.agrees hy]

lemma tendsto_bil {y A B : X 4} (hy : y ∈ R'.edge)
    {ι : Type} {l : Filter ι} {Y E' F' : ι → X 4}
    (h : Tendsto Y l (𝓝 y)) (he : Tendsto E' l (𝓝 A)) (hf : Tendsto F' l (𝓝 B)) :
    Tendsto (fun i => (sh.g (Y i)).bil (E' i) (F' i)) l (𝓝 ((sh.g y).bil A B)) := by
  have m : CAt 1 (fun z : X 4 × X 4 × X 4 => sh.g z.1) (y, A, B) :=
    (sh.metric y hy).reg.chain contDiffAt_fst
  have c := m.bil contDiffAt_snd.fst contDiffAt_snd.snd
  have t := c.continuousAt.tendsto.comp (h.prodMk_nhds (he.prodMk_nhds hf))
  simpa only [Function.comp_def] using t

section
variable (f a)

/-- Regular part in the covariant derivative of the difference quotient
(after extracting b). -/
def wobble (x e : X 4) (s : ℝ) : X 4 :=
  a (x+s•e) • slopeAt (n ∘ f) x e s +
  fderiv ℝ f (x+s•e) (kick R x e s) +
  a x • (conn sh.g (f x) (n (f x))).mv (slopeAt f x e s)

/-- Expression for the energy derivative in which the otherwise
singular term is regularized using the edge constraint. -/
def flux (x e : X 4) (s : ℝ) : ℝ :=
  (sh.g (f x)).bil (wobble R R' f a sh x e s) (slopeAt f x e s) -
    (a (x+s•e) - a x) * bend R' (f x) (slopeAt f x e s) s

end

variable {R}

/-- Limit calculation. At the edge point the wobble tends to
a times ∇_v n (with the shadow metric), v = df(e). Its pairing
with v therefore vanishes by the shadow Hessian condition.
And the correction term in flux tends to zero by continuity of
the second difference quotient of Ω. -/
lemma flux_zero (full : R.Full) (h : R.Turn R' f a x) (y : f x ∈ R'.edge)
    {e : X 4} (tan : fderiv ℝ R'.omega (f x) (fderiv ℝ f x e) = 0)
    {ι : Type} {l : Filter ι} {X' E' : ι → X 4} {S : ι → ℝ}
    (hx : Tendsto X' l (𝓝 x)) (he : Tendsto E' l (𝓝 e)) (hs : Tendsto S l (𝓝 0)) :
    Tendsto (fun i => flux R R' f a sh (X' i) (E' i) (S i)) l (𝓝 0) := by
  have ht : Tendsto (fun i => X' i + S i • E' i) l (𝓝 x) := by simpa using hx.add (hs.smul he)
  have hy := h.reg.continuousAt.tendsto.comp hx
  have hv := slope_lim h.reg hx he hs
  have n₀ := N_reg full h.src
  have g := sh.metric _ y
  have sm := R'.smooth _ y.1
  have n₁ := Conf.c_grad g sm
  let : ContinuousEval (X 4 →L[ℝ] X 4) (X 4) (X 4) :=
    ⟨continuous_fst.clm_apply continuous_snd⟩
  have k := (((n₀.continuousAt_fderiv (by decide)).tendsto.comp hx).eval he).sub
    (slope_lim n₀ hx he hs)
  have fd := (h.reg.continuousAt_fderiv (by decide)).tendsto.comp ht

  have j := slope_lim (f := n ∘ f) (n₁.chain h.reg) hx he hs
  rw [fderiv_comp _ n₁.diff1 h.reg.diff1, ContinuousLinearMap.comp_apply] at j
  have cn := ((conn_reg (k := 0) g (n (f x))).continuousAt.tendsto.comp
    (hy.prodMk_nhds (n₁.continuousAt.tendsto.comp hy))).mv hv
  dsimp only [Function.uncurry] at cn
  have as₀ := h.cont.tendsto.comp hx
  have as₁ := h.cont.tendsto.comp ht
  have w := ((as₁.smul j).add (fd.eval k)).add (as₀.smul cn)
  rw [sub_self, map_zero, add_zero, ← smul_add, Conf.fderiv_grad g sm,
    conn_symm g, sub_add_cancel] at w
  have bend_lim := (bend_cont y.1 _).tendsto.comp (hy.prodMk_nhds (hv.prodMk_nhds hs))
  have lim := (tendsto_bil R' sh y hy w hv).sub ((as₁.sub as₀).mul bend_lim)
  rw [sub_self, zero_mul, sub_zero, Mat.bil_smul_left, g.isMetric.bil_inv_mv_left,
    dotProduct_comm, Mat.dot_tp_mv, ← Mat.bil_eq_dot,
    sh.transported _ y _ tan, smul_zero] at lim
  exact lim

variable (γ : Arc R X₀ b I) (field : Along R X₀ b E I)
include γ field

lemma offset (t) (ht : t ∈ I) (s : ℝ) :
    HasDerivWithinAt (fun t => X₀ t + s • E t)
      (b t • (R.N (X₀ t+s•E t) + s • kick R (X₀ t) (E t) s)) I t := by
  have p := (normal_cov γ.full γ.flat (γ.edge ht)).mp (field.1 t ht)
  apply ((γ.deriv t ht).add (p.const_smul s)).congr_deriv
  rw [kick, smul_sub, smul_slopeAt]
  module

variable (tr : ∀ t ∈ I, ∀ᶠ x in 𝓝 (X₀ t), R.Turn R' f a x)
include tr

omit field in
lemma target_edge (ht : t ∈ I) : f (X₀ t) ∈ R'.edge :=
  (tr t ht).self_of_nhds.edge.mpr (γ.edge ht)

local notation "vel" => (fun u => (b u * a (X₀ u)) • n (f (X₀ u)))

omit field in
lemma push (ht : t ∈ I) : HasDerivWithinAt (f ∘ X₀) (vel t) I t := by
  apply ((tr t ht).self_of_nhds.reg.diff1.hasFDerivAt.comp_hasDerivWithinAt t
    (γ.deriv t ht)).congr_deriv
  rw [map_smul, Turn.normal (tr t ht) (γ.edge ht),
    shade_normal R' sh (target_edge R' γ tr ht), smul_smul]

/-- The possible rough term is proportional to the generator. -/
lemma vary (ht : t ∈ I) (hs : s ≠ 0)
    (edge : X₀ t + s • E t ∈ R.edge)
    (h : ∀ᶠ x in 𝓝 (X₀ t + s • E t), R.Turn R' f a x) :
    CovAt sh.g (f (X₀ t)) (vel t) (fun u => slopeAt f (X₀ u) (E u) s)
      (b t • (wobble R R' f a sh (X₀ t) (E t) s +
          slopeAt a (X₀ t) (E t) s • n (f (X₀ t)))) I t := by

  let z := X₀ t + s • E t
  have d := h.self_of_nhds.reg.diff1.hasFDerivAt.comp_hasDerivWithinAt t
    (offset γ field t ht s)
  have e := (d.sub (push R' sh γ tr ht)).const_smul s⁻¹
  rw [map_smul, map_add, map_smul, Turn.normal h edge,
    shade_normal R' sh (h.self_of_nhds.edge.mpr edge)] at e
  rw [CovAt]
  rw [show (fun u => slopeAt f (X₀ u) (E u) s) =
    (fun u => s⁻¹ • (f (X₀ u + s • E u) - f (X₀ u))) by ext u; simp [slopeAt, hs]]
  apply e.congr_deriv
  rw [inv_smul_eq_iff₀ hs]
  have eq : n (f z) = s • slopeAt (n ∘ f) (X₀ t) (E t) s + n (f (X₀ t)) := by
    rw [smul_slopeAt, Function.comp_apply, Function.comp_apply, sub_add_cancel]
  have ea : a z = s * slopeAt a (X₀ t) (E t) s + a (X₀ t) := by
    rw [← smul_eq_mul, smul_slopeAt, sub_add_cancel]
  rw [wobble, eq, ea, conn_smul, Mat.smul_mv]
  module

local notation "V" => (fun s t => slopeAt f (X₀ t) (E t) s)
local notation "en" => (fun s t => Mat.bil (sh.g (f (X₀ t))) (V s t) (V s t))

lemma vary_energy (ht : t ∈ I) (hs : s ≠ 0)
    (edge : X₀ t + s • E t ∈ R.edge)
    (h : ∀ᶠ x in 𝓝 (X₀ t + s • E t), R.Turn R' f a x) :
    HasDerivWithinAt (en s) (2 * b t * flux R R' f a sh (X₀ t) (E t) s) I t := by
  have y := target_edge R' γ tr ht
  have y' : f (X₀ t) + s • V s t ∈ R'.edge := by
    rw [smul_slopeAt, add_sub_cancel]
    exact h.self_of_nhds.edge.mpr edge
  have g := sh.metric _ y
  have d := vary R' sh γ field tr ht hs edge h
  apply (d.bil (q := f ∘ X₀) d g (push R' sh γ tr ht)).congr_deriv
  dsimp only [Function.comp_apply]
  rw [g.symm.self_of_nhds.bil (V s t), Mat.bil_smul_left, Mat.bil_add_left,
    Mat.bil_smul_left _ (slopeAt a _ _ _), Conf.grad_bil g,
    edge_taylor hs y y', flux, ← smul_slopeAt]
  simp only [smul_eq_mul]
  ring

variable (std : R.Standard)
include std

omit tr in
lemma shifted_edge (ht : t ∈ I) (hx : X₀ t + s • E t ∈ R.D) :
    X₀ t + s • E t ∈ R.edge := by
  have xt := γ.edge ht
  have tz := (std.sign _ xt.1).2.mp xt
  have ez := (std.plane _ xt (E t)).mp ((N_bil xt.1 _).symm.trans (field.2 _ ht))
  exact (std.sign _ hx).2.mpr (by simp [tz, ez])

local notation "J" => (fun u => fderiv ℝ f (X₀ u) (E u))

include sh in
lemma energy {u} (ht : t ∈ I) (hu : u ∈ I) :
    (R'.h (f (X₀ u))).bil (J u) (J u) = (R'.h (f (X₀ t))).bil (J t) (J t) := by
  rw [← sh.agrees (target_edge R' γ tr hu), ← sh.agrees (target_edge R' γ tr ht)]
  suffices en 0 u = en 0 t by simpa only [slopeAt_zero]
  refine steady (M := en) γ.interval ?_ ?_ ht hu
  · intro v hv
    simp only [slopeAt_zero]
    have r := slope_lim (v := E v) (tr v hv).self_of_nhds.reg
      tendsto_const_nhds tendsto_const_nhds
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    exact tendsto_bil R' sh (target_edge R' γ tr hv) tendsto_const_nhds r r
  intro v hv ε hε
  have tan : fderiv ℝ R'.omega (f (X₀ v)) (J v) = 0 := by
    rw [← (tr v hv).self_of_nhds.dz, Turn.dz_edge (tr v hv) (γ.edge hv),
      ← N_bil (γ.edge hv).1, field.2 v hv, mul_zero]

  let l := 𝓝[I] v ×ˢ 𝓝[>] (0:ℝ)
  have h₁ : Tendsto Prod.fst l (𝓝[I] v) := tendsto_fst
  have h₂ : Tendsto Prod.snd l (𝓝 0) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hx := (γ.cx v hv).tendsto.comp h₁
  have he := (field.1.continuousOn v hv).tendsto.comp h₁
  have shifted : Tendsto (fun z => X₀ z.1 + z.2 • E z.1) l (𝓝 (X₀ v)) := by
    simpa using hx.add (h₂.smul he)
  have lim := flux_zero R' sh γ.full (tr v hv).self_of_nhds (target_edge R' γ tr hv)
    tan hx he h₂
  have d := ((((γ.cont v hv).tendsto.comp h₁).const_mul 2).mul lim).norm
  rw [mul_zero, norm_zero] at d
  filter_upwards [h₁.eventually self_mem_nhdsWithin, tendsto_snd.eventually self_mem_nhdsWithin,
    d.eventually (ge_mem_nhds hε), shifted.eventually (eventually_eventually_nhds.mpr (tr v hv))]
    with z hz hs small h
  exact ⟨_, vary_energy R' sh γ field tr hz (show 0 < z.2 from hs).ne'
    (shifted_edge γ field std hz h.self_of_nhds.src) h, small⟩

end Screen

open Screen

/-- The scale is constant on generators. -/
public theorem Turn.affine {R R' : Rim} {I : Set ℝ} {X₀ : ℝ → X 4} {b : ℝ → ℝ}
    {f : X 4 → X 4} {a : X 4 → ℝ}
    (γ : Arc R X₀ b I) (std : R.Standard) (sh : Shadow R'.edge R'.h R'.omega)
    (tr : ∀ t ∈ I, ∀ᶠ x in 𝓝 (X₀ t), R.Turn R' f a x)
    {t u} (ht : t ∈ I) (hu : u ∈ I) :
    a (X₀ t) = a (X₀ u) := by
  obtain ⟨v, tangent, spacelike⟩ := Projection.direction std (edge_side (γ.edge ht))
  obtain ⟨E, p, rfl⟩ := γ.exists_along ht ((N_bil (γ.edge ht).1 v).trans tangent)
  have t₁ := (tr t ht).self_of_nhds
  have t₂ := (tr u hu).self_of_nhds
  have eq := (energy R' sh γ p tr std ht hu).symm
  rw [t₁.metric (edge_side (γ.edge ht)), t₂.metric (edge_side (γ.edge hu)),
    p.1.bil p.1 γ.metric γ.deriv γ.interval ht hu] at eq
  exact (sq_eq_sq₀ t₁.pos.le t₂.pos.le).mp (mul_right_cancel₀ spacelike.ne' eq)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Rim
