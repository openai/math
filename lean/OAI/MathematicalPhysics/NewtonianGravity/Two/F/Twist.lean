module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.TwistSpec

import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Twist.Orbit
import OAI.MathematicalPhysics.NewtonianGravity.IntegralConv
import OAI.MathematicalPhysics.NewtonianGravity.JoinConv

/-!
## The fractional-order pumping argument

Let T(η,s) be smooth, with T(η,0)=f(e₀(η))
for smooth f, and nonzero derivative in s. On the mesh,
where η=(t²,t³), evaluate at s a nonzero multiple of t⁵.
Suppose e₀(η) is asymptotic to a nonzero multiple of t².
Then T(η,s) can't always vanish: else f exhibits
fractional behavior along the mesh.

Apply with T the twist scalar in an interpolation between
the actual binding function and a fixed dial. The phase mismatch
identity controls the variation of the actual binding:
its spatial differential is s * X, with s as above (on the mesh).
Here s includes the center scale σ squared; X is regular through
the zero-spin limit, defined from the nominal maps and a winding
weight.

Build the interpolation of bindings via the radial primitive of X
from the actual continued center. The nominal center at the binding
there agrees with the actual one by uniqueness. Thus the nominal and
actual twists can both be evaluated at this same center.

The derivative in the interpolation parameter is nonzero as desired:
it is nonzero even in the zero-spin limit. Indeed the limiting spatial
dependence in the binding is via the primitive of an affine one-form,
giving exactly the signal of the twist variation formula. All relevant
quantities converge smoothly.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Twist

open Filter Wind
open scoped ContDiff Topology

noncomputable section

/-- Factor through a single vanishing. -/
private lemma peel {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) (h : f 0 = 0) :
    ∃ g, ContDiffAt ℝ ∞ g 0 ∧ f =ᶠ[𝓝 0] fun x => x * g x := by
  have hL := ContDiffAt.secantL hf (show ∞ + 1 ≤ ∞ by decide)
  refine ⟨fun x => secantL f 0 x 1,
    (hL.fun_comp 0 (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const, ?_⟩
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (ContDiffAt.eventually_secantL_apply hf (by decide))] with x hx
  dsimp only [id] at hx
  rw [sub_zero, h, sub_zero] at hx
  rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, hx]

/-- Smooth functions cannot have noninteger leading power. -/
private lemma oddSample {ι : Type*} {l : Filter ι} [l.NeBot] {t x u v : ι → ℝ} {a b : ℝ}
    (ht : Tendsto t l (𝓝 0)) (hn : ∀ᶠ i in l, t i ≠ 0)
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b))
    (ha : a ≠ 0)
    (hx : ∀ᶠ i in l, x i = (t i)^2 * u i)
    (n : ℕ) {w : ι → ℝ} {c} {f : ℝ → ℝ}
    (hw : Tendsto w l (𝓝 c)) (hc : c ≠ 0)
    (hf : ContDiffAt ℝ ∞ f 0)
    (he : ∀ᶠ i in l, w i * f (x i) = (t i)^(2*n+1) * v i) :
    b = 0 := by
  have hxt : Tendsto x l (𝓝 0) := by
    simpa using (((ht.pow 2).mul hu).congr' (hx.mono fun _ h => h.symm))
  have h₀ : f 0 = 0 := by
    have e := tendsto_nhds_unique_of_eventuallyEq
      (hw.mul (hf.continuousAt.tendsto.comp hxt)) ((ht.pow (2*n+1)).mul hv) he
    rw [zero_pow (Nat.succ_ne_zero _), zero_mul] at e
    exact (mul_eq_zero.mp e).resolve_left hc
  obtain ⟨g, hg, hg'⟩ := peel hf h₀
  have key : ∀ᶠ i in l, t i * (w i * u i * g (x i)) = (t i)^(2*n) * v i := by
    filter_upwards [he, hx, hn, hxt.eventually hg'] with i e ex hne eg
    apply mul_left_cancel₀ hne
    rw [← mul_assoc, ← sq, ← mul_assoc, ← mul_assoc, mul_comm ((t i)^2),
      mul_assoc _ ((t i)^2), ← ex, mul_assoc, ← eg, e, pow_succ', mul_assoc]
  cases n with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, one_mul] at key
    have e := tendsto_nhds_unique_of_eventuallyEq
      (ht.mul ((hw.mul hu).mul (hg.continuousAt.tendsto.comp hxt))) hv key
    exact e.symm.trans (zero_mul _)
  | succ n =>
    apply oddSample ht hn hu hv ha hx n (hw.mul hu) (mul_ne_zero hc ha) hg
    filter_upwards [key, hn] with i e hne
    rw [Nat.mul_succ, pow_succ', mul_assoc (t i) ((t i)^(2*n+1))] at e
    exact mul_left_cancel₀ hne e

def step (c : ℝ) (η : Pair) : ℝ := η.1 * η.2 * c

lemma step_tendsto (c : ℝ) : Tendsto (step c) (𝓝 0) (𝓝 0) := by
  have h : Continuous (step c) :=
    (continuous_fst.mul continuous_snd).mul continuous_const
  simpa [step] using h.tendsto 0

private lemma mesh_cubic {η} (h : IsMesh η) : η.2 = (√η.1)^3 := by
  rw [h.snd_eq, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast h.fst_pos.le]
  norm_num

private lemma step_mesh (c : ℝ) {η} (h : IsMesh η) :
    step c η = (√η.1)^5 * c := by
  rw [step, mesh_cubic h, show 5 = 2 + 3 from rfl, pow_add, Real.sq_sqrt h.fst_pos.le]

private lemma axis {x : Pair → ℝ} (hx : ContDiffAt ℝ ∞ x 0) (hz : x 0 = 0)
    (hd : deriv (fun a => x (a, 0)) 0 ≠ 0) :
    ∃ u, ContinuousAt u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ η in 𝓝 0, IsMesh η → x η = (√η.1)^2 * u η := by
  refine ⟨fun η => secantL x 0 η (1, √η.1), ?_, ?_, ?_⟩
  · exact ((smoothThru (contDiffAt_const.prodMk contDiffAt_id)
      (ContDiffAt.secantL hx (by decide))).continuousAt.clm_apply
      (continuousAt_const.prodMk continuousAt_fst.sqrt) :)
  · dsimp only
    rw [secantL_self, Prod.fst_zero, Real.sqrt_zero]
    exact ((hx.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt (f := fun a => (a,0)) 0
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))).deriv.symm.trans_ne hd
  · filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
      (ContDiffAt.eventually_secantL_apply hx (by decide))] with η he h
    have e : (√η.1)^2 • ((1, √η.1) : Pair) = η :=
      Prod.ext ((mul_one _).trans (Real.sq_sqrt h.fst_pos.le))
        (((pow_succ _ 2).symm).trans (mesh_cubic h).symm)
    dsimp only [id] at he
    rw [sub_zero, hz, sub_zero] at he
    rw [← smul_eq_mul, ← map_smul, e, he]

lemma fractional {T : Pair × ℝ → ℝ} {f : ℝ → ℝ} {x : Pair → ℝ} {c : ℝ}
    (hT : ContDiffAt ℝ ∞ T (0, 0))
    (hd : deriv (fun s => T (0, s)) 0 ≠ 0)
    (hf : ContDiffAt ℝ ∞ f 0)
    (hx : ContDiffAt ℝ ∞ x 0) (hz : x 0 = 0)
    (hd' : deriv (fun a => x (a, 0)) 0 ≠ 0) (hc : c ≠ 0)
    (he : ∀ᶠ η in 𝓝 0, T (η, 0) = f (x η)) :
    ∃ᶠ η in 𝓝 0, IsMesh η ∧ T (η, step c η) ≠ 0 := by
  obtain ⟨u, hu, hu₀, hux⟩ := axis hx hz hd'
  by_contra! he'
  have hD : divLast T (0,0) ≠ 0 := by
    change deriv (T ∘ Prod.mk 0) 0 ≠ 0 at hd
    rw [((hT.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))).deriv] at hd
    rwa [divLast_zero]
  let l := 𝓝[{η | IsMesh η}] (0 : Pair)
  have : l.NeBot := (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    _ tendsto_mesh ((eventually_gt_atTop 0).mono fun _ hn => isMesh_mesh hn)).neBot
  have hm : ∀ᶠ η in l, IsMesh η := self_mem_nhdsWithin
  have ht : Tendsto (fun η => √η.1) l (𝓝 0) := by
    simpa using ((continuous_fst.sqrt).tendsto (0 : Pair)).mono_left
      (show l ≤ _ from nhdsWithin_le_nhds)
  have hn := hm.mono fun η h => (Real.sqrt_pos_of_pos h.fst_pos).ne'
  have hs := (tendsto_id.prodMk_nhds (step_tendsto c)).mono_left
    (show l ≤ _ from nhdsWithin_le_nhds)
  have hv := tendsto_const_nhds (x := c) |>.mul
    ((ContDiffAt.divLast (m := ∞) hT (by decide)).continuousAt.tendsto.comp hs)
  apply mul_ne_zero hc hD
  refine oddSample (x := x) ht hn
    (hu.tendsto.mono_left nhdsWithin_le_nhds) hv hu₀ ?_ 2
    (tendsto_const_nhds (x := -1)) (neg_ne_zero.mpr one_ne_zero) hf ?_
  · exact (hm.and (hux.filter_mono nhdsWithin_le_nhds)).mono fun _ h => h.2 h.1
  · filter_upwards [hm, he.filter_mono nhdsWithin_le_nhds, he'.filter_mono nhdsWithin_le_nhds,
      hs.eventually (ContDiffAt.eventually_smul_divLast hT (by decide))] with η h e e' eq
    dsimp only [id] at eq
    rw [e, e' h, zero_sub, smul_eq_mul] at eq
    rw [neg_one_mul, ← eq, ← mul_assoc, ← step_mesh c h]
    rfl

/-! ## The radial primitive -/

open Pair
open scoped FrameCache

def prim (X : Pair → Pair → ℝ) (x y : Pair) : ℝ :=
  ∫ t in (0:ℝ)..1, X (x + t • (y - x)) (y - x)

private lemma segment_near {P : Pair → Prop} {x} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ Set.uIcc (0:ℝ) 1, P (x + t • (y-x)) := by
  refine isCompact_uIcc.eventually_forall_of_forall_eventually fun t _ => ?_
  have hc : Continuous (fun z : Pair × ℝ => x + z.2 • (z.1-x)) :=
    continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))
  exact (hc.tendsto (x,t)).eventually (by dsimp; rw [sub_self, smul_zero, add_zero]; exact h)

open intervalIntegral

lemma prim_exact {X : Pair → Pair → ℝ} {x : Pair} {s : ℝ} {f : Pair → ℝ}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (h : ∀ᶠ y in 𝓝 x, ∀ v, fderiv ℝ f y v = s * X y v) :
    (fun y => f x + s * prim X x y) =ᶠ[𝓝 x] f := by
  filter_upwards [segment_near (hf.and h)] with y hy
  let g := fun t : ℝ => x + t • (y - x)
  change ∀ t ∈ _, ContDiffAt _ _ _ (g t) ∧ ∀ v, fderiv ℝ f (g t) v = s * X (g t) v at hy
  have hg (t) : HasDerivAt g (y-x) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y-x)).const_add x
  have hi : ContinuousOn (fun t => fderiv ℝ f (g t) (y-x)) (Set.uIcc 0 1) :=
    fun t ht => ((((hy t ht).1.continuousAt_fderiv (by decide)).comp
      (hg t).continuousAt).clm_apply continuousAt_const).continuousWithinAt
  have he := integral_eq_sub_of_hasDerivAt
    (fun t ht => ((hy t ht).1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
      t (hg t)) hi.intervalIntegrable
  rw [integral_congr (fun t ht => (hy t ht).2 (y-x)), integral_const_mul] at he
  change s * prim X x y = _ at he
  rw [he]
  simp [g]

private lemma int_affine (a b : ℝ) :
    ∫ t in (0:ℝ)..1, a + t * b = a + b / 2 := by
  let f := fun t : ℝ => t * a + t^2 * (b / 2)
  have hd (t) : HasDerivAt f (a + t*b) t := by
    have h := ((hasDerivAt_id' t).mul_const a).add ((hasDerivAt_pow 2 t).mul_const (b / 2))
    rw [show a + t*b = 1*a + ((2:ℕ):ℝ)*t^(2-1)*(b/2) by ring]
    exact h
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((continuous_const.add (continuous_id.mul continuous_const)).intervalIntegrable _ _)]
  simp [f]

lemma prim_affine {X : Pair → Pair → ℝ} {x} {ℓ : Pair →L[ℝ] ℝ} {κ : ℝ} {P : End}
    (h : ∀ᶠ y in 𝓝 x, ∀ v, X y v = ℓ v + κ * area (P (y-x)) v) :
    ∀ᶠ y in 𝓝 x, prim X x y =
      ℓ (y-x) + κ * area (P (y-x)) (y-x) / 2 := by
  filter_upwards [segment_near h] with y hy
  rw [prim, ← int_affine]
  refine integral_congr fun t ht => ?_
  rw [hy t ht, add_sub_cancel_left, map_smul, map_smul,
    smul_apply, smul_eq_mul, mul_left_comm κ]

section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

lemma prim_cv {p : P} {x : Pair} {a : Idx → P → Pair}
    {X : Idx → P → Pair → Pair → ℝ}
    (hx : CV (p, x, 0) (fun i z => X i z.1 z.2.1 z.2.2))
    (ha : CV p a) (h : a none p = x) :
    CV (p, x) (fun i z => prim (X i z.1) (a i z.1) z.2) := by
  let g := fun i (z : (P × Pair) × ℝ) =>
    X i z.1.1 (a i z.1.1 + z.2 • (z.1.2 - a i z.1.1)) (z.1.2 - a i z.1.1)
  have hg (t) : CV ((p,x), t) g := by
    have u := CV.id ((p,x), t)
    have au := u.fst.fst.post ha
    have v := u.fst.snd.sub au
    exact ((u.fst.fst.prod ((au.add (u.snd.smul v)).prod v)).thru hx (by simp [h]) :)
  exact ⟨(cConv_intervalIntegral (a := 0) (b := 1) (fun t _ => (hg t).conv) :)⟩

end

/-! ## Winding family with the phase mismatch identity -/

structure Pump where
  S : Station
  σs : ℕ → ℝ
  s : Seed
  /-- Nominal family at spin multiplier u and free dial e. -/
  nominal : Fam Pair
  /-- Binding for the wind parameters η. -/
  binding : Idx → (Pair × ℝ) × Pair → ℝ
  /-- Weight converting phase mismatch to dial differential, at u=1. -/
  weight : Idx → Pair × Pair → ℝ

namespace Pump

variable (p : Pump)

def actual : RealFam :=
  fun i z => p.nominal i ((z.1.2, p.binding i z), z.2)

def model : Fam ℝ :=
  fun i z => p.nominal i ((1, z.1), z.2)

def e (i : Idx) (z : Pair × Pair) : ℝ :=
  p.binding i ((z.1, 1), z.2)

def size (n : ℕ) (η : Pair) : ℝ := step (p.σs n ^ 2) η

def κ : ℝ := p.weight none (0, p.s.x)

def X (i : Idx) (η x v : Pair) : ℝ :=
  let a := p.e i (η,x)
  p.weight i (η,x) * area
    (deriv (fun b => (p.model i (b,x)).1) a)
    (fderiv ℝ (fun y => (p.model i (a,y)).1) x v)

structure Good : Prop where
  nominal : CV ((1,0), p.s.x) p.nominal
  limit : p.nominal none =ᶠ[𝓝 ((1,0), p.s.x)] fun z => p.s.base z.1.1 z.1.2 z.2
  binding : CV ((0,1), p.s.x) p.binding
  zero (i u y) : p.binding i ((0,u),y) = 0
  edge : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ → Pair, deriv (fun a => p.e n ((a,0), x a)) 0 ≠ 0
  weight : CV (0, p.s.x) p.weight
  κ : p.κ ≠ 0
  constant (y) : p.weight none (0,y) = p.κ
  flow : ∀ᶠ z in tail ((0 : Pair), p.s.x), ∀ v,
    fderiv ℝ (fun y => p.e z.1 (z.2.1,y)) z.2.2 v = p.size z.1 z.2.1 * p.X z.1 z.2.1 z.2.2 v
  mesh : ∀ᶠ z in tail ((0 : Pair), p.s.x), IsMesh z.2.1 →
    Covered p.S (p.σs z.1) (piece p.actual z.1 z.2.1) z.2.2

namespace Good

variable {p : Pump} (h : p.Good)
include h

lemma wound : Wound p.S p.σs p.s p.actual where
  cv := by
    have i := CV.id (((0 : Pair),(1 : ℝ)), p.s.x)
    exact (((i.fst.snd.prod h.binding).prod i.snd).thru h.nominal (by rw [h.zero]) :)
  eq := by
    filter_upwards [((continuous_fst.prodMk continuous_const).prodMk continuous_snd
      |>.tendsto _).eventually h.limit] with z hz
    rw [piece, actual, h.zero]
    exact hz
  mesh := h.mesh

lemma model_limit :
    p.model none =ᶠ[𝓝 (0, p.s.x)] fun z => p.s.base 1 z.1 z.2 :=
  (((continuous_const.prodMk continuous_fst).prodMk continuous_snd
    |>.tendsto (0, p.s.x)).eventually h.limit :)

lemma model : Based p.s 0 p.model where
  cv := by
    have i := CV.id ((0 : ℝ), p.s.x)
    exact ((((CV.const 1).prod i.fst).prod i.snd).post h.nominal :)
  eq := ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.model_limit :)

lemma e_cv : CV (0, p.s.x) p.e := by
  have i := CV.id ((0 : Pair), p.s.x)
  exact (((i.fst.prod (CV.const 1)).prod i.snd).post h.binding :)

lemma e_zero (i y) : p.e i (0,y) = 0 := h.zero i 1 y

lemma X_cv : CV (0, p.s.x, 0) (fun i z => p.X i z.1 z.2.1 z.2.2) := by
  have sw := CV.id (p.s.x, (0 : ℝ))
  have de := ((sw.snd.prod sw.fst).post h.model.cv).fst.derivRight
  have dx := h.model.cv.fst.partialRight
  have i := CV.id ((0 : Pair), p.s.x, (0 : Pair))
  have j := i.fst.prod i.snd.fst
  have a := j.post h.e_cv
  have dy := ((a.prod i.snd.fst).thru dx (by rw [h.e_zero])).app i.snd.snd
  have db := (i.snd.fst.prod a).thru de (by rw [h.e_zero])
  exact ((j.post h.weight).mul ((db.clm area).app dy) :)

end Good

/-! ### Limiting radial primitive is quadratic -/

end Pump
namespace Seed

variable (s : Seed)

def velocity (y : Pair) : Pair :=
  deriv (fun e => (s.both 1 e).1) 0 + s.A (s.P y)

lemma smooth_path : ContDiffAt ℝ ∞ (s.both 1) 0 :=
  (smoothThru (contDiffAt_const.prodMk contDiffAt_id) s.smooth :)

lemma base_velocity (y : Pair) :
    deriv (fun e => (s.base 1 e y).1) 0 = s.velocity y := by
  have ha : HasDerivAt (fun e => (s.both 1 e).2.1) (s.A * s.P) 0 :=
    ((ContinuousLinearMap.fst ℝ End End).hasFDerivAt.comp_hasDerivAt 0 s.active.slope :)
  have h := ha.clm_apply (hasDerivAt_const _ y)
  rw [map_zero, add_zero] at h
  exact ((s.smooth_path.fst.differentiableAt (by decide)).hasDerivAt.add h).deriv

lemma base_space (y : Pair) :
    fderiv ℝ (fun z => (s.base 1 0 z).1) y = s.A :=
  ((s.A.hasFDerivAt.const_add (s.both 1 0).1).fderiv :)

def n (e : ℝ) : End := (s.both 1 e).2.2

lemma velocity_area (y v : Pair) :
    area (s.velocity y) (s.A v) =
      area (s.velocity s.x) (s.A v) + area (s.P (y-s.x)) v := by
  have e : s.velocity y = s.velocity s.x + s.A (s.P (y-s.x)) := by
    rw [velocity, velocity, add_assoc, ← map_add, ← map_add, add_sub_cancel]
  rw [e, map_add, add_apply, area_map, s.good.1, one_mul]

end Seed
namespace Pump

def lin (p : Pump) : Pair →L[ℝ] ℝ :=
  p.κ • ((area (p.s.velocity p.s.x)).comp p.s.A)

lemma Good.X_affine {p : Pump} (h : p.Good) :
    ∀ᶠ y in 𝓝 p.s.x, ∀ v, p.X none 0 y v =
      p.lin v + p.κ * area (p.s.P (y - p.s.x)) v := by
  filter_upwards [((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    h.model_limit.eventually_nhds)] with y hy v
  have he : (fun b => (p.model none (b,y)).1) =ᶠ[𝓝 0] fun b => (p.s.base 1 b y).1 :=
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hy).mono fun _ h =>
      congrArg Prod.fst h
  have hx : (fun z => (p.model none (0,z)).1) =ᶠ[𝓝 y] fun z => (p.s.base 1 0 z).1 :=
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hy).mono fun _ h =>
      congrArg Prod.fst h
  dsimp only [X]
  rw [h.constant, h.e_zero, he.deriv_eq, hx.fderiv_eq,
    p.s.base_velocity, p.s.base_space, p.s.velocity_area, mul_add]
  rfl

/-! ### Interpolate to the nominal twist at the central dial -/

abbrev Centers := Idx → Pair × ℝ → Pair

section
variable (p : Pump) (c : Centers)

/-- Actual continued center at spin multiplier one. -/
def point (i : Idx) (η : Pair) := c i (η, 1)

/-- Actual binding at the center. -/
def e₀ (i : Idx) (η : Pair) := p.e i (η, point c i η)

/-- Interpolating bindings and maps by a new parameter r. -/
def blend (i : Idx) (z : (Pair × ℝ) × Pair) : ℝ :=
  p.e₀ c i z.1.1 + z.1.2 * prim (p.X i z.1.1) (point c i z.1.1) z.2

def mix : RealFam :=
  fun i z => p.model i (p.blend c i z, z.2)

def T (i : Idx) (z : Pair × ℝ) : ℝ :=
  (jet p.s.ref (fun y => p.mix c i (z, y)) (point c i z.1)).twist

/-- Mixed germ at zero wind parameters. -/
def germ (r : ℝ) : Maps := fun y => p.mix c none ((0,r), y)

lemma blend_zero (i η y) : p.blend c i ((η,0),y) = p.e₀ c i η := by simp [blend]

end

namespace Good

variable {p : Pump} {c : Centers}
  (h : p.Good) (o : Orbit p.s (0,1) p.actual c)

include o in
lemma cvPoint : CV 0 (point c) :=
  (((CV.id (0 : Pair)).prod (CV.const 1)).post o.center :)

include h

lemma e₀_zero (c i) : p.e₀ c i 0 = 0 := h.e_zero _ _

lemma blend_origin (c i y) : p.blend c i ((0,0),y) = 0 := by
  rw [blend_zero, h.e₀_zero]

include o

lemma cvE₀ : CV 0 (p.e₀ c) :=
  (((CV.id (0 : Pair)).prod (cvPoint o)).thru h.e_cv (Prod.ext rfl o.x) :)

lemma cvBlend : CV ((0,0), p.s.x) (p.blend c) := by
  have hp := prim_cv (X := p.X) h.X_cv (cvPoint o) o.x
  have j := CV.id (((0 : Pair), (0 : ℝ)), p.s.x)
  exact ((j.fst.fst.post (h.cvE₀ o)).add
    (j.fst.snd.mul ((j.fst.fst.prod j.snd).post hp)) :)

lemma mixed : Based p.s (0,0) (p.mix c) where
  cv := by
    have j := CV.id (((0 : Pair), (0 : ℝ)), p.s.x)
    exact (((h.cvBlend o).prod j.snd).thru h.model.cv (by rw [h.blend_origin]) :)
  eq := by
    filter_upwards [h.model.eq] with y hy
    rw [mix, h.blend_origin]
    exact hy

lemma cvT : CV (0,0) (p.T c) := by
  have i := CV.id ((0 : Pair), (0 : ℝ))
  exact (((h.mixed o).family (i.fst.post (cvPoint o)) o.x).twist :)

/-! ### Nonzero response -/

lemma smooth_germ :
    ∀ᶠ z in 𝓝 (0,p.s.x), ContDiffAt ℝ ∞ (fun z => p.germ c z.1 z.2) z := by
  have i := CV.id ((0 : ℝ), p.s.x)
  have v := (((CV.const 0).prod i.fst).prod i.snd).post (h.mixed o).cv
  exact v.conv.eventually.mono fun _ a => a.contDiffAt

lemma signal : Signal p.s.x (p.germ c) p.s.n p.lin p.s.P (p.κ / 2) := by
  refine Eventually.of_forall fun r v => ?_
  let b := fun t : ℝ => t * (r * p.lin v) +
    t^2 * (r * ((p.κ / 2) * area (p.s.P v) v))
  have hb : Tendsto b (𝓝 0) (𝓝 0) := by
    have hc : Continuous b :=
      (continuous_id.mul continuous_const).add ((continuous_id.pow 2).mul continuous_const)
    simpa [b] using hc.tendsto 0
  have hy : Tendsto (fun t : ℝ => p.s.x + t • v) (𝓝 0) (𝓝 p.s.x) := by
    simpa using tendsto_const_nhds (x := p.s.x) |>.add
      ((tendsto_id (x := 𝓝 (0 : ℝ))).smul (tendsto_const_nhds (x := v)))
  filter_upwards [(hb.prodMk_nhds hy).eventually h.model_limit,
    hy.eventually (prim_affine h.X_affine)] with t he hp
  have eq : p.blend c none ((0,r), p.s.x + t • v) = b t := by
    rw [blend, h.e₀_zero, zero_add, show point c none 0 = p.s.x from o.x, hp,
      add_sub_cancel_left, map_smul, map_smul, map_smul, map_smul, smul_apply]
    simp only [b, smul_eq_mul]
    ring
  rw [germ, mix, eq]
  exact congrArg Prod.snd he

lemma response : deriv (fun r => p.T c none (0,r)) 0 ≠ 0 := by
  dsimp only [T]
  rw [show point c none 0 = p.s.x from o.x]
  exact variation p.s.aimed p.s.good.2 (div_ne_zero h.κ (by norm_num))
    (h.smooth_germ o) (jet_flat p.s.ref (h.mixed o).eq)
    p.s.smooth_path.snd.snd
    ((ContinuousLinearMap.snd ℝ End End).hasFDerivAt.comp_hasDerivAt 0 p.s.active.slope)
    (h.signal o)

/-! ### Endpoints of the interpolation -/

omit h in
lemma point_tendsto :
    Tendsto (fun z => point c z.1 z.2) (tail (0 : Pair)) (𝓝 p.s.x) := by
  have hp := (cvPoint o).conv.tendsto
  rw [show point c none 0 = p.s.x from o.x] at hp
  exact hp

lemma T_nominal {d} (od : Orbit p.s 0 p.model d) :
    ∀ᶠ z in tail (0 : Pair),
      p.T c z.1 (z.2,0) = (data p.s p.model d z.1 (p.e₀ c z.1 z.2)).twist := by
  have he := (h.cvE₀ o).conv.tendsto
  rw [h.e₀_zero] at he
  filter_upwards [(tail_move (he.prodMk_nhds (point_tendsto o))).eventually od.unique,
    (tail_move ((tail_snd _).prodMk_nhds tendsto_const_nhds)).eventually o.fixed]
    with z hu hz
  have eq : point c z.1 z.2 = d z.1 (p.e₀ c z.1 z.2) := hu hz
  simp only [T, mix, blend_zero, eq]
  rfl

lemma blend_exact :
    ∀ᶠ z in tail (0 : Pair),
      (fun y => p.blend c z.1 ((z.2, p.size z.1 z.2), y)) =ᶠ[𝓝 (point c z.1 z.2)]
      fun y => p.e z.1 (z.2,y) := by
  have hp := tail_move ((tail_snd _).prodMk_nhds (point_tendsto o))
  filter_upwards [hp.eventually (tail_local h.e_cv.conv.eventually_contDiffAt),
    hp.eventually (tail_local h.flow)] with z hs hd
  have hh := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hd
  dsimp only [id] at hh
  refine prim_exact ?_ hh
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hs] with y hy
  exact (smoothThru (contDiffAt_const.prodMk contDiffAt_id) hy :)

lemma T_actual :
    ∀ᶠ z in tail (0 : Pair), p.T c z.1 (z.2, p.size z.1 z.2) =
      (data p.s p.actual c z.1 (z.2,1)).twist := by
  filter_upwards [h.blend_exact o] with z hz
  refine congrArg Data.twist (jet_congr _ ?_)
  filter_upwards [hz] with y hy
  rw [mix, hy]
  rfl

omit h o in
private lemma core {P : Type*} [TopologicalSpace P] {x : P} {Q : ℕ × P → Prop}
    (hq : ∀ᶠ z in tail x, Q z) : ∀ᶠ n in atTop, Q (n,x) :=
  (tail_curry hq).mono fun _ h => h.self_of_nhds

omit o in
theorem result (hσ : SmallSpin p.σs) :
    ∀ᶠ R in atTop, ∀ᶠ n in atTop, Twisted (p.S.setup (p.σs n) R) := by
  obtain ⟨c,o⟩ := h.wound.based.orbit
  obtain ⟨d,od⟩ := h.model.orbit
  apply h.wound.result o hσ
  have ht := h.cvT o
  filter_upwards [core ht.conv.eventually_contDiffAt,
    core (ht.derivRight.conv.tendsto.eventually_ne (h.response o)),
    core od.fam.twist.conv.eventually_contDiffAt, core (h.cvE₀ o).conv.eventually_contDiffAt,
    h.edge, tail_curry (h.T_nominal o od), tail_curry (h.T_actual o)]
    with n hT hd hf hx hedge he ha
  have hfreq := fractional hT hd hf hx (h.e₀_zero c n)
    (hedge (fun a => point c n (a,0))) (pow_ne_zero 2 (hσ.pos n).ne') he
  exact (hfreq.and_eventually ha).mono fun _ hh => ⟨hh.1.1, hh.2 ▸ hh.1.2⟩

end Good
end Pump
end
end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Twist

/-! ## Assembly -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Twist

noncomputable section

open Pair Filter Wind Cross
open scoped Topology ContDiff PortCache FrameCache

/-! ## A single join -/

def inlet (x : Pair) : Port 3 := ((x,0), 0)

def both (F G : Cross 3) (b : ℝ) (z : Center 3) : Center 3 :=
  (F.product G (z,0) b).1

def summary (F G : Cross 3) (b : ℝ) (x : Pair) : Pair × End :=
  ((both F G b (x,0)).1, (FrmLin.restrict (fderiv ℝ (both F G b) (x,0))).2)

structure Match (σ : ℝ) (F G : Cross 3) (p η x : Pair) : Prop where
  reg : F.RegularAt G p η (inlet x)
  lf : F.SympAt σ (F.linkL G p η (inlet x))
  rt : G.SympAt σ (F.linkR G p η (inlet x))
  lp : F.PlanarAt (F.linkL G p η (inlet x))
  rp : G.PlanarAt (F.linkR G p η (inlet x))

namespace Match

variable {σ : ℝ} {F G : Cross 3} {p η x : Pair}
  (m : Match σ F G p η x)
local notation "b" => F.link G p η (inlet x)
include m

lemma dial_diff : DifferentiableAt ℝ (F.dial G b) (inlet x) :=
  (m.lf.dial m.rt).diff

lemma both_deriv : HasFDerivAt (both F G b) ((F.dial G b).block (inlet x)) (x,0) :=
  (hasFDerivAt_block m.dial_diff :)

lemma read :
    readout (F.join G p η) x = summary F G b x := by
  rw [summary, m.both_deriv.fderiv, restrict_dial m.lp m.rp m.lf.diff m.rt.diff rfl]
  exact Prod.ext rfl (normal_via m.lp m.rp m.lf.diff m.rt.diff m.reg.diff rfl)

lemma derivative_space (v : Pair) :
    fderiv ℝ (both F G b) (x,0) (v,0) =
      (fderiv ℝ (fun y => (summary F G b y).1) x v, 0) := by
  have hp : (F.dial G b).PlanarAt (inlet x) :=
    m.lp.via (B := fun _ => b) m.rp m.lf.diff.continuousAt continuousAt_const
  rw [m.both_deriv.fderiv]
  refine Prod.ext ?_ ?_
  · have h := m.both_deriv.comp (f := fun y => (y,0)) x (hasFDerivAt_prodMk_left ..)
    exact (DFunLike.congr_fun h.fst.fderiv v).symm
  · exact (hp.north m.dial_diff rfl ((v,0),0)).trans (map_zero _)

lemma derivative_dial :
    (deriv (fun a => (F.product G (inlet x) a).1) b).1 =
      deriv (fun a => (summary F G a x).1) b := by
  have hd := (Dx_product m.lf.diff m.rt.diff 0 0).diff
  have hd' := (hd.hasFDerivAt.comp b (hasFDerivAt_prodMk_right ..)).fst
  exact (congrArg Prod.fst hd'.hasDerivAt.deriv).trans hd'.fst.hasDerivAt.deriv.symm

lemma gap (v : Pair) :
    fderiv ℝ (fun z => F.gap G (z,0) b) (x,0) (v,0) =
      σ^2 * area (deriv (fun a => (summary F G a x).1) b)
        (fderiv ℝ (fun y => (summary F G b y).1) x v) := by
  refine (m.lf.gap m.rt (v,0)).trans ?_
  change σ^2 * centerForm 3 _ (fderiv ℝ (both F G b) (x,0) (v,0)) = _
  rw [m.derivative_space, centerForm_three, Symp.prodForm_apply, m.derivative_dial]
  dsimp only
  rw [map_zero, add_zero]

lemma diff : DifferentiableAt ℝ (fun z => F.link G p η (z,0)) (x,0) :=
  (m.reg.diff.comp (f := fun z => (z,0)) (x,0) (differentiableAt_id.prodMk
    (differentiableAt_const _)) :)

lemma derivative (v : Center 3) :
    fderiv ℝ (fun z => F.link G p η (z,0)) (x,0) v =
      (η.1 * η.2 * F.ratio G p η (inlet x)) *
        fderiv ℝ (fun z => F.gap G (z,0) b) (x,0) v := by
  have hr : Root p η (F.gap G (inlet x)) b := ⟨m.reg.self, m.reg.pos⟩
  refine hr.cancel (fderiv_link (g := fun z => F.gap G (z,0)) m.diff ?_ ?_ v)
  · exact ((Dx_gap m.lf.diff m.rt.diff 0 0).diff.comp
      (f := fun z => ((z.1,0),z.2)) ((x,0),b)
      ((differentiableAt_fst.prodMk (differentiableAt_const _)).prodMk differentiableAt_snd) :)
  · exact (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually m.reg.joins

lemma flow (v : Pair) :
    fderiv ℝ (fun y => F.link G p η (inlet y)) x v =
      step (σ^2) η *
        (F.ratio G p η (inlet x) * area (deriv (fun a => (summary F G a x).1) b)
          (fderiv ℝ (fun y => (summary F G b y).1) x v)) := by
  have hd := m.diff.hasFDerivAt.comp (f := fun y => (y,0)) x (hasFDerivAt_prodMk_left ..)
  refine (DFunLike.congr_fun hd.fderiv v).trans ((m.derivative (v,0)).trans ?_)
  rw [m.gap, mul_assoc, mul_left_comm _ (σ^2), ← mul_assoc, step]

end Match

lemma edge {p : Pair} (hp : Pos p) (F G : Cross 3) (z : ℝ → Port 3) :
    deriv (fun a => F.link G p (a,0) (z a)) 0 ≠ 0 := by
  have hz : (fun a => F.link G p (a,0) (z a)) = fun a => wb p (a,0) 0 :=
    funext fun a => link_const F G p (a,0) rfl _
  have hd := hasFDerivAt_prodMk_left (𝕜 := ℝ) (0:ℝ) (0:ℝ)
  rw [hz, deriv, fderiv_wb_zero (differentiableAt_const _) hd.differentiableAt
    (differentiableAt_const _) hp rfl, hd.fderiv]
  exact mul_ne_zero hp.regular_zero.factor_pos.ne' one_ne_zero

/-! ## Varying spin, on the mesh -/

lemma continuous_inlet : Continuous inlet :=
  (continuous_id.prodMk continuous_const).prodMk continuous_const

structure Ready (S : Station) (σ : ℝ) (η : Pair) (F G : ℝ → Cross 3)
    (w : ℝ × Port 3) : Prop where
  lf : (S.setup σ 0).Scaled F (𝓝 (linkLFam F G (fun _ => S.par) (fun _ => η) w))
  rt : (S.setup σ 0).Scaled G (𝓝 (linkRFam F G (fun _ => S.par) (fun _ => η) w))
  join : Joinable ∞ F G (fun _ => S.par) (fun _ => η) w

namespace Ready

variable {S : Station} {σ : ℝ} {η : Pair} {F G : ℝ → Cross 3} {u x}

lemma matched (r : Ready S σ η F G (u, inlet x)) :
    Match σ (F u) (G u) S.par η x :=
  ⟨r.join.regular, r.lf.passes.sympAt, r.rt.passes.sympAt,
    r.lf.passes.planarAt, r.rt.passes.planarAt⟩

lemma covered (hs : S.Good) (hm : IsMesh η)
    (h : ∀ᶠ w in 𝓝 (1,inlet x), Ready S σ η F G w) :
    Covered S σ
      (fun z => summary (F z.1) (G z.1) ((F z.1).link (G z.1) S.par η (inlet z.2)) z.2)
      x := by
  have r := h.self_of_nhds
  refine ⟨_, r.lf.join_nhds r.rt hs.seam (h.mono fun _ r => r.join)
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => hm), ?_⟩
  have ht := (continuous_fst.prodMk (continuous_inlet.comp continuous_snd)).tendsto
    ((1 : ℝ), x)
  exact (ht.eventually h).mono fun _ a => a.matched.read

end Ready

/-! ## Realize an aimed seed -/

open Density

abbrev Pass := Idx → ℝ → Cross 3

structure Shaped (S : Station) (σs : ℕ → ℝ) (f : Shape) (x : Center 3)
    (F : Pass) : Prop where
  cv : CV (1,x,0) (fun i z => F i z.1 z.2)
  limit : ∀ᶠ z : ℝ × Port 3 in 𝓝 (1,x,0),
    (F none z.1 z.2).1 = (f (z.1, z.2.2)).action z.2.1
  genuine : ∀ᶠ z in tail (1,x,0), (S.setup (σs z.1) 0).Scaled (F z.1) (𝓝 z.2)

lemma shaped {S σs f} (h : Available S σs f) (x) : ∃ F, Shaped S σs f x F := by
  obtain ⟨F, Fn, hl, hc, U, hU, hg⟩ := h.approx x
  refine ⟨fun i => i.elim F Fn, ⟨hc⟩, hl, ?_⟩
  filter_upwards [(tail_fst _).eventually hg, (tail_snd _).eventually
    (eventually_eventually_nhds.mpr hU)] with z hg hz
  exact hg.mono (le_principal_iff.mpr hz)

structure Dial where
  S : Station
  σs : ℕ → ℝ
  s : Seed
  F : Pass
  G : Pass
  good : S.Good
  left : Shaped S σs s.f (s.x,0) F
  right : Shaped S σs s.g (F none 1 (inlet s.x)).1 G

namespace Dial

variable (d : Dial)

def pump : Pump where
  S := d.S
  σs := d.σs
  s := d.s
  nominal i z := summary (d.F i z.1.1) (d.G i z.1.1) z.1.2 z.2
  binding i z := (d.F i z.1.2).link (d.G i z.1.2) d.S.par z.1.1 (inlet z.2)
  weight i z := (d.F i 1).ratio (d.G i 1) d.S.par z.1 (inlet z.2)

/-! ### Nominal map -/

abbrev Window := Pair × Center 3

def base : Window := ((1,0), d.s.x, 0)

def inL (z : Window) : ℝ × Port 3 := (z.1.1, z.2, 0, z.1.2)

def inR (i : Idx) (z : Window) : ℝ × Port 3 :=
  (z.1.1, (d.F i z.1.1 (inL z).2).1, z.1.2, 0)

def total (i : Idx) (z : Window) : Center 3 :=
  both (d.F i z.1.1) (d.G i z.1.1) z.1.2 z.2

lemma cvL : CV d.base (fun _ => inL) := by
  have z := CV.id d.base
  exact (z.fst.fst.prod (z.snd.prod ((CV.const (0:ℝ)).prod z.fst.snd)) :)

lemma cvR : CV d.base d.inR := by
  have z := CV.id d.base
  have mid := (d.cvL.post d.left.cv).fst
  exact (z.fst.fst.prod (mid.prod (z.fst.snd.prod (CV.const (0:ℝ)))) :)

lemma cvTotal : CV d.base d.total :=
  ((d.cvR.post d.right.cv).fst :)

lemma limitTotal :
    ∀ᶠ z in 𝓝 d.base, d.total none z = (d.s.both z.1.1 z.1.2).action z.2 := by
  filter_upwards [d.cvL.conv.contDiffAt.continuousAt.eventually d.left.limit,
    d.cvR.conv.contDiffAt.continuousAt.eventually d.right.limit]
    with z hl hr
  refine hr.trans ?_
  rw [Seed.both, Density.dial, Frm.after_action, ← show
    (d.F none z.1.1 (inL z).2).1 = (d.s.f (z.1.1,0,z.1.2)).action z.2 from hl]
  rfl

lemma cvNominal : CV ((1,0), d.s.x) d.pump.nominal := by
  have i := CV.id (((1,0) : Pair), d.s.x)
  have w := i.fst.prod (i.snd.prod (CV.const (0:Pair)))
  have jac := w.post d.cvTotal.partialRight
  exact ((w.post d.cvTotal).fst.prod (jac.clm FrmLin.restrict).snd :)

lemma limitNominal :
    d.pump.nominal none =ᶠ[𝓝 ((1,0), d.s.x)] fun z => d.s.base z.1.1 z.1.2 z.2 := by
  have ht : Tendsto (fun z => (z.1, z.2, 0)) (𝓝 ((1,0), d.s.x)) (𝓝 d.base) :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_const) |>.tendsto _
  filter_upwards [ht.eventually (eventually_eventually_nhds.mpr d.limitTotal)] with z hz
  have e : both (d.F none z.1.1) (d.G none z.1.1) z.1.2 =ᶠ[𝓝 (z.2,0)]
      (d.s.both z.1.1 z.1.2).action :=
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hz :)
  dsimp only [pump, summary]
  rw [e.eq_of_nhds, e.fderiv_eq, (Frm.hasFDeriv_action ..).fderiv, FrmLin.restrict_full]
  rfl

/-! ### Join with dial parameters -/

abbrev Par := Pair × ℝ

def center : Par × Port 3 := ((0,1), inlet d.s.x)

def over (f : Pass) (i : Idx) (a : Par) : Cross 3 := f i a.2

def par (_ : Par) := d.S.par

lemma joined : JoinConv ∞ atTop d.center
    (fun n : ℕ => over d.F n) (fun n => over d.G n) (fun _ => d.par) (fun _ => Prod.fst)
    (over d.F none) (over d.G none) d.par Prod.fst := by
  apply joinConv (by decide)
  · have z := CV.id (toLeft d.center 0)
    exact (((z.fst.snd.prod z.snd).post d.left.cv).conv :)
  · have z := CV.id (toRight (over d.F none) d.center 0)
    exact (((z.fst.snd.prod z.snd).post d.right.cv).conv :)
  · exact (CV.const d.S.par).conv
  · exact (CV.id _).fst.conv
  · exact d.good.par_pos
  · rfl

lemma cvBinding : CV ((0,1), d.s.x) d.pump.binding := by
  have z := CV.id (((0,1) : Par), d.s.x)
  have w := z.fst.prod ((z.snd.prod (CV.const (0:Pair))).prod (CV.const (0:Pair)))
  exact ⟨(w.conv.post d.joined.link :)⟩

lemma cvWeight : CV (0, d.s.x) d.pump.weight := by
  have z := CV.id ((0 : Pair), d.s.x)
  have w := (z.fst.prod (CV.const (1:ℝ))).prod
    ((z.snd.prod (CV.const (0:Pair))).prod (CV.const (0:Pair)))
  exact ⟨(w.conv.post (d.joined.ratio (by decide)) :)⟩

lemma weight_zero (i y) : d.pump.weight i (0,y) = Wind.slope d.S.par 0 0 :=
  Cross.ratio_zero ..

lemma ready : ∀ᶠ z in tail d.center,
    Ready d.S (d.σs z.1) z.2.1.1 (d.F z.1) (d.G z.1) (z.2.1.2, z.2.2) := by
  have hc : Continuous (fun z : Par × Port 3 => (z.1.2, z.2)) :=
    continuous_fst.snd.prodMk continuous_snd
  have tl := (hc.tendsto _).comp d.joined.tendsto_left
  have tr := (hc.tendsto _).comp d.joined.tendsto_right
  filter_upwards [(tail_move tl).eventually d.left.genuine,
    (tail_move tr).eventually d.right.genuine, d.joined.joinable]
    with z hl hr hj
  exact ⟨hl, hr, hj.comp (f := fun u => (z.2.1.1, u))
    (y := (z.2.1.2, z.2.2)) (contDiffAt_const.prodMk contDiffAt_id)⟩

lemma family : ∀ᶠ z in tail ((0 : Pair), d.s.x), ∀ᶠ w in 𝓝 (1,inlet z.2.2),
    Ready d.S (d.σs z.1) z.2.1 (d.F z.1) (d.G z.1) w := by
  have hc : Continuous (fun z : Pair × Pair => ((z.1,(1:ℝ)), inlet z.2)) :=
    (continuous_fst.prodMk continuous_const).prodMk (continuous_inlet.comp continuous_snd)
  filter_upwards [(tail_move ((hc.tendsto _).comp (tail_snd _))).eventually
    (tail_local d.ready)] with z hz
  exact ((((continuous_const.prodMk continuous_fst).prodMk continuous_snd).tendsto
    ((1:ℝ), inlet z.2.2)).eventually hz :)

lemma works : d.pump.Good where
  nominal := d.cvNominal
  limit := d.limitNominal
  binding := d.cvBinding
  zero i u _ := Cross.link_zero (d.F i u) (d.G i u) _ _
  edge := Eventually.of_forall fun n x =>
    (edge d.good.par_pos (d.F n 1) (d.G n 1) (inlet ∘ x) :)
  weight := d.cvWeight
  κ := (d.weight_zero ..).trans_ne d.good.par_pos.regular_zero.slope_pos.ne'
  constant y := (d.weight_zero _ y).trans (d.weight_zero ..).symm
  flow := d.family.mono fun _ h => h.self_of_nhds.matched.flow
  mesh := d.family.mono fun _ h hm => Ready.covered d.good hm h

end Dial

end

public theorem spec : Spec := by
  intro S σs hs hσ ht
  obtain ⟨s, af, ag⟩ := Seed.obtain_seed ht
  obtain ⟨F, hf⟩ := shaped af (s.x,0)
  obtain ⟨G, hg⟩ := shaped ag (F none 1 (inlet s.x)).1
  let d : Dial := ⟨S, σs, s, F, G, hs, hf, hg⟩
  exact (d.works.result hσ :)

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Twist
