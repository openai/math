module

public import OAI.Analysis.AsymptoticField.Flow.Param
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Regular dependence of Col flows

In the regime of stability (see also `Param`), the IVP is well-posed and its
endpoint is regular, jointly in the initial point and both times. Stability
holds on a relatively open set. The derivative is the usual flow derivative.

This theorem is intrinsic to Col, proved via Peano and the linearized equation,
without assuming that the vector field has a smooth representative.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

noncomputable section
namespace Flow

open Set Function Filter
open scoped Topology FastNormed

@[expose] public section

section
variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]

structure FlowRegularity (v : 𝓡 → X → X) (I : Set 𝓡) : Prop where
  reg : RegularOn (fun q => cflow v q.1 q.2.1 q.2.2) (stableDom v I)
  nhds : ∀ q ∈ stableDom v I, stableDom v I ∈ 𝓝[I ×ˢ I ×ˢ univ] q
  deriv : ∀ a ∈ I, ∀ b ∈ I, ∀ x, StableFlow v a b x →
    ∃ L, HasFDerivWithinAt (𝕜 := 𝓡) (fun q => cflow v q.1 q.2.1 q.2.2)
      L (I ×ˢ I ×ˢ univ) (a, b, x) ∧
    ∀ da db dx, L (da, db, dx) =
      cflow (clin v (fun t => cflow v a t x)) a b (dx - da • v a x) +
      db • v b (cflow v a b x)

namespace FlowRegularity
variable {v : 𝓡 → X → X} {I : Set 𝓡}

theorem isOpen (f : FlowRegularity v I) (o : IsOpen I) : IsOpen (stableDom v I) := by
  refine isOpen_iff_mem_nhds.mpr fun q h => ?_
  have d := f.nhds q h
  rwa [(o.prod (o.prod isOpen_univ)).nhdsWithin_eq ⟨h.1, h.2.1, trivial⟩] at d

theorem speedWithin (f : FlowRegularity v I) {a t : 𝓡} {x : X}
    (mem : (a, t, x) ∈ stableDom v I) :
    HasDerivWithinAt (fun s => cflow v a s x) (v t (cflow v a t x)) I t := by
  obtain ⟨L, h, e⟩ := f.deriv a mem.1 t mem.2.1 x mem.2.2
  refine (h.comp_hasDerivWithinAt (f := fun s => (a, s, x)) t
    ((hasDerivWithinAt_const _ _ a).prodMk
      ((hasDerivWithinAt_id ..).prodMk (hasDerivWithinAt_const ..)))
    (fun _ hs => ⟨mem.1, hs, trivial⟩)).congr_deriv ?_
  have z := e 0 0 0
  rw [show (0, 0, 0) = (0 : 𝓡 × 𝓡 × X) from rfl, map_zero,
    zero_smul, zero_smul, add_zero] at z
  rw [e, zero_smul, one_smul, ← z, zero_add]

theorem speed (f : FlowRegularity v I) (o : IsOpen I) {a t : 𝓡} {x : X}
    (mem : (a, t, x) ∈ stableDom v I) :
    HasDerivAt (fun s => cflow v a s x) (v t (cflow v a t x)) t :=
  (f.speedWithin mem).hasDerivAt (o.mem_nhds mem.2.1)

end FlowRegularity

end

/-!
## The first variation

Differentiate the fixed-time endpoint w.r.t. parameters and initial point.
Extend the linearized system with the (constant) parameter increment.
Its endpoint is linear and bounded by triangular stability; use Duhamel
and uniform linearization to show that the bottom component is the derivative.
-/

namespace ParamODE

variable [Scale] {P X : Type} {P₀ X₀ : ℕ → Type} [Model P P₀] [Model X X₀]
  [NormedAddCommGroup P] [NormedSpace 𝓡 P] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

section
variable (w : ParamODE P X) {p : P} {y : 𝓡 → X}

def vari (p : P) (y : 𝓡 → X) (t : 𝓡) : P × X →L[𝓡] P × X :=
  ContinuousLinearMap.prod 0
    ((w.D (t, p, y t)).comp (ContinuousLinearMap.inr 𝓡 𝓡 (P × X)))

theorem vari_apply (t : 𝓡) (d : P × X) :
    w.vari p y t d = (0, w.D (t, p, y t) (0, d)) := rfl

def VSol (p : P) (y : 𝓡 → X) (d : P × X) (z : 𝓡 → X) : Prop :=
  CTraj (fun t x => w.D (t, p, y t) (0, d.1, x)) z w.I ∧ z w.a = d.2

variable {w} [ModelVectorSpace P P₀] [ModelVectorSpace X X₀] {M : ℝ}

theorem Ref.vari_stable (h : w.Ref p y M) :
    ∃ K, LinStable (fun t z => w.vari p y t z) w.a w.b K := by
  refine linStable_zero.triangular h.lin _ ?_ (fun _ _ _ => rfl)
    (fun _ ht _ => (w.clin_eq h.par ht _).symm)
  exact (NearlyInternalOn.const _).prod ((w.niD h.par h.traj.ni).comp
    (NearlyInternalOn.id.fst.prod ((NearlyInternalOn.const _).prod NearlyInternalOn.id.snd))
    (fun _ hz => ⟨hz.1, trivial⟩))

theorem Ref.exists_vSol (h : w.Ref p y M) (d) : ∃ z, w.VSol p y d z := by
  obtain ⟨_, l⟩ := h.vari_stable
  obtain ⟨z, hz, i⟩ := (l.good d).exists_traj
  refine ⟨fun t => (z t).2, ⟨hz.ni.snd, ?_⟩, congrArg _ i⟩
  intro t ht
  have e : (z t).1 = d.1 :=
    (hz.ni.fst.eq_of_deriv_zero_of_mem (fun r hr => (hz.deriv r hr).fst) ht).trans
      (congrArg _ i)
  rw [← e]
  exact (hz.deriv t ht).snd

omit [ModelVectorSpace P P₀] [ModelVectorSpace X X₀] in
theorem VSol.traj {d z} (h : w.VSol p y d z) :
    CTraj (fun t x => w.vari p y t x) (fun t => (d.1, z t)) w.I :=
  ⟨(NearlyInternalOn.const _).prod h.1.ni, fun t ht =>
    (hasDerivWithinAt_const t w.I d.1).prodMk (h.1.deriv t ht)⟩

/-- The derivative at a stable data point is the variation endpoint. -/
theorem Ref.deriv (h : w.Ref p y M) :
    ∃ L : P × X →L[𝓡] X,
      HasFDerivWithinAt w.endpoint L (w.S ×ˢ univ) (p, y w.a) ∧
      ∀ d z, w.VSol p y d z → z w.b = L d := by
  obtain ⟨N, l⟩ := h.vari_stable
  refine ⟨(ContinuousLinearMap.snd 𝓡 P X).comp l.prop, ?_, ?_⟩
  swap
  · intro d z hz
    have e := l.cflow_eq hz.traj
    rw [hz.2, Prod.mk.eta] at e
    exact congrArg Prod.snd e.symm
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨K, k, g⟩ := h.compare
  have k0 : 0 < K := zero_lt_one.trans_le k
  obtain ⟨ε, he, hc⟩ := exists_pos_mul_lt hc (‖w.b - w.a‖ * N * K)
  obtain ⟨R, hR, r⟩ := w.approx h.par h.traj.ni he
  filter_upwards [g, nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (div_pos hR k0))]
    with q hq d
  let d₀ := q - (p, y w.a)
  have dr : K * ‖d₀‖ ≤ R := by
    rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀' k0] at d
    exact d.le
  have dp : ‖q.1 - p‖ ≤ K * ‖d₀‖ :=
    le_trans (show ‖q.1 - p‖ ≤ ‖d₀‖ from le_max_left ..)
      (le_mul_of_one_le_left (norm_nonneg _) k)
  obtain ⟨z, hz, i, e⟩ := cflow_spec (w.good hq.1).exists_traj
  -- Increment solves the linearized system with a little-o forcing term.
  let u := fun t => (q.1 - p, z t - y t)
  let f := fun t => ((0 : P), w.v q.1 t (z t) - w.v p t (y t) - w.D (t, p, y t) (0, u t))
  have n : NearlyInternalOn u w.I := (NearlyInternalOn.const _).prod (hz.ni.sub h.traj.ni)
  have bnd t (ht : t ∈ w.I) : ‖f t‖ ≤ ε * (K * ‖d₀‖) := by
    have dz := hq.2 t ht _ (hz.mono (uIcc_subset_uIcc_left ht)) i
    simpa [f, u, Prod.norm_def] using
      ((r _ hq.1.1 (dp.trans dr) t ht _ (dz.trans dr)).2.trans
        (mul_le_mul_of_nonneg_left (max_le dp dz) he.le))
  have err := l.error n (f := f) (fun t ht => by
    rw [vari_apply]
    unfold f
    rw [Prod.mk_add_mk, add_sub_cancel, add_zero]
    exact (hasDerivWithinAt_const t w.I (q.1 - p)).prodMk
      ((hz.deriv t ht).sub (h.traj.deriv t ht))) bnd
  have ua : u w.a = d₀ := by unfold u; rw [i]; rfl
  rw [ua] at err
  have e' : y w.b = w.endpoint (p, y w.a) :=
    h.good.eq h.traj rfl right_mem_uIcc
  rw [← e', show w.endpoint q = z w.b from e.symm]
  refine le_trans ?_ (err.trans ?_)
  · exact norm_snd_le (u w.b - l.prop d₀)
  · rw [mul_left_comm ε K, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc.le (norm_nonneg _)

end

/-!
## Tangent induction

The variation is itself a trajectory of the tangent field. It is stable:
the new linearized equation is triangular with the old one on both diagonal
blocks. Thus regularity of the fixed-time endpoint follows by induction.
-/

variable (w : ParamODE P X)

def tangent : ParamODE (P × P) (X × X) where
  S := w.S ×ˢ univ
  star := w.star.prod (StarLocal.of_isOpen isOpen_univ)
  unique := w.unique.prod uniqueDiffOn_univ
  a := w.a
  b := w.b
  ne := w.ne
  v q t z := (w.v q.1 t z.1, w.D (t, q.1, z.1) (0, q.2, z.2))
  reg := by
    have A : RegularOn (fun q => (q.1, q.2.1.1, q.2.2.1))
        (w.I ×ˢ (w.S ×ˢ (univ : Set P)) ×ˢ (univ : Set (X × X))) := by fun_prop
    exact (w.reg'.comp A (fun _ h => ⟨h.1, h.2.1.1, trivial⟩)).prod
      (w.regD.comp (A.prod ((RegularOn.const 0).prod
        (RegularOn.id.snd.fst.snd.prod RegularOn.id.snd.snd.snd)))
        (fun _ h => ⟨⟨h.1, h.2.1.1, trivial⟩, trivial⟩))

variable {p : P} {t : 𝓡}

theorem diff_space (hp : p ∈ w.S) (ht : t ∈ w.I) :
    Differentiable 𝓡 (w.v p t) :=
  differentiableOn_univ.mp (((w.reg_slice hp).comp
    ((RegularOn.const t).prod RegularOn.id) (fun _ h => ⟨ht, h⟩)).diff)

theorem tangent_blocks (hp : p ∈ w.S) (ht : t ∈ w.I) (q : P) (x z : X) :
    let J := fderiv 𝓡 (w.tangent.v (p, q) t) (x, z)
    let A := fderiv 𝓡 (w.v p t) x
    (∀ d, (J d).1 = A d.1) ∧ (∀ d, (J (0, d)).2 = A d) := by
  have b := (w.tangent.diff_space (p := (p, q)) ⟨hp, trivial⟩ ht (x, z)).hasFDerivAt
  constructor
  · have a := (w.diff_space hp ht x).hasFDerivAt.comp (f := Prod.fst) (x, z) (hasFDerivAt_fst ..)
    exact DFunLike.congr_fun (b.fst.unique a)
  · have a := (w.D (t, p, x)).hasFDerivAt.comp z
      ((hasFDerivAt_prodMk_right (0 : 𝓡) (q, z)).comp z (hasFDerivAt_prodMk_right q z))
    have r := (b.snd.comp z (hasFDerivAt_prodMk_right x z)).unique a
    intro d
    rw [w.fderiv_eq hp ht]
    exact DFunLike.congr_fun r d

variable {w} [ModelVectorSpace P P₀] [ModelVectorSpace X X₀] {y : 𝓡 → X} {M : ℝ}

omit [ModelVectorSpace P P₀] in
theorem Ref.tangent {d : P × X} {z : 𝓡 → X}
    (h : w.Ref p y M) (hz : w.VSol p y d z) :
    ∃ N, w.tangent.Ref (p, d.1) (fun t => (y t, z t)) N := by
  let v := w.tangent.v (p, d.1)
  have hp : (p, d.1) ∈ w.tangent.S := ⟨h.par, trivial⟩
  have traj : CTraj v (fun t => (y t, z t)) w.I :=
    ⟨h.traj.ni.prod hz.1.ni, fun t ht => (h.traj.deriv t ht).prodMk (hz.1.deriv t ht)⟩
  obtain ⟨N, l⟩ := h.lin.triangular h.lin
    (fun t => fderiv 𝓡 (v t) (y t, z t))
    (w.tangent.clin_ni hp traj.ni)
    (fun _ ht => (w.tangent_blocks h.par ht ..).1)
    (fun _ ht => (w.tangent_blocks h.par ht ..).2)
  exact ⟨N, hp, traj, l⟩

variable (w)

/-- The tangent endpoint is stable on the whole tangent bundle,
and gives the derivative of the endpoint. -/
theorem endpoint_tangent {q} (hq : q ∈ w.dom) :
    ∃ L, HasFDerivWithinAt (𝕜 := 𝓡) w.endpoint L w.dom q ∧
      ∀ d : P × X, ((q.1, d.1), (q.2, d.2)) ∈ w.tangent.dom ∧
        L d = (w.tangent.endpoint ((q.1, d.1), (q.2, d.2))).2 := by
  obtain ⟨y, M, h, i⟩ := w.has_ref hq
  obtain ⟨L, hd, e⟩ := h.deriv
  rw [i] at hd
  refine ⟨L, hd.mono (fun _ h => ⟨h.1, trivial⟩), fun d => ?_⟩
  obtain ⟨z, hz⟩ := h.exists_vSol d
  obtain ⟨N, r⟩ := h.tangent hz
  rw [← i, ← hz.2, ← e _ _ hz]
  exact ⟨⟨r.par, _, r.traj, rfl, _, r.lin⟩,
    congrArg Prod.snd (r.good.eq r.traj rfl right_mem_uIcc)⟩

private theorem endpoint_kreg (n : ℕ) : RegularUpToOn n w.endpoint w.dom := by
  induction n generalizing P X P₀ X₀ with
  | zero => exact w.ni
  | succ n ih =>
    choose! L hd e using fun q => w.endpoint_tangent (q := q)
    refine ⟨w.ni, L, hd, ?_⟩
    let swap := fun z : (P × X) × (P × X) => ((z.1.1, z.2.1), z.1.2, z.2.2)
    have hs : RegularOn swap (w.dom ×ˢ univ) := by unfold swap; fun_prop
    have h := (ih w.tangent).comp (hs n) (fun _ h => (e _ h.1 _).1)
    exact (RegularUpToOn.snd.after h).congr (fun _ h => (e _ h.1 _).2)

theorem endpoint_reg : RegularOn w.endpoint w.dom := w.endpoint_kreg

end ParamODE
end

/-!
## Varying both times

Pull the ODE back to the unit interval, using the times as parameters.
Verify the formula for the derivative by exhibiting a solution to the
variational equation.
-/

section
variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]

private structure AffineData (v : 𝓡 → X → X) (I : Set 𝓡) : Prop where
  reg : RegularOn (uncurry v) (I ×ˢ univ)
  int : I.OrdConnected
  unique : UniqueDiffOn 𝓡 I

namespace AffineData
variable {v : 𝓡 → X → X} {I : Set 𝓡} {a b t : 𝓡}

private def φ (a b t : 𝓡) := a + t * (b - a)

@[local simp] private theorem start (a b : 𝓡) : φ a b 0 = a := by simp [φ]
@[local simp] private theorem stop (a b : 𝓡) : φ a b 1 = b := by simp [φ]

private theorem segment (ht : t ∈ uIcc (0 : 𝓡) 1) : φ a b t ∈ uIcc a b := by
  have h := affine_uIcc (c := a) (d := b - a) ht
  simpa [φ] using h

variable (H : AffineData v I)
include H

private theorem inside (ha : a ∈ I) (hb : b ∈ I) (ht : t ∈ uIcc (0 : 𝓡) 1) :
    φ a b t ∈ I := H.int.uIcc_subset ha hb (segment ht)

variable [ModelVectorSpace X X₀]

private def ode (H : AffineData v I) : ParamODE (𝓡 × 𝓡) X where
  S := I ×ˢ I
  star := (StarLocal.of_convex H.int.convex).prod (StarLocal.of_convex H.int.convex)
  unique := H.unique.prod H.unique
  a := 0
  b := 1
  ne := zero_ne_one
  v p := timeChange v p.1 (p.2 - p.1)
  reg := by
    change RegularOn (fun q : 𝓡 × (𝓡 × 𝓡) × X => (q.2.1.2 - q.2.1.1) •
      uncurry v (φ q.2.1.1 q.2.1.2 q.1, q.2.2)) _
    apply RegularOn.smul (by fun_prop)
    apply H.reg.comp (f := fun q : 𝓡 × (𝓡 × 𝓡) × X =>
      (φ q.2.1.1 q.2.1.2 q.1, q.2.2))
    · unfold φ; fun_prop
    · exact fun _ h => ⟨H.inside h.2.1.1 h.2.1.2 h.1, trivial⟩

private theorem D_eq (ha : a ∈ I) (hb : b ∈ I) (ht : t ∈ uIcc (0 : 𝓡) 1)
    (x : X) (da db : 𝓡) (z : X) :
    H.ode.D (t, (a, b), x) (0, (da, db), z) =
      (b - a) • fderivWithin 𝓡 (uncurry v) (I ×ˢ univ)
        (φ a b t, x) (φ da db t, z) + (db - da) • v (φ a b t) x := by
  let f := fun q : 𝓡 × (𝓡 × 𝓡) × X => (φ q.2.1.1 q.2.1.2 q.1, q.2.2)
  have mf : MapsTo f H.ode.region (I ×ˢ univ) :=
    (fun _ h => ⟨H.inside h.2.1.1 h.2.1.2 h.1, trivial⟩)
  have hm : (t, (a, b), x) ∈ H.ode.region := ⟨ht, ⟨ha, hb⟩, trivial⟩
  have i := hasFDerivWithinAt_id (𝕜 := 𝓡) (t, (a, b), x) H.ode.region
  have l := i.snd.fst.snd.sub i.snd.fst.fst
  have df := (i.snd.fst.fst.add (i.fst.mul l)).prodMk i.snd.snd
  have d := l.smul ((H.reg.diff _ (mf hm)).hasFDerivWithinAt.comp _ (f := f) df mf)
  rw [show φ da db t = da + (t * (db - da) + (b - a) * 0) by simp [φ]]
  exact DFunLike.congr_fun (d.fderivWithin (H.ode.unique_region _ hm)) (0, (da, db), z)

/-- Varying the two times is just sliding along solutions: the derivative
of the reparametrized path, with the underlying solution held fixed,
is a particular solution of the variational equation (without imposing
its initial condition). Here we verify that by direct calculation. -/
private theorem shift_velocity (ha : a ∈ I) (hb : b ∈ I) (da db : 𝓡) {y : 𝓡 → X}
    (hy : CTraj (H.ode.v (a, b)) y H.ode.I) :
    let c := fun t => φ da db t • v (φ a b t) (y t)
    CTraj (fun t z => H.ode.D (t, (a, b), y t) (0, (da, db), z)) c H.ode.I := by
  let g := fun t => (φ a b t, y t)
  let V := uncurry v ∘ g
  have m : MapsTo g H.ode.I (I ×ˢ univ) := fun _ ht => ⟨H.inside ha hb ht, trivial⟩
  have n : NearlyInternalOn V H.ode.I :=
    H.reg.ni.comp ((by unfold φ; fun_prop : NearlyInternalOn (φ a b) H.ode.I).prod hy.ni) m
  refine ⟨NearlyInternalOn.smul (by unfold φ; fun_prop) n, ?_⟩
  intro t ht
  have df s r : HasDerivWithinAt (φ s r) (r - s) H.ode.I t :=
    (dc_affine s (r - s) t).hasDerivWithinAt
  let L := fderivWithin 𝓡 (uncurry v) (I ×ˢ univ) (g t)
  have dV : HasDerivWithinAt V (L (b - a, (b - a) • V t)) H.ode.I t :=
    (H.reg.diff _ (m ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t
      ((df a b).prodMk (hy.deriv t ht)) m
  have e : (b - a) • L (φ da db t, φ da db t • V t)
      = φ da db t • L (b - a, (b - a) • V t) := by
    rw [← map_smul, ← map_smul]
    simp [smul_smul, mul_comm]
  rw [H.D_eq ha hb ht]
  change HasDerivWithinAt _ ((b - a) • L (φ da db t, φ da db t • V t) + _) _ _
  rw [e]
  exact (df da db).smul dV

/-- Thus the general variation is obtained by adding a solution of the
homogeneous linearized equation, correcting for the initial condition. -/
private theorem variation (ha : a ∈ I) (hb : b ∈ I) {y ξ : 𝓡 → X}
    (hy : CTraj v y (uIcc a b))
    (hξ : CTraj (clin v y) ξ (uIcc a b)) {da db : 𝓡} {dx : X}
    (hi : ξ a = dx - da • v a (y a)) :
    H.ode.VSol (a, b) (fun t => y (φ a b t)) ((da, db), dx)
      (fun t => ξ (φ a b t) + φ da db t • v (φ a b t) (y (φ a b t))) := by
  have l : CTraj (clin (H.ode.v (a, b)) (fun t => y (φ a b t))) (fun t => ξ (φ a b t)) H.ode.I := by
    have r := hξ.toUnit
    rw [← clin_timeChange] at r
    exact r
  have s := H.shift_velocity ha hb da db (y := fun t => y (φ a b t)) hy.toUnit
  refine ⟨⟨l.ni.add s.ni, ?_⟩, ?_⟩
  · intro t ht
    have d := (l.deriv t ht).add (s.deriv t ht)
    rw [H.ode.clin_eq ⟨ha, hb⟩ ht, ← map_add] at d
    simp at d
    exact d
  · change ξ (φ a b 0) + φ da db 0 • v (φ a b 0) (y (φ a b 0)) = dx
    simp [hi]

omit [ModelVectorSpace X X₀] in
private theorem regSlice (ha : a ∈ I) : Regular (v a) :=
  H.reg.comp ((RegularOn.const a).prod RegularOn.id) (fun _ h => ⟨ha, h⟩)

omit H [ModelVectorSpace X X₀] in
private def assoc : 𝓡 × 𝓡 × X →L[𝓡] (𝓡 × 𝓡) × X :=
  (ContinuousLinearEquiv.prodAssoc 𝓡 𝓡 𝓡 X).symm

private theorem mem_dom {q} : assoc q ∈ H.ode.dom ↔ q ∈ stableDom v I :=
  ⟨fun h => ⟨h.1.1, h.1.2, (stableFlow_toUnit (H.regSlice h.1.1)).mp h.2⟩,
   fun h => ⟨⟨h.1, h.2.1⟩, (stableFlow_toUnit (H.regSlice h.1)).mpr h.2.2⟩⟩

private theorem nhds {q} (hq : q ∈ stableDom v I) :
    stableDom v I ∈ 𝓝[I ×ˢ I ×ˢ univ] q := by
  have t : Tendsto assoc (𝓝[I ×ˢ I ×ˢ univ] q) (𝓝[H.ode.S ×ˢ univ] (assoc q)) :=
    assoc.continuous.continuousWithinAt.tendsto_nhdsWithin
      (fun _ h => ⟨⟨h.1, h.2.1⟩, trivial⟩)
  exact (t.eventually (H.ode.dom_nhds (H.mem_dom.mpr hq))).mono (fun _ h => H.mem_dom.mp h)

private theorem good {q} (hq : q ∈ stableDom v I) :
    GoodFlow v q.1 q.2.1 q.2.2 :=
  hq.2.2.good (H.reg.mono
    (prod_mono (H.int.uIcc_subset hq.1 hq.2.1) Subset.rfl))

private theorem eq_endpoint :
    EqOn (fun q => cflow v q.1 q.2.1 q.2.2)
      (fun q => H.ode.endpoint (assoc q)) (stableDom v I) := by
  rintro ⟨a, b, x⟩ hq
  let y := fun t => cflow v a t x
  have hy : CTraj (H.ode.v (a, b)) (fun t => y (φ a b t)) H.ode.I :=
    (H.good hq).traj.toUnit
  have i : y (φ a b 0) = x := by simp [y]
  have e : y (φ a b 1) = H.ode.endpoint (assoc (a, b, x)) :=
    (H.ode.good (H.mem_dom.mpr hq)).eq hy i right_mem_uIcc
  rwa [stop] at e

private theorem regular : FlowRegularity v I := by
  refine ⟨(H.ode.endpoint_reg.comp
    ((RegularOn.id.fst.prod RegularOn.id.snd.fst).prod RegularOn.id.snd.snd)
    (fun _ h => H.mem_dom.mpr h)).congr H.eq_endpoint, fun _ => H.nhds, ?_⟩
  intro a ha b hb x hs
  have hq : (a, b, x) ∈ stableDom v I := ⟨ha, hb, hs⟩
  let y := fun t => cflow v a t x
  let z := fun t => y (φ a b t)
  have hy : CTraj v y (uIcc a b) := (H.good hq).traj
  obtain ⟨M, l⟩ := hs.canonical (H.good hq)
  have ref : H.ode.Ref (a, b) z M := by
    have v' := l.toUnit
    rw [← clin_timeChange] at v'
    exact ⟨⟨ha, hb⟩, hy.toUnit, v'⟩
  obtain ⟨L, d, e⟩ := ref.deriv
  refine ⟨L.comp assoc, ?_, ?_⟩
  · have i : z H.ode.a = x := by change y (φ a b 0) = x; simp [y]
    rw [i] at d
    exact (d.comp (f := assoc) (a, b, x) (assoc (X := X)).hasFDerivAt.hasFDerivWithinAt
      (s := I ×ˢ I ×ˢ univ) (fun _ h => ⟨⟨h.1, h.2.1⟩, trivial⟩)).congr_of_eventuallyEq
      (eventually_of_mem (H.nhds hq) (fun _ h => H.eq_endpoint h)) (H.eq_endpoint hq)
  · intro da db dx
    let ξ := fun t => cflow (clin v y) a t (dx - da • v a x)
    have u := H.variation ha hb hy (ξ := ξ) (l.traj _)
      (da := da) (db := db) (dx := dx) (by simp [ξ, y])
    have r : L ((da, db), dx) = ξ (φ a b 1) + φ da db 1 • v (φ a b 1) (y (φ a b 1)) :=
      (e _ _ u).symm
    rwa [stop, stop] at r

end AffineData

private theorem regular_subsingleton {v : 𝓡 → X → X} {I : Set 𝓡}
    (hv : RegularOn (uncurry v) (I ×ˢ univ)) (s : I.Subsingleton) :
    FlowRegularity v I := by
  constructor
  · exact RegularOn.id.snd.snd.congr (fun _ h => by rw [s h.1 h.2.1, cflow_self])
  · intro _ _
    apply mem_of_superset self_mem_nhdsWithin
    intro q h
    refine ⟨h.1, h.2.1, ?_⟩
    rw [s h.1 h.2.1]
    exact stableFlow_self
      (hv.comp ((RegularOn.const _).prod RegularOn.id) (fun _ _ => ⟨h.2.1, trivial⟩))
  · intro a ha b hb x _
    obtain rfl := s ha hb
    let L : 𝓡 × 𝓡 × X →L[𝓡] X :=
      let A := ContinuousLinearMap.fst 𝓡 𝓡 (𝓡 × X)
      let B := ContinuousLinearMap.snd 𝓡 𝓡 (𝓡 × X)
      (ContinuousLinearMap.snd 𝓡 𝓡 X).comp B - A.smulRight (v a x) +
        ((ContinuousLinearMap.fst 𝓡 𝓡 X).comp B).smulRight (v a x)
    refine ⟨L, L.hasFDerivAt.hasFDerivWithinAt.congr' ?_ ⟨ha, ha, trivial⟩, ?_⟩
    · rintro ⟨c, d, y⟩ h
      obtain rfl : c = d := s h.1 h.2.1
      change cflow v c c y = y - c • v a x + c • v a x
      rw [cflow_self, sub_add_cancel]
    · intro da db dx
      rw [cflow_self, cflow_self]
      rfl

end

/-! ## Main results -/

public section

variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
  {v : 𝓡 → X → X} {I : Set 𝓡}

theorem RegOn.flowRegularity (hv : RegularOn (uncurry v) (I ×ˢ univ)) (hI : I.OrdConnected) :
    FlowRegularity v I := by
  rcases I.subsingleton_or_nontrivial with h | h
  · exact regular_subsingleton hv h
  · refine AffineData.regular ⟨hv, hI, ?_⟩
    intro a ha
    obtain ⟨b, hb, ne⟩ := h.exists_ne a
    exact (col_uniqueDiffOn_uIcc ne _ right_mem_uIcc).mono (hI.uIcc_subset hb ha)

theorem RegOn.cflow (hv : RegularOn (uncurry v) (I ×ˢ univ)) (hI : I.OrdConnected) :
    RegularOn (fun q => cflow v q.1 q.2.1 q.2.2) (stableDom v I) :=
  (RegOn.flowRegularity hv hI).reg

theorem RegOn.cflow_of_stable (hv : RegularOn (uncurry v) (I ×ˢ univ)) (hI : I.OrdConnected)
    (hs : ∀ a ∈ I, ∀ b ∈ I, ∀ x, StableFlow v a b x) :
    RegularOn (fun q => Flow.cflow v q.1 q.2.1 q.2.2) (I ×ˢ I ×ˢ univ) :=
  (RegOn.cflow hv hI).mono fun _ h => ⟨h.1, h.2.1, hs _ h.1 _ h.2.1 _⟩

end
end Flow

end

end OAI.Analysis.AsymptoticField
