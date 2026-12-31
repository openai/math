module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.SeamEnergy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.FourthAxialComplexAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBoundsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcRenew
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack

/-!
# Column operators

Internal to constructing single-copy columns in `Correct`.
Setup in `Pass`.

Notation:
* `P`: diagonal wave operator. `T`: leading transport.
* `G`: exponential carrier. `Q`: conjugate of `P`, divided by `iM`.
* `linC`: constraint, with symbol `S`, right inverse `L`, complementary projection `π`.
  `D` is its conjugate divided by `iM`.
* `J`: **conjugated** gauge generator (the original is `lie`).

All conjugations are designed to preserve support of amplitudes,
and are exact on the desired short slab. Though phase and coefficients
might be nonsmooth far from the tube, all amplitudes vanish there.

After the operator estimates, we prove the **differential compatibility**
of `linC` and `P`, allowing local vacuum errors (final lemmas).

* For a gauge column `H = lie Z`, `linC H` is negligible
  by `xF_eq` (given that `P Z` is negligible).
  Then `P H` is controlled by vacuum errors using BoundsAPI.
* On a shear column H we already have `linC H` negligible.
  `P H` is a wave with amplitude z (`Duo`). Its projection `π z`
  is negligible by construction, leaving only to bound the constraint
  symbol `S z`. BoundsAPI implies `linC (P H)` is controlled by local
  vacuum errors and `P H`. Thus if z has size r on a halo (larger
  than the vacuum-error budget), `S z` has size r-m up to the contribution
  of derivatives on z, of size r-m+mesh by interpolation again. This
  improves z itself (`Duo.improve`); iterate.

We use BoundsAPI and `xF_eq` after projecting to real and imaginary parts,
with local projection identities tracked as `Plays`.

We interpolate vacuum errors from halo bounds to jets through order 2
(`Calm`). Weaker improvement `r-m/2` suffices in `Duo.improve`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.Pass

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open scoped Dominance ER.PolyEst Price

variable [Epoch] {R : Region} {A : Pass R}
open ER Filter Topology
open Ep (K)

section Operators
open scoped ER.PolyRel.Tactic

open WKB

/-! ## Notation for operators in a pass -/

@[expose] public section

section
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ι : Type}

def lift (L : F →L[ℝ] G) : (ι → F) →L[ℝ] (ι → G) :=
  .piMap (fun _ => L)

def up : (ι → ℝ) →L[ℝ] (ι → ℂ) := lift Complex.ofRealCLM

end

abbrev Spacetime (k : Shape) := X 4 → k.Idx → ℂ

variable (A) [Cur]

abbrev G (x : X 4) := carrier A.lot.φ A.a.M x

def iM : ℂ := Complex.I * A.a.M

def T (k : Shape) : Spacetime k → Spacetime k :=
  WKB.T (waveEq R k) A.lot.φ

def Q (k : Shape) : Spacetime k → Spacetime k :=
  WKB.Q (waveEq R k) A.lot.φ A.a.M

abbrev P (R : Region) (k : Shape) : Spacetime k → Spacetime k :=
  Twin.single (waveEq R k)

end

variable (A) {x : ℋ (X 4)}

public theorem carrier_bd (x : ℋ (X 4)) : K.Mag 0 (A.G x) := by
  have h : Ev (‖A.G x‖ = 1) := .all (by simp [G, carrier, Complex.norm_exp])
  dominance only [h]

omit [Epoch] in
public theorem up_apply {ι : Type} (v : ι → ℝ) (i : ι) : up v i = v i := rfl

/-! ## Complex principal constraint and its splitting -/

public section
variable [Cur]

def S (x : X 4) := (Raw.symC_linear (up (upar R x)) (up (A.ξ x))).mk'

def L (x : X 4) :=
  (Raw.liftC_linear (up (R.host x)) (up (upar R x)) (up (A.ξ x)) (up (A.η x))).mk'

def π (x : X 4) := LinearMap.id - (A.L x).comp (A.S x)

theorem π_eq (x : X 4) (v : Ten ℂ) : A.π x v = v - A.L x (A.S x v) := by rfl

theorem s_up (x : X 4) (v : Ten ℝ) : A.S x (up v) = up (A.S₀ x v) := by
  simp only [S, S₀, IsLinearMap.mk'_apply]
  symm
  funext i
  rw [up_apply]
  polygraph Complex.ofRealHom

private theorem l_up (x : X 4) (v : Four ℝ) : A.L x (up v) =
    up (Raw.liftC (R.host x) (upar R x) (A.ξ x) (A.η x) v) := by
  simp only [L, IsLinearMap.mk'_apply]
  symm
  funext i
  rw [up_apply]
  polygraph Complex.ofRealHom

end

@[expose] public section
variable {ι : Type}

abbrev real : (ι → ℂ) →L[ℝ] (ι → ℝ) := lift Complex.reCLM

abbrev imag : (ι → ℂ) →L[ℝ] (ι → ℝ) := lift Complex.imCLM

omit [Epoch] in
private theorem parts (v : ι → ℂ) : up (real v) + Complex.I • up (imag v) = v := by
  funext i
  change ↑(v i).re + Complex.I * ↑(v i).im = v i
  rw [mul_comm, Complex.re_add_im]

omit [Epoch] in
private theorem pair_zero (v w : ι → ℝ) :
    up v + Complex.I • up w = 0 ↔ v = 0 ∧ w = 0 := by
  simp [funext_iff, Complex.ext_iff, up_apply, forall_and]

variable [Cur]

theorem s_zero (x : X 4) (v : Ten ℂ) :
    A.S x v = 0 ↔ A.S₀ x (real v) = 0 ∧ A.S₀ x (imag v) = 0 := by
  conv_lhs => rw [← parts v, map_add, map_smul, s_up, s_up, pair_zero]

theorem Front.sl {A : Pass R} {x : X 4} (h : A.Front x) (v : Four ℂ) :
    A.S x (A.L x v) = v := by
  rw [← parts v, map_add, map_smul, map_add, map_smul, l_up, l_up, s_up, s_up]
  simp only [S₀, IsLinearMap.mk'_apply, Raw.liftC_right h.inv h.pair]

end

/-! ## Conjugating the first-order readings -/

section
variable [Cur]

/-- First jets. -/
abbrev First (ι : Type) := (ι → ℂ) × Four (ι → ℂ)

def constraint (R : Region) (x : X 4) : First IdS →ₗ[ℂ] Four ℂ :=
  IsLinearMap.mk' (fun p =>
    Raw.linCT (up (R.host x)) (up (upar R x)) (lift up (grad4 R.host x))
      (up (R.aux x)) p.1 p.2) (by unfold Raw.linCT; polylinear)

def gauge (R : Region) (x : X 4) : First (Fin 4) →ₗ[ℂ] Ten ℂ :=
  IsLinearMap.mk' (fun p =>
    Raw.J (up (R.host x)) (lift up (grad4 R.host x))
      (Raw.z (up (R.aux x))) p.1 p.2) (by polylinear)

variable {ι : Type} [Fintype ι]

def first (v : X 4 → ι → ℂ) (x : X 4) : First ι := (v x, grad4 v x)

def axis (x : X 4) (v : ι → ℂ) : First ι :=
  (0, fun i => up (A.ξ x) i • v)

theorem constraint_axis (x : X 4) (v : Ten ℂ) :
    constraint R x (A.axis x v) = A.S x v := by
  simp only [constraint, Raw.linCT, axis, S, IsLinearMap.mk'_apply]
  rw [Inp.linC_decomp]
  rw [← Raw.lorenz_symbol]
  exact (congrArg (_ + ·) ((Inp.linC_linear _ _).map_zero)).trans (add_zero _)

theorem linC_first (x : X 4) (v : X 4 → Ten ℂ) :
    linC R v x = constraint R x (first v x) := by
  simp only [linC, Frozen.linCℂ, constraint, IsLinearMap.mk'_apply]
  rfl

theorem lie_first (x : X 4) (v : X 4 → Four ℂ) :
    lie R v x = gauge R x (first v x) := by
  simp only [lie, Frozen.Jℂ, gauge, IsLinearMap.mk'_apply]
  rfl

omit [Epoch] [Cur] in
theorem first_congr {x : X 4} {u v : X 4 → ι → ℂ} (e : u =ᶠ[𝓝 x] v) :
    first u x = first v x :=
  Prod.ext e.self_of_nhds (funext fun i => pd_congr i e)

omit [Epoch] [Cur] in
theorem first_zero {x : X 4} {v : X 4 → ι → ℂ} (hv : v =ᶠ[𝓝 x] 0) :
    first v x = 0 := by
  rw [first_congr hv]
  exact Prod.ext rfl (funext fun i => pd_const i 0)

public theorem linC_congr (R : Region) {x : X 4} {u v : X 4 → Ten ℂ}
    (e : u =ᶠ[𝓝 x] v) : linC R u x = linC R v x := by
  rw [linC_first, first_congr e, linC_first]

public theorem lie_congr (R : Region) {x : X 4} {u v : X 4 → Four ℂ}
    (e : u =ᶠ[𝓝 x] v) : lie R u x = lie R v x := by
  rw [lie_first, first_congr e, lie_first]

theorem first_wave {v : X 4 → ι → ℂ} {x : X 4} (hv : CAt 1 v x)
    (hφ : CAt 1 A.lot.φ x) :
    first (A.wave v) x = A.G x • (first v x + A.iM • A.axis x (v x)) := by
  simp only [first, axis, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
  congr 1
  funext i
  change pd i (WKB.wave _ _ _) x = A.G x • (pd i v x + A.iM • up (A.ξ x) i • v x)
  rw [WKB.pd_wave _ hφ hv, smul_smul]; rfl

@[expose] public def D (v : X 4 → Ten ℂ) (x : X 4) :=
  A.S x (v x) + A.iM⁻¹ • linC R v x

public def J (v : X 4 → Four ℂ) (x : X 4) :=
  gauge R x (first v x + A.iM • A.axis x (v x))

theorem linC_zero {x : X 4} {v : X 4 → Ten ℂ} (h : v =ᶠ[𝓝 x] 0) :
    linC R v x = 0 := by
  rw [linC_first, first_zero h, map_zero]

omit [Fintype ι] in
theorem axis_zero (x : X 4) : A.axis x (0 : ι → ℂ) = 0 := by simp only [axis, smul_zero]; rfl

omit [Epoch] [Cur] in
theorem first_add {v w : X 4 → ι → ℂ} {x : X 4} (hv : CAt 1 v x) (hw : CAt 1 w x) :
    first (v+w) x = first v x + first w x :=
  Prod.ext rfl (funext fun i => pd_add i hv.diff1 hw.diff1)

public theorem d_add {v w : X 4 → Ten ℂ} {x : X 4} (hv : CAt 1 v x) (hw : CAt 1 w x) :
    A.D (v+w) x = A.D v x + A.D w x := by
  simp only [D, linC_first, Pi.add_apply, map_add, first_add hv hw, smul_add]
  exact add_add_add_comm ..

end

public theorem iMag : K.Mag A.m A.iM := imag_mag A.mag

private theorem first_wave_all {ι : Type} [Fintype ι] {v : ℋ (X 4 → ι → ℂ)} {r : ℝ}
    (h : A.Amp r v) (hx : Ev (x ∈ A.lot.all)) :
    Ev (first (A.wave v) x = A.G x • (first v x + A.iM • A.axis x (v x))) := by
  by_cases ht : Ev (x ∈ A.lot.tube)
  · evt [(h.tame x hx).smooth, A.slim.valid (A.slim.core_tube ht)] with s f
    exact A.first_wave (s.lower le_top) (f.smooth.lower le_top)
  · evt [h.localize x hx (Ev.not_iff.mpr ht)] with e
    have ew : A.wave v =ᶠ[𝓝 x] 0 := wave_vanish e
    rw [first_zero ew, first_zero e, e.self_of_nhds, Pi.zero_apply, axis_zero,
      smul_zero, add_zero, smul_zero]

variable {r : ℝ}

public theorem conjugate {v : ℋ (X 4 → Ten ℂ)} (h : A.Amp r v) :
    Ev (∀ x ∈ A.lot.all, linC R (A.wave v) x = A.G x • A.iM • A.D v x) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  evt [A.first_wave_all h hx, A.iMag.lo.ne_zero] with e n
  rw [linC_first, e, map_smul, map_add, map_smul, constraint_axis, D, smul_add A.iM,
    smul_inv_smul₀ n, linC_first, add_comm]

public theorem create {v : ℋ (X 4 → Four ℂ)} (h : A.Amp r v) :
    Ev (Set.EqOn (A.wave (A.J v)) (lie R (A.wave v)) A.lot.all) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  evt [A.first_wave_all h hx] with e
  rw [lie_first, e, map_smul]
  rfl

/-! ## Operator estimates and support -/

private structure Background (A : Pass R) (x : ℋ (X 4)) : Prop where
  g : K.Tame x R.mesh 0 (fun x => up (R.host x))
  u : K.Tame x R.mesh 0 (fun x => up (upar R x))
  p : K.Tame x R.mesh 0 (fun x => lift up (grad4 R.host x))
  a : K.Tame x R.mesh 0 (fun x => up (R.aux x))
  ξ : K.Tame x R.mesh 0 (fun x => up (A.ξ x))
  η : K.Tame x R.mesh 0 (fun x => up (A.η x))

private theorem background (hx : A.Core x) : A.Background x :=
  have h := A.air hx
  ⟨(h.host.tame.clm _).weaken (soft R) le_rfl,
   (h.u.clm _).weaken (soft R) le_rfl,
   (h.host_grad.clm _).weaken (soft R) le_rfl,
   (h.aux.tame.clm _).weaken (soft R) le_rfl,
   ((A.cov hx).clm _).weaken (soft R) le_rfl,
   ((A.partner hx).clm _).weaken (soft R) le_rfl⟩

section
variable (hx : A.Core x)
include hx

private theorem t_l {v : ℋ (X 4 → Four ℂ)} (h : K.Tame x R.mesh r v) :
    K.Tame x R.mesh r (fun x => A.L x (v x)) := by
  have c := A.background hx
  simp only [L, IsLinearMap.mk'_apply]
  polyest [c.g, c.u, c.ξ, c.η, h]

private theorem t_constraint {v : ℋ (X 4 → First IdS)} (h : K.Tame x R.mesh r v) :
    K.Tame x R.mesh r (fun x => constraint R x (v x)) := by
  have c := A.background hx
  simp only [constraint, Raw.linCT, IsLinearMap.mk'_apply]
  polyest [c.g, c.u, c.p, c.a, h.fst, h.snd]

private theorem t_gauge {v : ℋ (X 4 → First (Fin 4))} (h : K.Tame x R.mesh r v) :
    K.Tame x R.mesh r (fun x => gauge R x (v x)) := by
  have c := A.background hx
  simp only [gauge, IsLinearMap.mk'_apply]
  polyest [c.g, c.p, c.a, h.fst, h.snd]

private theorem t_axis {ι : Type} [Fintype ι] {v : ℋ (X 4 → ι → ℂ)}
    (h : K.Tame x R.mesh r v) :
    K.Tame x R.mesh r (fun x => A.axis x (v x)) := by
  refine Scale.Tame.zero.prodMk (.pi fun i => ?_)
  simpa only [zero_add] using! (((A.background hx).ξ.clm (.proj i)).smul h)

end

private theorem t_first {ι : Type} [Fintype ι] {v : ℋ (X 4 → ι → ℂ)}
    (h : K.Tame x R.mesh r v) : K.Tame x R.mesh (r+R.mesh) (first v) :=
  (h.weaken le_rfl (by price only [R.mesh_pos])).prodMk (.pi fun i => h.pd i)

private theorem linC_tame {v : ℋ (X 4 → Ten ℂ)}
    (hx : A.Core x) (h : K.Tame x R.mesh r v) :
    K.Tame x R.mesh (r+R.mesh) (linC R v) := by
  have e [Cur] : linC R v = (fun x => constraint R x (first v x)) := funext fun x => linC_first ..
  simp only [e]
  exact A.t_constraint hx (t_first h)

/-- Turn a local operator estimate into an amplitude estimate (including support). -/
private theorem transfer {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℋ (X 4 → F)} {g : ℋ (X 4 → G)} {t : ℝ} (h : A.Amp r f)
    (ht : ∀ x, A.Core x → K.Tame x R.mesh r f → K.Tame x R.mesh t g)
    (hz : ∀ [Cur] (x : X 4), f =ᶠ[𝓝 x] 0 → g x = 0) :
    A.Amp t g :=
  A.slim.amp (fun x hx =>
    have c := A.slim.core_tube hx
    ht x c (h.tame _ c.1))
    (fun x hx hn => (h.localize x hx hn).mono (hz _))

public theorem amp_s {v : ℋ (X 4 → Ten ℂ)} (h : A.Amp r v) :
    A.Amp r (fun x => A.S x (v x)) := by
  refine A.transfer h ?_ ?_
  · intro x hx t
    have c := A.background hx
    simp only [S, IsLinearMap.mk'_apply]
    polyest [c.u, c.ξ, t]
  · intro _ x e
    rw [e.self_of_nhds, Pi.zero_apply, map_zero]

public theorem amp_l {v : ℋ (X 4 → Four ℂ)} (h : A.Amp r v) :
    A.Amp r (fun x => A.L x (v x)) := by
  refine A.transfer h (fun _ hx => A.t_l hx) ?_
  intro _ x e
  rw [e.self_of_nhds, Pi.zero_apply, map_zero]

public theorem amp_pi {v : ℋ (X 4 → Ten ℂ)} (h : A.Amp r v) :
    A.Amp r (fun x => A.π x (v x)) :=
  h.sub (A.amp_l (A.amp_s h))

public theorem amp_c {v : ℋ (X 4 → Ten ℂ)} (h : A.Amp r v) :
    A.Amp (r+R.mesh) (linC R v) :=
  A.transfer h (fun _ => A.linC_tame) (fun _ => linC_zero)

public theorem amp_j {v : ℋ (X 4 → Four ℂ)} (h : A.Amp r v) :
    A.Amp (A.m+r) (A.J v) := by
  refine A.transfer h ?_ ?_
  · intro x c t
    exact A.t_gauge c
      (((t_first t).weaken le_rfl (by price only [A.mpm])).add
        ((Scale.Tame.const A.iMag.bd).smul (A.t_axis c t)))
  · intro _ x e
    rw [J, first_zero e, e.self_of_nhds, Pi.zero_apply, axis_zero, smul_zero, add_zero, map_zero]

public theorem amp_T {k : Shape} {a : ℋ (Spacetime k)} (h : A.Amp r a) :
    A.Amp (r+R.mesh) (A.T k a) :=
  (A.pilot k).t_amp h

public theorem amp_Q {k : Shape} {a : ℋ (Spacetime k)} (h : A.Amp r a) :
    A.Amp (r+R.mesh) (A.Q k a) :=
  (A.pilot k).q_amp h A.mag A.mpm

@[expose] public def defect [Cur] (v : X 4 → Ten ℂ) (x : X 4) :=
  A.π x (A.Q .red v x)

end Operators

/-! ## The potential -/

private def potential (R : Region) [Cur] (x : X 4) :=
  Real.log (R.rho x) - Shape.red.rate R * x 0

variable {x : ℋ (X 4)}

private theorem ell (hx : A.Core x) :
    Ev (CAt 3 (potential R) x ∧ Raw.z (R.aux x) = grad4 (potential R) x) := by
  have w := A.air hx
  evt [w.smooth_rho, w.rho_pos, w.drho] with d p h
  let L : X 4 →L[ℝ] ℝ := Shape.red.rate R • ContinuousLinearMap.proj 0
  refine ⟨((d.lower le_top).log p.ne').sub L.contDiff.contDiffAt, ?_⟩
  have hf : HasFDerivAt (potential R) _ x :=
    ((d.differentiableAt (by simp)).hasFDerivAt.log p.ne').sub L.hasFDerivAt
  funext i
  simp only [grad4, pd, hf.fderiv, sub_apply, smul_apply, smul_eq_mul]
  change Raw.z (R.aux x) i = (R.rho x)⁻¹ * pd i R.rho x -
    Shape.red.rate R * (Pi.single i 1 : X 4) 0
  rw [h i, inv_mul_cancel_left₀ p.ne']
  by_cases e : i = 0 <;> simp [e, Ne.symm]

/-- Pointwise identities on the core hold on germs there. -/
private theorem germ (hx : A.Core x) {p : ℋ (X 4 → Prop)}
    (h : ∀ y : ℋ (X 4), A.Core y → Ev (p y)) :
    Ev (∀ᶠ y in 𝓝 x, p y) := by
  have e : Ev (∀ y, ‖y-x‖ ≤ K.val ^ (-R.mesh) → y ∈ A.lot.all → p y) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun d => Ev.imp_iff.mpr fun t =>
      h _ (A.core_add hx (.of_le d) (neg_neg_of_pos R.mesh_pos) t)
  evt [e, hx.1, A.slim.open_all] with e t o
  have b : 0 < K.val ^ (-R.mesh) := Real.rpow_pos_of_pos K.pos _
  filter_upwards [Metric.closedBall_mem_nhds x b, o.mem_nhds t] with y d ht
  exact e y (by rwa [← dist_eq_norm]) ht

private theorem grad (hx : A.Core x) :
    Ev (Raw.z ∘ R.frozen.a =ᶠ[𝓝 x] grad4 (potential R)) :=
  germ hx fun _ hy => (ell hy).mono And.right

open View

/-! ## Interpolation and negligibility tools -/

variable {q r : ℝ}

omit [Epoch] in
private theorem burn {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (X 4 → F)}
    {c : ℝ} (n : ℕ) (h : K.Sym c q f x)
    (p : 0 ≤ c) (hr : q + c*n ≤ r) :
    K.g.Sym n f x 1 (K.val ^ r) := by
  refine ⟨h.uc.lower le_top, fun w e _ => ?_⟩
  have le : (w.length : ℝ) ≤ n := by exact_mod_cast e
  have d := ((h.kpds w).kval.mono (show _ ≤ r by price only [p, hr, le])).dom
  simpa [Pi.one_def, List.map_const'] using d

private abbrev proj (L : ℂ →L[ℝ] ℝ) {ι : Type} (H : X 4 → ι → ℂ) (x : X 4) :=
  lift L (H x)

private def back {ι : Type} : ((ι → ℝ) × (ι → ℝ)) →L[ℝ] ι → ℂ :=
  up.comp (.fst ..) + Complex.I • up.comp (.snd ..)

section
omit [Epoch]
variable {ι : Type} [Fintype ι]

private theorem parts_bd {v : ℋ (ι → ℂ)}
    (h : ∀ L : ℂ →L[ℝ] ℝ, K.Bd q (lift L v)) : K.Bd q v :=
  (Scale.Bd.of_dom (((h Complex.reCLM).dom.prodMk (h Complex.imCLM).dom).clm back)).congr
    (.all (parts v))

private theorem parts_sym {v : ℋ (X 4 → ι → ℂ)}
    (h : ∀ L : ℂ →L[ℝ] ℝ, K.Sym r q (proj L v) x) :
    K.Sym r q v x :=
  (((h Complex.reCLM).prodMk (h Complex.imCLM)).clm back).congr
    (.all (Eventually.of_forall fun y => (parts (v y)).symm))

end

/-! ## Vacuum hypotheses on a halo -/

private theorem sym_C (hx : A.Core x) : K.Sym R.mesh 0 (R.frozen.C R.host) x := by
  have h := A.air hx
  have t : K.Tame x R.soft 0 (fun x => Raw.C (R.host x) (upar R x) (grad4 R.host x) (R.aux x)) := by
    polyest [h.host.tame, h.u, h.host_grad, h.aux.tame]
  exact t.sym.kcost (soft R)

private theorem sym_F (hx : A.Core x) : K.Sym R.mesh 0 (R.frozen.F R.host) x := by
  have h := A.air hx
  simp only [Scale.Sym, Real.rpow_zero]
  refine .of_fin fun n _ => ?_
  have adm := Climate.adm h h.lift
  refine (Inp.F_twin (Climate.input h ⟨K, h.lift, n, K.val ^ R.mesh, ?_⟩).twin adm adm).left
  intro F _ _ m f t w d
  simpa only [Real.rpow_zero] using
    ((t.high w (by omega)).sym.kcost (soft R)).lower (l := n) le_top

/-- The differentiation-scale halo is healthy and vacuum to size q. -/
private def Calm (A : Pass R) (x : ℋ (X 4)) (q : ℝ) :=
  ∀ y : ℋ (X 4), K.Bd (-R.mesh) (y-x) →
    A.Core y ∧ K.Bd q (R.frozen.C R.host y) ∧ K.Bd q (R.frozen.F R.host y)

private theorem Calm.core (h : A.Calm x q) : A.Core x :=
  (h x (by simp only [sub_self]; exact .zero)).1

private theorem Calm.move (h : A.Calm x q) {y : ℋ (X 4)} (hy : K.Bd (-R.mesh) (y-x)) :
    A.Calm y q :=
  fun z hz => h z (by simpa only [sub_add_sub_cancel] using hz.add hy)

private theorem calm (hx : A.Core x) (ht : A.time 9 x)
    (hv : Ev (R.Vac R.host x (K.val ^ (-2 * R.soft)) q)) :
    A.Calm x q := by
  intro y hy
  have core : A.Core y :=
    have p := neg_neg_of_pos R.mesh_pos
    A.core_add hx hy p (A.span (r := 9.5) (A.time_add ht (by norm_num) hy p) (by norm_num))
  have d : Ev (dist y x ≤ K.val ^ (-2 * R.soft)) := by
    simp only [dist_eq_norm]
    exact hy _ (by price only [R.mesh_pos])
  exact ⟨core, .of_le ((hv.and d).mono fun h => (h.1 y h.2).1),
    .of_le ((hv.and d).mono fun h => (h.1 y h.2).2)⟩

private theorem Calm.hc (h : A.Calm x q) :
    K.g.Sym 2 (R.frozen.C R.host) x 1 (K.val ^ (q+2*R.mesh)) :=
  burn 2 (K.renew_ball fun y hy => ⟨sym_C (h y hy).1, (h y hy).2.1⟩)
    R.mesh_pos.le (by price only)

private theorem Calm.hf (h : A.Calm x q) :
    K.g.Sym 1 (R.frozen.F R.host) x 1 (K.val ^ (q+2*R.mesh)) :=
  burn 1 (K.renew_ball fun y hy => ⟨sym_F (h y hy).1, (h y hy).2.2⟩)
    R.mesh_pos.le (by price only [R.mesh_pos])

private abbrev Field (A : Pass R) {ι : Type} [Fintype ι] (r : ℝ)
    (H : ℋ (X 4 → ι → ℂ)) :=
  WKB.Amp K A.lot A.m r H

private theorem field {ι : Type} [Fintype ι] {v : ℋ (X 4 → ι → ℂ)} (h : A.Amp r v) :
    A.Field r (A.wave v) := A.slim.wave h A.mag.bd A.mpm

variable {H : ℋ (X 4 → Ten ℂ)}

private theorem tiny_of_calm (h : A.Field r H)
    (bd : ∀ x : ℋ (X 4), ∀ q, A.Calm x q → K.Bd (q + 20*A.m) (P R .red H x)) :
    A.Tiny (P R .red H) := by
  intro x ht q hv
  by_cases e : Ev (x ∈ A.lot.tube)
  · exact bd _ _ (calm (A.slim.core_tube e) ht hv)
  refine Scale.Bd.zero.congr ?_
  evt [h.localize x (A.span ht (by norm_num)) (Ev.not_iff.mpr e)] with z
  unfold P
  rw [Twin.single_congr _ z, Twin.single_zero]
  rfl

/-! ## Projecting and estimating on the core -/

section
/-- `w` plays the role of component `L` of `H` on the core. -/
private structure Plays (A : Pass R) (L : ℂ →L[ℝ] ℝ)
    (H : ℋ (X 4 → Ten ℂ)) (w : ℋ TenF) : Prop where
  smooth {x : ℋ (X 4)} : A.Core x → Ev (CAt ⊤ H x)
  proj_eq (x : ℋ (X 4)) : A.Core x → Ev (proj L H x = w x)

variable {L : ℂ →L[ℝ] ℝ} {w : ℋ TenF}

private theorem Plays.eq (e : A.Plays L H w) (hx : A.Core x) :
    Ev (proj L H =ᶠ[𝓝 x] w) :=
  germ hx e.proj_eq

private theorem Plays.c (e : A.Plays L H w) (hx : A.Core x) :
    Ev (proj L (linC R H) x = R.frozen.linC R.host w x) := by
  evt [e.smooth hx, e.eq hx] with h hw
  have a : proj L (linC R H) x = R.frozen.linC R.host (proj L H) x :=
    funext (R.frozen.linCℂ_real R.host L (h.differentiableAt (by simp)))
  have b : grad4 (proj L H) x = grad4 w x := funext fun i => pd_congr i hw
  rw [a, Frozen.linC_eq_linCT, Frozen.linC_eq_linCT, hw.self_of_nhds, b]

private theorem Plays.f (e : A.Plays L H w) (hx : A.Core x) :
    Ev (proj L (P R .red H) x = R.frozen.linF R.host w x) := by
  evt [e.smooth hx, e.eq hx, (A.air hx).tempo] with h hw t
  have d : CAt 2 w x := ((h.lower le_top).clm (lift L)).congr_of_eventuallyEq hw.symm
  rw [R.frozen.linF_eq_acc t d]
  exact (Twin.single_clm _ L (h.lower le_top)).symm.trans (Twin.single_congr _ hw)

private theorem Plays.null (e : A.Plays L H w) (hx : A.Core x) (h : A.Null (linC R H)) :
    K.g.Sym 2 (R.frozen.linC R.host w) x 1 (K.val ^ q) := by
  refine ((low_of.mp (h 2 q) x hx.1).clm (lift L)).congr ?_
  exact germ hx fun _ hy => (e.c hy).mono Eq.symm

private theorem wave_jet {ι : Type} [Fintype ι] {Z : ℋ (X 4 → ι → ℂ)}
    (h : A.Field (-A.m/2) Z) (L : ℂ →L[ℝ] ℝ) (hx : A.Core x) :
    K.g.Sym 3 (proj L Z) x 1 (K.val ^ (3*A.m)) := by
  have p := R.mesh_pos.le.trans A.mpm
  exact (burn 3 (h.tame _ hx.1).sym p (by price only [p])).clm _

end

/-! ## Gauge columns -/

private structure GaugePair (A : Pass R) (Z : ℋ (X 4 → Four ℂ)) (H : ℋ (X 4 → Ten ℂ)) : Prop where
  potential : A.Field (-A.m/2) Z
  wave : A.Field (A.m + -A.m/2) H
  relation : Ev (Set.EqOn H (lie R Z) A.lot.all)
  null : A.Null (P R .x Z)

private def undo (R : Region) [Cur] (y : X 4) (w : Four ℝ) :=
  unpack (upar R y) 0 0 • Raw.mv (R.host y) w

private theorem sym_undo {v : ℋ VecF} (hx : A.Core x) (hv : K.Sym R.soft q v x) :
    K.Sym R.soft q (fun y => undo R y (v y)) x := by
  have h := A.air hx
  have a := h.u.sym
  have b := h.host.tame.sym
  simp only [Real.rpow_zero] at a b
  unfold undo
  unfold Scale.Sym at hv ⊢
  polyest [a, b, hv]

namespace GaugePair

variable {Z : ℋ (X 4 → Four ℂ)} (w : A.GaugePair Z H)
include w

private theorem plays (L : ℂ →L[ℝ] ℝ) :
    A.Plays L H (R.frozen.J R.host (proj L Z)) where
  smooth hx := (w.wave.tame _ hx.1).smooth
  proj_eq x hx := by
    evt [hx.1, (w.potential.tame _ hx.1).smooth, w.relation] with hx m e
    rw [proj, e hx]
    exact funext (R.frozen.Jℂ_real R.host L (m.differentiableAt (by simp)))

private theorem undo_X (hx : A.Core x) (L : ℂ →L[ℝ] ℝ) :
    Ev (proj L (linC R H) x = undo R x (proj L (P R .x Z) x)) := by
  have b := A.air hx
  evt [(w.plays L).c hx, (w.potential.tame _ hx.1).smooth, b.tempo, ell hx, grad hx,
    b.host.tame.smooth, b.aux.tame.smooth] with h z t e gz m a
  have hv : CAt 2 (proj L Z) x := (z.lower le_top).clm (lift L)
  have px : proj L (P R .x Z) x = R.frozen.xF R.host (proj L Z) x := by
    rw [R.frozen.xF_eq_acc t hv]
    exact (Twin.single_clm _ L (z.lower le_top)).symm
  have d := t.lorentz.det
  rw [h, px, Frozen.xF_eq (m.lower le_top) d (a.lower le_top) (e.1.lower (by decide)) gz hv, undo]
  generalize R.frozen.linC R.host _ x = v
  change v = _ • (tensor R.host x).mv
    (normalizer (R.host x) • Mat.mv (unpack (upar R x)) v)
  simp only [normalizer, upar, invTen_unpack]
  erw [Mat.mv_smul, Mat.mv_inv_mv d, smul_inv_smul₀ t.inv_zero_neg.ne]

private theorem constraint : A.Null (linC R H) := by
  refine (null_iff_band 0 R.soft).mpr fun q => (band_zero_of R.soft_pos.le).mpr fun x hx => ?_
  by_cases e : Ev (x ∈ A.lot.tube)
  · have h := A.slim.core_tube e
    refine parts_sym fun L => (sym_undo (v := proj L (P R .x Z)) h
      (((band_zero_of R.soft_pos.le).mp w.null.band x hx).clm (lift L))).congr ?_
    exact germ h fun _ hy => w.undo_X hy L
  · refine Gauge.Sym.zero.congr ?_
    evt [w.wave.localize x hx (Ev.not_iff.mpr e)] with z
    exact z.eventually_nhds.mono fun y => linC_zero

private theorem tiny : A.Tiny (P R .red H) := by
  refine tiny_of_calm w.wave fun x q e => parts_bd fun L => ?_
  have a := w.plays L
  have h := A.air e.core
  have d := Frozen.dom_linF_J (s := R.frozen)
    (h.lift.sym h.host.low) (h.lift.sym h.aux.low) h.tempo (Climate.adm h h.lift).size
    ((ell e.core).mono And.left) (grad e.core) (.all .rfl) (.all .rfl)
    e.hc e.hf (wave_jet w.potential L e.core)
    ((a.null (q := q) e.core w.constraint).lower (by decide))
  refine Scale.Bd.congr ?_ ((a.f e.core).mono Eq.symm)
  dominance only [d, R.mesh_pos, A.mpm]

end GaugePair

/-! ## Shear columns -/

private structure Duo (A : Pass R) (H z : ℋ (X 4 → Ten ℂ)) : Prop where
  wave : A.Field (-A.m/2) H
  amp : A.Amp A.m z
  relation : Ev (Set.EqOn (P R .red H) (A.wave z) A.lot.all)
  constraint : A.Null (linC R H)
  rem {x : ℋ (X 4)} : Ev (x ∈ A.lot.all) → ∀ q, K.Bd q (A.π x (z x))

namespace Duo

variable {z : ℋ (X 4 → Ten ℂ)} (w : A.Duo H z)
include w

private theorem plays (L : ℂ →L[ℝ] ℝ) :
    A.Plays L H (proj L H) where
  smooth hx := (w.wave.tame _ hx.1).smooth
  proj_eq _ _ := .all rfl

private theorem double (L : ℂ →L[ℝ] ℝ) :
    A.Plays L (A.wave z) (R.frozen.linF R.host (proj L H)) where
  smooth hx := ((field w.amp).tame _ hx.1).smooth
  proj_eq x hx := by
    evt [hx.1, (w.plays L).f hx, w.relation] with hx e r
    rw [proj, ← r hx]; exact e

private theorem bound (hx : A.Core x) (hz : K.Bd r (z x)) :
    K.Bd r (P R .red H x) := by
  have d : K.Bd r (A.G x • z x) := by dominance only [A.carrier_bd x, hz]
  exact d.congr ((w.relation.and hx.1).mono fun e => (e.1 e.2).symm)

private theorem twice (e : A.Calm x q) (hr : q+4*A.m ≤ r) (hz : K.Bd r (z x)) :
    K.Bd r (linC R (A.wave z) x) := by
  refine parts_bd fun L => ?_
  have h := w.plays L
  have f : K.Bd r (R.frozen.linF R.host (proj L H) x) :=
    (Scale.Bd.of_dom ((w.bound e.core hz).dom.clm (lift L))).congr (h.f e.core)
  have b := A.air e.core
  have d := Frozen.dom_linC_linF (s := R.frozen)
    (b.lift.sym b.host.low) (b.lift.sym b.aux.low) b.tempo (Climate.adm b b.lift).size
    ((ell e.core).mono And.left) (grad e.core) (.all .rfl) (.all .rfl)
    e.hc e.hf (wave_jet w.wave L e.core) (h.null (q := q) e.core w.constraint) f.dom
  refine Scale.Bd.congr ?_ (((w.double L).c e.core).mono Eq.symm)
  dominance only [d, R.mesh_pos, A.gap, hr]

private theorem improve (e : A.Calm x q) (hr : q+4*A.m ≤ r)
    (hz : K.Sym R.mesh r z x) :
    K.Bd (r-A.m/2) (z x) := by
  have d : K.Bd r (A.G x • A.iM • A.D z x) :=
    (w.twice e hr hz.kval).congr
      (((A.conjugate w.amp).and e.core.1).mono fun h => h.1 x h.2)
  have c := (A.linC_tame e.core ⟨(w.amp.tame _ e.core.1).smooth, hz⟩).val
  have a : K.Bd (r-A.m/2) (A.S x (z x)) := by
    unfold D at d
    dominance only [d, A.carrier_bd x, A.iMag, c, A.gap, R.mesh_pos]
  have p := w.rem e.core.1 (r-A.m/2)
  simp only [π_eq] at p
  dominance only [p, (A.t_l e.core (.const a)).val]

private theorem bootstrap (q : ℝ) : ∀ x : ℋ (X 4), A.Calm x q → K.Bd (q+4*A.m) (z x) := by
  have t {x : ℋ (X 4)} (h : A.Calm x q) := w.amp.tame x h.core.1
  have d := half_pos (R.mesh_pos.trans_le A.mpm)
  refine arch_back (fun r => ∀ x : ℋ (X 4), A.Calm x q → K.Bd r (z x)) d A.m
    (fun _ le _ h => (t h).val.mono le) fun r hr ih x h => ?_
  have u := K.renew_ball fun _ e => ⟨(t (h.move e)).sym, ih _ (h.move e)⟩
  simpa only [add_sub_cancel_right] using w.improve h (hr.trans (le_add_of_nonneg_right d.le)) u

private theorem tiny : A.Tiny (P R .red H) :=
  tiny_of_calm w.wave fun _ _ h =>
    (w.bound h.core (w.bootstrap _ _ h)).mono (by price only [A.mpm, R.mesh_pos])

end Duo

/-! ## Differential compatibility -/

variable (A)

/-- If `P Z` is negligible, the gauge column `lie Z` solves the
constraint up to negligible and `P` up to local vacuum errors. -/
public theorem gauge_solution {z : ℋ (Spacetime .x)} (h : A.Amp (-A.m/2) z)
    (n : A.Null (P R .x (A.wave z))) :
    A.Null (linC R (A.wave (A.J z))) ∧ A.Tiny (P R .red (A.wave (A.J z))) :=
  have d : A.GaugePair (A.wave z) (A.wave (A.J z)) :=
    ⟨field h, field (A.amp_j h), A.create h, n⟩
  ⟨d.constraint, d.tiny⟩

/-- If a column solves the constraint and projected wave equation up to negligible,
then it solves the full equation up to local vacuum errors. -/
public theorem shear_solution {v : ℋ (Spacetime .red)} (h : A.Amp (-A.m/2) v)
    (n : A.Null (linC R (A.wave v))) (d : A.Null (A.defect v)) :
    A.Tiny (P R .red (A.wave v)) := by
  apply Duo.tiny (z := A.iM • A.Q .red v)
  refine ⟨field h, ((A.amp_Q h).const_smul A.iMag.bd).weaken (by price only [A.gap]),
    ?_, n, ?_⟩
  · evt [(A.pilot .red).single_wave h A.mag.lo.ne_zero] with e
    exact fun x hx => (e x hx).trans (mul_smul ..)
  · intro x hx q
    have a := (d.bd (q-A.m)).of_val x hx
    have b : K.Bd q (A.iM • A.defect v x) := by dominance only [a, A.iMag]
    exact b.congr (.all (map_smul (A.π x) ..).symm)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.Pass
