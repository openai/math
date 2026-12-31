module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CalDefs
import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model.Scalar
import OAI.MathematicalPhysics.NewtonianGravity.Three.Laws
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.Three.Harmonic
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.Integral
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Charge
open Filter Topology
open scoped FastCore

variable {D : Dim} {ι : Type} {l : Filter ι}
variable (M : Model D l)

/-- Accessible width, much larger than actual diagonal arguments. -/
def γ : ι → ℝ := M.w (-0.01)

/-- Shape parameters (scaled to width one). -/
abbrev Shape := ℂ × ℝ

def spin (θ : ℝ) (s : Shape) : Shape :=
  (Complex.exp (Complex.I * θ) * s.1, s.2)

/-- Parameter on the diagonal. -/
def diag (i : ι) (p : D.NB) : Shape :=
  let t := (M.nb i).lam p / γ M i
  (t, t)

/-- The extension at fixed offset and the extreme amplitude computed there. -/
structure Extends (h : NGerm D l ℝ) (F : ι → Shape × D.NB → ℂ)
    (A : ℕ → ι → Alpha → ℂ) : Prop where
  invariant : NB.Invariant 0 (M.valid.scInv * h)
  diagonal : (AGerm.ofReal (M.valid.scInv * h)).Rep
    (fun i p => ((M.nb i).lam p : ℂ) * F i (diag M i p, p))
  bound : LocEst l ({0} ×ˢ D.nbDom) (M.w 1) F
  vanishes : ∀ᶠ z in (ADom.local l D.nbDom).filter,
    F z.1 (0, z.2) = 0 ∧ fderiv ℝ (fun s => F z.1 (s, z.2)) 0 = 0
  yaw : ∀ᶠ z in (ADom.local l D.nbDom).filter, ∀ᶠ θ : ℝ in 𝓝 0, ∀ᶠ s : Shape in 𝓝 0,
    F z.1 (s, Dim.NB.yaw θ z.2) = F z.1 (spin θ s, z.2)
  extreme {m : ℕ} (hm : D.Required m) : ∀ᶠ z in (ADom.local l D.nbDom).filter,
    Harmonic.dz^[m] (fun a => F z.1 ((a, 0), z.2)) 0 / m.factorial =
      (γ M z.1 : ℂ) ^ m * A m z.1 z.2.alpha * z.2.moment m

/-- The hypotheses over all offsets and estimates relating the amplitudes. -/
structure Family (d : ι → ℝ) (h : D.Z → NGerm D l ℝ)
    (F : D.Z → ι → Shape × D.NB → ℂ)
    (A : D.Z → ℕ → ι → Alpha → ℂ) : Prop where
  sample (z) : Extends M (h z) (F z) (A z)
  amp {m : ℕ} (hm : D.Required m) : LocEst l Set.univ (M.w 0.0001) (A 0 m)
  diff {m : ℕ} (hm : D.Required m) (z) : LocEst l Set.univ (M.w (-0.039)) (A z m - A 0 m)
  moment {m : ℕ} (hm : D.Required m) (x : Alpha) :
    AEst l (fun _ => x) 1 (fun i y => A 0 m i y - d i • M.moment m i)
      (fun i => ‖M.moment m i‖) ∧
    (fun i => A 0 m i x - d i • M.moment m i) =o[l] M.moment m

end OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Charge

end
end

open scoped OAI.MathematicalPhysics.NewtonianGravity.Three.FastCore

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Charge
open Harmonic Filter Topology
open Complex (I)
open scoped ContDiff ComplexConjugate

/-! ### Shape-linear forms and their three projections -/

private inductive Kind where
  | pos | neg | vert

private def shift : Kind → ℤ
  | .pos => 1
  | .neg => -1
  | .vert => 0

open ContinuousLinearMap in
private def proj : Kind → (Shape →L[ℝ] ℂ) →L[ℝ] ℂ
  | .pos => (2 : ℂ)⁻¹ • (apply ℝ ℂ (1, 0) - I • apply ℝ ℂ (I, 0))
  | .neg => (2 : ℂ)⁻¹ • (apply ℝ ℂ (1, 0) + I • apply ℝ ℂ (I, 0))
  | .vert => apply ℝ ℂ (0, 1)

private lemma proj_sum (L : Shape →L[ℝ] ℂ) (s : Shape) :
    L s = s.1 * proj .pos L + conj s.1 * proj .neg L + s.2 * proj .vert L := by
  simp only [proj, smul_apply, sub_apply, add_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul]
  vector

private def factor (j : ℤ) (θ : ℝ) : ℂ :=
  Complex.exp (I * (j : ℂ) * θ)

private lemma proj_shift {L L' : Shape →L[ℝ] ℂ} {θ : ℝ} {j : ℤ}
    (h : ∀ s, L' s = factor j θ * L (spin θ s)) (k : Kind) :
    proj k L' = factor (j + shift k) θ * proj k L := by
  have hp : factor 1 θ = Complex.exp (I * θ) := by rw [factor, Int.cast_one, mul_one]
  have hn : factor (-1) θ = conj (Complex.exp (I * θ)) := by
    rw [factor, Int.cast_neg, Int.cast_one, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal, mul_neg_one]
  have hz : factor 0 θ = 1 := by
    rw [factor, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero]
  have add : factor (j + shift k) θ = factor j θ * factor (shift k) θ := by
    rw [factor, Int.cast_add, mul_add, add_mul, Complex.exp_add]
    rfl
  rw [add]
  cases k <;>
    simp only [proj, smul_apply, sub_apply, add_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul, h, shift, hp, hn, hz, spin] <;> vector

/-! ### Equivariance of averaged derivatives -/
section

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {F : E × X → ℂ} {p p' : E}

private lemma slice {s : X} (h : AnalyticAt ℝ F (p, s)) :
    HasFDerivAt (fun x => F (p, x)) (fderiv ℝ F (p, s) ∘L .inr ℝ E X) s :=
  h.differentiableAt.hasFDerivAt.comp s
    ((hasFDerivAt_const p s).prodMk (hasFDerivAt_id s))

private lemma line_integral {s : X}
    (h : ∀ t ∈ Set.uIcc (0 : ℝ) 1, AnalyticAt ℝ F (p, t • s)) (v : X) :
    hdmd F (p, s) v = ∫ t in (0 : ℝ)..1, fderiv ℝ F (p, t • s) (0, v) := by
  have hc : ContinuousOn (fun t : ℝ => fderiv ℝ F (p, t • s)) (Set.uIcc 0 1) :=
    fun t ht => ((h t ht).fderiv.continuousAt.comp (f := fun u : ℝ => (p, u • s))
      (continuousAt_const.prodMk (continuousAt_id.smul continuousAt_const))).continuousWithinAt
  have e (t : ℝ) : AffineMap.lineMap (p, 0) (p, s) t = (p, t • s) := by
    simp [AffineMap.lineMap_apply_module']
  change secantL F (p, 0) (p, s) (0, v) = _
  simp only [secantL, e]
  exact ContinuousLinearMap.intervalIntegral_apply hc.intervalIntegrable _

private lemma rays {P : X → Prop} (h : ∀ᶠ x in 𝓝 0, P x) :
    ∀ᶠ s : X in 𝓝 0, ∀ t ∈ Set.uIcc (0 : ℝ) 1, P (t • s) := by
  refine isCompact_uIcc.eventually_forall_of_forall_eventually fun t _ => ?_
  have ht : Tendsto (fun q : X × ℝ => q.2 • q.1) (𝓝 (0, t)) (𝓝 0) :=
    (continuousAt_snd.smul continuousAt_fst).tendsto.trans_eq (congrArg nhds (smul_zero _))
  exact ht.eventually h

private lemma transform (R : X →L[ℝ] X) {c : ℂ}
    (hp : AnalyticAt ℝ F (p, 0)) (hp' : AnalyticAt ℝ F (p', 0))
    (h : (fun s => F (p', s)) =ᶠ[𝓝 0] (fun s => c * F (p, R s))) :
    ∀ᶠ s : X in 𝓝 0, ∀ v, hdmd F (p', s) v = c * hdmd F (p, R s) (R v) := by
  have hr : Tendsto R (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using R.continuous.tendsto 0
  filter_upwards [hr.eventually (rays ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    hp.eventually_analyticAt)), rays ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    hp'.eventually_analyticAt), rays (eventually_eventually_nhds.mpr h)]
    with s hs hs' he v
  rw [line_integral hs', line_integral hs, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht => ?_
  have a : AnalyticAt ℝ F (p, R (t • s)) := by rw [map_smul]; exact hs t ht
  have d := ((slice a).comp _ R.hasFDerivAt).const_mul c
  have e := (slice (hs' t ht)).unique (d.congr_of_eventuallyEq (he t ht))
  rw [← map_smul]
  exact DFunLike.congr_fun e v

end

/-! ### Iterating the Wirtinger derivative -/

private lemma dz_z (z : ℂ) : dz (fun w => w) z = 1 := by unfold dz; fd; vector

private lemma dz_bar (z : ℂ) : dz (fun w => conj w) z = 0 := by unfold dz; fd; vector

private lemma id_an : AnalyticAt ℝ (fun z : ℂ => z) 0 := analyticAt_id

private lemma coeff_z {f : ℂ → ℂ} (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    dz^[n + 1] (fun z => z * f z) 0 = (n + 1 : ℂ) * dz^[n] f 0 := by
  have step (f : ℂ → ℂ) (hf : AnalyticAt ℝ f 0) (n : ℕ) :
      dz^[n + 1] (fun z => z * f z) 0 =
        dz^[n] f 0 + dz^[n] (fun z => z * dz f z) 0 := by
    rw [Function.iterate_succ_apply, ← dz_iterate_add n hf
      (id_an.fun_mul (analyticAt_dz hf))]
    refine dz_iterate_congr n (hf.eventually_analyticAt.mono fun z hz => ?_)
    have hi : DifferentiableAt ℝ (fun z : ℂ => z) z := differentiableAt_id
    rw [dz_mul hi hz.differentiableAt, dz_z, one_mul]
  induction n generalizing f with
  | zero =>
    rw [step _ hf, Function.iterate_zero_apply, Function.iterate_zero_apply, zero_mul,
      add_zero, Nat.cast_zero, zero_add, one_mul]
  | succ n ih =>
    rw [step _ hf, ih (analyticAt_dz hf), Nat.cast_succ, add_mul (_ + 1) 1,
      Function.iterate_succ_apply, one_mul, add_comm]

private lemma bar_analytic (z : ℂ) : AnalyticAt ℝ (fun w => conj w) z := by cd

private lemma coeff_bar {f : ℂ → ℂ} (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    dz^[n] (fun z => conj z * f z) 0 = 0 := by
  induction n generalizing f with
  | zero => rw [Function.iterate_zero_apply, map_zero, zero_mul]
  | succ n ih =>
    refine (dz_iterate_congr n ?_).trans (ih (analyticAt_dz hf))
    refine hf.eventually_analyticAt.mono fun z hz => ?_
    rw [dz_mul (bar_analytic z).differentiableAt hz.differentiableAt, dz_bar, zero_mul, zero_add]

/-! ### The child terms -/
section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E × Shape → ℂ} {p p' : E}

private def child (k : Kind) (F : E × Shape → ℂ) (x : E × Shape) : ℂ :=
  proj k (hdmd F x)

private lemma child_zero (hp : AnalyticAt ℝ F (p, 0))
    (h : fderiv ℝ (fun s => F (p, s)) 0 = 0) (k : Kind) :
    child k F (p, 0) = 0 := by
  rw [child, hdmd_zero, ← (slice hp).fderiv, h, map_zero]

private lemma child_shift {θ : ℝ} {j : ℤ}
    (hp : AnalyticAt ℝ F (p, 0)) (hp' : AnalyticAt ℝ F (p', 0))
    (h : ∀ᶠ s in 𝓝 0, F (p', s) = factor j θ * F (p, spin θ s))
    (k : Kind) :
    ∀ᶠ s in 𝓝 0,
      child k F (p', s) = factor (j + shift k) θ * child k F (p, spin θ s) := by
  let R : Shape →L[ℝ] Shape :=
    (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (I * θ))).prodMap (.id ..)
  exact (transform R hp hp' h).mono fun _ hs => proj_shift hs k

private lemma child_sum {s : Shape} (h : hdmd F (p, s) s = F (p, s) - F (p, 0)) :
    F (p, s) = F (p, 0) + (s.1 * child .pos F (p, s) + conj s.1 * child .neg F (p, s)
      + s.2 * child .vert F (p, s)) := by
  rw [← sub_eq_iff_eq_add', ← h]
  exact proj_sum _ _

/-- Positive pure-power coefficient. -/
private def coeff (F : E × Shape → ℂ) (p : E) (n : ℕ) : ℂ :=
  dz^[n] (fun z => F (p, z, 0)) 0 / n.factorial

private lemma child_coeff (hp : AnalyticAt ℝ F (p, 0)) (n : ℕ) :
    coeff F p (n + 1) = coeff (child .pos F) p n := by
  have hd : ContDiffAt ℝ ω F (p, 0) := hp.contDiffAt
  have hg : AnalyticAt ℝ (hdmd F) (p, 0) := (ContDiffAt.hdmd hd le_top).analyticAt
  have hi : AnalyticAt ℝ (fun z : ℂ => (p, z, (0 : ℝ))) 0 := by cd
  have ha (k : Kind) : AnalyticAt ℝ (fun z => child k F (p, z, 0)) 0 :=
    ((proj k).analyticAt _).comp (hg.comp (f := fun z => (p, z, 0)) hi)
  have e : (fun z => F (p, z, 0)) =ᶠ[𝓝 0] (fun z =>
      F (p, 0) + (z * child .pos F (p, z, 0) + conj z * child .neg F (p, z, 0))) := by
    refine (hi.continuousAt.eventually (ContDiffAt.eventually_hdmd_apply hd (by decide))).mono fun z h
      => ?_
    simpa only [Complex.ofReal_zero, zero_mul, add_zero] using child_sum h
  have a := id_an.fun_mul (ha .pos)
  have b := (bar_analytic 0).fun_mul (ha .neg)
  have ne : (n : ℂ) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr n.succ_ne_zero
  rw [coeff, coeff, dz_iterate_congr _ e,
    dz_iterate_add _ analyticAt_const (a.fun_add b), dz_iterate_const n.succ_ne_zero,
    dz_iterate_add _ a b, coeff_z (ha .pos), coeff_bar (ha .neg), zero_add, add_zero,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_div_mul_left _ _ ne]

end

/-! ### On the normalized base -/

open Asymptotics

section

variable {D : Dim} {ι : Type} {l : Filter ι}
variable {M : Model D l} {d m : ℕ} {j : ℤ} {F : ι → D.NB × Shape → ℂ}

/-- Induction hypotheses on a term at depth d. -/
private structure Branch (M : Model D l) (d : ℕ) (j : ℤ)
    (F : ι → D.NB × Shape → ℂ) : Prop where
  freq : |j| ≤ (d : ℤ)
  bound (x) : x ∈ D.nbDom → AEst l (fun _ => (x, 0)) 1 F (M.w 1)
  yaw : ∀ᶠ z in (ADom.local l D.nbDom).filter, ∀ᶠ θ : ℝ in 𝓝 0, ∀ᶠ s : Shape in 𝓝 0,
    F z.1 (Dim.NB.yaw θ z.2, s) = factor j θ * F z.1 (z.2, spin θ s)
  zero : d < 2 → ∀ᶠ z in (ADom.local l D.nbDom).filter, F z.1 (z.2, 0) = 0
  der : d = 0 → ∀ᶠ z in (ADom.local l D.nbDom).filter,
    fderiv ℝ (fun s => F z.1 (z.2, s)) 0 = 0

private lemma width : ∀ᶠ i in l, 0 < (1 : ι → ℝ) i :=
  .of_forall fun _ => zero_lt_one

private lemma identity {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    AEst l (fun _ => x) 1 (fun _ y => y) 1 :=
  .id width (isBigO_const_one ℝ x l)

private lemma initial {h F A} (s : Extends M h F A) :
    Branch M 0 0 (fun i x => F i (x.2, x.1)) where
  freq := by simp
  bound x hx := by
    have a := identity (l := l) (x, (0 : Shape))
    exact (a.snd.prodMk a.fst).post (s.bound (0, x) ⟨rfl, hx⟩)
  yaw := s.yaw.mono fun _ h => h.mono fun _ ht => ht.mono fun _ hs => by
    rw [hs, factor, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  zero _ := s.vanishes.mono fun _ => And.left
  der _ := s.vanishes.mono fun _ => And.right

private lemma near_fixed {E : Type} [NormedAddCommGroup E] (x : E) :
    near l (fun _ => x) 1 = l ×ˢ 𝓝 x :=
  near_const x

private lemma Branch.analytic (h : Branch M d j F) :
    ∀ᶠ z in (ADom.local l D.nbDom).filter, AnalyticAt ℝ (F z.1) (z.2, 0) := by
  refine ADom.eventually_local.mpr fun x hx => ?_
  have a := (h.bound x hx).analyticAt
  rw [near_fixed] at a
  exact (tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds)).eventually a

private lemma Branch.split (h : Branch M d j F) (k : Kind) :
    Branch M (d + 1) (j + shift k) (fun i => child k (F i)) where
  freq := by
    rw [Nat.cast_succ]
    exact (abs_add_le ..).trans (add_le_add h.freq (by cases k <;> decide))
  bound x hx := by
    have a := (h.bound x hx).hdmd
    simp only [Pi.one_apply, div_one] at a
    exact a.clm (proj k)
  yaw := by
    filter_upwards [h.analytic, h.yaw] with z ha hz
    have ht := z.2.deriv_yaw.continuousAt.tendsto
    rw [Dim.NB.yaw_zero] at ht
    filter_upwards [(ht.prodMk_nhds tendsto_const_nhds).eventually ha.eventually_analyticAt, hz]
      with θ ha' he using child_shift ha ha' he k
  zero hd := (h.analytic.and (h.der (by omega))).mono fun _ a => child_zero a.1 a.2 k
  der hd := (d.succ_ne_zero hd).elim

private lemma ratio_bound (M : Model D l) :
    (M.w (-10) * (γ M)⁻¹) =O[l] M.w (-9) := by
  rw [γ, ← Scale.w_neg, ← Scale.w_add]
  exact M.scale.big (by norm_num)

private lemma diag_input (M : Model D l) (x) (hx : x ∈ D.nbDom) :
    AEst l (fun _ => x) 1 (fun i p => (p, diag M i p)) 1 ∧
    (fun i => (x, diag M i x) - (x, 0)) =o[l] (1 : ι → ℝ) := by
  have t : AEst l (fun _ => x) 1 (fun i p => (M.nb i).lam p / γ M i) (M.w (-9)) := by
    simp only [div_eq_mul_inv]
    exact ((M.est_lam.gest.aest M.valid.lam_rep hx).mul
      (AEst.const width (isBigO_refl (γ M)⁻¹ _))).mono (ratio_bound M)
  have a : AEst l (fun _ => x) 1 (diag M) (M.w (-9)) := (t.clm Complex.ofRealCLM).prodMk t
  have small : M.w (-9) =o[l] (1 : ι → ℝ) :=
    (isLittleO_one_iff ℝ).mpr (M.scale.tendsto_w_neg (by norm_num))
  refine ⟨(identity x).prodMk (a.mono small.isBigO), ?_⟩
  simp only [Prod.mk_sub_mk, sub_self, sub_zero]
  exact (isLittleO_one_iff ℝ).mpr (tendsto_const_nhds.prodMk_nhds
    ((isLittleO_one_iff ℝ).mp (a.isBigO.trans_isLittleO small)))

private lemma Branch.diagonal (h : Branch M d j F) :
    LocEst l D.nbDom (M.w 1) (fun i p => F i (p, diag M i p)) := by
  intro x hx
  obtain ⟨a, t⟩ := diag_input M x hx
  exact a.post ((h.bound x hx).move t)

private lemma Branch.center (h : Branch M d j F) :
    LocEst l D.nbDom (M.w 1) (fun i p => F i (p, 0)) :=
  fun x hx => ((identity x).prodMk (AEst.zero width)).post (h.bound x hx)

private lemma Branch.hadamard (h : Branch M d j F) :
    ∀ᶠ z in (ADom.local l D.nbDom).filter,
      hdmd (F z.1) (z.2, diag M z.1 z.2) (diag M z.1 z.2)
        = F z.1 (z.2, diag M z.1 z.2) - F z.1 (z.2, 0) := by
  refine ADom.eventually_local.mpr fun x hx => ?_
  obtain ⟨a, t⟩ := diag_input M x hx
  have ht := a.tendsto width
  rw [near_fixed, near_move t] at ht
  exact ht.eventually (h.bound x hx).eventually_hdmd_apply

private lemma Branch.charge (h : Branch M d j F) {g : NGerm D l ℂ}
    (r : g.Rep (fun i p => F i (p, 0))) : NB.Charge j g := by
  apply (r.dir NB.yaw_rep).eq (r.const_smul _)
  filter_upwards [r.analytic, h.yaw] with z ha hz
  have a := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 z.2.deriv_yaw z.2.yaw_zero.symm
  have b := (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul (I * j)).cexp).mul_const
    (F z.1 (z.2, 0))
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_one,
    mul_one, one_mul] at b
  refine a.unique (b.congr_of_eventuallyEq (hz.mono fun θ hθ => ?_))
  have e : spin θ 0 = 0 := by simp [spin]
  have hh := hθ.self_of_nhds
  rw [e] at hh
  exact hh

/-! ### Power accounting -/

/-- From depth 2 on, after factoring out q powers, the cost multiplier
has banked 24 powers of X; thus after applying the factor to F we
can still ask for 23. -/
private def cost (M : Model D l) (d : ℕ) : ι → ℝ :=
  fun i => (M.nb i).dq * ((M.nb i).dq * (γ M i)⁻¹) ^ d

private lemma cost_bound (M : Model D l) (hd : 2 ≤ d) : cost M d =O[l] M.w (-24) := by
  have h := M.dq_upper.mul (isBigO_refl (γ M)⁻¹ l)
  have a := M.dq_upper.mul ((h.trans (ratio_bound M)).pow d)
  change cost M d =O[l] (M.w (-10) * M.w (-9) ^ d) at a
  rw [← Scale.w_mul_nat, ← Scale.w_add] at a
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact a.trans (M.scale.big (by linarith only [hd']))

private def weight (M : Model D l) (d : ℕ) (i : ι) (p : D.NB) : ℂ :=
  (M.nb i).lam p * (↑((M.nb i).lam p / γ M i) : ℂ) ^ d

private lemma weight_factor (M : Model D l) (d : ℕ) (i : ι) (p : D.NB) :
    weight M d i p = (p.q : ℂ) ^ (d + 1) * cost M d i := by
  rw [weight, NBScale.lam, cost, div_eq_mul_inv, mul_right_comm, pow_succ]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  ring

private def Piece (M : Model D l) (m : ℕ) (f : ι → D.NB → ℂ) : Prop :=
  ∃ g, M.Tail False (-23) m g ∧ g.Rep f

private lemma Piece.add {f g} (a : Piece M m f) (b : Piece M m g) :
    Piece M m (fun i p => f i p + g i p) :=
  let ⟨_, ha, ra⟩ := a
  let ⟨_, hb, rb⟩ := b
  ⟨_, ha.add hb, ra.add rb⟩

private lemma Piece.congr {f g : ι → D.NB → ℂ} (a : Piece M m f)
    (h : ∀ᶠ z in (ADom.local l D.nbDom).filter, f z.1 z.2 = g z.1 z.2) : Piece M m g :=
  let ⟨_, ha, ra⟩ := a
  ⟨_, ha, ra.congr h⟩

private lemma Piece.zero : Piece M m (fun _ _ => 0) :=
  ⟨_, .zero, AGerm.zero_rep⟩

private lemma piece_weight {f : ι → D.NB → ℂ}
    (h : LocEst l D.nbDom (M.w 1) f) (hd : 2 ≤ d)
    (allowed : ∀ g : NGerm D l ℂ, g.Rep f →
      let t := (AGerm.const (cost M d) : NGerm D l ℝ) • g
      Est M.scale (-23) t → M.Tail False (-23) m (AGerm.ofReal NB.q ^ (d + 1) * t)) :
    Piece M m (fun i p => weight M d i p * f i p) := by
  let g : NGerm D l ℂ := AGerm.safe f
  have r : g.Rep f := LocEst.safe_rep h
  have a : Est M.scale 1 g := r.gest h
  have b : Est M.scale (-24) (AGerm.const (cost M d) : NGerm D l ℝ) :=
    Est.const (cost_bound M hd)
  refine ⟨_, allowed g r ((b.smul a).mono (by norm_num)),
    ((NB.q_rep.ofReal.pow _).mul ((AGerm.const_rep _).smul r)).congr (.of_forall fun z => ?_)⟩
  rw [weight_factor, Complex.real_smul, mul_assoc]

/-! ### The positive extreme -/

/-- The contribution from this branch to the positive extreme at m.
It is only the pure z coefficient, and that only if we've always taken
the positive child. -/
private def tip (M : Model D l) (m d : ℕ) (j : ℤ)
    (F : ι → D.NB × Shape → ℂ) (i : ι) (p : D.NB) : ℂ :=
  if d ≤ m ∧ j = (d : ℤ) then weight M m i p * coeff (F i) p (m - d) else 0

/-- The d-th layer (evaluation at shape zero), except the extreme. -/
private def layer (M : Model D l) (m d : ℕ) (j : ℤ)
    (F : ι → D.NB × Shape → ℂ) (i : ι) (p : D.NB) : ℂ :=
  if d = m ∧ j = (d : ℤ) then 0 else weight M d i p * F i (p, 0)

private lemma Branch.layer_piece (h : Branch M d j F)
    (hd : d < D.maxMoment + 2) : Piece M m (layer M m d j F) := by
  unfold layer
  split
  · exact Piece.zero
  · rename_i ne
    rcases lt_or_ge d 2 with ht | ht
    · exact Piece.zero.congr ((h.zero ht).mono fun _ hz => by rw [hz, mul_zero])
    apply piece_weight h.center ht
    intro g r
    have hf := h.freq
    exact .low (by omega) (by omega) (by omega) (by omega)
      False.elim ((h.charge r).smul (AGerm.const_dir ..))

private lemma tip_step {i : ι} {p : D.NB} (a : AnalyticAt ℝ (F i) (p, 0)) :
    weight M d i p * F i (p, 0) - tip M m d j F i p =
      layer M m d j F i p - tip M m (d + 1) (j + 1) (fun i => child .pos (F i)) i p := by
  unfold layer tip
  split
  · rename_i e
    rcases e.1.eq_or_lt with rfl | lt
    · rw [ite_eq_left ⟨rfl, e.2⟩, ite_eq_right (by omega), Nat.sub_self, coeff,
        Function.iterate_zero_apply, Nat.factorial_zero, Nat.cast_one, div_one]
      exact (sub_self _).trans (sub_self _).symm
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), show m - d = (m - (d + 1)) + 1 by omega,
      child_coeff a]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private def rest (M : Model D l) (m d : ℕ) (j : ℤ)
    (F : ι → D.NB × Shape → ℂ) (i : ι) (p : D.NB) : ℂ :=
  weight M d i p * F i (p, diag M i p) - tip M m d j F i p

/-- The central decomposition by backwards induction on depth. At the
last depth, the whole term is high. At the other steps, take out
one layer and invoke one-step tip accounting. -/
private lemma Branch.expansion (h : Branch M d j F) (hm : D.Required m)
    (hd : d ≤ D.maxMoment + 2) : Piece M m (rest M m d j F) := by
  induction hd using Nat.decreasingInduction generalizing j F with
  | self =>
    have ne : ¬ (D.maxMoment + 2 ≤ m ∧ j = ((D.maxMoment + 2 : ℕ) : ℤ)) := by
      have := hm.2
      omega
    unfold rest
    simp only [tip, ite_eq_right ne, sub_zero]
    exact piece_weight h.diagonal (by omega) (fun _ _ => .high)
  | of_succ d hd ih =>
    have kid (k) := ih (h.split k)
    refine ((h.layer_piece hd).add (((kid .pos).add (kid .neg)).add (kid .vert))).congr ?_
    filter_upwards [h.analytic, h.hadamard] with ⟨i, p⟩ a ha
    have hv (k : Kind) (hk : shift k ≤ 0) :
        tip M m (d + 1) (j + shift k) (fun i => child k (F i)) i p = 0 := by
      have := le_trans (le_abs_self _) h.freq
      rw [tip, ite_eq_right (by omega)]
    dsimp only [rest]
    rw [hv .neg (by decide), hv .vert (by decide)]
    symm
    rw [child_sum ha, mul_add, add_sub_right_comm, tip_step a]
    have ws : weight M (d + 1) i p = weight M d i p * (diag M i p).1 := by
      rw [weight, weight, pow_succ, mul_assoc]; rfl
    rw [ws]
    simp only [diag, Complex.conj_ofReal, shift, sub_zero, mul_add, ← mul_assoc]
    abel

/-! ### Calibration -/

private lemma tide_tail {h G A} (s : Extends M h G A) (hm : D.Required m)
    {b : AlphaGerm l ℂ} (amp : b.Rep (A m)) :
    M.Tail False (-23) m (AGerm.ofReal (M.valid.scInv * h) - M.edge m b) := by
  obtain ⟨g, hg, r⟩ := (initial s).expansion hm (Nat.zero_le _)
  have e : g = AGerm.ofReal (M.valid.scInv * h) - M.edge m b := by
    apply r.eq (s.diagonal.sub ((M.valid.lam_rep.ofReal.pow _).mul
      ((NB.moment_rep m).mul (amp.lift D))))
    filter_upwards [s.extreme hm] with ⟨i, p⟩ ex
    rw [rest, tip, ite_eq_left ⟨Nat.zero_le _, Int.natCast_zero.symm⟩, Nat.sub_zero, coeff]
    dsimp only
    rw [ex, weight, pow_zero, mul_one, weight, pow_succ']
    congr 1
    have ng : (γ M i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.w_pos _ _).ne'
    simp only [mul_assoc]
    rw [← mul_assoc (_ ^ m), ← mul_pow, Complex.ofReal_div, div_mul_cancel₀ _ ng,
      mul_comm (p.moment m)]
  rw [← e]
  exact hg

end

/-- Charged expansion for samples. -/
public theorem Family.quality {D : Dim} {ι : Type} {l : Filter ι} {M : Model D l}
    {d h F A} (s : Family M d h F A) : M.Quality 0 d h := by
  -- First calibrate at zero offset.
  let b (m) : AlphaGerm l ℂ := AGerm.safe (A 0 m)
  have r {m} (hm : D.Required m) : (b m).Rep (A 0 m) :=
    LocEst.safe_rep (s.amp hm)
  have t {m} (hm : D.Required m) := tide_tail (s.sample 0) hm (r hm)
  constructor
  · have info : M.BaseInfo 0.0001 (h 0) 0 b := by
      refine ⟨(s.sample 0).invariant, .zero, ?_, fun hm => (r hm).gest (s.amp hm), fun hm => ?_⟩
      · rw [map_zero]
        exact .zero
      · rw [map_zero, sub_zero]
        exact (t hm).mono (by norm_num)
    refine ⟨_, _, info, ?_, ?_, fun hm => ?_⟩
    · rw [map_zero, zero_mul, AGerm.const_zero, sub_zero]
      exact .zero
    · rw [Model.duration, map_zero, mul_zero, sub_zero, zero_mul, AGerm.const_zero, sub_zero]
      exact .zero
    · refine (Close.rep_iff ((r hm).sub (AGerm.const_rep _))).mpr fun x _ =>
        ⟨(s.moment hm x).1, (s.moment hm x).2.norm_right⟩
  · intro z
    rw [AGerm.const_zero, zero_mul, sub_zero]
    -- For general offset estimate the difference, using subtraction
    -- closure of tails and the saving on amplitude differences.
    let u (m) : AlphaGerm l ℂ := AGerm.safe (A z m - A 0 m)
    suffices info : M.BaseInfo (-0.039) (h z - h 0) 0 u from
      info.offset (by norm_num)
    rw [Model.BaseInfo, mul_sub]
    refine ⟨(s.sample z).invariant.sub (s.sample 0).invariant, .zero,
      ?_, fun hm => LocEst.gest (s.diff hm z), ?_⟩
    · rw [map_zero]
      exact .zero
    · intro m hm
      have ru : (u m).Rep (A z m - A 0 m) :=
        LocEst.safe_rep (s.diff hm z)
      have rz : (u m + b m).Rep (A z m) :=
        (ru.add (r hm)).congr (.of_forall fun _ => sub_add_cancel _ _)
      have add : M.edge m (u m + b m) = M.edge m (u m) + M.edge m (b m) := by
        unfold Model.edge
        rw [map_add, mul_add, mul_add]
      have diff := (tide_tail (s.sample z) hm rz).sub (t hm)
      rw [add, ← sub_sub, sub_sub_sub_cancel_right, sub_right_comm] at diff
      rw [map_zero, sub_zero, map_sub]
      exact diff.mono (by norm_num)

end OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Charge
