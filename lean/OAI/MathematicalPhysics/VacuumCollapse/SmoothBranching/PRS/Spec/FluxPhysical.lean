module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.FluxMotion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCurvatureAssembly
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasConservation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Regular

/-!
# Differentiating the physical equations

Local calculus for the solver. In particular:

* linearization along smooth families computes the same operator as along lines;
* the linearized Einstein residual is conserved if linearized transport holds.

To prove conservation it suffices to test at a single spacetime point: correct
the test family off that point to make transport exact at the point; then apply
the exact conservation identity. Smooth division by the amplitude justifies
taking the derivative, including through the differential operators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter _root_.Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Bichar Render

variable {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a : P} {x : V 4} {p : V 3}

section
variable {n : ℕ∞ω}
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {q : Q}

open Function

@[elab_without_expected_type]
lemma cdGo (a : P) {f : P → Q} {g : Q → F}
    (hf : ContDiffAt ℝ n f a) (hg : ContDiffAt ℝ n g (f a)) :
    ContDiffAt ℝ n (fun x => g (f x)) a :=
  hg.comp a hf

lemma cd_fderiv {f : P → Q → F}
    (hf : ContDiffAt ℝ (n + 1) (uncurry f) (a, q)) :
    ContDiffAt ℝ n (fun z : P × Q => fderiv ℝ (f z.1) z.2) (a, q) :=
  ContDiffAt.fderiv (f := fun z => f z.1)
    (cdGo ((a,q),q) (contDiffAt_fst.fst.prodMk contDiffAt_snd) hf) contDiffAt_snd le_rfl

private lemma cd_pd {f : P → V 4 → F}
    (hf : ContDiffAt ℝ (n + 1) (uncurry f) (a, x)) (i) :
    ContDiffAt ℝ n (fun z : P × V 4 => pd i (f z.1) z.2) (a, x) :=
  (cd_fderiv hf).clm_apply contDiffAt_const

lemma cd_traceRev_val {g h : P → Mat 4 4} (hg : ContDiffAt ℝ n g a)
    (hh : ContDiffAt ℝ n h a) (hd : (g a).det ≠ 0) :
    ContDiffAt ℝ n (fun z => h z - (((g z)⁻¹ * h z).trace / 2) • g z) a := by
  have ht := (hg.matrix_inv hd).matrix_mul hh
  exact hh.sub (((ContDiffAt.sum fun i _ => ht.matrix_elem i i).div_const 2).smul hg)

lemma cd_traceRev {g h : Met} (hg : ContDiffAt ℝ n g x)
    (hh : ContDiffAt ℝ n h x) (hd : (g x).det ≠ 0) :
    ContDiffAt ℝ n (traceRev g h) x :=
  cd_traceRev_val hg hh hd

/-! Parameter versions of the regularity calculations. -/

open Coord

variable {g h : P → Met}

private lemma cd_christ (hg : ContDiffAt ℝ (n + 1) (uncurry g) (a, x))
    (hd : (g a x).det ≠ 0) :
    ContDiffAt ℝ n (uncurry fun b => christ (g b)) (a, x) := by
  have hp i j k := (cd_pd hg i).matrix_elem j k
  have hi := (hg.of_le (self_le_add_right n 1)).matrix_inv hd
  simp only [contDiffAt_pi]
  exact fun i j k => contDiffAt_const.mul (.sum fun l _ =>
    (hi.matrix_elem i l).mul (((hp j k l).add (hp k j l)).sub (hp l j k)))

private lemma cd_div (hg : ContDiffAt ℝ (n + 1) (uncurry g) (a, x))
    (hh : ContDiffAt ℝ (n + 1) (uncurry h) (a, x)) (hd : (g a x).det ≠ 0) :
    ContDiffAt ℝ n (uncurry fun b => Coord.div (g b) (h b)) (a, x) := by
  have hc := cd_christ hg hd
  have hh' := hh.of_le (self_le_add_right n 1)
  have hn : ContDiffAt ℝ n (uncurry fun b => nabla (g b) (h b)) (a, x) := by
    simp only [contDiffAt_pi]
    exact fun i j k => ((cd_pd hh i).matrix_elem j k).sub (.sum fun l _ =>
      ((hc.t3 l i j).mul (hh'.matrix_elem l k)).add ((hc.t3 l i k).mul (hh'.matrix_elem j l)))
  have hi := (hg.of_le (self_le_add_right n 1)).matrix_inv hd
  unfold uncurry Coord.div
  exact contDiffAt_pi.mpr fun j => .sum fun i _ => .sum fun l _ =>
    (hi.matrix_elem i l).mul (hn.t3 i l j)

lemma cd_ricci (hg : ContDiffAt ℝ (n + 2) (uncurry g) (a, x)) (hd : (g a x).det ≠ 0) :
    ContDiffAt ℝ n (uncurry fun b => ricci (g b)) (a, x) := by
  have hc := cd_christ (n := n+1) (hg.of_le (by rw [add_assoc]; exact le_rfl)) hd
  have hl := hc.of_le (self_le_add_right n 1)
  have hu : ContDiffAt ℝ n (uncurry fun b => riemannUp (g b)) (a, x) := by
    simp only [contDiffAt_pi]
    exact fun i j k l =>
      (((cd_pd hc k).t3 i l j).sub ((cd_pd hc l).t3 i k j)).add (.sum fun r _ =>
        ((hl.t3 i k r).mul (hl.t3 r l j)).sub ((hl.t3 i l r).mul (hl.t3 r k j)))
  simp only [contDiffAt_matrix, uncurry, Coord.ricci, Matrix.of_apply]
  exact fun j l => .sum fun i _ => hu.t4 i j i l

private lemma cd_liouville {B : P → V 4 → V 3 → ℝ}
    (hg : ContDiffAt ℝ (n + 1) (uncurry g) (a, x))
    (hd : Sliced (g a x))
    (hB : ContDiffAt ℝ (n + 1) (uncurry fun b => uncurry (B b)) (a, x, p)) (hp : p ≠ 0) :
    ContDiffAt ℝ n (fun z : P × V 4 × V 3 => Gas.liouville (g z.1) (B z.1) z.2.1 z.2.2)
      (a, x, p) := by
  have hf := (tends_force_param (Gi := fun _ : Unit => g) (G := g) (l := ⊥)
    hg.tendsCAt hd hp).contDiffAt
  have hm := cdGo (a, x, p) (contDiffAt_fst.prodMk contDiffAt_snd.fst)
    (hg.of_le (self_le_add_right n 1))
  have ht := cdGo (a, x, p) (hm.prodMk contDiffAt_snd.snd) (cd_tang hd hp)
  exact (cd_fderiv hB).clm_apply (ht.prodMk (cdGo (a, x, p)
    ((contDiffAt_fst.prodMk contDiffAt_snd.snd).prodMk contDiffAt_snd.fst) hf))

end

section
variable {k : ℕ}

open Function

lemma cd_dslope [FiniteDimensional ℝ P] [CompleteSpace F] {f : ℝ → P → F}
    (hf : ContDiffAt ℝ (k+1 : ℕ) (uncurry f) (0, a)) :
    ContDiffAt ℝ k
      (fun z : ℝ × P => dslope (fun t => f t z.2) 0 z.1) (0, a) :=
  cdGo (0, a) (contDiffAt_snd.prodMk contDiffAt_fst)
    (Sphere.dslope_smooth (k := k)
      (cdGo (a, (0:ℝ)) (contDiffAt_snd.prodMk contDiffAt_fst)
        (hf.of_le (by simp))))

lemma cd_deriv [FiniteDimensional ℝ P] [CompleteSpace F] {f : ℝ → P → F}
    (hf : ContDiffAt ℝ (k+1 : ℕ) (uncurry f) (0, a)) :
    ContDiffAt ℝ k (fun z => deriv (fun t => f t z) 0) a := by
  simp_rw [← dslope_same]
  exact cdGo a ((contDiffAt_const (c := (0:ℝ))).prodMk contDiffAt_id) (cd_dslope hf)

@[elab_without_expected_type]
lemma derGo (t : ℝ) {u : ℝ → P} {v : P} {f : P → F}
    (du : HasDerivAt u v t) (hf : DifferentiableAt ℝ f (u t)) :
    HasDerivAt (fun s => f (u s)) (fderiv ℝ f (u t) v) t :=
  hf.hasFDerivAt.comp_hasDerivAt t du

/-- Reading the derivative on the diagonal in terms of those on the axes. -/
private lemma deriv_diag {f : ℝ × ℝ → F} (hf : DifferentiableAt ℝ f (0,0)) :
    HasDerivAt (fun t => f (t,t))
      (deriv (fun t => f (t,0)) 0 + deriv (fun t => f (0,t)) 0) 0 := by
  have hi := hasDerivAt_id' (0:ℝ)
  have hc := hasDerivAt_const (0:ℝ) (0:ℝ)
  rw [(derGo 0 (hi.prodMk hc) hf).deriv, (derGo 0 (hc.prodMk hi) hf).deriv,
    ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact derGo 0 (hi.prodMk hi) hf

end

namespace Motion

open Function

variable {m h h' : Motion} {k n : ℕ}

/-- Joint regularity for families. Only tested at nonzero momentum.
Doesn't require symmetry or homogeneity. -/
structure Family (M : P → Motion) (k : ℕ) (a : P) (x : V 4) : Prop where
  metric : ContDiffAt ℝ k (uncurry fun b => (M b).g) (a, x)
  root : ∀ p, p ≠ 0 →
    ContDiffAt ℝ k (uncurry fun b => uncurry (M b).B) (a, x, p)

section
variable {M N : P → Motion}

lemma Family.of_le (hM : Family M n a x) (h : k ≤ n) : Family M k a x where
  metric := hM.metric.of_le (Nat.cast_le.mpr h)
  root p hp := (hM.root p hp).of_le (Nat.cast_le.mpr h)

lemma Family.via (b : F) {f : F → P} (hM : Family M k (f b) x)
    (hf : ContDiffAt ℝ k f b) : Family (fun z => M (f z)) k b x where
  metric := cdGo (b, x) ((cdGo (b,x) contDiffAt_fst hf).prodMk contDiffAt_snd) hM.metric
  root p hp := cdGo (b, x, p) ((cdGo (b,x,p) contDiffAt_fst hf).prodMk contDiffAt_snd)
    (hM.root p hp)

lemma Family.add (hM : Family M k a x) (hN : Family N k a x) :
    Family (fun b => M b + N b) k a x where
  metric := hM.metric.add hN.metric
  root p hp := (hM.root p hp).add (hN.root p hp)

lemma Family.smul (hM : Family M k a x) {f : P → ℝ} (hf : ContDiffAt ℝ k f a) :
    Family (fun b => f b • M b) k a x where
  metric := (cdGo (a,x) contDiffAt_fst hf).smul hM.metric
  root p hp := (cdGo (a,x,p) contDiffAt_fst hf).smul (hM.root p hp)

lemma Reg.family (hm : m.Reg k x) (a : P) : Family (fun _ => m) k a x where
  metric := cdGo (a,x) contDiffAt_snd hm.metric
  root p hp := cdGo (a,x,p) contDiffAt_snd (hm.root p hp)

lemma Reg.line (hm : m.Reg k x) (hh : h.Reg k x) (t : ℝ) :
    Family (fun s => m + s • h) k t x :=
  (hm.family t).add ((hh.family t).smul contDiffAt_id)

end

variable {M : ℝ → Motion}

def velocity (M : ℝ → Motion) : Motion :=
  fun y => (deriv (fun t => (M t).g y) 0, fun p => deriv (fun t => (M t).B y p) 0)

private def diffQuot (M : ℝ → Motion) (s : ℝ) : Motion :=
  fun y => (dslope (fun t => (M t).g y) 0 s, fun p => dslope (fun t => (M t).B y p) 0 s)

private lemma diffQuot_zero : diffQuot M 0 = velocity M := by
  funext y
  simp only [diffQuot, velocity, dslope_same]

private lemma smul_diffQuot (s : ℝ) : M 0 + s • diffQuot M s = M s := by
  funext y
  refine Prod.ext ?_ (funext fun p => ?_) <;>
    simp only [diffQuot, Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Sphere.smul_dslope, g, B, add_sub_cancel]

private lemma Family.diffQuot (hM : Family M (k + 1) 0 x) :
    Family (diffQuot M) k 0 x where
  metric := cd_dslope hM.metric
  root p hp := cd_dslope (hM.root p hp)

/-- Generic linearization of operators varying smoothly with the fields. -/
private def SmoothOp (x : V 4) (O : Motion → F) : Prop :=
  ∀ ⦃P : Type⦄ [NormedAddCommGroup P] [NormedSpace ℝ P] {N : P → Motion} {a : P},
    Family N 3 a x → Sliced ((N a).g x) →
      DifferentiableAt ℝ (fun b => O (N b)) a

private def variation (O : Motion → F) (m h : Motion) : F :=
  deriv (fun t : ℝ => O (m + t • h)) 0

namespace SmoothOp

variable {O : Motion → F}

private lemma along (hO : SmoothOp x O) (hM : Family M 4 0 x) (hd : Sliced ((M 0).g x)) :
    HasDerivAt (fun t => O (M t)) (variation O (M 0) (velocity M)) 0 := by
  have ha : Family (fun _ : ℝ × ℝ => M 0) 3 (0, 0) x :=
    (Family.via (f := fun _ => 0) _ hM contDiffAt_const).of_le (by decide)
  have hb := Family.via (f := Prod.snd) ((0:ℝ),0) (hM.diffQuot (k := 3)) contDiffAt_snd
  have hc := hO (ha.add (hb.smul contDiffAt_fst)) (by simpa)
  unfold variation
  simpa only [smul_diffQuot, diffQuot_zero, zero_smul, add_zero, deriv_const'] using deriv_diag hc

variable (hm : m.Reg 3 x) (hd : Sliced (m.g x)) (hh : h.Reg 3 x)
include hm hd hh

private lemma line (hO : SmoothOp x O) :
    HasDerivAt (fun t : ℝ => O (m + t • h)) (variation O m h) 0 :=
  (hO (hm.line hh 0) (by simpa)).hasDerivAt

private lemma add (hO : SmoothOp x O) (hh' : h'.Reg 3 x) :
    variation O m (h + h') = variation O m h + variation O m h' := by
  let z : ℝ × ℝ := (0, 0)
  have hc := hO ((hm.family z).add
    (((hh.family z).smul contDiffAt_fst).add ((hh'.family z).smul contDiffAt_snd)))
    (by simpa [z])
  simpa only [variation, smul_add, zero_smul, add_zero, zero_add] using (deriv_diag hc).deriv

private lemma smul (hO : SmoothOp x O) (c : ℝ) :
    variation O m (c • h) = c • variation O m h := by
  have hi : HasDerivAt (fun t => t * c) c 0 := by simpa using (hasDerivAt_id' 0).mul_const c
  unfold variation
  simp_rw [smul_smul]
  exact ((hO.line hm hd hh).scomp_of_eq 0 hi (zero_mul c).symm).deriv

end SmoothOp

section

lemma Family.deriv_g (hM : Family M (k+1) 0 x) :
    HasDerivAt (fun t => (M t).g x) ((velocity M).g x) 0 :=
  ((cdGo (0:ℝ) (contDiffAt_id.prodMk (contDiffAt_const (c := x))) hM.metric).differentiableAt
    (by simp)).hasDerivAt

lemma Family.deriv_B (hM : Family M (k+1) 0 x) (hp : p ≠ 0) :
    HasDerivAt (fun t => (M t).B x p) ((velocity M).B x p) 0 :=
  ((cdGo (0:ℝ) (contDiffAt_id.prodMk (contDiffAt_const (c := (x,p)))) (hM.root p hp)
    ).differentiableAt (by simp)).hasDerivAt

lemma isSymm_deriv {f : ℝ → Mat 4 4} {A : Mat 4 4} (h : HasDerivAt f A 0)
    (hf : ∀ᶠ t in 𝓝 0, (f t).IsSymm) : A.IsSymm :=
  h.matrix_transpose.unique (h.congr_of_eventuallyEq hf)

lemma Family.velocity_reg (hM : Family M (k+1) 0 x)
    (hs : ∀ᶠ t in 𝓝 0, ((M t).g x).IsSymm)
    (hz : ∀ᶠ t in 𝓝 0, (M t).B x 0 = 0)
    (hh : ∀ᶠ t in 𝓝 0, Gas.Homo (-2) ((M t).B x)) :
    (velocity M).Reg k x where
  metric := cd_deriv hM.metric
  symm := isSymm_deriv hM.deriv_g hs
  root p hp := cd_deriv (hM.root p hp)
  at_zero := ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hz).deriv
  homo := by
    intro c p hc hp
    exact (hM.deriv_B (smul_ne_zero hc.ne' hp)).unique
      (((hM.deriv_B hp).const_mul _).congr_of_eventuallyEq (hh.mono fun _ h => h hc hp))

end

end Motion

/-! ## Conservation algebra -/

section
variable {g h h' : Met}

open Coord

lemma traceRev_add : traceRev g (h+h') = traceRev g h + traceRev g h' := by
  funext y
  simp only [Pi.add_apply, traceRev, Matrix.mul_add, trace_add, add_div, add_smul]
  exact add_sub_add_comm ..

lemma traceRev_smul (c : ℝ) : traceRev g (c • h) = c • traceRev g h := by
  funext y
  rw [Pi.smul_apply, traceRev, traceRev, Pi.smul_apply, Matrix.mul_smul, trace_smul,
    smul_eq_mul, mul_div_assoc, smul_sub, smul_smul]

lemma divergence_add (dh : DifferentiableAt ℝ h x) (dh' : DifferentiableAt ℝ h' x) :
    Coord.div g (h+h') x = Coord.div g h x + Coord.div g h' x := by
  have hn (i j k) : nabla g (h+h') x i j k = nabla g h x i j k + nabla g h' x i j k := by
    simp only [nabla, pd_add dh dh', Pi.add_apply, Matrix.add_apply, _root_.mul_add,
      Finset.sum_add_distrib]
    rw [← add_sub_add_comm, add_add_add_comm]
  funext j
  simp only [Coord.div, Pi.add_apply, hn, _root_.mul_add, Finset.sum_add_distrib]

lemma divergence_smul (c : ℝ) : Coord.div g (c • h) x = c • Coord.div g h x := by
  funext j
  simp only [Coord.div, Pi.smul_apply, nabla, pd_const_smul, Matrix.smul_apply,
    mul_smul_comm, ← smul_add, ← Finset.smul_sum, ← smul_sub]

namespace Conserved

lemma congr {g' : Met} (hc : Conserved g h x) (hg : g =ᶠ[𝓝 x] g') (hh : h =ᶠ[𝓝 x] h') :
    Conserved g' h' x := by
  have he : traceRev g h =ᶠ[𝓝 x] traceRev g' h' :=
    (hg.and hh).mono fun y ⟨eg, eh⟩ => by rw [traceRev, traceRev, eg, eh]
  exact (div_congr hg he).symm.trans hc

lemma smul (hc : Conserved g h x) (c : ℝ) : Conserved g (c • h) x := by
  unfold Conserved at *
  rw [traceRev_smul, divergence_smul, hc, smul_zero]

lemma add (hc : Conserved g h x) (hc' : Conserved g h' x)
    (hg : ContDiffAt ℝ 1 g x) (hd : (g x).det ≠ 0)
    (dh : ContDiffAt ℝ 1 h x) (dh' : ContDiffAt ℝ 1 h' x) :
    Conserved g (h+h') x := by
  unfold Conserved at *
  rw [traceRev_add, divergence_add ((cd_traceRev hg dh hd).differentiableAt one_ne_zero)
    ((cd_traceRev hg dh' hd).differentiableAt one_ne_zero), hc, hc', add_zero]

lemma sub (hc : Conserved g h x) (hc' : Conserved g h' x)
    (hg : ContDiffAt ℝ 1 g x) (hd : (g x).det ≠ 0)
    (dh : ContDiffAt ℝ 1 h x) (dh' : ContDiffAt ℝ 1 h' x) :
    Conserved g (h-h') x := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ h']
  exact hc.add (hc'.smul (-1:ℝ)) hg hd dh (dh'.const_smul (-1:ℝ))

lemma ricci (hg : IsMetricAt 3 g x) : Conserved g (Coord.ricci g) x := by
  let := makeCurvatureAPI
  have he : traceRev g (Coord.ricci g) =ᶠ[𝓝 x] einstein g := by
    filter_upwards [hg.eventually (by decide)] with y hy
    have hs := (hy.of_le (show 2 ≤ (3 : ℕ∞ω) by decide)).isSymm_ricci
    rw [traceRev, einstein, div_eq_inv_mul]
    have eq : ((g y)⁻¹ * Coord.ricci g y).trace = scalar g y := by
      simp only [trace, diag_apply, Matrix.mul_apply, Coord.scalar]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        congrArg _ (hs.apply i j)
    rw [eq]
  exact (div_congr (EventuallyEq.refl _ _) he).trans hg.div_einstein

end Conserved

end

/-- Taking the first variation of a vanishing, conserved tensor. -/
lemma conserved_deriv {g T : ℝ → Met}
    (hg : ContDiffAt ℝ 1 (Function.uncurry g) (0, x)) (hd : (g 0 x).det ≠ 0)
    (hT : ContDiffAt ℝ 2 (Function.uncurry T) (0, x))
    (hz : T 0 =ᶠ[𝓝 x] 0)
    (hc : ∀ᶠ t in 𝓝 0, Conserved (g t) (T t) x) :
    Conserved (g 0) (fun y => deriv (fun t => T t y) 0) x := by
  let Q : ℝ → Met := fun t y => dslope (fun s => T s y) 0 t
  have hq : ContDiffAt ℝ 1 (Function.uncurry Q) (0, x) := cd_dslope (k := 1) hT
  let R := fun t => traceRev (g t) (Q t)
  have hr : ContDiffAt ℝ 1 (Function.uncurry R) (0, x) :=
    cd_traceRev_val hg hq hd
  have hv : ContinuousAt (fun t => Coord.div (g t) (R t) x) 0 :=
    (cdGo (0:ℝ) (contDiffAt_id.prodMk (contDiffAt_const (c := x)))
      (cd_div (n := 0) hg hr hd)).continuousAt
  simp_rw [← dslope_same]
  refine tendsto_nhds_unique_of_eventuallyEq (hv.continuousWithinAt (s := {(0:ℝ)}ᶜ))
    tendsto_const_nhds ?_
  filter_upwards [hc.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hne
  change Conserved (g t) (Q t) x
  refine (ht.smul t⁻¹).congr (EventuallyEq.refl _ _) (hz.mono fun y hy => ?_)
  dsimp only [Q]
  rw [dslope_of_ne _ (show t ≠ 0 from hne), slope_def_module, hy, Pi.zero_apply, sub_zero,
    sub_zero, Pi.smul_apply]

namespace Motion
open Function

variable {m h h' : Motion} {k n : ℕ}

lemma Family.cd_L {M : P → Motion} (hM : Family M (k+1) a x)
    (hd : Sliced ((M a).g x)) (hp : p ≠ 0) :
    ContDiffAt ℝ k (uncurry fun b => uncurry (M b).L) (a, x, p) :=
  cd_liouville (g := fun b => (M b).g) (B := fun b => (M b).B)
    (hM.metric.of_le (by simp)) hd ((hM.root p hp).of_le (by simp)) hp

private lemma smooth_L (hp : p ≠ 0) : SmoothOp x (fun m => m.L x p) := by
  intro P _ _ M a hM hd
  exact (cdGo a (contDiffAt_id.prodMk (contDiffAt_const (c := (x,p))))
    (hM.cd_L (k := 2) hd hp)).differentiableAt (by decide)

lemma Family.deriv_L {M : ℝ → Motion} (hM : Family M 4 0 x)
    (hd : Sliced ((M 0).g x)) (hp : p ≠ 0) :
    HasDerivAt (fun t => (M t).L x p) ((M 0).dL (velocity M) x p) 0 :=
  (smooth_L hp).along hM hd

section

variable (hm : m.Reg 3 x) (hd : Sliced (m.g x)) (hh : h.Reg 3 x)
include hm hd hh

lemma hasDerivAt_dL (hp : p ≠ 0) :
    HasDerivAt (fun t : ℝ => L (m + t • h) x p) (m.dL h x p) 0 :=
  (smooth_L hp).line hm hd hh

lemma dL_add (hh' : h'.Reg 3 x) (hp : p ≠ 0) :
    m.dL (h+h') x p = m.dL h x p + m.dL h' x p :=
  (smooth_L hp).add hm hd hh hh'

lemma dL_smul (c : ℝ) (hp : p ≠ 0) :
    m.dL (c • h) x p = c * m.dL h x p :=
  (smooth_L hp).smul hm hd hh c

end

lemma cd_dL (hm : m.Reg (k+2) x) (hd : Sliced (m.g x))
    (hh : h.Reg (k+2) x) (hp : p ≠ 0) :
    ContDiffAt ℝ k (uncurry (m.dL h)) (x, p) :=
  cd_deriv ((hm.line hh 0).cd_L (by simpa) hp)

/-! ## Making transport exact at a point -/

section
open Classical

private def err (m : Motion) (x : V 4) (p : V 3) :=
  if p = 0 then 0 else m.L x p

private def correct (x : V 4) (m : Motion) : Motion :=
  fun y => (m.g y, fun p => m.B y p - (y 0 - x 0) * err m x p)

private lemma correct_id (hm : ∀ p, p ≠ 0 → m.L x p = 0) :
    correct x m = m := by
  funext y
  have he p : err m x p = 0 := by unfold err; split; rfl; exact hm _ ‹_›
  simp only [correct, he, mul_zero, sub_zero, g, B]

private lemma correct_B : (correct x m).B x = m.B x := by
  funext p
  simp [B, correct]

private lemma Family.cd_err {M : P → Motion} (hx : Family M (k+1) a x)
    (hd : Sliced ((M a).g x)) (hp : p ≠ 0) :
    ContDiffAt ℝ k (fun z : P × V 3 => err (M z.1) x z.2) (a, p) := by
  apply (cdGo (a,p) (contDiffAt_fst.prodMk
    ((contDiffAt_const (c := x)).prodMk contDiffAt_snd)) (hx.cd_L hd hp)
    ).congr_of_eventuallyEq
  exact (continuousAt_snd.eventually (eventually_ne_nhds hp)).mono fun _ hn => ite_eq_right hn

private lemma Family.correct {M : P → Motion} {y : V 4}
    (hx : Family M (k+1) a x) (hd : Sliced ((M a).g x)) (hy : Family M (k+1) a y) :
    Family (fun b => correct x (M b)) k a y where
  metric := hy.metric.of_le (by simp)
  root p hp := ((hy.root p hp).of_le (by simp)).sub
    ((((contDiffAt_pi.mp contDiffAt_snd.fst) 0).sub contDiffAt_const).mul
      (cdGo (a,y,p) (contDiffAt_fst.prodMk contDiffAt_snd.snd) (hx.cd_err hd hp)))

private lemma L_correct (hm : m.Reg 2 x) (hd : Sliced (m.g x)) (hp : p ≠ 0) :
    (correct x m).L x p = 0 := by
  let pr : V 4 × V 3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)
  have hB := ((hm.root p hp).differentiableAt (by decide)).hasFDerivAt
  have he : DifferentiableAt ℝ (fun z : V 4 × V 3 => err m x z.2) (x,p) :=
    ((hm.family x).cd_err (k := 1) hd hp).differentiableAt (by decide)
  have hc : HasFDerivAt (uncurry (correct x m).B)
      (fderiv ℝ (uncurry m.B) (x,p) - m.L x p • pr) (x,p) := by
    have hh := hB.sub ((pr.hasFDerivAt.sub_const (pr (x,p))).mul he.hasFDerivAt)
    simp only [sub_self, zero_smul, zero_add, show err m x p = _ from ite_eq_right hp] at hh
    exact hh
  rw [L, Gas.liouville, hc.fderiv, _root_.sub_apply, _root_.smul_apply]
  change m.L x p - m.L x p * 1 = 0
  rw [mul_one, sub_self]

private lemma velocity_correct
    (hm : m.Reg 3 x) (hd : Sliced (m.g x)) (hh : h.Reg 3 x)
    (hL : ∀ p, p ≠ 0 → m.dL h x p = 0) :
    velocity (fun t => correct x (m + t • h)) = h := by
  have line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : E) :
      HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add u)
  funext y
  refine Prod.ext (line (m.g y) (h.g y)).deriv (funext fun p => ?_)
  have he : HasDerivAt (fun t : ℝ => err (m + t • h) x p) 0 0 := by
    by_cases hp : p = 0
    · simp [err, hp, hasDerivAt_const]
    · simp only [err, ite_eq_right hp]
      exact hL p hp ▸ hasDerivAt_dL hm hd hh hp
  have hv := (line (m.B y p) (h.B y p)).sub (he.const_mul (y 0 - x 0))
  rw [mul_zero, sub_zero] at hv
  exact hv.deriv

end

end Motion

section

open EAlg

/-- Conservation of the physical brightness tensor. Translate
`Render.Gas.dvg_density` back from contravariant density variables. -/
lemma conserved_tensor [GeometryAPI] {g : Met} {B : V 4 → V 3 → ℝ}
    (hg : ContDiffAt ℝ 2 g x) (hs : ∀ᶠ y in 𝓝 x, Sliced (g y))
    (hB : ∀ p, p ≠ 0 → ContDiffAt ℝ 1 (Function.uncurry B) (x,p))
    (hh : Gas.Homo (-4) (B x))
    (hz : ∀ p, p ≠ 0 → Gas.liouville g B x p = 0) :
    Conserved g (fun y => Gas.tensor (g y) (B y)) x := by
  let f y := ten (g y)
  let t y := ten (Gas.tensor (g y) (B y))
  have ef : (fun y => mat (f y)) =ᶠ[𝓝 x] g :=
    hs.mono fun _ h => mat_ten_of_isSymm h.isSymm
  have et y : mat (t y) = Gas.tensor (g y) (B y) :=
    mat_ten_of_isSymm (Gas.isSymm_tensor ..)
  have sf : ∀ᶠ y in 𝓝 x, Sliced (mat (f y)) :=
    (ef.and hs).mono fun _ ⟨e,h⟩ => (congrArg Sliced e).mpr h
  have hd := sf.self_of_nhds.det_ne
  have df : ContDiffAt ℝ 2 f x := ten.contDiff.comp_contDiffAt x hg
  have dt : ContDiffAt ℝ 1 t x := ten.contDiff.comp_contDiffAt x
    (Gas.cd_tensor (hg.of_le (by decide)) hs.self_of_nhds hB (by decide))
  have eL : Gas.liouville (Cyl.met f) B x = Gas.liouville g B x :=
    Motion.L_congr (m := fun y => (mat (f y), B y)) (m' := fun y => (g y, B y))
      (ef.mono fun y e => Prod.ext e rfl)
  have eR : (fun y => dualTen (Gas.density (mat (f y)) (B y))) =ᶠ[𝓝 x]
      fun y => raise (f y) *ᵥ t y := by
    filter_upwards [ef, hs] with y e h
    rw [raise_mulVec, dvol, et, e, abs_of_neg h.toLorentz.det_neg, Gas.density_eq h,
      map_smul, pull, h.isSymm.inv.eq]
  have hc := Gas.dvg_density df sf hB hh (eL.symm ▸ hz)
  rw [WJ.j1_congr eR, dvg_raise (df.differentiableAt (by decide))
    (dt.differentiableAt (by decide)) hd, smul_eq_zero] at hc
  have et' : (fun y => mat (t y)) =ᶠ[𝓝 x] traceRev g (fun y => Gas.tensor (g y) (B y)) :=
    hs.mono fun y h => by
      beta_reduce
      rw [et, traceRev, Gas.trace_tensor h, zero_div, zero_smul, sub_zero]
  unfold Conserved
  rw [← Coord.div_congr ef et', ← mulVec_inv_mulVec₀ hd (Coord.div _ _ _),
    hc.resolve_left (dvol_pos hd).ne', mulVec_zero]

end

namespace Motion

open Function
variable {m h h' : Motion} {M : ℝ → Motion} {k : ℕ}

lemma Reg.cd_tensor (hm : m.Reg k x) (hd : Sliced (m.g x)) :
    ContDiffAt ℝ k m.tensor x :=
  Gas.cd_tensor (B := fun y => (m.B y) ^ 2) hm.metric hd
    (fun p hp => (hm.root p hp).pow 2) (WithTop.coe_le_coe.mpr le_top)

lemma Family.cd_tensor {N : P → Motion}
    (hN : Family N k a x) (hd : Sliced ((N a).g x)) :
    ContDiffAt ℝ k (uncurry fun b => (N b).tensor) (a, x) :=
  Gas.cd_tensor (B := fun z : P × V 4 => ((N z.1).B z.2) ^ 2) hN.metric hd
    (fun p hp => (cdGo ((a,x),p) (contDiffAt_fst.fst.prodMk
      (contDiffAt_fst.snd.prodMk contDiffAt_snd)) (hN.root p hp)).pow 2)
    (WithTop.coe_le_coe.mpr le_top)

lemma Family.cd_E {N : P → Motion}
    (hN : Family N (k+2) a x) (hd : Sliced ((N a).g x)) :
    ContDiffAt ℝ k (uncurry fun b => (N b).E) (a, x) :=
  (cd_ricci (g := fun b => (N b).g) (hN.metric.of_le (by simp)) hd.det_ne).sub
    ((hN.cd_tensor hd).of_le (by simp))

private lemma smooth_tensor : SmoothOp x (fun m => m.tensor x) := by
  intro P _ _ N a hN hd
  exact (cdGo a (contDiffAt_id.prodMk (contDiffAt_const (c := x)))
    (hN.cd_tensor hd)).differentiableAt (by decide)

private lemma smooth_E : SmoothOp x (fun m => m.E x) := by
  intro P _ _ N a hN hd
  exact (cdGo a (contDiffAt_id.prodMk (contDiffAt_const (c := x)))
    (hN.cd_E (k := 1) hd)).differentiableAt (by decide)

lemma Family.deriv_tensor (hM : Family M 4 0 x) (hd : Sliced ((M 0).g x)) :
    HasDerivAt (fun t => (M t).tensor x) ((M 0).dTensor (velocity M) x) 0 :=
  smooth_tensor.along hM hd

lemma Family.deriv_E (hM : Family M 4 0 x) (hd : Sliced ((M 0).g x)) :
    HasDerivAt (fun t => (M t).E x) ((M 0).dE (velocity M) x) 0 :=
  smooth_E.along hM hd

section

variable (hm : m.Reg 3 x) (hd : Sliced (m.g x)) (hh : h.Reg 3 x)
include hm hd hh

lemma hasDerivAt_dTensor :
    HasDerivAt (fun t : ℝ => tensor (m + t • h) x) (m.dTensor h x) 0 :=
  smooth_tensor.line hm hd hh

lemma hasDerivAt_dE :
    HasDerivAt (fun t : ℝ => E (m + t • h) x) (m.dE h x) 0 :=
  smooth_E.line hm hd hh

lemma dE_eq : m.dE h x = Coord.linRic m.g h.g x - m.dTensor h x := by
  have hd' := (hasDerivAt_dE hm hd hh).fun_add (hasDerivAt_dTensor hm hd hh)
  simp only [E, Pi.sub_apply, sub_add_cancel] at hd'
  exact eq_sub_of_add_eq hd'.deriv.symm

lemma dE_add (hh' : h'.Reg 3 x) : m.dE (h+h') x = m.dE h x + m.dE h' x :=
  smooth_E.add hm hd hh hh'

lemma dE_smul (c : ℝ) : m.dE (c • h) x = c • m.dE h x :=
  smooth_E.smul hm hd hh c

lemma dTensor_smul (c : ℝ) : m.dTensor (c • h) x = c • m.dTensor h x :=
  smooth_tensor.smul hm hd hh c

end

lemma cd_dE (hm : m.Reg (k+3) x) (hd : Sliced (m.g x)) (hh : h.Reg (k+3) x) :
    ContDiffAt ℝ k (m.dE h) x :=
  cd_deriv ((hm.line hh 0).cd_E (by simpa))

lemma Reg.isMetric (hm : ∀ᶠ y in 𝓝 x, m.Reg k y) (hd : Sliced (m.g x)) :
    Coord.IsMetricAt k m.g x :=
  ⟨hm.self_of_nhds.metric, hm.mono (fun _ hy => hy.symm), hd.det_ne⟩

lemma sliced_line (hm : m.Reg k x) (hd : Sliced (m.g x)) (hh : h.Reg k x) :
    ∀ᶠ t : ℝ in 𝓝 0, Sliced ((m + t • h).g x) := by
  have hc := cdGo (0:ℝ) (contDiffAt_id.prodMk (contDiffAt_const (c := x)))
    (hm.line hh 0).metric
  exact hc.continuousAt.tendsto.eventually_sliced (by simpa [uncurry])
    (.of_forall fun t => (hm.add (hh.smul t)).symm)

lemma symm_dE (hm : ∀ᶠ y in 𝓝 x, m.Reg 3 y) (hd : Sliced (m.g x))
    (hh : ∀ᶠ y in 𝓝 x, h.Reg 3 y) : (m.dE h x).IsSymm := by
  let := makeCurvatureAPI
  apply isSymm_deriv (hasDerivAt_dE hm.self_of_nhds hd hh.self_of_nhds)
  filter_upwards [sliced_line hm.self_of_nhds hd hh.self_of_nhds] with t ht
  have hg := Reg.isMetric ((hm.and hh).mono (fun _ hy => hy.1.add (hy.2.smul t))) ht
  exact (hg.of_le (by decide)).isSymm_ricci.sub (Gas.isSymm_tensor ..)

/-! ## Conservation -/

lemma Reg.brightness (hm : m.Reg k x) : Gas.Homo (-4) ((m.B x)^2) := by
  intro c p hc hp
  rw [Pi.pow_apply, Pi.pow_apply, hm.homo hc hp, mul_pow,
    show (-4:ℤ) = -2 * 2 from rfl, _root_.zpow_mul, _root_.zpow_ofNat]

variable [EAlg.GeometryAPI]

lemma conserved_E (hm : m.Reg 1 x) (hg : Coord.IsMetricAt 3 m.g x) (hd : Sliced (m.g x))
    (hz : ∀ p, p ≠ 0 → m.L x p = 0) :
    Conserved m.g m.E x := by
  refine (Conserved.ricci hg).sub ?_ hm.metric hd.det_ne (hg.ricci_contDiffAt (by decide))
    (hm.cd_tensor hd)
  refine conserved_tensor (B := fun y => (m.B y)^2) (hg.contDiffAt.of_le (by decide))
    (hg.contDiffAt.continuousAt.tendsto.eventually_sliced hd hg.eventually_isSymm)
    (fun p hp => (hm.root p hp).pow 2) hm.brightness ?_
  intro p hp
  have df := (hm.root p hp).differentiableAt (by decide)
  have e : (fun y => (m.B y)^2) = (fun y p => m.B y p * m.B y p) :=
    funext fun y => sq (m.B y)
  unfold L at hz
  rw [e, Gas.liouville_mul _ df df, hz p hp, zero_mul, mul_zero, zero_add]

private lemma conserved_correct (hm : ∀ᶠ y in 𝓝 x, m.Reg 5 y)
    (hd : Sliced (m.g x)) : Conserved (correct x m).g (correct x m).E x := by
  have hx : m.Reg 2 x := hm.self_of_nhds.of_le (by decide)
  have cf := hx.family (0:ℝ)
  refine conserved_E (m := correct x m) ?_ ((Reg.isMetric hm hd).of_le (by decide))
    hd (fun p => L_correct hx hd)
  exact {
    metric := hx.metric.of_le (by decide)
    symm := hx.symm
    root := fun p hp => cdGo (x,p) ((contDiffAt_const (c := (0:ℝ))).prodMk contDiffAt_id)
      ((cf.correct (k := 1) hd cf).root p hp)
    at_zero := correct_B.symm ▸ hx.at_zero
    homo := correct_B.symm ▸ hx.homo }

/-- Conservation of the linearized Einstein residual. Hypotheses on an open
set as in our application; linearized transport itself needed only at `x`. -/
theorem conserved_dE (hm : ∀ᶠ y in 𝓝 x, m.ExactAt 5 y)
    (hh : ∀ᶠ y in 𝓝 x, h.Reg 5 y)
    (hL : ∀ p, p ≠ 0 → m.dL h x p = 0) :
    Conserved m.g (m.dE h) x := by
  let M (t : ℝ) := correct x (m + t • h)
  have hx := hm.self_of_nhds
  have hy := hh.self_of_nhds
  have h0 : M 0 = m := by
    unfold M; rw [zero_smul, add_zero]; exact correct_id hx.L
  have cv : velocity M = h :=
    velocity_correct (hx.toReg.of_le (by decide)) hx.sliced (hy.of_le (by decide)) hL
  have cm : ∀ᶠ y in 𝓝 x, Family M 4 0 y ∧ Sliced ((M 0).g y) :=
    (hm.and hh).mono fun y h => ⟨(hx.toReg.line hy 0).correct
      (by simpa using hx.sliced) (h.1.toReg.line h.2 0), h0.symm ▸ h.1.sliced⟩
  obtain ⟨cf, cd⟩ := cm.self_of_nhds
  have cz : (M 0).E =ᶠ[𝓝 x] 0 := by rw [h0]; exact hm.mono fun _ e => e.E
  have ch : ∀ᶠ t in 𝓝 0, Conserved (M t).g (M t).E x :=
    (sliced_line hx.toReg hx.sliced hy).mono fun t ht =>
      conserved_correct ((hm.and hh).mono fun _ h => h.1.toReg.add (h.2.smul t)) ht
  have hc := conserved_deriv (cf.metric.of_le (by decide)) cd.det_ne
    (cf.cd_E (k := 2) cd) cz ch
  refine hc.congr (by rw [h0]) (cm.mono fun y cy => ?_)
  beta_reduce
  rw [(cy.1.deriv_E cy.2).deriv, cv, h0]

end Motion

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec
