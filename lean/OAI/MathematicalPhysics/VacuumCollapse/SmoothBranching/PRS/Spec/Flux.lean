module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.FluxAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Curvature
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.RunSolver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.FluxDecode
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.AngularOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith

/-!
# Physical mode solver

We prove two results for the paired scattering argument (PRS I.C
and SB Rb), `Compatibility` on the primary and the global,
conditional solver `FluxAPI`. The latter is one of the outputs of the
spectral argument (once we have the spectral test), used both for
the full-mode solvability criterion and for steering (control of
the two horizon traces).

Here is the organization:

* Propagation. In a radial interval an `Anchored` solution satisfies
  the full linearized system in Cartesian space and the full radial
  system off the horizon. The same argument works both inside one
  primary (used for `Compatibility`) and through its horizon.
  We allow a prior contribution: a globally defined perturbation,
  partially correct, not necessarily in the EF ansatz. We keep its
  Vlasov as well as Einstein errors when forming the forcing.
* Extension through the center (`Pack`).
* Cutoff formulas (in the section "Correction force").
* Solve given one successful test, in the section "Paired solver".
  The strategy there is:

  1. Solve forward on one side (`Request.forward`) without exceptions.
     Pack, using a cutoff in the overlap.
  2. Transfer the error to the other side (`Leg.book`). Solve
     "backwards" there, by shooting from both ends and using a
     central correction to match. This matching
     (`Booked.back`, developed earlier since logically independent)
     is what requires the spectral test.
  3. Both solvers also admit quantitative estimates,
     given trials on collars. We track these through the above
     argument.

See the accompanying proof guide for context.

# Identification of stress and closure of the constrained system

For propagation, we apply the radial uniqueness statement in
`CurvatureAPI` to the physical Einstein residual. Thus we need
the full momentum-space interpretation of the reduced variables. The
regularity and transport results for these variables were prepared
in the imports. We begin by identifying stress.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Flux

set_option autoImplicit false

noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter _root_.Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Bichar Render

open scoped Tempo
open Sphere

section

variable {m n : ℕ} {S : Box} {i : Bool} (ν : ℂ) {P : Profile m} {t : ℝ × ℝ} {z : ℝ}

section Stress

open MeasureTheory
open scoped Real

open Lens

def integrand (l : Lens) (u : Strain) (f w : V 2 → ℝ) (z θ : ℝ) : Mat 4 4 :=
  let ζ := polarW θ 1
  (l.r⁻¹ * z⁻¹) • response u.f (hom f z⁻¹ ζ) (hom w z⁻¹ ζ)
    (jump u z⁻¹ ζ) (l.covector 0 z⁻¹ ζ)

lemma leaf_line (r : ℝ) (a : ℂ) (g : SO) :
    leaf S i ν P (r • a) t g =
    leaf S i ν P 0 t g + r • (leaf S i ν P a t g - leaf S i ν P 0 t g) := by
  ext
  simp only [leaf, pulse_smul, smul_mul_assoc, pulse_zero, zero_mul, Complex.zero_re,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- First variation along the EF family, computed in polar momentum. -/
lemma tensor_dt (h : On S i P n t.2) (hn : 4 ≤ n) (g j) :
    (S.panel i).read ((background S).dTensor (decode S i ν P j)) t g =
    ∫ z in Ioi 0, ∫ θ in Ioc (-π) π,
      integrand (lens S i t g) (shape ν P (coord j) t g) (leaf S i ν P 0 t g)
        (leaf S i ν P (coord j) t g - leaf S i ν P 0 t g) z θ := by
  have hd := ((h.smooth_curve ν g j).of_le hn).deriv_tensor (by
    rw [curve_zero _ _ h.valid]
    exact (h.exactAt g).sliced)
  rw [curve_zero _ _ h.valid] at hd
  refine (On.deriv_pull hd ((S.panel i).frame t g)).unique ?_
  simp only [Motion.tensor, Motion.g, Motion.B, curve_eq ν P h.valid h.loc,
    model, shape_smul, leaf_line]
  have dc (a) : ContDiff ℝ 1 (leaf S i ν P a t g) :=
    ContDiff.of_le (n := n) (contDiff_iff_contDiffAt.mpr fun w =>
      On.cd_leaf ν (t := fun _ => t) (g := fun _ => g) (a := fun _ => a) h
        contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_id)
      (by norm_cast; omega)
  refine deriv_pulled (lens_valid h.valid h.loc g) (u := shape ν P (coord j) t g)
    (sample_trace ..) (dc 0) ((dc _).sub (dc _)) ⟨max 0 (5 + S.q i t.2), ?_⟩
  intro ζ hζ
  simp [On.leaf_far ν h.valid h.loc h.reg.band hζ]

lemma hom_leaf (hz : 0 < z) (a g θ) :
    hom (leaf S i ν P a t g) z⁻¹ (polarW θ 1) =
      scale t.1 * ((S.p.rad i).f t.2 z +
        (pulse ν a t.1 * P.gas t.2 z (g * SO.phase θ)).re) := by
  rw [hom, leaf, inv_inv,
    show z • polarW θ 1 = polarW θ z by rw [polarW, ← mulVec_smul, smul_ax, mul_one]; rfl]
  simp only [rad_polarW, abs_of_pos hz, align_polarW _ _ hz]
  field_simp

lemma jump_rot {u v : Strain} {O} (h : Rot u v O) (c ζ) :
    jump u c (O *ᵥ ζ) = jump v c ζ := by
  rw [jump, jump, h.H, h.Z, h.speed, pull, ← mulVec_mulVec, ← mulVec_mulVec,
    mulVec_transpose O u.Z, ← dotProduct_mulVec, dotProduct_mulVec ζ, vecMul_transpose]

lemma kCov_eq (l : Lens) (hz : z ≠ 0) (θ : ℝ) :
    kCov (ray l.q z) θ = (fun b => (l.covector 0 z⁻¹ (polarW θ 1) b : ℂ)) := by
  have eq : l.hamil 0 z⁻¹ (polarW θ 1) = Radial.energy l.q z := by
    rw [hamil, Q_zero, M_zero, one_mulVec, ← rad_sq, rad_polarW,
      abs_one, show (0 : Strain).Z = 0 from rfl, zero_dotProduct, sub_zero, Radial.energy]
    field_simp
    ring
  have d : dir θ = (fun b => (polarW θ 1 b : ℂ)) := by
    simp [dir, polarW, col, mulVec, dotProduct, Fin.sum_univ_two]
    rfl
  rw [kCov, ray, d]
  unfold covector
  rw [eq]
  funext b
  fin_cases b
  · exact (Complex.ofReal_neg _).symm
  · exact (Complex.ofReal_neg _).symm
  all_goals rfl

lemma dsCov_eq : dsCov = (fun b => (ds b : ℂ)) := by
  funext b
  fin_cases b <;> rfl

lemma real_dyad (a : ℂ) (v w : V 4) :
    realMat 0 (a • vecMulVec (fun b => (v b : ℂ)) (fun b => (w b : ℂ))) =
      a.re • vecMulVec v w := by
  ext
  simp [vecMulVec]

lemma real_kernel (l : Lens) (hz : z ≠ 0) (θ : ℝ) (b c a : ℂ) :
    realMat 0 (a • stressKernel (ray l.q z) θ b c) =
      let k := l.covector 0 z⁻¹ (polarW θ 1)
      (a*b).re • vecMulVec k k + (a*c).re • (vecMulVec ds k + vecMulVec k ds) := by
  dsimp only
  rw [stressKernel, kCov_eq l hz, dsCov_eq]
  simp only [smul_add, smul_smul, map_add, real_dyad]

lemma beta_coeff (ψ : ℝ) (u : Polar m) (b : Gas m) (a : ℂ) (g : SO) :
    (a * Formula.beta ψ u b g).re =
      2*ψ*((a*b g).re - ψ*(sample g (a • u)).f) := by
  simp [Formula.beta, val0_apply, sample_eq, Strain.f]
  ring

lemma gamma_coeff (ψ : ℝ) (u : Polar m) (q : ℝ) (hz : z ≠ 0) (a : ℂ) (g : SO) :
    (a * Formula.gamma 1 (ray q z) ψ u g).re =
      ψ^2 * -jump (sample g (a • u)) z⁻¹ (ax 1) := by
  rw [Vlasov.jump_eq _ _ _ hz, neg_neg]
  simp only [Formula.gamma, Angular.smul_apply, smul_eq_mul]
  rw [mul_left_comm, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rfl

lemma response_eq (l : Lens) (ψ : ℝ) (u : Polar m) (b : Gas m)
    (a : ℂ) (g : SO) (hz : z ≠ 0) (θ c : ℝ) :
    let U := sample g (a • u)
    let g' := g * SO.phase θ
    response U.f (c*ψ) (c*(a*b g').re) (jump U z⁻¹ (polarW θ 1))
      (l.covector 0 z⁻¹ (polarW θ 1)) =
      c^2 • realMat 0 (a • stressKernel (ray l.q z) θ
        (Formula.beta ψ u b g') (Formula.gamma 1 (ray l.q z) ψ u g')) := by
  dsimp only
  have hr := sample_rot (SO.phase_ang g θ).symm (a • u)
  rw [polar_rel] at hr
  rw [response, real_kernel _ hz, beta_coeff, gamma_coeff _ _ _ hz, hr.f, ← jump_rot hr,
    sub_eq_add_neg, ← neg_smul, smul_add (c^2), smul_smul, smul_smul]
  rw [polarW]
  congr 2 <;> ring

lemma hom_sub (f w : V 2 → ℝ) (c ζ) :
    hom (f - w) c ζ = hom f c ζ - hom w c ζ := sub_div ..

lemma scale_cancellation :
    (S.a i t)⁻¹ * scale t.1 ^ 2 = (S.p.rad i).R t.2 ^ 2 * π⁻¹ := by
  rw [Box.a, scale, div_pow, inv_div, div_pow, Real.sq_sqrt Real.pi_pos.le]
  field_simp

/-- Identification with radial stress: after changing variables, the two
nested integrals are literally in the same order. -/
lemma On.tensor (h : On S i P n t.2) (hn : 4 ≤ n) (g j) :
    (S.panel i).read ((background S).dTensor (decode S i ν P j)) t g =
    realMat j (Complex.exp (-ν * t.1) • Source.eval g
      (stress (S.p.rad i) t.2 (P.state t.2).1 (P.gas t.2))) := by
  let M : CMat 4 4 →L[ℝ] Mat 4 4 :=
    (realMat 0).comp (ContinuousLinearMap.lsmul ℝ ℂ (pulse ν (coord j) t.1))
  let L : Source m →L[ℝ] Mat 4 4 := M.comp ((Source.eval g).restrictScalars ℝ)
  have LM (a) : L a = M (Source.eval g a) := rfl
  rw [tensor_dt ν h hn, ← realMat_coord, smul_smul]
  change _ = L (stress ..)
  have hi := integrable_stress h.valid.pair h.loc (P.state t.2).1 h.reg.continuousOn
  rw [stress, map_smul, ← L.integral_comp_comm hi, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  rw [map_smul, LM, stressInt_apply, eval_tensor, ← Complex.ofReal_inv,
    Complex.coe_smul, map_smul, smul_smul, smul_smul,
    ← M.integral_comp_comm (cont_kernel _ _ _ _).integrableOn_Ioc, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
  rw [integrand, hom_sub, hom_leaf _ hz, hom_leaf _ hz, pulse_zero, zero_mul, Complex.zero_re,
    add_zero, ← mul_sub, add_sub_cancel_left, shape, response_eq _ _ _ _ _ _ (mem_Ioi.mp hz).ne',
    smul_smul]
  rw [show (lens S i t g).r = S.a i t from rfl, mul_right_comm, scale_cancellation,
    mul_right_comm]
  rfl

end Stress

/-! ## Reading the physical Einstein equation -/

def ein (S : Box) (u : Fin 2 → Motion) : Fin 2 → Met :=
  fun j => (background S).dE (u j)

variable {y : ℝ}

/-- The Ricci and stress identifications together. No reduced equation
needed beyond the kinematic relation; in particular this will also apply
to a profile being cut off. -/
lemma records_decode [CurvatureAPI] (hn : 4 ≤ n) (ne : y ≠ S.p.c i)
    (h : ∀ᶠ y in 𝓝 y, On S i P n y)
    (hd : ∀ᶠ y in 𝓝 y, (deriv P.state y).1 = du ((S.p.rad i).l y) (P.state y)) :
    Records (S.panel i) ν (ein S (decode S i ν P)) y
      (curvature (S.p.rad i) ν P y - stress (S.p.rad i) y (P.state y).1 (P.gas y)) := by
  let A := fun j => Coord.linRic (background S).g (decode S i ν P j).g
  have hy := h.self_of_nhds
  have hr : Records (S.panel i) ν A y (curvature (S.p.rad i) ν P y) := by
    refine records_iff.mpr fun s g j =>
      CurvatureAPI.formula hy.valid hy.loc ne (hy.reg.state.of_le (by norm_cast; omega)) hd
        (h.mono fun y hy s g => On.metric ν (t := (s, y)) hy g j) s g ?_
    exact (On.decode_reg ν (t := (s, y)) (k := 2) hy (by omega) g j).metric
  have ht : Records (S.panel i) ν (fun j => (background S).dTensor (decode S i ν P j)) y
      (stress (S.p.rad i) y (P.state y).1 (P.gas y)) :=
    records_iff.mpr (fun s => On.tensor ν (t := (s, y)) hy hn)
  refine (hr.sub ht).congr fun s g j => ?_
  have bg := On.exactAt (t := (s, y)) hy g
  exact (Motion.dE_eq (bg.toReg.of_le (by omega)) bg.sliced
    (On.decode_reg ν (t := (s, y)) hy hn g j)).symm

/-! ## Pilot setup for propagation

There may already be an approximate solution `u`. Its error mass is
the forcing for the EF-gauge solve. This is used when applying a second
mode solver in the other direction.
-/

/-- The forcing correctly cancels discrepancies of u with the target,
tested at one radius. -/
structure Sync (S : Box) (i : Bool) (ν : ℂ) (T : Fin 2 → Met)
    (u : Fin 2 → Motion) (F : Force m) (y : ℝ) : Prop where
  state : Records (S.panel i) ν (T - ein S u) y (F.state y)
  gas : ∀ s g j z, 0 < z →
    rate S i (s, y) g z * (background S).dL (u j)
      ((S.panel i).atFrame (s, y) g) (ticket S i (s, y) g z) =
        -(scale s * Vlasov.out ν s g j (F.gas y z))

/-- Starting data over an interval. Target T, forcing F,
preliminary motion u. -/
structure Base (S : Box) (i : Bool) (ν : ℂ) (n : ℕ) (T : Fin 2 → Met)
    (u : Fin 2 → Motion) (F : Force m) (J : Set ℝ) : Prop where
  valid : S.Valid
  order : 6 ≤ n
  loc : J ⊆ Iio (S.top i)
  small : S.p.c i ∈ J → S.p.Small i n
  cd : ∀ j x, x ≠ 0 → ContDiffAt ℝ 1 (T j) x
  conserved : ∀ j x, x ≠ 0 → Conserved (background S).g (T j) x
  reg : ∀ j, ∀ x ∈ S.Domain i J, (u j).Reg 5 x
  sync : ∀ y ∈ J, Sync S i ν T u F y

/-- Reduced solution over an interval on the above setup. -/
structure Pilot (S : Box) (i : Bool) (ν : ℂ) (n : ℕ) (T : Fin 2 → Met)
    (u : Fin 2 → Motion) (F : Force m) (J : Set ℝ) (P : Profile m) : Prop
    extends Base S i ν n T u F J where
  op : IsOpen J
  conn : IsPreconnected J
  reduced : ∀ y ∈ J, ReducedAt (S.p.rad i) ν n F P y
  tail : S.p.c i ∈ J → Sealed (S.p.rad i) (S.p.c i) n P

variable {ν}
variable {T : Fin 2 → Met} {u : Fin 2 → Motion} {F : Force m} {J : Set ℝ} {x : V 4}

lemma Sync.at_zero (r : Records (S.panel i) ν T y (F.state y))
    (hz : ∀ s g j, u j =ᶠ[𝓝 ((S.panel i).atFrame (s, y) g)] 0)
    (hg : ∀ z, 0 < z → F.gas y z = 0) :
    Sync S i ν T u F y where
  state := r.congr (by
    intro s g j
    rw [Pi.sub_apply, Pi.sub_apply, ein, Motion.dE_congr .rfl (hz s g j),
      Motion.dE_zero, sub_zero])
  gas s g j z h := by
    rw [Motion.dL_congr .rfl (hz s g j), Motion.dL_zero, hg z h, map_zero, mul_zero, mul_zero, neg_zero]

lemma dom_frame (hy : t.2 ∈ J) (g) :
    (S.panel i).atFrame t g ∈ S.Domain i J := ⟨_, hy, g, rfl⟩

lemma dom_ne (hx : x ∈ S.Domain i J) : x ≠ 0 := by
  obtain ⟨_, _, _, rfl⟩ := hx
  apply S.atFrame_ne

lemma Base.mono {I : Set ℝ} (h : Base S i ν n T u F J) (sub : I ⊆ J) :
    Base S i ν n T u F I :=
  { h with
    loc := sub.trans h.loc
    small := fun he => h.small (sub he)
    reg := fun j _ ⟨t, ht, g, e⟩ => h.reg j _ ⟨t, sub ht, g, e⟩
    sync := fun y hy => h.sync y (sub hy) }

namespace Pilot

variable (H : Pilot S i ν n T u F J P)
include H

lemma four : 4 ≤ n := le_trans (by decide) H.order

lemma on (hy : y ∈ J) : On S i P n y where
  valid := H.valid
  order := le_trans (by decide) H.order
  loc := H.loc hy
  small e := H.small (e ▸ hy)
  smooth := (eventually_mem_set.mpr (H.op.mem_nhds hy)).mono fun y hy => (H.reduced y hy).reg
  tail := by rintro rfl; exact H.tail hy

lemma evo (hy : y ∈ J) (ne : y ≠ S.p.c i) :
    Evolution (S.p.rad i) ν F P y :=
  (H.reduced y hy).evo (H.valid.q_ne ne (H.loc hy))

lemma nhds (hx : x ∈ S.Domain i J) : ∀ᶠ x in 𝓝 x, x ∈ S.Domain i J :=
  (H.valid.isOpen_domain i H.op).mem_nhds hx

lemma bg (hx : x ∈ S.Domain i J) :
    (background S).ExactAt 5 x := by
  obtain ⟨t, hy, g, rfl⟩ := hx
  exact ((H.on hy).exactAt g).of_le (le_trans (by decide) H.order)

lemma dec (hx : x ∈ S.Domain i J) (j) : (decode S i ν P j).Reg 5 x := by
  obtain ⟨t, hy, g, rfl⟩ := hx
  exact (H.on hy).decode_reg ν H.order g j

lemma combo (hx : x ∈ S.Domain i J) (j) : (u j + decode S i ν P j).Reg 5 x :=
  (H.reg j x hx).add (H.dec hx j)

/-! ## Physical transport -/

lemma ticket_zero (hy : t.2 ∈ J) (ne : t.2 ≠ S.p.c i) (hz : 0 < z) (g j) :
    (background S).dL (u j + decode S i ν P j)
      ((S.panel i).atFrame t g) (ticket S i t g z) = 0 := by
  apply (mul_eq_zero.mp _).resolve_left (rate_ne H.valid (H.loc hy) g z)
  have hx := dom_frame (S := S) (i := i) hy g
  have bg := H.bg hx
  have e := H.evo hy ne
  rw [Motion.dL_add (bg.toReg.of_le (by decide)) bg.sliced
      ((H.reg j _ hx).of_le (by decide)) ((H.dec hx j).of_le (by decide))
      (ticket_ne H.valid (H.loc hy) g hz), mul_add, (H.on hy).transport ν H.four hz e.du,
    e.gas z hz, (H.sync t.2 hy).gas t.1 g j z hz, neg_add_cancel]

lemma dL_frame (hy : t.2 ∈ J) (ne : t.2 ≠ S.p.c i) (g j) {p} (hp : p ≠ 0) :
    (background S).dL (u j + decode S i ν P j) ((S.panel i).atFrame t g) p = 0 := by
  have hx := dom_frame (S := S) (i := i) hy g
  exact dL_zero H.valid (H.loc hy)
    ((H.nhds hx).mono fun _ h => (H.bg h).toReg.of_le (by decide))
    ((H.nhds hx).mono fun _ h => (H.combo h j).of_le (by decide))
    (H.bg hx).sliced (fun g _ hz => H.ticket_zero hy ne hz g j) hp

lemma dL (hx : x ∈ S.Domain i J) (j) {p} (hp : p ≠ 0) :
    (background S).dL (u j + decode S i ν P j) x p = 0 := by
  have d := (Motion.cd_dL (k := 3) (H.bg hx).toReg (H.bg hx).sliced (H.combo hx j) hp).continuousAt
  obtain ⟨⟨s, y⟩, hy, g, rfl⟩ := hx
  by_cases ne : y ≠ S.p.c i
  · exact H.dL_frame hy ne g j hp
  have c := (On.cd_place (t := fun z => (s, z)) (g := fun _ => g) (H.on hy)
    (contDiffAt_const.prodMk contDiffAt_id) contDiffAt_const).continuousAt
  refine isClosed_singleton.mem_of_tendsto
    (d.tendsto.comp ((c.tendsto.mono_left (nhdsWithin_le_nhds (s := {y}ᶜ))).prodMk_nhds
      (tendsto_const_nhds (x := p)))) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (H.op.mem_nhds hy)]
    with z hz hJ using H.dL_frame (t := (s, z)) hJ (not_ne_iff.mp ne ▸ hz) g j hp

/-! ## Propagation -/

lemma cd_ein (hx : x ∈ S.Domain i J) (j) :
    ContDiffAt ℝ 1 (ein S (u + decode S i ν P) j) x :=
  Motion.cd_dE (k := 1) ((H.bg hx).toReg.of_le (by decide)) (H.bg hx).sliced
    ((H.combo hx j).of_le (by decide))

lemma conserved_residual [EAlg.GeometryAPI] (hx : x ∈ S.Domain i J) (j) :
    Conserved (background S).g ((ein S (u + decode S i ν P) - T) j) x := by
  have bg := H.bg hx
  refine Conserved.sub (h := ein S (u + decode S i ν P) j) ?_ (H.conserved j x (dom_ne hx))
    (bg.metric.of_le (by decide)) bg.sliced.det_ne (H.cd_ein hx j) (H.cd j x (dom_ne hx))
  exact Motion.conserved_dE ((H.nhds hx).mono (fun _ => H.bg))
    ((H.nhds hx).mono fun _ h => H.combo h j) (fun _ => H.dL hx j)

variable [CurvatureAPI]

lemma residual (hy : y ∈ J) (ne : y ≠ S.p.c i) :
    Records (S.panel i) ν (ein S (u + decode S i ν P) - T) y
      (curvature (S.p.rad i) ν P y - total (S.p.rad i) F P y) := by
  have hJ := eventually_mem_set.mpr (H.op.mem_nhds hy)
  have e := records_decode ν H.four ne (hJ.mono fun _ => H.on)
    ((hJ.and (eventually_ne_nhds ne)).mono fun _ hz => (H.evo hz.1 hz.2).du)
  rw [total, ← sub_sub]
  refine (e.sub (H.sync y hy).state).congr fun s g j => ?_
  have hx := dom_frame (S := S) (i := i) (t := (s, y)) hy g
  simp only [Pi.sub_apply, ein, Pi.add_apply]
  rw [Motion.dE_add ((H.bg hx).toReg.of_le (by decide)) (H.bg hx).sliced
    ((H.reg j _ hx).of_le (by decide)) ((H.dec hx j).of_le (by decide))]
  abel

lemma full_iff (hy : y ∈ J) (ne : y ≠ S.p.c i) :
    FullAt (S.p.rad i) ν F P y ↔
      ∀ s g j, (ein S (u + decode S i ν P) - T) j ((S.panel i).atFrame (s, y) g) = 0 := by
  have r := H.residual hy ne
  constructor
  · intro (h : _ = _) s g j
    rw [h, sub_self] at r
    have e := records_iff.mp r s g j
    have d := (H.valid.regular_one (t := (s, y)) (H.loc hy) g).det
    rw [← pull_one ((ein S (u + decode S i ν P) - T) j ((S.panel i).atFrame (s, y) g)),
      ← mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr d), pull_mul]
    rw [Panel.read] at e
    rw [e]
    simp [pull]
  · intro h
    exact sub_eq_zero.mp (r.rep_eq.symm.trans (rep_zero (h 0)))

end Pilot

/-- A pilot solution satisfying the full Ricci equation at an anchor.
This yields both physical and full radial conclusions throughout. -/
structure Anchored (S : Box) (i : Bool) (ν : ℂ) (n : ℕ) (T : Fin 2 → Met)
    (u : Fin 2 → Motion) (F : Force m) (J : Set ℝ) (P : Profile m) : Prop
    extends Pilot S i ν n T u F J P where
  anchor : ∃ y ∈ J, y ≠ S.p.c i ∧ FullAt (S.p.rad i) ν F P y

namespace Anchored

variable [CurvatureAPI] [EAlg.GeometryAPI] (H : Anchored S i ν n T u F J P)
include H

theorem zero (hx : x ∈ S.Domain i J) (j) :
    (ein S (u + decode S i ν P) - T) j x = 0 := by
  obtain ⟨y, hy, ne, fa⟩ := H.anchor
  refine CurvatureAPI.propagate H.valid H.op H.conn H.loc
    (fun he => (H.small he).mono (le_trans (by decide) H.order))
    (T := (ein S (u + decode S i ν P) - T) j)
    (fun _ hx => (H.cd_ein hx j).sub (H.cd j _ (dom_ne hx)))
    (fun _ hx => H.conserved_residual hx j) ?_
    hy (fun s g => (H.full_iff hy ne).mp fa s g j) x hx
  intro z hz hne s g
  refine ⟨m, _, j, _, records_iff.mp (H.residual hz hne) s g j,
    sub_eq_zero.mpr (H.evo hz hne).curvature_fst, sub_eq_zero.mpr (H.evo hz hne).curvature_tf⟩

theorem full (hy : y ∈ J) (ne : y ≠ S.p.c i) :
    FullAt (S.p.rad i) ν F P y :=
  (H.full_iff hy ne).mpr fun _ g => H.zero (dom_frame hy g)

theorem solves (hx : x ∈ S.Domain i J) (j) :
    (background S).SolvesAt 5 (u j + decode S i ν P j) (T j) x where
  toReg := H.combo hx j
  E := sub_eq_zero.mp (H.zero hx j)
  L _ := H.dL hx j

end Anchored

open Polaris

/-- Matching a flat solution in the inner collar. -/
def Fits (ν : ℂ) (P : Profile m) : Prop :=
  ∃ M : ℝ → State m, FlatPatch ν M ∧ ∀ y ∈ Ioo (-4) (-3.9), P.IsAt y (M, 0)

lemma collar_lt (H : S.Dry) : -3.9 < S.p.c i :=
  lt_trans (by norm_num) (H.pair.c_lower i)

theorem Pilot.collar [CurvatureAPI] (H : Pilot S i ν n T u F J P)
    (sub : Ioo (-4) (-3.9) ⊆ J) {M : ℝ → State m} (flat : FlatPatch ν M)
    (start : P.Starts (M (-4)))
    (q : ∀ y ∈ Ioo (-4) (-3.9), F.state y = 0) :
    Fits ν P ∧ Anchored S i ν n T u F J P := by
  have h := CurvatureAPI.collar H.valid.pair (le_trans (by decide) H.order) flat start q
    (fun y hy => H.reduced y (sub hy))
  obtain ⟨y, hy⟩ := nonempty_Ioo.mpr (by norm_num : (-4:ℝ) < -3.9)
  have ne : y < S.p.c i := hy.2.trans (collar_lt H.valid.toDry)
  exact ⟨⟨M, flat, fun x hx => (h x hx).1⟩, H, y, sub hy, ne.ne, (h y hy).2⟩

/-! ## Compatibility on the primary side -/

lemma conserved_zero (g : Met) (x) : Conserved g 0 x := by
  rw [Conserved, show traceRev g 0 = 0 by ext; simp [traceRev]]
  ext; simp [Coord.div, Coord.nabla, pd]

theorem compact [CurvatureAPI] [EAlg.GeometryAPI] (H : S.Valid)
    (hr : 0 ≤ ν.re) {seed : Seed m} (se : Seeds m seed) :
    FullCompact S.p i ν seed := by
  intro v P hp
  have p : Pilot S i ν 6 0 0 0 (Ioo (-4) (S.p.c i)) P :=
    { valid := H
      order := le_rfl
      loc := fun _ hy => hy.2.trans (H.c_lt_top i)
      small := fun he => (he.2.false).elim
      cd := fun _ _ _ => contDiffAt_const
      conserved := fun _ _ _ => conserved_zero _ _
      reg := fun _ _ _ => Motion.Reg.zero _ _
      sync := fun _ _ => Sync.at_zero (Records.zero (fun _ _ _ => rfl))
        (fun _ _ _ => .rfl) (fun _ _ => rfl)
      op := isOpen_Ioo
      conn := isPreconnected_Ioo
      reduced := hp.2
      tail := fun he => (he.2.false).elim }
  obtain ⟨M, flat, e⟩ := se.solves ν hr v
  have a := (p.collar (Ioo_subset_Ioo_right (collar_lt H.toDry).le)
    flat (e.symm ▸ hp.1) (fun _ _ => rfl)).2
  exact fun _ hy => a.full hy hy.2.ne

public theorem makeCompatibility [CurvatureAPI] [EAlg.GeometryAPI] [Boxes] : Compatibility where
  compact p hp _ _ hr _ _ se := by
    obtain ⟨B, h⟩ := Boxes.exists_maker
    rw [← h.pair p]
    exact compact (h.valid hp) hr se

end

/-!
# Packing an annular solution

Part of the paired scattering proof. In an EF panel, a profile
(for one complex mode) can be decoded to a pair of real perturbations.
Here we extend these perturbations to the whole punctured spacetime.
We suppose:

* at the near end of the solver annulus (flat region, near an axis),
  we have agreement with a center column solution;
* at the far end, the profile dies out.

Then there is an extension that solves the homogeneous physical
equations through the near center, and is zero toward the other
center.
-/

section

open Polaris

variable {S : Box} {i : Bool} {x : V 4} {y z b : ℝ} {ν : ℂ}
variable {m n k : ℕ} {P : Profile m}

/-! ## Cover geometry -/

lemma exp_core (hx : x ∈ S.Core i y) (t : ℝ) : Real.exp t • x ∈ S.Core i y :=
  ⟨(smul_mem_port _ (Real.exp_pos _) _).mpr hx.1,
    by rw [outof_exp_smul hx.1, sp_sub, sp_tx, sub_zero]; exact hx.2⟩

lemma exp_domain (H : S.Dry) {J} (hx : x ∈ S.Domain i J) (t : ℝ) :
    Real.exp t • x ∈ S.Domain i J := by
  obtain ⟨s, hs, g, rfl⟩ := hx
  refine ⟨(s.1 + -t, s.2), hs, g, ?_⟩
  simpa using H.similar i s (-t) g

lemma outside (H : S.Dry) (hx : x ∈ S.Core i y) (le : y ≤ z) :
    x ∉ S.Core (!i) (S.p.Y - z) := by
  intro h'
  have h'' := into_mem_other.mp ((into_outof hx.1).symm ▸ h'.1)
  have hne : sp x ≠ 0 := by
    rw [← into_outof hx.1]
    exact Box.sp_into_zero.not.mpr h''
  obtain ⟨g, e⟩ := H.exists_atFrame i hne
  rw [← e, H.atFrame_core] at hx
  rw [← e, H.core_other] at h'
  exact not_lt_of_ge (sub_le_sub_left (hx.le.trans le) _) h'

lemma two_cover (H : S.Dry) (i : Bool) (hx : x ≠ 0) (lt : z < y) :
    x ∈ S.Core i y ∨ x ∈ S.Core (!i) (S.p.Y - z) := by
  by_cases he : sp x = 0
  · obtain ⟨j, h⟩ := H.cover_axis hx he
    have : j = i ∨ j = !i := by cases j <;> cases i <;> decide
    rcases this with e|e <;> subst j
    · exact .inl (h _)
    · exact .inr (h _)
  obtain ⟨g, e⟩ := H.exists_atFrame i he
  rw [← e, H.atFrame_core, H.core_other, sub_lt_sub_iff_left]
  exact (lt_or_ge _ _).imp_right fun h => lt.trans_le h

lemma split (H : S.Dry) (hx : x ∈ S.Core i b) (lt : z < y) :
    x ∈ S.Core i y ∨ x ∈ S.Domain i (Ioo z b) := by
  by_cases he : sp x = 0
  · exact .inl ((H.core_axis _ _ he).mpr hx.1)
  obtain ⟨g, e⟩ := H.exists_atFrame i he
  rw [← e, H.atFrame_core] at hx
  rw [← e, H.atFrame_core, H.atFrame_domain]
  exact (lt_or_ge _ _).imp_right fun h => ⟨lt.trans_le h, hx⟩

/-! ## Flat pullback -/

def center (D : Mat 4 4) (h : Met) : Motion :=
  fun x => (pull (h (D *ᵥ x)) D, 0)

lemma center_reg (D : Mat 4 4) (h : Met)
    (cd : ContDiffAt ℝ k h (D *ᵥ x)) (hs : (h (D *ᵥ x)).IsSymm) :
    (center D h).Reg k x :=
  { Motion.Reg.zero x k with
    metric := (contDiffAt_const.matrix_mul (cd.comp x
      (f := matCL 4 4 D) (matCL 4 4 D).contDiff.contDiffAt)).matrix_mul contDiffAt_const
    symm := hs.pull _ }

lemma jac (D : Mat 4 4) (x : V 4) : jacmat (matCL 4 4 D) x = D :=
  (matCL 4 4).injective (by rw [matCL_jacmat, (matCL 4 4 D).fderiv])

lemma center_ric (D : Mat 4 4) (g : Met) (hd : D.det ≠ 0)
    (hg : Coord.IsMetricAt 2 g (D *ᵥ x)) :
    (center D g).E x = pull (Coord.ricci g (D *ᵥ x)) D := by
  let := makeCurvatureAPI
  have e : (center D g).g = Coord.pullback (matCL 4 4 D) g := by
    funext p; rw [Coord.pullback, jac]; rfl
  rw [Motion.E, Pi.sub_apply, Motion.tensor, show (center D g).B x = 0 from rfl, sq,
    mul_zero, Render.Gas.tensor_zero, sub_zero, e,
    hg.ricci_pullback (f := matCL 4 4 D) (matCL 4 4 D).contDiff.contDiffAt (by rwa [jac]),
    Coord.pullback, jac]
  rfl

lemma center_solve {D : Mat 4 4} {h : Met} (hd : D.det ≠ 0)
    (cd : ContDiffAt ℝ ∞ h (D *ᵥ x)) (hs : ∀ᶠ y in 𝓝 (D *ᵥ x), (h y).IsSymm)
    (hr : deriv (fun r : ℝ => Coord.ricci ((fun _ => eta 4) + r • h) (D *ᵥ x)) 0 = 0)
    (k : ℕ) :
    (center D (fun _ => eta 4)).SolvesAt k (center D h) 0 x := by
  let g (r : ℝ) : Met := (fun _ => eta 4) + r • h
  have e (r : ℝ) :
      center D (fun _ => eta 4) + r • center D h = center D (g r) := by
    funext z; apply Prod.ext <;> simp [center, g, pull, Matrix.mul_add, Matrix.add_mul]
  let y := D *ᵥ x
  have nz : (g 0 y).det ≠ 0 := by simpa [g] using (sliced_eta 4).det_ne
  have cg : ContDiffAt ℝ ∞ (Function.uncurry g) (0, y) :=
    contDiffAt_const.add (contDiffAt_fst.smul (cd.comp (0, y) (f := Prod.snd) contDiffAt_snd))
  have reg : ∀ᶠ r in 𝓝 0, Coord.IsMetricAt 2 (g r) y := by
    have c : ContinuousAt (fun r => g r y) 0 :=
      cg.continuousAt.comp (f := fun r => (r, y)) (continuousAt_id.prodMk continuousAt_const)
    filter_upwards [c.matrix_det.eventually_ne nz] with r hr
    exact ⟨contDiffAt_const.add ((cd.of_le (by decide)).const_smul r),
      hs.mono fun _ h => (isSymm_eta _).add (h.smul r), hr⟩
  have diff : DifferentiableAt ℝ (fun r => Coord.ricci (g r) y) 0 :=
    ((cd_ricci (n := 1) (cg.of_le (by decide)) nz).comp 0 (f := fun r => (r, y))
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
  have dk : ContDiffAt ℝ k h y :=
    cd.of_le (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)
  refine ⟨center_reg D h dk hs.self_of_nhds, ?_, ?_⟩
  · have dr : HasDerivAt (fun r => Coord.ricci (g r) y) 0 0 :=
      diff.hasDerivAt.congr_deriv hr
    refine (?_ : HasDerivAt _ (pull 0 D) _).deriv.trans (by simp [pull])
    refine (On.deriv_pull dr D).congr_of_eventuallyEq ?_
    exact reg.mono fun r hg => by beta_reduce; rw [e]; exact center_ric D (g r) hd hg
  · intro p _
    simp [Motion.dL, e, Motion.L, Gas.liouville,
      show ∀ r, Function.uncurry (center D (g r)).B = 0 from fun _ => rfl]

lemma center_background (H : S.Valid) (hx : x ∈ S.Core i (-3.7)) :
    center (S.D i) (fun _ => eta 4) =ᶠ[𝓝 x] background S := by
  filter_upwards [(S.isOpen_core i _).mem_nhds hx] with y hy
  refine Prod.ext (H.met_core i hy).symm ?_
  change 0 = Gas.promote 1 S.root y
  ext p
  simp [Gas.promote, H.root_core i hy]

lemma isWave_zero (ν : ℂ) {E : Type} [AddCommGroup E] [Module ℝ E] (x : V 4) :
    IsWave ν (0 : Fin 2 → V 4 → E) x := by
  intro t j
  change 0 = Cyl.cscale _ 0 j
  rw [map_zero]; rfl

lemma wave_zero (ν : ℂ) (x : V 4) : Motion.Wave ν 0 x :=
  ⟨isWave_zero _ _, isWave_zero _ _⟩

lemma center_wave {D : Mat 4 4} {h : V 4 → CMat 4 4}
    (hh : ∀ t : ℝ, h (Real.exp t • (D *ᵥ x)) =
      Complex.exp (ν * t) • h (D *ᵥ x)) :
    Motion.Wave ν (fun j => center D (realMat j ∘ h)) x := by
  refine ⟨?_, isWave_zero _ _⟩
  intro t j
  simp only [Motion.g, center, Function.comp_apply, mulVec_smul, hh,
    ← realMat_pullC, map_smul]
  exact realMat_cscale ..

lemma garden_frame (H : S.Dry) {t : ℝ × ℝ} (hy : t.2 < -3.7) (g) :
    garden.frame t g = S.D i * (S.panel i).frame t g := by
  have e : ((S.panel i).post (matCL 4 4 (S.D i))).frame t g = garden.frame t g := by
    apply Panel.frame_congr
    filter_upwards [continuousAt_snd.eventually (gt_mem_nhds hy)] with u hu g
    exact H.D_atFrame i hu.le g
  rw [← e, Panel.post_frame
    ((H.regular_one (hy.trans (H.core_lt_top i)) g).map.differentiableAt one_ne_zero)
    (matCL 4 4 (S.D i)).differentiableAt, jac]

lemma agree {t : ℝ × ℝ} (h : Met) (g : SO) (j)
    (hy : t.2 < -3.7) (onY : On S i P n t.2)
    (hv : ∀ z, 0 < z → P.gas t.2 z = 0)
    (read : pull (h (garden.atFrame t g)) (garden.frame t g) =
      (Real.exp (-t.1) / (-t.2)) ^ 2 • realMat j (Complex.exp (-ν * t.1) •
        Polar.eval (qFlat t.2) g (P.state t.2).1)) :
    center (S.D i) h ((S.panel i).atFrame t g) =
      decode S i ν P j ((S.panel i).atFrame t g) := by
  have H := onY.valid.toDry
  have hc := H.pair.core i t.2 (hy.le.trans (by norm_num))
  have ep : S.D i *ᵥ (S.panel i).atFrame t g = garden.atFrame t g :=
    H.D_atFrame i hy.le _
  have q : S.q i t.2 = qFlat t.2 := hc.q.trans (by unfold qFlat; ring)
  apply Prod.ext
  · apply (pull_eq_iff (H.regular_one onY.loc g).det).mp
    change pull (pull _ _) _ = (S.panel i).read (decode S i ν P j).g t g
    rw [← pull_mul, ep, ← garden_frame H hy, read, onY.metric, q, Box.a, hc.R]
  · exact (decode_vacuum ν onY.valid onY.loc (fun z _ => hc.f z) hv j g).symm

lemma inner_subset (H : S.Dry) : S.Core i (-3.9) ⊆ S.Core i (-3.7) :=
  H.core_mono i (by norm_num)

lemma island_open : IsOpen island :=
  isOpen_lt (continuous_rad.comp continuous_sp) (by fun_prop)

lemma transplant (H : S.Valid) (fits : Fits ν P)
    (onY : ∀ y ∈ Ioo (-4) (-3.9), On S i P n y) (k : ℕ) :
    ∃ h : Fin 2 → Motion,
      (∀ x ∈ S.Core i (-3.9), Motion.Wave ν h x ∧
        ∀ j, (background S).SolvesAt k (h j) 0 x) ∧
      (∀ x ∈ S.Domain i (Ioo (-4) (-3.9)), ∀ j, h j x = decode S i ν P j x) := by
  obtain ⟨M, p, he⟩ := fits
  obtain ⟨f, w, eq⟩ := p.patch
  refine ⟨fun j => center (S.D i) (realMat j ∘ f), ?_, ?_⟩
  · intro x hx
    have hx' := inner_subset H.toDry hx
    have hy : S.D i *ᵥ x ∈ island := H.D_island hx'
    refine ⟨center_wave (w _ hy), fun j => ?_⟩
    obtain ⟨cd, _, hr⟩ := (eq j).1 _ hy
    exact (center_solve (H.D_det i) cd (Eventually.mono (island_open.mem_nhds hy)
      fun _ h => ((eq j).1 _ h).2.1) hr k).congr (center_background H hx') .rfl
  · rintro x ⟨⟨s, y⟩, hy, g, rfl⟩ j
    have hb : y ∈ belt := ⟨lt_trans (by norm_num) hy.1, hy.2.trans (by norm_num)⟩
    have h := he y hy
    apply agree _ _ _ (hy.2.trans (by norm_num)) (onY y hy) h.gas
    rw [h.state]
    exact (eq j).2 y hb s g

/-! ## Extension -/

/-- Regular wave motion through the punctured spacetime. -/
structure Floats (k : ℕ) (ν : ℂ) (h : Fin 2 → Motion) : Prop where
  reg : ∀ x, x ≠ 0 → ∀ j, (h j).Reg k x
  wave : ∀ x, x ≠ 0 → Motion.Wave ν h x

/-- Global extension by a central vacuum patch on one side and zero
on the other. -/
structure Pack (S : Box) (i : Bool) (b z : ℝ) (ν : ℂ)
    (P : Profile m) (k : ℕ) (h : Fin 2 → Motion) : Prop extends Floats k ν h where
  inner : ∀ x ∈ S.Core i (-3.9), ∀ j, (background S).SolvesAt k (h j) 0 x
  ann : ∀ x ∈ S.Domain i (Ioo (-4) b), ∀ j, h j x = decode S i ν P j x
  outer : ∀ x ∈ S.Core (!i) (S.p.Y - z), ∀ j, h j x = 0

theorem pack (H : S.Valid) (fits : Fits ν P) (lo : -3.9 ≤ z) (lt : z < b)
    (onY : ∀ y ∈ Ioo (-4) b, On S i P n y)
    (zero : ∀ y ∈ Ioo z b, P.IsAt y 0) (hk : k+1 ≤ n) :
    ∃ h, Pack S i b z ν P k h := by
  classical
  obtain ⟨f, hf, e⟩ := transplant H fits
    (fun y hy => onY y ⟨hy.1, hy.2.trans (lo.trans_lt lt)⟩) k
  let C := S.Core i (-3.9)
  let A := S.Domain i (Ioo (-4) b)
  let B := S.Core (!i) (S.p.Y - z)
  let h : Fin 2 → Motion := fun j x =>
    if x ∈ C then f j x else if x ∈ A then decode S i ν P j x else 0
  have oc : IsOpen C := S.isOpen_core ..
  have oa : IsOpen A := H.isOpen_domain i isOpen_Ioo
  have ob : IsOpen B := S.isOpen_core ..
  have c (x) (hx : x ∈ C) (j) : h j x = f j x := ite_eq_left hx
  have a (x) (hx : x ∈ A) (j) : h j x = decode S i ν P j x := by
    by_cases hc : x ∈ C
    · rw [c _ hc]
      apply e
      obtain ⟨t, ht, g, rfl⟩ := hx
      exact ⟨t, ⟨ht.1, (H.atFrame_core ..).mp hc⟩, g, rfl⟩
    simp [h, hc, hx]
  have v (x) (hx : x ∈ B) (j) : h j x = 0 := by
    by_cases ha : x ∈ A
    · rw [a _ ha]
      obtain ⟨t, ht, g, rfl⟩ := ha
      have hz : z < t.2 := (sub_lt_sub_iff_left _).mp ((H.core_other ..).mp hx)
      exact decode_zero ν H (onY t.2 ht).loc (zero _ ⟨hz, ht.2⟩) j g
    have hc : x ∉ C := fun hc => outside H.toDry hc lo hx
    simp [h, hc, ha]
  have core (x) (hx : x ∈ C) (j) : (background S).SolvesAt k (h j) 0 x :=
    ((hf x hx).2 j).congr .rfl
      (Eventually.mono (oc.mem_nhds hx) fun _ hy => (c _ hy j).symm)
  have cover (x) (hx : x ≠ 0) : (x ∈ C ∨ x ∈ A) ∨ x ∈ B :=
    (two_cover H.toDry i hx lt).imp_left fun hy => split H.toDry hy (by norm_num)
  refine ⟨h, ⟨?_, ?_⟩, core, a, v⟩
  · intro x hx j
    rcases cover x hx with (hc|ha)|hb
    · exact (core x hc j).toReg
    · have hr : (decode S i ν P j).Reg k x := by
        obtain ⟨t, ht, g, rfl⟩ := ha
        exact (onY t.2 ht).decode_reg ν hk g j
      exact hr.congr (Eventually.mono (oa.mem_nhds ha) fun _ hy => (a _ hy j).symm)
    · exact (Motion.Reg.zero x k).congr (Eventually.mono (ob.mem_nhds hb) fun _ hy => (v _ hy j).symm)
  · intro x hx
    rcases cover x hx with (hc|ha)|hb
    · exact (hf x hc).1.congr (fun s j => (c _ (exp_core hc s) j).symm)
    · have hw : Motion.Wave ν (decode S i ν P) x := by
        obtain ⟨t, ht, g, rfl⟩ := ha
        exact (onY t.2 ht).wave ν g
      exact hw.congr (fun s j => (a _ (exp_domain H.toDry ha s) j).symm)
    · exact (wave_zero ν x).congr (fun s j => (v _ (exp_core hb s) j).symm)

end

/-!
# Correction force

Part of the paired scattering solver. We truncate a first
solution by multiplying its profile by a cutoff. This creates
commutator errors in curvature and transport in a bridge strip.
Here we give the corresponding correction force on the other side.
It involves no derivatives of the profile.

This part concerns the profile-level formulas, support and
regularity; the interpretation as a cancellation for the physical
equations is given separately.
-/

section
open scoped DecArith

open Gate

-- Shortcut when restricting scalars in spaces of operators.

local instance (priority := 1200) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    IsScalarTower ℝ ℂ E := by infer_instance

variable {S : Box} {i : Bool} {m n : ℕ} {ν : ℂ} {y z : ℝ}

/-! ## Intervals

Bridge strip from `start` to `stop` is in the overlap. The narrower
strip from `lo` to `hi` will contain the commutator support.
-/

def lo (S : Box) (i : Bool) := S.p.m i - 0.125
def hi (S : Box) (i : Bool) := S.p.m i + 0.125
def start (S : Box) (i : Bool) := S.p.m i - 0.25

lemma y_lo (S : Box) (i : Bool) : S.p.Y - lo S i = hi S (!i) := by
  rw [lo, hi, ← S.Y_mid]; ring
lemma y_hi (S : Box) (i : Bool) : S.p.Y - hi S i = lo S (!i) := by
  rw [hi, lo, ← S.Y_mid]; ring
lemma y_start (S : Box) (i : Bool) : S.p.Y - start S i = stop S (!i) := by
  rw [start, stop, ← S.Y_mid]; ring
lemma y_stop (S : Box) (i : Bool) : S.p.Y - stop S i = start S (!i) := by
  rw [stop, start, ← S.Y_mid]; ring

lemma across (hy : y ∈ Ioo (start S i) (stop S i)) :
    S.p.Y - y ∈ Ioo (start S (!i)) (stop S (!i)) := by
  rw [← y_stop, ← y_start]
  exact ⟨sub_lt_sub_left hy.2 _, sub_lt_sub_left hy.1 _⟩

lemma start_lo : start S i < lo S i :=
  sub_lt_sub_left (by norm_num) _
lemma lo_hi : lo S i < hi S i := by
  rw [lo, hi, sub_eq_add_neg]
  gcongr; norm_num
lemma hi_stop : hi S i < stop S i := by
  rw [hi, stop]; gcongr; norm_num
lemma lo_stop : lo S i < stop S i := lo_hi.trans hi_stop

section

variable (H : S.Dry) (i : Bool)
include H

lemma start_gap : S.p.c i + 0.1 < start S i := by
  rw [start]; darith [H.pair.m_lower i]
lemma c_start : S.p.c i < start S i :=
  lt_trans (lt_add_of_pos_right _ (by norm_num)) (start_gap H i)
lemma c_lo : S.p.c i < lo S i := (c_start H i).trans start_lo
lemma c_stop : S.p.c i < stop S i := (c_lo H i).trans lo_stop
lemma stop_top : stop S i < S.top i := by
  rw [S.lt_top, y_stop]
  exact c_start H _

end

def χ (S : Box) (i : Bool) (y : ℝ) : ℂ := Real.smoothTransition (4 * (hi S i - y))

lemma χ_hi (hy : hi S i < y) : χ S i y = 0 := by
  rw [χ, Real.smoothTransition.zero_of_nonpos, Complex.ofReal_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hy.le)

lemma χ_lo (hy : y < lo S i) : χ S i y = 1 := by
  rw [χ, Real.smoothTransition.one_of_one_le, Complex.ofReal_one]
  rw [lo] at hy
  rw [hi]; darith [hy]

namespace Clip

def a (S : Box) (i : Bool) : ℝ → ℂ := deriv (χ S i)
def b (S : Box) (i : Bool) : ℝ → ℂ := deriv (a S i)

lemma smooth_deriv {f : ℝ → ℂ} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) :=
  (h.fderiv_right (by decide)).clm_apply contDiff_const

lemma χ_inf : ContDiff ℝ ∞ (χ S i) :=
  Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub contDiff_id)))

lemma a_inf : ContDiff ℝ ∞ (a S i) := smooth_deriv χ_inf
lemma b_inf : ContDiff ℝ ∞ (b S i) := smooth_deriv a_inf

lemma χ_deriv : HasDerivAt (χ S i) (a S i y) y :=
  (χ_inf.differentiable (by decide) y).hasDerivAt

lemma a_deriv : HasDerivAt (a S i) (b S i y) y :=
  (a_inf.differentiable (by decide) y).hasDerivAt

lemma outside_aux {d : ℂ} (e : χ S i =ᶠ[𝓝 y] fun _ => d) :
    a S i y = 0 ∧ b S i y = 0 := by
  have e' : a S i =ᶠ[𝓝 y] fun _ => 0 :=
    e.eventuallyEq_nhds.mono fun _ h => h.deriv_eq.trans (deriv_const ..)
  exact ⟨e'.eq_of_nhds, e'.deriv_eq.trans (deriv_const ..)⟩

lemma inactive (h : y ∉ Icc (lo S i) (hi S i)) : a S i y = 0 ∧ b S i y = 0 := by
  rcases lt_or_ge y (lo S i) with hy|hy
  · exact outside_aux ((gt_mem_nhds hy).mono fun _ h => χ_lo h)
  · have : hi S i < y := lt_of_not_ge fun h' => h ⟨hy, h'⟩
    exact outside_aux ((lt_mem_nhds this).mono fun _ h => χ_hi h)

def N : State m →L[ℂ] State m :=
  (0 : State m →L[ℂ] Polar m).prod (ContinuousLinearMap.fst _ _ _)

lemma du_N (l : ℂ) (v : State m) : du l (N v) = v.1 := by
  rw [du_apply, show N v = (0, v.1) from rfl]
  simp

end Clip

open Clip

/-! ## Cut profile -/

variable {P : Profile m}

/-- Cut the Polar metric and gas by the same cutoff. The first-order
metric variables pick up a derivative correction. -/
def clip (S : Box) (i : Bool) (P : Profile m) : Profile m :=
  (fun y => χ S i y • P.state y + a S i y • N (P.state y),
   fun y => χ S i y • P.gas y)

lemma clip_state : (clip S i P).state y =
    χ S i y • P.state y + a S i y • N (P.state y) := rfl
lemma clip_gas : (clip S i P).gas y = χ S i y • P.gas y := rfl

lemma clip_metric : ((clip S i P).state y).1 = χ S i y • (P.state y).1 := by
  rw [clip_state, show N (P.state y) = (0, (P.state y).1) from rfl]; simp

lemma clip_high (hy : hi S i < y) : (clip S i P).IsAt y 0 := by
  have h := inactive (S := S) (i := i) (y := y) (fun h => hy.not_ge h.2)
  constructor
  · rw [clip_state, χ_hi hy, h.1, zero_smul, zero_smul, add_zero]; rfl
  · intro z _; rw [clip_gas, χ_hi hy, zero_smul]; rfl

lemma clip_low (hy : y < lo S i) : (clip S i P).IsAt y P := by
  have h := inactive (S := S) (i := i) (y := y) (fun h => hy.not_ge h.1)
  constructor
  · rw [clip_state, χ_lo hy, h.1, one_smul, zero_smul, add_zero]
  · intro z _; rw [clip_gas, χ_lo hy, one_smul]

lemma fin : (n : ℕ∞ω) ≤ ∞ := by
  rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top

lemma clip_reg (h : P.RegAt (S.p.rad i) n y) :
    (clip S i P).RegAt (S.p.rad i) n y := by
  have dc := (χ_inf (S := S) (i := i)).of_le (fin (n := n))
  constructor
  · exact (dc.contDiffAt.smul h.state).add ((a_inf.of_le fin).contDiffAt.smul
      ((N.restrictScalars ℝ).contDiff.comp_contDiffAt y h.state))
  · intro z hz; exact ((dc.comp contDiff_fst).contDiffAt).smul (h.gas z hz)
  · intro z hz he
    rw [clip_gas, Pi.smul_apply, h.band z hz he, smul_zero]

lemma clip_sealed (H : S.Dry) (h : Sealed (S.p.rad i) (S.p.c i) n P) :
    Sealed (S.p.rad i) (S.p.c i) n (clip S i P) := by
  intro e he
  refine (h e he).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually (gt_mem_nhds (c_lo H i))] with t ht
  rw [clip_gas, χ_lo ht, one_smul]

lemma On.clip (h : On S i P n y) : On S i (clip S i P) n y :=
  { h with
    smooth := h.smooth.mono fun _ h => clip_reg h
    tail := by
      rintro rfl
      exact clip_sealed h.valid.toDry (h.tail rfl) }

/-- Agreement of decodes at one point. -/
lemma decode_congr (ν : ℂ) {Q : Profile m} {t : ℝ × ℝ}
    (H : S.Valid) (hy : t.2 < S.top i) (hp : P.IsAt t.2 Q) (j g) :
    decode S i ν P j ((S.panel i).atFrame t g) =
      decode S i ν Q j ((S.panel i).atFrame t g) := by
  have he (r : ℝ) : curve S i ν P j r ((S.panel i).atFrame t g) =
      curve S i ν Q j r ((S.panel i).atFrame t g) := by
    have el (d) : leaf S i ν P d t g = leaf S i ν Q d t g := by
      ext w
      rcases (rad_nonneg w).eq_or_lt with h|h
      · simp [leaf, ← h]
      · simp [leaf, hp.gas _ h]
    simp only [curve_eq ν _ H hy, model, el, shape, hp.state]
  simp only [decode, Motion.velocity, Motion.g, Motion.B, he]

/-! ## Commutators -/

namespace Clip

/-- Coefficient for the curvature commutator. -/
def R (S : Box) (i : Bool) (ν : ℂ) (y : ℝ) : State m →L[ℂ] Source m :=
  (ric ν (params (S.p.rad i) y)).comp ((a S i y • N).prod
    (a S i y • (ContinuousLinearMap.snd ℂ _ _ + du ((S.p.rad i).l y)) +
      b S i y • ContinuousLinearMap.fst _ _ _))

lemma R_eq (s : State m) :
    R S i ν y s = ric ν (params (S.p.rad i) y)
      (a S i y • N s,
       a S i y • (s.2 + du ((S.p.rad i).l y) s) + b S i y • s.1) := rfl

lemma deriv_clip (hd : DifferentiableAt ℝ P.state y) :
    deriv (clip S i P).state y =
      χ S i y • deriv P.state y + a S i y • P.state y +
        (a S i y • N (deriv P.state y) + b S i y • N (P.state y)) :=
  ((χ_deriv.smul hd.hasDerivAt).add (a_deriv.smul
    ((N.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt y hd.hasDerivAt))).deriv

lemma du_clip (hd : DifferentiableAt ℝ P.state y) (l : ℂ)
    (hu : (deriv P.state y).1 = du l (P.state y)) :
    (deriv (clip S i P).state y).1 = du l ((clip S i P).state y) := by
  rw [deriv_clip hd, clip_state, map_add, map_smul, map_smul, du_N]
  simp [N, hu]

lemma curvature_clip (hd : DifferentiableAt ℝ P.state y)
    (hu : (deriv P.state y).1 = du ((S.p.rad i).l y) (P.state y)) :
    curvature (S.p.rad i) ν (clip S i P) y =
      χ S i y • curvature (S.p.rad i) ν P y + R S i ν y (P.state y) := by
  rw [curvature, curvature, deriv_clip hd, clip_state, R_eq, ← map_smul (ric ν _), ← map_add]
  apply congrArg
  refine Prod.ext rfl ?_
  simp only [Prod.snd_add, Prod.smul_snd]
  rw [show (N (deriv P.state y)).2 = _ from hu,
    show (N (P.state y)).2 = (P.state y).1 from rfl, smul_add]
  abel

def spray (S : Box) (i : Bool) (y z : ℝ) : State m →L[ℂ] Gas m :=
  gasSource ((S.p.rad i).l y) (ray (S.q i y) z) (particle (S.p.rad i) y z)

/-- Coefficient for the Vlasov commutator. -/
def G (S : Box) (i : Bool) (y z : ℝ) : State m × Gas m →L[ℂ] Gas m :=
  a S i y •
    (((z^2 / 2 + S.q i y : ℝ) : ℂ) • ContinuousLinearMap.snd _ _ _ -
      ((spray S i y z).comp N).comp (ContinuousLinearMap.fst _ _ _))

lemma G_eq (v : State m × Gas m) :
    G S i y z v =
      a S i y •
        (((z^2 / 2 + S.q i y : ℝ) : ℂ) • v.2 - spray S i y z (N v.1)) := rfl

lemma gas_deriv (hd : DifferentiableAt ℝ (Function.uncurry P.gas) (y, z)) (t : ℝ × ℝ) :
    fderiv ℝ (Function.uncurry (clip S i P).gas) (y, z) t =
      χ S i y • fderiv ℝ (Function.uncurry P.gas) (y, z) t +
        (t.1 • a S i y) • P.gas y z := by
  have h := (((χ_deriv (S := S) (i := i) (y := y)).hasFDerivAt.comp
    (y, z) (f := Prod.fst) hasFDerivAt_fst).smul hd.hasFDerivAt).fderiv
  exact congrArg (fun L => L t) h

lemma vlasov_clip (hd : DifferentiableAt ℝ (Function.uncurry P.gas) (y, z)) :
    vlasov (S.p.rad i) ν (clip S i P) y z =
      χ S i y • vlasov (S.p.rad i) ν P y z +
        G S i y z (P.state y, P.gas y z) := by
  rw [vlasov, vlasov, gas_deriv hd, clip_gas, Pi.smul_apply, clip_state, G_eq]
  simp only [map_smul, map_add, Complex.coe_smul, smul_add, smul_sub, spray, Box.q]
  rw [smul_comm (1+ν) (χ S i y), smul_comm z (χ S i y),
    smul_assoc, smul_comm (_ : ℝ) (a S i y)]
  abel

/-! ## Coefficient regularity -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X} {r w : X → ℝ}

lemma apply_cd {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : X → E →L[ℂ] F} {g : X → E}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun x => f x (g x)) x :=
  ((ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ).contDiff.comp_contDiffAt x hf).clm_apply hg

lemma pred : (n : ℕ∞ω) ≤ ↑(n+1 : ℕ) := Nat.cast_le.mpr (Nat.le_succ n)

lemma R_cd {s : X → State m}
    (hr : RadialAt (S.p.rad i) (n+1) (r x))
    (dr : ContDiffAt ℝ n r x) (ds : ContDiffAt ℝ n s x) :
    ContDiffAt ℝ n (fun x => R S i ν (r x) (s x)) x := by
  simp_rw [R_eq]
  have du := ((contDiff_du (m := m)).restrict_scalars ℝ).of_le le_top
    |>.comp_contDiffAt x (cplx ((hr.l.of_le pred).comp x dr))
  have da := ((a_inf (S := S) (i := i)).of_le fin).comp_contDiffAt x dr
  have db := ((b_inf (S := S) (i := i)).of_le fin).comp_contDiffAt x dr
  refine apply_cd (((contDiff_ric.restrict_scalars ℝ).of_le le_top).comp_contDiffAt x
    (contDiffAt_const.prodMk (hr.params.comp x dr))) ?_
  exact (da.smul (apply_cd contDiffAt_const ds)).prodMk
    ((da.smul (ds.snd.add (apply_cd du ds))).add (db.smul ds.fst))

lemma G_cd {s : X → State m × Gas m}
    (hr : RadialAt (S.p.rad i) (n+1) (r x))
    (dr : ContDiffAt ℝ n r x) (dw : ContDiffAt ℝ n w x) (hne : w x ≠ 0)
    (ds : ContDiffAt ℝ n s x) :
    ContDiffAt ℝ n (fun x => G S i (r x) (w x) (s x)) x := by
  simp_rw [G_eq]
  have da := ((a_inf (S := S) (i := i)).of_le fin).comp_contDiffAt x dr
  have dq := (hr.q.of_le pred).comp x dr
  have di : ContDiffAt ℝ n (fun x => spray (m := m) S i (r x) (w x)) x :=
    ((contDiff_gasScale.restrict_scalars ℝ).of_le le_top).comp_contDiffAt x
      ((contDiffAt_const (c := (1:ℂ))).prodMk ((cplx ((hr.l.of_le pred).comp x dr)).prodMk
        ((contDiffAt_ray dq dw hne).prodMk ((hr.particle (w x)).comp x
          (f := fun x => (r x, w x)) (dr.prodMk dw)))))
  exact da.smul (((cplx (((dw.pow 2).div_const 2).add dq)).smul ds.snd).sub
    (apply_cd di (apply_cd contDiffAt_const ds.fst)))

lemma R_out (hy : y ∉ Icc (lo S i) (hi S i)) (s : State m) :
    R S i ν y s = 0 := by
  rw [R_eq, (inactive hy).1, (inactive hy).2, zero_smul, zero_smul, zero_smul, add_zero,
    ← Prod.zero_eq_mk, map_zero]

lemma G_out (hy : y ∉ Icc (lo S i) (hi S i)) (v : State m × Gas m) :
    G S i y z v = 0 := by
  rw [G_eq, (inactive hy).1, zero_smul]

lemma G_zero (H : S.Dry) (hy : y < S.top i) (hz : 0 < z)
    (he : |Radial.energy (S.q i y) z| ∉ Ioo 1.6 1.9) (s : State m) :
    G S i y z (s, 0) = 0 := by
  simp [G_eq, spray, particle_zero H.pair hy hz he, gasSource_zero]

/-! ## Transfer coefficients

Here `i` denotes the **second** side, and `!i` the side where
we made the cut. -/

def turnover : Gas m →L[ℂ] Gas m :=
  project fun g => Angular.eval (g * SO.phase Real.pi)

lemma turnover_apply (f : Gas m) (g : SO) : turnover f g = f (g * SO.phase Real.pi) :=
  Angular.pick_apply (f.poly.rot_right _) trivial g

def other (S : Box) (i : Bool) (y z : ℝ) : ℝ := 2 * S.q i y / z

def cross (S : Box) (i : Bool) (ν : ℂ) (y : ℝ) : Source m →L[ℂ] Source m :=
  Complex.exp (ν * S.p.w i y) • reframe (swapFrame (S.q i y))

def roll (S : Box) (i : Bool) (ν : ℂ) (y z : ℝ) : Gas m →L[ℂ] Gas m :=
  ((z / other S i y z : ℝ) : ℂ) • Complex.exp ((ν+1) * S.p.w i y) • turnover

def row (S : Box) (i : Bool) (ν : ℂ) (y : ℝ) :
    Source m × State m →L[ℂ] Source m :=
  (1 - χ S (!i) (S.p.Y-y)) • ContinuousLinearMap.fst _ _ _ -
    ((cross S i ν y).comp (R S (!i) ν (S.p.Y-y))).comp (ContinuousLinearMap.snd _ _ _)

lemma row_eq (v : Source m × State m) :
    row S i ν y v =
      (1 - χ S (!i) (S.p.Y-y)) • v.1 - cross S i ν y (R S (!i) ν (S.p.Y-y) v.2) := rfl

def col (S : Box) (i : Bool) (ν : ℂ) (y z : ℝ) :
    State m × Gas m →L[ℂ] Gas m :=
  (roll S i ν y z).comp (G S (!i) (S.p.Y-y) (other S i y z))

lemma col_eq (v : State m × Gas m) :
    col S i ν y z v =
      roll S i ν y z (G S (!i) (S.p.Y-y) (other S i y z) v) := rfl

lemma cd_pull {A : X → Mat 4 4} {v : X → CMat 4 4}
    (da : ContDiffAt ℝ n A x) (dv : ContDiffAt ℝ n v x) :
    ContDiffAt ℝ n (fun x => pullC (A x) (v x)) x := by
  have h (i) : ContDiffAt ℝ n (fun x => realMat i (pullC (A x) (v x))) x := by
    simp_rw [realMat_pullC]
    exact (da.matrix_transpose.matrix_mul ((realMat i).contDiff.comp_contDiffAt x dv)).matrix_mul da
  exact joinPair.contDiff.comp_contDiffAt x
    (f := fun x i => realMat i (pullC (A x) (v x))) (contDiffAt_pi.mpr h)

lemma cd_reframe {A : X → Mat 4 4} {v : X → Source m}
    (da : ContDiffAt ℝ n A x) (dv : ContDiffAt ℝ n v x) :
    ContDiffAt ℝ n (fun x => reframe (A x) (v x)) x :=
  Source.contDiffAt_pick (f := fun x g => pullC (A x) (Source.eval g (v x)))
    (fun g => cd_pull da (((Source.eval g).restrictScalars ℝ).contDiff.comp_contDiffAt x dv))

end Clip

/-- In the bridge. -/
structure Bridge (S : Box) (i : Bool) (y : ℝ) : Prop where
  H : S.Dry
  lower : S.p.c i < y
  upper : y < S.top i

lemma bridge (H : S.Dry) (hy : y ∈ Icc (start S i) (stop S i)) :
    Bridge S i y :=
  ⟨H, (c_start H i).trans_le hy.1, hy.2.trans_lt (stop_top H i)⟩

namespace Bridge

variable (h : Bridge S i y)
include h

lemma opp : Bridge S (!i) (S.p.Y-y) :=
  ⟨h.H, (S.lt_top i).mp h.upper, (S.lt_top_other i).mpr h.lower⟩

lemma qpos : 0 < S.q i y := h.H.q_pos h.lower h.upper

lemma opp_q : S.q (!i) (S.p.Y-y) = S.q i y :=
  (h.H.pair.matching i y h.lower h.upper).q

lemma radial (n) : RadialAt (S.p.rad i) n y :=
  radialAt h.H.pair h.upper (.inl h.qpos.ne')

lemma q_cd : ContDiffAt ℝ n (S.q i) y := (h.radial n).q

lemma w_cd : ContDiffAt ℝ n (S.p.w i) y :=
  ((h.H.pair.smooth.w i y h.lower h.upper).of_le fin).comp y
    (f := fun t => (0, t)) (contDiffAt_const.prodMk contDiffAt_id)

lemma other_pos (hz : 0 < z) : 0 < other S i y z :=
  div_pos (mul_pos (by norm_num) h.qpos) hz

lemma other_cd (hz : 0 < z) :
    ContDiffAt ℝ n (fun t : ℝ × ℝ => other S i t.1 t.2) (y, z) :=
  (contDiffAt_const.mul (h.q_cd.comp (y, z) (f := Prod.fst) contDiffAt_fst)).div
    contDiffAt_snd hz.ne'

lemma energy_other (hz : 0 < z) :
    Radial.energy (S.q (!i) (S.p.Y-y)) (other S i y z) =
      -Radial.energy (S.q i y) z := by
  rw [h.opp_q]
  unfold Radial.energy other
  have := h.qpos
  field_simp
  ring

lemma cross_cd {v : ℝ → Source m} (dv : ContDiffAt ℝ n v y) :
    ContDiffAt ℝ n (fun t => cross S i ν t (v t)) y :=
  (contDiffAt_const.mul (cplx h.w_cd)).cexp.smul
    (cd_reframe ((contDiffAt_swapFrame _ h.qpos.ne').comp y h.q_cd) dv)

lemma roll_cd {v : ℝ × ℝ → Gas m} (hz : 0 < z) (dv : ContDiffAt ℝ n v (y, z)) :
    ContDiffAt ℝ n (fun t : ℝ × ℝ => roll S i ν t.1 t.2 (v t)) (y, z) :=
  (cplx (contDiffAt_snd.div (h.other_cd hz) (h.other_pos hz).ne')).smul
    ((contDiffAt_const.mul (cplx (h.w_cd.comp (y, z) (f := Prod.fst) contDiffAt_fst))).cexp.smul
      ((turnover.restrictScalars ℝ).contDiff.comp_contDiffAt (y, z) dv))

lemma row_cd {v : ℝ → Source m × State m} (dv : ContDiffAt ℝ n v y) :
    ContDiffAt ℝ n (fun t => row S i ν t (v t)) y := by
  simp_rw [row_eq]
  have dr : ContDiffAt ℝ n (fun t => S.p.Y-t) y :=
    contDiffAt_const.sub contDiffAt_id
  have dc := ((χ_inf (S := S) (i := !i)).of_le fin).comp_contDiffAt y dr
  exact ((contDiffAt_const.sub dc).smul dv.fst).sub
    (h.cross_cd (R_cd (h.opp.radial _) dr dv.snd))

lemma col_cd {v : ℝ × ℝ → State m × Gas m} (hz : 0 < z)
    (dv : ContDiffAt ℝ n v (y, z)) :
    ContDiffAt ℝ n (fun t : ℝ × ℝ => col S i ν t.1 t.2 (v t)) (y, z) := by
  simp_rw [col_eq]
  have dr : ContDiffAt ℝ n (fun t : ℝ × ℝ => S.p.Y-t.1) (y, z) := contDiffAt_const.sub contDiffAt_fst
  have hg := G_cd (x := (y, z)) (r := fun t => S.p.Y-t.1)
    (w := fun t => other S i t.1 t.2) (h.opp.radial _) dr (h.other_cd hz) (h.other_pos hz).ne' dv
  exact h.roll_cd hz hg

lemma row_cont : ContinuousAt (row S i ν (m := m)) y :=
  continuousAt_clm_apply.mpr fun _ => (h.row_cd (n := 0) contDiffAt_const).continuousAt

lemma col_cont (hz : 0 < z) :
    ContinuousAt (Function.uncurry (col S i ν (m := m))) (y, z) :=
  continuousAt_clm_apply.mpr fun _ => (h.col_cd (n := 0) hz contDiffAt_const).continuousAt

end Bridge

/-! ## Correction force -/

/-- Forcing for solver on side `i`, taking account of a clipped profile
from the opposite side. `T` here is the radial reading of the
target Ricci source on side `i`. -/
def correction (S : Box) (i : Bool) (ν : ℂ) (T : ℝ → Source m) (P : Profile m) :
    Force m :=
  (fun y => row S i ν y (T y, P.state (S.p.Y-y)),
   fun y z => col S i ν y z
    (P.state (S.p.Y-y), P.gas (S.p.Y-y) (other S i y z)))

namespace Correction

variable {T : ℝ → Source m}

lemma state :
    (correction S i ν T P).state y = row S i ν y (T y, P.state (S.p.Y-y)) := rfl

lemma gas :
    (correction S i ν T P).gas y z = col S i ν y z
      (P.state (S.p.Y-y), P.gas (S.p.Y-y) (other S i y z)) := rfl

lemma low (hy : y < lo S i) : (correction S i ν T P).IsAt y (T, 0) := by
  have h : hi S (!i) < S.p.Y-y := (y_lo S i) ▸ sub_lt_sub_left hy S.p.Y
  constructor
  · rw [state, row_eq, χ_hi h, R_out (fun t => h.not_ge t.2), map_zero,
      sub_zero, sub_zero, one_smul]
    rfl
  · intro z _
    rw [gas, col_eq, G_out (fun t => h.not_ge t.2), map_zero]; rfl

lemma high (hy : hi S i < y) : (correction S i ν T P).IsAt y 0 := by
  have h : S.p.Y-y < lo S (!i) := (y_hi S i) ▸ sub_lt_sub_left hy S.p.Y
  constructor
  · rw [state, row_eq, χ_lo h, R_out (fun t => h.not_ge t.1), map_zero,
      sub_self, zero_smul, sub_zero]
    rfl
  · intro z _
    rw [gas, col_eq, G_out (fun t => h.not_ge t.1), map_zero]; rfl

lemma bridge_band (h : Bridge S i y)
    (hp : Banded (S.q (!i) (S.p.Y-y)) (P.gas (S.p.Y-y))) :
    Banded (S.q i y) ((correction S i ν T P).gas y) := by
  intro z hz he
  have e : |Radial.energy (S.q (!i) (S.p.Y-y)) (other S i y z)| ∉ Ioo 1.6 1.9 := by
    rwa [h.energy_other hz, abs_neg]
  rw [gas, col_eq, hp _ (h.other_pos hz) e, G_zero h.H h.opp.upper (h.other_pos hz) e, map_zero]

lemma reg (H : S.Dry) (hy : y < stop S i) (dt : ContDiffAt ℝ n T y)
    (hp : ∀ s ∈ Ioo (start S (!i)) (stop S (!i)), P.RegAt (S.p.rad (!i)) n s) :
    (correction S i ν T P).RegAt (S.p.rad i) n y := by
  rcases lt_or_ge y (lo S i) with hl|hl
  · have g : (Fields.RegAt (m := m) (T, 0) (S.p.rad i) n y) :=
      ⟨dt, fun _ _ => contDiffAt_const, fun _ _ _ => rfl⟩
    exact g.congr ((gt_mem_nhds hl).mono fun _ h => low h)
  have hys : start S i < y := start_lo.trans_le hl
  have h := bridge H ⟨hys.le, hy.le⟩
  have g := hp (S.p.Y-y) (across ⟨hys, hy⟩)
  constructor
  · exact h.row_cd (dt.prodMk (g.state.comp y (f := fun y => S.p.Y-y)
      (contDiffAt_const.sub contDiffAt_id)))
  · intro z hz
    have dy : ContDiffAt ℝ n (fun t : ℝ × ℝ => S.p.Y-t.1) (y, z) :=
      contDiffAt_const.sub contDiffAt_fst
    exact h.col_cd hz ((g.state.comp (y, z) (f := fun t => S.p.Y-t.1) dy).prodMk
      ((g.gas _ (h.other_pos hz)).comp (y, z)
        (f := fun t : ℝ × ℝ => (S.p.Y-t.1, other S i t.1 t.2))
        (dy.prodMk (h.other_cd hz))))
  · exact bridge_band h g.band

/-! ## Estimate -/

lemma range_bound (H : S.Dry) (i : Bool) :
    ∃ a > 0, ∃ b, ∀ y ∈ Icc (start S i) (stop S i), ∀ z, 0 < z →
      |Radial.energy (S.q i y) z| ≤ 2 → z ∈ Icc a b := by
  have ne : (Icc (start S i) (stop S i)).Nonempty :=
    nonempty_Icc.mpr (start_lo.trans lo_stop).le
  have dq : ContinuousOn (S.q i) (Icc (start S i) (stop S i)) :=
    fun _ hy => ((bridge H hy).q_cd (n := 0)).continuousAt.continuousWithinAt
  obtain ⟨r, hr, lo⟩ := isCompact_Icc.exists_isMinOn ne dq
  obtain ⟨s, _, hi⟩ := isCompact_Icc.exists_isMaxOn ne dq
  have := (bridge H hr).qpos
  refine ⟨min 1 (S.q i r/3), by positivity, 5 + S.q i s,
    fun y hy z hz he => ⟨le_trans ?_ (z_lower hz he), (z_upper hz he).trans ?_⟩⟩
  · gcongr; exact (lo hy).trans (le_abs_self _)
  · gcongr; exact hi hy

/-- Estimate at a single radial point, assuming a bound over the strip
on the other side. -/
def Cost (S : Box) (i : Bool) (m : ℕ) (ν : ℂ) (K : ℝ) : Prop :=
  ∀ (T : ℝ → Source m) (P : Profile m) (D : ℝ),
    (∀ y ∈ Ioo (start S (!i)) (stop S (!i)),
      Banded (S.q (!i) y) (P.gas y) ∧ ‖P.state y‖ ≤ D ∧ ∀ z, 0 < z → ‖P.gas y z‖ ≤ D) →
    ∀ y, y < stop S i → ‖T y‖ ≤ D →
      ‖(correction S i ν T P).state y‖ ≤ K * D ∧
      ∀ z, 0 < z → ‖(correction S i ν T P).gas y z‖ ≤ K * D

theorem cost (H : S.Dry) (i : Bool) (m : ℕ) (ν : ℂ) :
    ∃ K ≥ 1, Cost S i m ν K := by
  obtain ⟨a, ha, b, bound⟩ := range_bound H i
  let I := Icc (start S i) (stop S i)
  have hr : ContinuousOn (row (m := m) S i ν) I :=
    fun _ hy => (bridge H hy).row_cont.continuousWithinAt
  have hc : ContinuousOn (Function.uncurry (col (m := m) S i ν)) (I ×ˢ Icc a b) :=
    fun _ ht => ((bridge H ht.1).col_cont (ha.trans_le ht.2.1)).continuousWithinAt
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hr
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  let K := max (max R C) 1
  have hk : 1 ≤ K := le_max_right ..
  refine ⟨K, hk, ?_⟩
  intro T P D hp y hy ht
  have hd := (norm_nonneg _).trans ht
  have hm := le_mul_of_one_le_left hd hk
  rcases lt_or_ge y (lo S i) with hl|hl
  · have eq := low (ν := ν) (T := T) (P := P) hl
    rw [eq.state]
    refine ⟨ht.trans hm, fun z hz => ?_⟩
    rw [eq.gas z hz]
    simpa using hd.trans hm
  have hy' := start_lo.trans_le hl
  have hyI : y ∈ I := ⟨hy'.le, hy.le⟩
  have h := bridge H hyI
  obtain ⟨band, hp₁, hp₂⟩ := hp _ (across ⟨hy', hy⟩)
  constructor
  · rw [state]
    have : R ≤ K := le_max_of_le_left (le_max_left ..)
    apply ContinuousLinearMap.le_of_opNorm_le_of_le _ ((hR _ hyI).trans this)
    exact (Prod.norm_def _).trans_le (max_le ht hp₁)
  intro z hz
  by_cases he : |Radial.energy (S.q i y) z| ∈ Ioo 1.6 1.9
  · rw [gas]
    have he' := bound y hyI z hz (he.2.le.trans (by norm_num))
    have : C ≤ K := le_max_of_le_left (le_max_right ..)
    apply ContinuousLinearMap.le_of_opNorm_le_of_le _ ((hC (y, z) ⟨hyI, he'⟩).trans this)
    exact (Prod.norm_def _).trans_le (max_le hp₁ (hp₂ _ (h.other_pos hz)))
  · rw [bridge_band h band z hz he, norm_zero]
    exact hd.trans hm

/-! ## Overlap transfer identities -/

lemma record_cross (h : Bridge S i y) {A : Fin 2 → Met} {v : Source m}
    (r : Records (S.panel (!i)) ν A (S.p.Y-y) v) :
    Records (S.panel i) ν A y (cross S i ν y v) := by
  have he := r.reframe (-(S.p.w i y)) (swapFrame (S.q i y))
    (fun s => h.H.atFrame_match (t := (s, y)) h.lower h.upper)
    (fun s => h.H.frame_match (t := (s, y)) h.lower h.upper)
    (h.H.regular_one h.upper)
  rw [Complex.ofReal_neg, neg_mul_neg, map_smul] at he
  exact he

lemma transfer_record (h : Bridge S i y) {A B : Fin 2 → Met} {v : Source m}
    (ra : Records (S.panel (!i)) ν A (S.p.Y-y) v)
    (rb : Records (S.panel (!i)) ν B (S.p.Y-y)
      (χ S (!i) (S.p.Y-y) • v + R S (!i) ν (S.p.Y-y) (P.state (S.p.Y-y)))) :
    Records (S.panel i) ν (A-B) y
      ((correction S i ν (rep (S.panel i) m A) P).state y) := by
  have a := record_cross h ra
  have b := record_cross h rb
  rw [map_add, map_smul] at b
  rw [state, row_eq, a.rep_eq, sub_smul, one_smul, sub_sub]
  exact a.sub b

lemma roll_out (v : Gas m) (s : ℝ) (g : SO) (j : Fin 2) :
    scale s * Vlasov.out ν s g j (roll S i ν y z v) =
      (z / other S i y z) *
        (scale (s-S.p.w i y) *
          Vlasov.out ν (s-S.p.w i y) (g * SO.phase Real.pi) j v) := by
  let d := S.p.w i y
  let w := z / other S i y z
  let c := v (g * SO.phase Real.pi)
  have e : Complex.exp (-ν * s) * (w * (Complex.exp ((ν+1)*d) * c)) =
      (w * Real.exp d) • (Complex.exp (-ν * (s-d : ℝ)) * c) := by
    rw [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_sub,
      mul_left_comm _ (w : ℂ), ← mul_assoc (Complex.exp _), ← Complex.exp_add,
      mul_assoc (w : ℂ), ← mul_assoc (Complex.exp d), ← Complex.exp_add]
    rw [show -ν*s + (ν+1)*d = d + -ν*(s-d) by ring]
  rw [Vlasov.out_eq, Vlasov.out_eq, pulse_part, pulse_part]
  rw [roll, _root_.smul_apply, _root_.smul_apply,
    Angular.smul_apply, Angular.smul_apply, turnover_apply]
  change scale s * part j (Complex.exp (-ν * s) * (w * (Complex.exp ((ν+1)*d) * c))) = _
  rw [e, map_smul, smul_eq_mul,
    show scale (s-d) = Real.exp d * scale s by
      rw [scale, scale, show -(s-d) = d + -s by ring, Real.exp_add]; ring]
  change _ = w * (Real.exp d * scale s * part j (Complex.exp (-ν * (s-d : ℝ)) * c))
  ring

lemma transfer_ticket (H : S.Valid) (h : Bridge S i y)
    {L : Fin 2 → V 4 → V 3 → ℝ}
    (hl : ∀ (s : ℝ) (g : SO) j z, 0 < z →
      let t := (s, S.p.Y-y)
      rate S (!i) t g z *
        L j ((S.panel (!i)).atFrame t g) (ticket S (!i) t g z) =
        scale s * Vlasov.out ν s g j (G S (!i) t.2 z (P.state t.2, P.gas t.2 z)))
    (s : ℝ) (g : SO) j (hz : 0 < z) :
    rate S i (s, y) g z * L j ((S.panel i).atFrame (s, y) g) (ticket S i (s, y) g z) =
      -(scale s * Vlasov.out ν s g j ((correction S i ν T P).gas y z)) := by
  obtain ⟨e, f, r⟩ := transition H (t := (s, y)) h.lower h.upper g hz
  rw [← e, ← f, r, neg_div, neg_mul, neg_mul, mul_assoc, gas, col_eq, roll_out]
  exact congrArg (fun r => -(z / other S i y z * r))
    (hl (s-S.p.w i y) (g * SO.phase Real.pi) j _ (h.other_pos hz))

end Correction
end

/-!
# Paired solver
-/

open Gate Solver Polaris

variable {m n : ℕ} {S : Box} {i : Bool} {ν : ℂ}
variable {T : Fin 2 → Met} {u : Fin 2 → Motion} {F : Force m} {P : Profile m}
variable {δ : ℝ}

/-- Radial solver annulus. -/
def ann (S : Box) (i : Bool) := Ioo (-4) (stop S i)

lemma bottom_c (H : S.Dry) : -4 < S.p.c i :=
  lt_trans (by norm_num) (collar_lt H)

lemma c_ann (H : S.Dry) : S.p.c i ∈ ann S i := ⟨bottom_c H, c_stop H i⟩

lemma collar_ann (H : S.Dry) : Ioo (-4) (-3.9) ⊆ ann S i :=
  Ioo_subset_Ioo_right ((collar_lt H).trans (c_stop H i)).le

/-- Problem for the single-panel solver, including the target and preliminary
physical perturbation. -/
structure Booked (S : Box) (i : Bool) (ν : ℂ) (n : ℕ) (δ : ℝ)
    (T : Fin 2 → Met) (u : Fin 2 → Motion) (F : Force m) : Prop
    extends Base S i ν n T u F (ann S i) where
  input : Input (S.p.rad i) (S.p.c i) n (stop S i) δ F
  quiet : ∀ y ∈ Ioo (-4) (-3.9), F.state y = 0

/-- Solution with propagation and central matching. -/
structure RunOK (S : Box) (i : Bool) (ν : ℂ) (n : ℕ)
    (T : Fin 2 → Met) (u : Fin 2 → Motion) (F : Force m) (P : Profile m) : Prop
    extends Anchored S i ν n T u F (ann S i) P where
  fits : Fits ν P

def Started (ν : ℂ) (P : Profile m) : Prop :=
  ∃ M, FlatPatch ν M ∧ P.Starts (M (-4))

abbrev Fades (S : Box) (i : Bool) {E : Type} [Zero E] (P : Fields E m) :=
  ∀ᶠ y in 𝓝[<] (stop S i), P.IsAt y 0

/-! ## Backward solver -/

namespace Booked

variable (h : Booked S i ν n δ T u F)
include h

lemma run [CurvatureAPI]
    (hp : Through (S.p.rad i) (S.p.c i) ν n (stop S i) F P) (st : Started ν P) :
    RunOK S i ν n T u F P := by
  obtain ⟨M, flat, st⟩ := st
  have pilot : Pilot S i ν n T u F (ann S i) P :=
    ⟨h.toBase, isOpen_Ioo, isPreconnected_Ioo, hp.reduced, fun _ => hp.sealed⟩
  obtain ⟨f, a⟩ := pilot.collar (collar_ann h.valid.toDry) flat st h.quiet
  exact ⟨a, f⟩

variable {N : State m} {r : BandData m}

lemma left [CurvatureAPI]
    (p : Left (S.p.rad i) (S.p.c i) ν n F P N r) (st : Started ν P) :
    Anchored S i ν n T u F (Ioo (-4) (S.p.c i)) P := by
  obtain ⟨M, flat, st⟩ := st
  have pilot : Pilot S i ν n T u F (Ioo (-4) (S.p.c i)) P :=
    ⟨h.mono (Ioo_subset_Ioo_right (c_stop h.valid.toDry i).le),
      isOpen_Ioo, isPreconnected_Ioo, p.reduced, fun he => he.2.false.elim⟩
  exact (pilot.collar (Ioo_subset_Ioo_right (collar_lt h.valid.toDry).le) flat st h.quiet).2

lemma right (endF : Fades S i F)
    (p : Right (S.p.rad i) (S.p.c i) ν n (stop S i) F P N r) (endP : Fades S i P) :
    Anchored S i ν n T u F (Ioo (S.p.c i) (stop S i)) P := by
  refine ⟨⟨h.mono (Ioo_subset_Ioo_left (bottom_c h.valid.toDry).le),
    isOpen_Ioo, isPreconnected_Ioo, p.reduced, fun he => he.1.false.elim⟩, ?_⟩
  have inside := Ioo_mem_nhdsLT (c_stop h.valid.toDry i)
  obtain ⟨z, hz, hP⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp endP
  obtain ⟨y, ⟨hF, hy⟩, hy'⟩ := ((endF.and (eventually_mem_set.mpr inside)).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT hz))).exists
  exact ⟨y, hy, hy.1.ne', (fullAt_zero _ _ _).congr
    (mem_of_superset (isOpen_Ioo.mem_nhds hy') hP) hF⟩

/-- Hit specified metric and transverse-gas horizon data on the primary.
This uses a particular solution (the one with no central data) and
the spectral test. -/
lemma hit {test : Pair.Test} (sound : Sound test) (hr : 0 ≤ ν.re)
    (pass : test (S.p.half i) m ν) (sm : S.p.Small i (n+2))
    (p : Left (S.p.rad i) (S.p.c i) ν n F P N r)
    (dr : ContDiff ℝ n r)
    (st : P.Starts 0)
    (v : Polar m) {b : BandData m} (db : ContDiff ℝ n b) :
    ∃ Q M, Left (S.p.rad i) (S.p.c i) ν n F Q M b ∧ M.1 = v ∧ Started ν Q := by
  have one : 1 ≤ n := le_trans (by decide) h.order
  obtain ⟨seed, se, go⟩ := sound m
  have d : ContDiff ℝ n (fun x => (b - r) x) := by
    simp only [Packet.sub_apply]
    exact db.sub dr
  obtain ⟨V, Q, M, inb, tr, e⟩ :=
    go S.p h.valid.pair i ν hr pass n h.order sm (v-N.1) (b-r) d
  obtain ⟨L, flat, l⟩ := se.solves ν hr V
  refine ⟨Q+P, M+N, ⟨?_, ?_⟩, by rw [Prod.fst_add, e, sub_add_cancel], L, flat, ?_⟩
  · intro y hy
    simpa only [zero_add] using (inb.2 _ hy).add h.valid.pair
      (hy.2.trans (h.valid.c_lt_top _)) (p.reduced _ hy) one
  · have ev := eventually_mem_set.mpr
      (Ioo_mem_nhdsLT (bottom_c (i := i) h.valid.toDry))
    simpa only [sub_add_cancel] using tr.add h.valid.pair nhdsWithin_le_nhds p.trace
      (ev.mono fun _ hy => (inb.2 _ hy).reg)
      (ev.mono fun _ hy => (p.reduced _ hy).reg) one
  · rw [l]
    simpa only [add_zero] using inb.1.add st

variable {d : Drum m} {A : ℝ}
variable [CurvatureAPI] [EAlg.GeometryAPI]

theorem back {test : Pair.Test} (sound : Sound test) (hr : 0 ≤ ν.re)
    (pass : test (S.p.half i) m ν) (sm : S.p.Small i (n+2))
    (solve : Solver (S.p.rad i) (S.p.c i) ν n (stop S i) δ d A)
    (endF : Fades S i F) :
    ∃ P, RunOK S i ν n T u F P ∧ Fades S i P ∧
      (∀ v D, d.Trial (S.p.c i) (S.p.c i + δ) F.state v D →
        Bound (S.p.c i) (stop S i) δ F D →
        ‖Drum.observe (P.state (S.p.c i)) - Drum.strike v‖ ≤ A * D) := by
  obtain ⟨Q, N, b, q, db, endQ, est⟩ := solve.backRight F h.input endF
  obtain ⟨_, _, _, p₀, dr, st₀⟩ := solve.particular F h.input
  obtain ⟨P, M, p, e, st⟩ :=
    h.hit sound hr pass sm p₀ dr (Profile.starts_zero st₀) N.1 db
  have lo := bottom_c (i := i) h.valid.toDry
  have hi := c_stop h.valid.toDry i
  have ew : M.2.1 = N.2.1 := by
    refine w_match h.valid.pair hr (h.input.reg _ ⟨lo, hi⟩).state.continuousAt
      p.trace q.trace ?_ ?_ e
    · filter_upwards [Ioo_mem_nhdsLT lo] with y hy using (h.left p st).full hy hy.2.ne
    · filter_upwards [Ioo_mem_nhdsGT hi] with y hy using (h.right endF q endQ).full hy hy.1.ne'
  obtain ⟨R, th, val, eP, eQ⟩ := solve.upgrade h.input p q e ew
  refine ⟨R, h.run th ?_, ?_, by rw [val]; exact est⟩
  · obtain ⟨M₀, flat, start⟩ := st
    refine ⟨M₀, flat, Tendsto.congr' ?_ start⟩
    filter_upwards [Ioo_mem_nhdsGT lo] with y hy using (eP y hy).state.symm
  · filter_upwards [Ioo_mem_nhdsLT hi, endQ] with y hy ey using (eQ y hy).trans ey

end Booked

/-! ## Solver input on both sides -/

def direct (S : Box) (i : Bool) (m : ℕ) (T : Fin 2 → Met) : Force m :=
  (rep (S.panel i) m T, 0)

/-- Background and source for both sides. -/
structure Request (S : Box) (m : ℕ) (ν : ℂ) (n : ℕ) (δ : ℝ)
    (T : Fin 2 → Met) : Prop where
  high : S.High (n+2)
  order : 6 ≤ n
  src : WaveSource n m ν (background S).g T
  clear : Clear S T
  size : δ ∈ Ioo 0 0.1

variable {y : ℝ}

namespace Request

variable (h : Request S m ν n δ T)
include h

lemma valid : S.Valid := h.high.toValid
lemma dry : S.Dry := h.valid.toDry

lemma center (i) : S.p.c i ∈ ann S i := c_ann h.dry

lemma strip (i) : Ioo (start S i) (stop S i) ⊆ ann S i :=
  Ioo_subset_Ioo_left ((h.center i).1.trans (c_start h.dry i)).le

lemma gap (i) : S.p.c i + δ < start S i :=
  lt_trans (by gcongr; exact h.size.2) (start_gap h.dry i)

lemma loc (hy : y ∈ ann S i) : y < S.top i :=
  hy.2.trans (stop_top h.dry i)

lemma record (hy : y ∈ ann S i) :
    Records (S.panel i) ν T y (rep (S.panel i) m T y) :=
  h.src.rep_records h.dry (h.loc hy)

lemma cd (hy : y ∈ ann S i) :
    ContDiffAt ℝ n (rep (S.panel i) m T) y :=
  h.src.rep_cd h.dry (h.loc hy)

lemma book
    (reg : ∀ j, ∀ x ∈ S.Domain i (ann S i), (u j).Reg 5 x)
    (sync : ∀ y ∈ ann S i, Sync S i ν T u F y)
    (regF : ∀ y ∈ ann S i, F.RegAt (S.p.rad i) n y)
    (low : ∀ y, y < lo S i → F.IsAt y (direct S i m T)) :
    Booked S i ν n δ T u F := by
  have quiet (y) (hy : y < -3.9) : F.IsAt y 0 := by
    refine (low y (hy.trans ((collar_lt h.dry).trans (c_lo h.dry i)))).trans
      ⟨?_, fun _ _ => rfl⟩
    exact rep_zero (fun g j => h.clear i _ ((h.valid.atFrame_core ..).mpr hy) j)
  exact {
    valid := h.valid
    order := h.order
    loc := fun _ => h.loc
    small := fun _ => (h.high.small i).mono (by omega)
    cd := (h.src.of_le (le_trans (by decide : 1 ≤ 6) h.order)).cd
    conserved := h.src.conserved
    reg := reg
    sync := sync
    input :=
      ⟨regF, (gt_mem_nhds (by norm_num : (-4 : ℝ) < -3.9) |>.mono quiet).filter_mono
        nhdsWithin_le_nhds, fun y hy => (low y (hy.2.trans_lt ((h.gap i).trans start_lo))).gas⟩
    quiet := fun y hy => (quiet y hy.2).state }

lemma book_direct (i) : Booked S i ν n δ T 0 (direct S i m T) :=
  h.book (fun _ _ _ => .zero ..)
    (fun _ hy => Sync.at_zero (h.record hy) (fun _ _ _ => .rfl) (fun _ _ => rfl))
    (fun _ hy => ⟨h.cd hy, fun _ _ => contDiffAt_const, fun _ _ _ => rfl⟩)
    (fun _ _ => ⟨rfl, fun _ _ => rfl⟩)

end Request

/-- First solution on side `i`, packed after clipping near the far end. -/
structure Leg (S : Box) (i : Bool) (ν : ℂ) (n : ℕ) (δ : ℝ)
    (T : Fin 2 → Met) (P : Profile m) (u : Fin 2 → Motion) : Prop where
  req : Request S m ν n δ T
  run : RunOK S i ν n T 0 (direct S i m T) P
  packet : Pack S i (stop S i) (hi S i) ν (clip S i P) (n-1) u

def mark (S : Box) (i : Bool) (P : Profile m) : Drum.Strike m :=
  Drum.observe (P.state (S.p.c i))

def Close (S : Box) (i : Bool) (P : Profile m)
    (v : Bool → Drum.Reg m) (D : ℝ) : Prop :=
  ‖mark S i P - Drum.strike (v i)‖ ≤ D

variable {e : Bool}
variable {d : Bool → Drum m} {A : Bool → ℝ}

/-- Consequences of the trial for the direct solution. -/
def Watched (S : Box) (e : Bool) (δ : ℝ) (d : Bool → Drum m) (K : ℝ)
    (T : Fin 2 → Met) (P : Profile m) : Prop :=
  ∀ v D, Trial S e δ d T v D →
    Close S (!e) P v (K*D) ∧ Bound (S.p.c (!e)) (stop S (!e)) δ P (K*D)

def Ready (S : Box) (ν : ℂ) (n : ℕ) (δ : ℝ)
    (d : Bool → Drum m) (A : Bool → ℝ) : Prop :=
  ∀ i, Solver (S.p.rad i) (S.p.c i) ν n (stop S i) δ (d i) (A i)

variable {test : Pair.Test}

theorem Request.forward [CurvatureAPI] (h : Request S m ν n δ T)
    (solve : Ready S ν n δ d A) (sound : Sound test) (hr : 0 ≤ ν.re) (e : Bool) :
    ∃ P u, Leg S (!e) ν n δ T P u ∧ Watched S e δ d (A (!e)) T P := by
  let i := !e
  have b := h.book_direct i
  obtain ⟨P, through, start, est⟩ := (solve i).forward _ b.input
  have run := b.run through (by
    obtain ⟨seed, se, _⟩ := sound m
    obtain ⟨M, f, e⟩ := se.solves ν hr 0
    refine ⟨M, f, ?_⟩
    rw [e, map_zero]
    exact Profile.starts_zero start)
  have lt := (collar_lt h.dry).trans (c_lo h.dry i)
  have fit : Fits ν (clip S i P) := by
    obtain ⟨M, f, h⟩ := run.fits
    exact ⟨M, f, fun y hy => (clip_low (hy.2.trans lt)).trans (h y hy)⟩
  obtain ⟨u, pkt⟩ := pack (k := n-1) h.valid fit (lt.trans lo_hi).le hi_stop
    (fun _ hy => (run.on hy).clip) (fun _ hy => clip_high hy.1)
    (by have := h.order; omega)
  refine ⟨P, u, ⟨h, run, pkt⟩, ?_⟩
  intro v D tr
  refine est tr.quiet _ _ (tr.left i) (tr.right i) ⟨tr.bound i, fun _ _ _ _ => ?_⟩
  change ‖(0 : Gas m)‖ ≤ D
  rw [norm_zero]
  exact (tr.left i).nonneg

/-! ## Forcing the other solver -/

variable {x : V 4} {z : ℝ}

lemma Pack.ann_eq (pk : Pack S i (stop S i) z ν P n u)
    (H : S.Dry) (hx : x ∈ S.Domain i (Flux.ann S i)) (j) :
    u j =ᶠ[𝓝 x] decode S i ν P j :=
  Eventually.mono ((H.isOpen_domain i isOpen_Ioo).mem_nhds hx) (fun _ hy => pk.ann _ hy j)

lemma Pack.outer_zero (pk : Pack S i (stop S i) z ν P n u)
    (hx : x ∈ S.Core (!i) (S.p.Y-z)) (j) :
    u j =ᶠ[𝓝 x] 0 :=
  Eventually.mono ((S.isOpen_core _ _).mem_nhds hx) (fun _ hy => pk.outer _ hy j)

def returnForce (S : Box) (e : Bool) (ν : ℂ) (T : Fin 2 → Met) (P : Profile m) : Force m :=
  correction S e ν (rep (S.panel e) m T) P

lemma returnFades : Fades S i (returnForce S i ν T P) :=
  (eventually_mem_set.mpr (Ioo_mem_nhdsLT hi_stop)).mono fun _ hy => Correction.high hy.1

namespace Leg

section
open Clip

variable (h : Leg S i ν n δ T P u)
include h

lemma diff (hy : y ∈ ann S i) : DifferentiableAt ℝ P.state y :=
  (h.run.on hy).reg.state.differentiableAt (h.run.on hy).nonzero

lemma du_clip (hy : y ∈ ann S i) (ne : y ≠ S.p.c i) :
    (deriv (clip S i P).state y).1 = du ((S.p.rad i).l y) ((clip S i P).state y) :=
  Clip.du_clip (h.diff hy) _ (h.run.evo hy ne).du

lemma record_clip [CurvatureAPI] [EAlg.GeometryAPI] (hy : y ∈ ann S i)
    (ne : y ≠ S.p.c i) :
    Records (S.panel i) ν (ein S u) y
      (χ S i y • rep (S.panel i) m T y + R S i ν y (P.state y)) := by
  have he := eventually_mem_set.mpr (h.run.op.mem_nhds hy)
  have r := records_decode ν h.run.four ne (he.mono fun _ hy => (h.run.on hy).clip)
    ((he.and (eventually_ne_nhds ne)).mono fun _ hy => h.du_clip hy.1 hy.2)
  rw [curvature_clip (h.diff hy) (h.run.evo hy ne).du, h.run.full hy ne,
    clip_metric, clip_gas, stress_smul, total, smul_add,
    add_assoc, add_sub_cancel_left] at r
  exact r.congr fun _ g j =>
    Motion.dE_congr .rfl (h.packet.ann_eq h.req.dry (dom_frame hy g) j).symm

lemma ticket_clip (hy : y ∈ ann S i) (ne : y ≠ S.p.c i) (s : ℝ) (g j) (hz : 0 < z) :
    rate S i (s, y) g z * (background S).dL (u j)
      ((S.panel i).atFrame (s, y) g) (ticket S i (s, y) g z) =
        scale s * Vlasov.out ν s g j (G S i y z (P.state y, P.gas y z)) := by
  have d := ((h.run.on hy).reg.gas z hz).differentiableAt (h.run.on hy).nonzero
  rw [Motion.dL_congr .rfl (h.packet.ann_eq h.req.dry (dom_frame hy g) j),
    (h.run.on hy).clip.transport ν h.run.four hz (h.du_clip hy ne),
    vlasov_clip d, (h.run.evo hy ne).gas z hz]
  rw [show (direct S i m T).gas y z = 0 from rfl, smul_zero, zero_add]

lemma order : 5 ≤ n-1 := by have := h.req.order; omega

end

variable (h : Leg S (!e) ν n δ T P u)
include h

lemma zero (hx : x ∈ S.Core e (lo S e)) (j) : u j =ᶠ[𝓝 x] 0 :=
  h.packet.outer_zero (by rw [y_hi, Bool.not_not]; exact hx) j

lemma book [CurvatureAPI] [EAlg.GeometryAPI] :
    Booked S e ν n δ T u (returnForce S e ν T P) := by
  refine h.req.book (fun j _ hx => (h.packet.reg _ (dom_ne hx) j).of_le h.order)
    ?_ ?_ (fun _ => Correction.low)
  · intro y hy
    rcases lt_or_ge y (lo S e) with low|high
    · have he : (returnForce S e ν T P).IsAt y (direct S e m T) := Correction.low low
      exact Sync.at_zero (by rw [he.state]; exact h.req.record hy)
        (fun s g => h.zero ((h.req.valid.atFrame_core ..).mpr low)) he.gas
    have ys : start S e < y := start_lo.trans_le high
    have b := bridge h.req.dry ⟨ys.le, hy.2.le⟩
    have ys' := across ⟨ys, hy.2⟩
    have hy' := h.req.strip _ ys'
    have ne := ((c_start h.req.dry _).trans ys'.1).ne'
    exact
      { state := Correction.transfer_record b (h.req.record hy') (h.record_clip hy' ne)
        gas := fun s g j _ => Correction.transfer_ticket h.req.valid b
          (L := fun j => (background S).dL (u j)) (fun _ _ _ _ => h.ticket_clip hy' ne _ _ _) s g j }
  · intro y hy
    exact Correction.reg h.req.dry hy.2 (h.req.cd hy)
      (fun _ hs => (h.run.on (h.req.strip _ hs)).reg)

end Leg

/-! ## Global fields -/

lemma Pack.inner_clear (pk : Pack S i (stop S i) z ν P n u) (hc : Clear S T)
    (hx : x ∈ S.Core i (-3.9)) (j) :
    (background S).SolvesAt n (u j) (T j) x :=
  { pk.inner x hx j with E := (pk.inner x hx j).E.trans (hc i x hx j).symm }

lemma Leg.solves [CurvatureAPI] [EAlg.GeometryAPI]
    (h : Leg S i ν n δ T P u)
    (hx : x ∈ S.Core i (lo S i)) (j) :
    (background S).SolvesAt 5 (u j) (T j) x := by
  have q (x) (ha : x ∈ S.Domain i (Ioo (-4) (lo S i))) : x ∈ S.Domain i (ann S i) := by
    obtain ⟨t, hy, g, rfl⟩ := ha
    exact ⟨t, ⟨hy.1, hy.2.trans lo_stop⟩, g, rfl⟩
  rcases split h.req.dry hx (by norm_num : (-4:ℝ) < -3.9) with hc|ha
  · exact (h.packet.inner_clear h.req.clear hc j).of_le h.order
  · refine (h.run.solves (q _ ha) j).congr .rfl ?_
    rw [Pi.zero_apply, zero_add]
    filter_upwards [(h.req.valid.isOpen_domain i isOpen_Ioo).mem_nhds ha] with x hx
    rw [h.packet.ann x (q _ hx) j]
    obtain ⟨t, hy, g, rfl⟩ := hx
    exact (decode_congr ν h.req.valid (hy.2.trans (lo_stop.trans (stop_top h.req.dry i)))
      (clip_low hy.2) j g).symm

variable {w : Fin 2 → Motion} {Q : Profile m}

lemma splice [CurvatureAPI] [EAlg.GeometryAPI]
    (h : Leg S (!e) ν n δ T P u)
    (r : RunOK S e ν n T u F Q)
    (pk : Pack S e (stop S e) z ν Q (n-1) w)
    (hz : z ∈ Ico (hi S e) (stop S e)) (hx : x ≠ 0) (j) :
    (background S).SolvesAt 5 (u j + w j) (T j) x := by
  rcases two_cover h.req.dry e hx hz.2 with ha|ho
  · rcases split h.req.dry ha (by norm_num : (-4:ℝ) < -3.9) with hc|ha
    · refine ((pk.inner_clear h.req.clear hc j).of_le h.order).congr .rfl ?_
      have lt := (collar_lt h.req.dry).trans (c_lo h.req.dry e)
      filter_upwards [h.zero (h.req.valid.core_mono _ lt.le hc) j] with y hy
      rw [Pi.add_apply, hy, Pi.zero_apply, zero_add]
    · exact (r.solves ha j).congr .rfl (.add .rfl (pk.ann_eq h.req.dry ha j).symm)
  · have le : S.p.Y-z ≤ lo S (!e) := by rw [← y_hi]; exact sub_le_sub_left hz.1 _
    refine (h.solves (h.req.valid.core_mono _ le ho) j).congr .rfl ?_
    filter_upwards [pk.outer_zero ho j] with y hy
    rw [Pi.add_apply, hy, Pi.zero_apply, add_zero]

lemma RunOK.read (h : RunOK S i ν n T u F P) (hc : S.p.c i ∈ ann S i)
    (eq : ∀ᶠ y in 𝓝 (S.p.c i), y ∈ ann S i → ∀ s g j,
      let x := (S.panel i).atFrame (s, y) g
      w j x = decode S i ν P j x) :
    Read S ν w i (mark S i P) := by
  have nh := h.op.mem_nhds hc
  refine ⟨fun y => (P.state y).1, rfl, ?_, ?_⟩
  · have cp := (h.on hc).reg.state
    have one : 1 ≤ (n : ℕ∞ω) := by exact_mod_cast (le_trans (by decide : 1 ≤ 4) h.four)
    have cd : ContinuousAt (deriv P.state) (S.p.c i) :=
      (cp.derivWithin (m := 0) (by rwa [zero_add])).continuousAt
    have d : HasDerivAt (fun y => (P.state y).1.1) ((deriv P.state (S.p.c i)).1.1) (S.p.c i) :=
      (cp.differentiableAt (h.on hc).nonzero).hasDerivAt.fst.fst
    refine d.congr_deriv (tendsto_nhds_unique_of_eventuallyEq
      (cd.fst.fst.tendsto.mono_left (show 𝓝[≠] (S.p.c i) ≤ _ from nhdsWithin_le_nhds))
      (cp.continuousAt.snd.fst.tendsto.mono_left nhdsWithin_le_nhds) ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds nh, self_mem_nhdsWithin] with y hy ne
    have := congrArg Prod.fst (h.evo hy ne).du
    exact this
  · filter_upwards [eq, nh] with y ey hy s g j
    rw [Panel.read, Motion.g, ey hy]
    exact On.metric ν (t := (s, y)) (h.on hy) g j

theorem splice_solution [CurvatureAPI] [EAlg.GeometryAPI]
    (h : Leg S (!e) ν n δ T P u)
    (r : RunOK S e ν n T u F Q) (fade : Fades S e Q) :
    ∃ v, WaveSolution (n-1) ν (background S) T v ∧
      Read S ν v (!e) (mark S (!e) P) ∧ Read S ν v e (mark S e Q) := by
  obtain ⟨a, ha, zero⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp fade
  let z := max a (hi S e)
  have hz : z ∈ Ico (hi S e) (stop S e) := ⟨le_max_right .., max_lt ha hi_stop⟩
  have lo := (collar_lt h.req.dry).trans ((c_lo h.req.dry e).trans lo_hi)
  obtain ⟨w, pkt⟩ := pack (k := n-1) r.valid r.fits (lo.le.trans hz.1) hz.2
    (fun _ => r.on) (fun _ hy => zero ⟨(le_max_left ..).trans_lt hy.1, hy.2⟩)
    (by have := r.order; omega)
  refine ⟨u+w, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j x hx
    exact { splice h r pkt hz hx j with
      toReg := (h.packet.reg x hx j).add (pkt.reg x hx j) }
  · exact fun x hx => (h.packet.wave x hx).add (pkt.wave x hx)
  · refine h.run.read (h.req.center _) ?_
    have lt : S.p.c (!e) < S.p.Y - z := (c_start h.req.dry _).trans (by
      rw [← y_stop]; exact sub_lt_sub_left hz.2 _)
    filter_upwards [gt_mem_nhds lt, gt_mem_nhds (c_lo h.req.dry (!e))] with y ly cy hy s g j
    dsimp only
    rw [Pi.add_apply, Pi.add_apply, pkt.outer _ ((r.valid.atFrame_core ..).mpr ly), add_zero,
      h.packet.ann _ (dom_frame hy g)]
    exact decode_congr ν r.valid (h.run.loc hy) (clip_low cy) j g
  · refine r.read (h.req.center _) ?_
    filter_upwards [gt_mem_nhds (c_lo h.req.dry e)] with y cy hy s g j
    dsimp only
    rw [Pi.add_apply, Pi.add_apply,
      (h.zero ((r.valid.atFrame_core ..).mpr cy) j).eq_of_nhds, Pi.zero_apply,
      zero_add, pkt.ann _ (dom_frame hy g)]

/-! ## Gate estimate and conclusion -/

/-- The constant used to scale the control bound in the return solver. -/
def scaleBack (K a : ℝ) := K * max a 1

lemma transfer_bound {K D a : ℝ} {v : Bool → Drum.Reg m}
    (cost : Correction.Cost S e m ν K)
    (h : Leg S (!e) ν n δ T P u)
    (tr : Trial S e δ d T v D)
    (bound : Bound (S.p.c (!e)) (stop S (!e)) δ P (a * D)) :
    Bound (S.p.c e) (stop S e) δ (returnForce S e ν T P)
      (scaleBack K a * D) := by
  have hd := (tr.left e).nonneg
  have le := le_mul_of_one_le_left hd (le_max_right a 1)
  have le' := mul_le_mul_of_nonneg_right (le_max_left a 1) hd
  rw [scaleBack, mul_assoc]
  have out := cost (rep (S.panel e) m T) P (max a 1 * D) (by
    intro y hy
    have hmean : y ∈ Ico (S.p.c (!e) + δ) (stop S (!e)) :=
      ⟨((h.req.gap _).trans hy.1).le, hy.2⟩
    exact ⟨(h.run.on (h.req.strip _ hy)).reg.band, (bound.state y hmean).trans le',
      fun z hz => (bound.gas y hmean z hz).trans le'⟩)
  exact ⟨fun y hy => (out y hy.2 ((tr.bound _ _ hy).trans le)).1,
    fun y hy => (out y hy.2 ((tr.bound _ _ hy).trans le)).2⟩

lemma transfer_trial {K D : ℝ} {v : Bool → Drum.Reg m}
    (h : Request S m ν n δ T) (hk : 1 ≤ K)
    (tr : Trial S e δ d T v D) (a : ℝ) :
    (d e).Trial (S.p.c e) (S.p.c e + δ) (returnForce S e ν T P).state
      (v e) (scaleBack K a * D) := by
  have le : D ≤ scaleBack K a * D :=
    le_mul_of_one_le_left (tr.right e).nonneg (one_le_mul_of_one_le_of_one_le hk (le_max_right ..))
  refine ((tr.right e).mono le).congr ?_
  rw [uIcc_of_le (le_add_of_nonneg_right h.size.1.le)]
  intro y hy
  exact (Correction.low (hy.2.trans_lt ((h.gap e).trans start_lo))).state

variable [CurvatureAPI] [EAlg.GeometryAPI]

/-- Construction once the two solvers are ready at common width. All
constants here fixed before the choice of forcing or trials. -/
theorem gate {k : ℕ} (solve : Ready S ν (k+90) δ d A)
    (H : S.High (k+100)) (hd : δ ∈ Ioo 0 0.1)
    (sound : Sound test) (hr : 0 ≤ ν.re)
    (pass : test (S.p.half e) m ν) :
    ∃ C, Gate S k ν e δ d C := by
  obtain ⟨K, hk, cost⟩ := Correction.cost H.toDry e m ν
  let a := A (!e)
  let b := A e * scaleBack K a
  refine ⟨max a b, fun i => (solve i).good, (solve _).pos.trans_le (le_max_left ..), ?_⟩
  intro T src clear
  have h : Request S m ν (k+90) δ T :=
    ⟨H.of_le (by omega) (by omega), by omega, src.of_le (by omega), clear, hd⟩
  obtain ⟨P, u, leg, est⟩ := h.forward solve sound hr e
  obtain ⟨Q, r, fade, est'⟩ := leg.book.back sound hr pass (h.high.small e) (solve e) returnFades
  obtain ⟨w, ws, v, v'⟩ := splice_solution leg r fade
  refine ⟨w, ws.of_le (by omega),
    (fun i => if i = e then mark S e Q else mark S (!e) P), ?_, ?_⟩
  · intro i
    beta_reduce
    split
    · next eq => rw [eq]; exact v'
    · next ne =>
      rw [show i = !e from Bool.eq_not_of_ne ne]
      exact v
  · intro f D tr i
    have nn := (tr.left e).nonneg
    obtain ⟨hP, bound⟩ := est f D tr
    have hQ := est' _ _ (transfer_trial h hk tr a) (transfer_bound cost leg tr bound)
    rw [← mul_assoc] at hQ
    beta_reduce
    split
    · next eq =>
      rw [eq]
      exact hQ.trans (mul_le_mul_of_nonneg_right (le_max_right ..) nn)
    · next ne =>
      rw [show i = !e from Bool.eq_not_of_ne ne]
      exact le_trans hP (mul_le_mul_of_nonneg_right (le_max_left ..) nn)

public theorem makeFluxAPI [SolverAPI] : FluxAPI where
  gate := by
    intro test sound S k H ν hr e m pass
    have ready := eventually_all.mpr fun i =>
      SolverAPI.solver H.pair i ν hr m (k+90) (by omega)
        ((H.small i).mono (by omega)) (stop S i) (c_stop H.toDry i) (stop_top H.toDry i)
    filter_upwards [ready, Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 0.1)] with δ hd hs
    choose d A ok using hd
    exact ⟨d, gate ok H hs sound hr pass⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Spec.Flux.makeFluxAPI
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Spec.Flux.makeCompatibility

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Flux
