module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Trace

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APICoreCompact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APICoreKernel

/-!
# Full momentum and complex generators

Real geometry of the sheets for comparing quartics, using complex
spinor coordinates (unlike the earlier emphasis on tangential momentum).

* Leg bracket, transverse and good loci.
* The full momentum map is a submersion on noncollinear pairs.
* Complex GL₂ action on spinors; differential action on spinors
  and momenta. We also allow independent phases on each leg.
* Combining the Ward identities of Kernel: complex Ward identity
  for the radial moment in absence of higher moments.
* Unitary mixing. On the full conservation sheet and the good
  locus, there is a unique unitary matrix taking output to input
  spinors. Reduction to a real rotation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Matrix Function Filter MeasureTheory
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexConjugate Real
open scoped FastInstances FastInstances.Elementwise CartVolume

sb_fix_matrix

open scoped RealArith

open Spin

/-! ## Leg brackets -/

theorem bil_bracket : Bil bracket := bil_wedge.pre lin_asSpin lin_asSpin

section

variable (a b : V 4) (u v : ℝ)

theorem bracket_comm : bracket a b = -bracket b a := wedge_comm ..

@[simp] theorem bracket_self : bracket a a = 0 := wedge_self _

theorem wedge_smul {R : Type*} [CommRing R] (r s : R) (x y : Fin 2 → R) :
    wedge (r • x) (s • y) = r * s * wedge x y := by
  simp only [wedge, Pi.smul_apply, smul_eq_mul]; ring

theorem bracket_phase :
    bracket (phase u a) (phase v b) = cis (u+v) * bracket a b := by
  unfold bracket
  rw [asSpin_phase_cis, asSpin_phase_cis, wedge_smul, cis_add]

theorem bracket_smul :
    bracket (u • a) (u • b) = u^2 • bracket a b := by
  rw [bil_bracket.smul_left, bil_bracket.smul_right, smul_smul, sq]

theorem bracket_flip :
    bracket (mirror true a) (mirror true b) = conj (bracket a b) := by
  simp [bracket, mirror_true, asSpin_flip, wedge]

end

section

variable {a b : V 4} {X : Quad} {r : ℝ}

@[symm] theorem Transverse.symm (h : Transverse a b) : Transverse b a where
  rad_ne := h.rad_ne.symm
  bracket_ne s t := by rw [bracket_comm]; exact neg_ne_zero.mpr (h.bracket_ne t s)

theorem Transverse.phase (h : Transverse a b) (u v : ℝ) :
    Transverse (phase u a) (phase v b) where
  rad_ne := by rw [rad_phase, rad_phase]; exact h.rad_ne
  bracket_ne s t := by
    rw [mirror_phase, mirror_phase, bracket_phase]
    exact mul_ne_zero (cis_ne_zero _) (h.bracket_ne s t)

theorem Transverse.smul (h : Transverse a b) (hr : r ≠ 0) :
    Transverse (r • a) (r • b) where
  rad_ne := by
    rw [qua_rad.smul, qua_rad.smul, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul]
    exact (mul_right_injective₀ (abs_ne_zero.mpr (pow_ne_zero _ hr))).ne h.rad_ne
  bracket_ne s t := by
    rw [mirror_smul, mirror_smul, bracket_smul]
    exact smul_ne_zero (pow_ne_zero _ hr) (h.bracket_ne s t)

theorem Good.phase (h : Good X) {Y : Quad}
    (he : ∀ i, ∃ u, leg i Y = phase u (leg i X)) : Good Y where
  rad_ne i := by
    rw [(he i).choose_spec, rad_phase]; exact h.rad_ne i
  transverse := by
    intro i j hij
    rw [(he i).choose_spec, (he j).choose_spec]
    exact (h.transverse hij).phase ..

theorem Good.phases (h : Good X) (u v : ℝ × ℝ) : Good (quadPhases u v X) :=
  h.phase (by intro i; fin_cases i <;> exact ⟨_, rfl⟩)

theorem Good.smul (h : Good X) (hr : r ≠ 0) : Good (r • X) where
  rad_ne i := by
    rw [(lin_leg _).map_smul, qua_rad.smul]
    exact mul_ne_zero (pow_ne_zero _ hr) (h.rad_ne i)
  transverse := by
    intro i j hij
    rw [(lin_leg _).map_smul, (lin_leg _).map_smul]
    exact (h.transverse hij).smul hr

theorem RegPair.smul {C : Pr} (h : RegPair C) (hr : r ≠ 0) : RegPair (r • C) where
  fst := by rw [Prod.smul_fst, qua_rad.smul]; exact mul_ne_zero (pow_ne_zero _ hr) h.fst
  snd := by rw [Prod.smul_snd, qua_rad.smul]; exact mul_ne_zero (pow_ne_zero _ hr) h.snd
  ne := by
    rw [Prod.smul_fst, Prod.smul_snd, qua_tang.smul, qua_tang.smul]
    exact (smul_right_injective _ (pow_ne_zero _ hr)).ne h.ne

end

theorem isOpen_transverse : IsOpen {C : Pr | Transverse C.1 C.2} := by
  rw [isOpen_iff_mem_nhds]
  intro C h
  change Transverse C.1 C.2 at h
  have h₁ : ∀ᶠ D : Pr in 𝓝 C, |rad D.1| ≠ |rad D.2| :=
    (isOpen_ne_fun (qua_rad.continuous.comp continuous_fst).abs
      (qua_rad.continuous.comp continuous_snd).abs).mem_nhds h.rad_ne
  have h₂ : ∀ᶠ D : Pr in 𝓝 C, ∀ s t, bracket (mirror s D.1) (mirror t D.2) ≠ 0 :=
    eventually_all.mpr fun s ↦ eventually_all.mpr fun t ↦
      let q := (bil_bracket.pre ((lin_mirror s).comp Lin.fst)
        ((lin_mirror t).comp Lin.snd)).diag
      (isOpen_ne_fun q.continuous continuous_const).mem_nhds (h.bracket_ne s t)
  exact (h₁.and h₂).mono (fun _ h ↦ (⟨h.1, h.2⟩ : Transverse _ _))

theorem isOpen_good : IsOpen good := by
  rw [isOpen_iff_mem_nhds]
  intro X h
  change Good X at h
  have h₁ : ∀ᶠ Y in 𝓝 X, ∀ i, rad (leg i Y) ≠ 0 :=
    eventually_all.mpr fun i ↦ (isOpen_ne_fun
      (qua_rad.continuous.comp (lin_leg i).continuous) continuous_const).mem_nhds (h.rad_ne i)
  have h₂ : ∀ᶠ Y in 𝓝 X, ∀ i j, i ≠ j → Transverse (leg i Y) (leg j Y) :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ eventually_all.mpr fun hij ↦
      (isOpen_transverse.preimage ((lin_leg i).prod (lin_leg j)).continuous).mem_nhds
        (h.transverse hij)
  exact (h₁.and h₂).mono fun _ h ↦ (⟨h.1, fun _ _ ↦ h.2 _ _⟩ : Good _)

theorem Good.eventually {X} (h : Good X) : ∀ᶠ Y in 𝓝 X, Good Y :=
  isOpen_good.mem_nhds h

/-! ## Momentum submersion -/

abbrev Mom4 := V 3 × ℝ

def legMom (a : V 4) : Mom4 := (tang a, rad a)

def bothMom (C : Pr) : Mom4 := (total C, depth C)

/-- Momentum with signs (for grouping legs in any order). -/
def pairMom (s t : Bool) (C : Pr) : Mom4 :=
  signAct s (legMom C.1) + signAct t (legMom C.2)

theorem lin_signAct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Bool) : Lin (signAct (E := E) s) := by
  cases s
  · exact Lin.id
  exact Lin.of_linear (-LinearMap.id)

theorem qua_legMom : Qua legMom := qua_tang.prod qua_rad

theorem qua_pairMom (s t) : Qua (pairMom s t) :=
  ((qua_legMom.pre Lin.fst).post (lin_signAct s)).add
    ((qua_legMom.pre Lin.snd).post (lin_signAct t))

theorem qua_bothMom : Qua bothMom := qua_pairMom false false

theorem pairMom_default : pairMom false false = bothMom := rfl

theorem bothMom_eq (C : Pr) : bothMom C = legMom C.1 + legMom C.2 := rfl

theorem fault_eq (X : Quad) : fault X = bothMom X.1 - bothMom X.2 := rfl

theorem densPack_bothMom (C) : densPack (bothMom C) = density C := (density_eq C).symm

theorem conjTranspose_densPack (p) : (densPack p)ᴴ = densPack p :=
  slash_conjTranspose _

theorem d_bothMom (C D) :
    densPack (fderiv ℝ bothMom C D) =
      asPairMat D * (asPairMat C)ᴴ + asPairMat C * (asPairMat D)ᴴ := by
  rw [qua_bothMom.d, lin_densPack.map_sub, lin_densPack.map_add]
  simp only [densPack_bothMom, density, lin_asPairMat.map_add,
    conjTranspose_add, add_mul, mul_add]
  abel

def liftBothMom (C : Pr) (p : Mom4) : Pr :=
  ofPairMat ((2⁻¹:ℝ) • (densPack p * ((asPairMat C)⁻¹)ᴴ))

theorem d_liftBothMom {C} (h : (asPairMat C).det ≠ 0) (p) :
    fderiv ℝ bothMom C (liftBothMom C p) = p := by
  apply densPack_injective
  rw [d_bothMom, liftBothMom, asPairMat_ofPairMat,
    Matrix.smul_mul, mul_assoc, ← conjTranspose_mul,
    conjTranspose_smul, conjTranspose_mul (densPack _),
    conjTranspose_conjTranspose, Matrix.mul_smul,
    ← mul_assoc _ _ (densPack _)ᴴ,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
    conjTranspose_one, mul_one, one_mul, conjTranspose_densPack, star_trivial,
    ← add_smul]
  norm_num

theorem surj_bothMom {C} (h : (asPairMat C).det ≠ 0) :
    Surjective (fderiv ℝ bothMom C) :=
  fun p ↦ ⟨_, d_liftBothMom h p⟩

theorem d_pairMom (s t C D) :
    fderiv ℝ (pairMom s t) C D =
      signAct s (fderiv ℝ legMom C.1 D.1) + signAct t (fderiv ℝ legMom C.2 D.2) := by
  rw [(qua_pairMom ..).d, qua_legMom.d, qua_legMom.d]
  simp only [pairMom, Prod.fst_add, Prod.snd_add, (lin_signAct _).map_sub,
    (lin_signAct _).map_add]
  abel

theorem surj_pairMom {C : Pr} (h : bracket C.1 C.2 ≠ 0) (s t) :
    Surjective (fderiv ℝ (pairMom s t) C) := by
  intro p
  obtain ⟨D, rfl⟩ := surj_bothMom (by rw [det_asPairMat]; exact h) p
  have eq (s a b) : signAct s (fderiv ℝ legMom a (signAct s b)) =
      fderiv ℝ legMom a b := by cases s <;> simp
  exact ⟨(signAct s D.1, signAct t D.2), by
    rw [← pairMom_default, d_pairMom, d_pairMom]
    exact congrArg₂ (·+·) (eq ..) (eq ..)⟩

theorem d_fault_bothMom (X Y) :
    fderiv ℝ fault X Y =
      fderiv ℝ bothMom X.1 Y.1 - fderiv ℝ bothMom X.2 Y.2 := by
  rw [qua_fault.d, qua_bothMom.d, qua_bothMom.d]
  simp only [fault_eq, Prod.fst_add, Prod.snd_add]
  abel

theorem surj_fault_fst {X : Quad} (h : (asPairMat X.1).det ≠ 0) :
    Surjective (fderiv ℝ fault X) := by
  intro p
  obtain ⟨D, rfl⟩ := surj_bothMom h p
  exact ⟨(D, 0), by rw [d_fault_bothMom]; simp⟩

theorem surj_fault {X} (h : Good X) :
    Surjective (fderiv ℝ fault X) :=
  surj_fault_fst h.det_fst

/-! ## Complex left action -/

def cpair (M : CM 2) (C : Pr) : Pr := (cact M C.1, cact M C.2)
def cquad (M : CM 2) (X : Quad) : Quad := (cpair M X.1, cpair M X.2)

theorem bil_cact : Bil cact := (bil_mulVec.pre Lin.id lin_asSpin).post lin_asReal

theorem bil_cpair : Bil cpair :=
  (bil_cact.pre Lin.id Lin.fst).prod (bil_cact.pre Lin.id Lin.snd)

theorem bil_cquad : Bil cquad :=
  (bil_cpair.pre Lin.id Lin.fst).prod (bil_cpair.pre Lin.id Lin.snd)

section

variable (M N U : CM 2) (a b : V 4) (C D : Pr) (X : Quad)

theorem asSpin_cact : asSpin (cact M a) = M *ᵥ asSpin a :=
  asSpin_asReal _

theorem bracket_cact :
    bracket (cact M a) (cact M b) = M.det * bracket a b := by
  rw [bracket, asSpin_cact, asSpin_cact, wedge_mulVec]
  rfl

theorem asPairMat_cpair : asPairMat (cpair M C) = M * asPairMat C :=
  ext_cols (asSpin_cact M _) (asSpin_cact M _)

theorem cpair_mix : cpair M (mix C U) = mix (cpair M C) U :=
  asPairMat_injective (by
    rw [asPairMat_cpair, asPairMat_mix, asPairMat_mix, asPairMat_cpair, mul_assoc])

theorem leg_cquad (i : Fin 4) : leg i (cquad M X) = cact M (leg i X) := by
  fin_cases i <;> rfl

@[simp] theorem one_cact : cact 1 a = a :=
  asSpin_injective (by rw [asSpin_cact, one_mulVec])

@[simp] theorem one_cpair : cpair 1 C = C :=
  Prod.ext (one_cact _) (one_cact _)

@[simp] theorem one_cquad : cquad 1 X = X :=
  Prod.ext (one_cpair _) (one_cpair _)

theorem mul_cact : cact (M*N) a = cact M (cact N a) :=
  asSpin_injective (by rw [asSpin_cact, asSpin_cact, asSpin_cact, mulVec_mulVec])

theorem mul_cpair : cpair (M*N) C = cpair M (cpair N C) :=
  Prod.ext (mul_cact ..) (mul_cact ..)

theorem mul_cquad : cquad (M*N) X = cquad M (cquad N X) :=
  Prod.ext (mul_cpair ..) (mul_cpair ..)

theorem cact_scalar (z : ℂ) :
    asSpin (cact (z • 1) a) = z • asSpin a := by
  rw [asSpin_cact, smul_mulVec, one_mulVec]

theorem cact_cis (t : ℝ) : cact (cis t • 1) a = phase t a :=
  asSpin_injective (by rw [cact_scalar, asSpin_phase_cis])

theorem cact_I : cact (Complex.I • 1) a = phase (π/2) a := by
  rw [← cact_cis, cis_pi_div_two]

theorem cact_phase (t) : cact M (phase t a) = phase t (cact M a) :=
  asSpin_injective (by rw [asSpin_cact, asSpin_phase_cis,
    asSpin_phase_cis, asSpin_cact, mulVec_smul])

theorem cpair_phases (u) : cpair M (phases u C) = phases u (cpair M C) :=
  Prod.ext (cact_phase ..) (cact_phase ..)

theorem cquad_phases (u v) :
    cquad M (quadPhases u v X) = quadPhases u v (cquad M X) :=
  Prod.ext (cpair_phases ..) (cpair_phases ..)

theorem cquad_I : cquad (Complex.I • 1) X = quadI X :=
  Prod.ext (Prod.ext (cact_I _) (cact_I _)) (Prod.ext (cact_I _) (cact_I _))

theorem cpair_between {C} (h : (asPairMat C).det ≠ 0) :
    cpair (asPairMat D * (asPairMat C)⁻¹) C = D :=
  asPairMat_injective (by rw [asPairMat_cpair, mul_assoc,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), mul_one])

theorem density_cpair :
    density (cpair M C) = M * density C * Mᴴ := by
  rw [density, density, asPairMat_cpair, conjTranspose_mul]
  simp only [mul_assoc]

theorem fault_cquad {X} (h : fault X = 0) :
    fault (cquad M X) = 0 := by
  rw [fault_zero_iff_density] at *
  unfold cquad
  rw [density_cpair, density_cpair, h]

@[simp] theorem radial_quadPhases (u v) :
    radial (quadPhases u v X) = radial X := by simp [radial, quadPhases]

@[simp] theorem balance_quadPhases (u v) :
    balance (quadPhases u v X) = balance X := by simp [balance, quadPhases]

@[simp] theorem fault_quadPhases (u v) :
    fault (quadPhases u v X) = fault X := by simp [fault]

end

namespace Lor

/-! ## Induced infinitesimal action on momentum -/

/-- Density description: `p ↦ M p + p Mᴴ`. -/
def out (M : CM 2) (p : Mom4) : Mom4 :=
  fderiv ℝ bothMom (ofPairMat 1) (ofPairMat (M * densPack p))

theorem bil_out : Bil out :=
  ((bil_matmul.pre Lin.id lin_densPack).post lin_ofPairMat).post
    (Lin.of_linear (fderiv ℝ bothMom (ofPairMat 1)).toLinearMap)

section

variable (M N : CM 2) (C : Pr) (X : Quad) (p : Mom4)

theorem dens_out :
    densPack (out M p) = M * densPack p + densPack p * Mᴴ := by
  rw [out, d_bothMom, asPairMat_ofPairMat, asPairMat_ofPairMat, conjTranspose_one,
    mul_one, one_mul, conjTranspose_mul, conjTranspose_densPack]

theorem d_bothMom_cpair :
    fderiv ℝ bothMom C (cpair M C) = out M (bothMom C) :=
  densPack_injective (by
    rw [d_bothMom, asPairMat_cpair, conjTranspose_mul, dens_out,
      densPack_bothMom, density]
    simp only [mul_assoc])

theorem d_fault_cquad :
    fderiv ℝ fault X (cquad M X) = out M (fault X) := by
  rw [cquad, d_fault_bothMom, d_bothMom_cpair, d_bothMom_cpair,
    fault_eq, (bil_out.right M).map_sub]

theorem out_bracket :
    out (M*N - N*M) p = out M (out N p) - out N (out M p) :=
  densPack_injective (by
    simp only [lin_densPack.map_sub, dens_out, conjTranspose_sub,
      conjTranspose_mul, sub_mul, mul_sub, add_mul, mul_add, mul_assoc]
    abel)

theorem out_one : out 1 p = (2:ℝ) • p :=
  densPack_injective (by rw [dens_out, two_smul, lin_densPack.map_add,
    conjTranspose_one, mul_one, one_mul])

theorem out_I : out (Complex.I • 1) p = 0 :=
  densPack_injective (by
    rw [dens_out, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_I,
      Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one, neg_smul, add_neg_cancel,
      lin_densPack.map_zero])

end

end Lor

/-! ## Trace calculations -/

section Trace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : E → E}

def Lin.tr (hf : Lin f) : ℝ := LinearMap.trace ℝ E hf.linear

theorem Lin.tr_add (hf : Lin f) (hg : Lin g) :
    (hf.add hg).tr = hf.tr + hg.tr :=
  _root_.map_add (LinearMap.trace ℝ E) hf.linear hg.linear

theorem Lin.tr_sub (hf : Lin f) (hg : Lin g) :
    (hf.sub hg).tr = hf.tr - hg.tr :=
  _root_.map_sub (LinearMap.trace ℝ E) hf.linear hg.linear

theorem Lin.tr_smul (a : ℝ) (hf : Lin f) :
    ((Lin.const_smul a).comp hf).tr = a * hf.tr :=
  _root_.map_smul (LinearMap.trace ℝ E) a hf.linear

theorem Lin.tr_congr (hf : Lin f) (hg : Lin g) (h : ∀ x, f x = g x) :
    hf.tr = hg.tr := by
  obtain rfl := funext h; rfl

theorem Lin.tr_comm (hf : Lin f) (hg : Lin g) :
    (hf.comp hg).tr = (hg.comp hf).tr :=
  LinearMap.trace_mul_comm ℝ hf.linear hg.linear

theorem Lin.tr_zero (hf : Lin f) (h : ∀ x, f x = 0) : hf.tr = 0 := by
  rw [hf.tr_congr ((Lin.const_smul 0).comp Lin.id) (fun x ↦ by rw [h, zero_smul]),
    Lin.id.tr_smul, zero_mul]

theorem Lin.tr_anti (hf : Lin f) (hg : Lin g)
    (h : Involutive g) (ha : ∀ x, g (f (g x)) = -f x) :
    hf.tr = 0 := by
  have e := (hg.comp (hf.comp hg)).tr_congr ((Lin.const_smul (-1)).comp hf)
    (fun x ↦ by rw [ha, neg_one_smul])
  rw [hg.tr_comm (hf.comp hg), hf.tr_smul,
    ((hf.comp hg).comp hg).tr_congr hf (fun x ↦ by rw [h])] at e
  rarith [e]

theorem Lin.tr_id [FiniteDimensional ℝ E] :
    (Lin.id (E := E)).tr = Module.finrank ℝ E :=
  LinearMap.trace_id ℝ E

theorem Lin.tr_prod [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hf : Lin f) {g : F → F} (hg : Lin g) :
    ((hf.comp Lin.fst).prod (hg.comp Lin.snd)).tr = hf.tr + hg.tr :=
  LinearMap.trace_prodMap' hf.linear hg.linear

theorem Bil.lin_tr {B : F → E → E} (h : Bil B) :
    Lin (fun y ↦ (h.right y).tr) where
  map_add x y := ((h.right _).tr_congr _ (h.add_left x y)).trans
    ((h.right x).tr_add (h.right y))
  map_smul a x := ((h.right _).tr_congr _ (h.smul_left a x)).trans
    ((h.right x).tr_smul a)

/-- A real-linear functional annihilating commutators. -/
private theorem of_cyclic {t : CM 2 → ℝ} (ht : Lin t)
    (h : ∀ M N, t (M*N - N*M) = 0) (M : CM 2) :
    t M = t ((M.trace/2) • 1) := by
  let A := mat2 1 0 0 0
  let B := mat2 0 (M 0 1) (-M 1 0) 0
  let C := mat2 0 ((M 0 0 - M 1 1)/2) 0 0
  let D := mat2 0 0 1 0
  have e : M - (M.trace/2) • 1 = (A*B - B*A) + (C*D - D*C) := by
    apply mat2_ext <;>
      simp [A, B, C, D, mat2, trace, Matrix.mul_apply] <;> ring
  rw [← sub_eq_zero, ← ht.map_sub, e, ht.map_add, h, h, add_zero]

/-- Trace computation for a Lie algebra representation of gl₂(ℂ). -/
theorem Bil.tr_matrix {B : CM 2 → E → E} (h : Bil B)
    (hbr : ∀ M N x, B (M*N - N*M) x = B M (B N x) - B N (B M x))
    (hi : (h.right (Complex.I • 1)).tr = 0) (M : CM 2) :
    (h.right M).tr = M.trace.re / 2 * (h.right 1).tr := by
  have hc (M N) : (h.right (M*N - N*M)).tr = 0 := by
    have m := h.right M
    have n := h.right N
    rw [(h.right _).tr_congr ((m.comp n).sub (n.comp m)) (hbr M N),
      (m.comp n).tr_sub (n.comp m), m.tr_comm n, sub_self]
  have hs (z : ℂ) : (h.right (z • 1)).tr = z.re * (h.right 1).tr := by
    conv_lhs => rw [← Complex.re_add_im z, add_smul, mul_smul,
      Complex.coe_smul, Complex.coe_smul]
    exact (h.lin_tr.map_add _ _).trans (by
      rw [h.lin_tr.map_smul, h.lin_tr.map_smul, hi, smul_zero, add_zero, smul_eq_mul])
  exact (of_cyclic h.lin_tr hc M).trans ((hs _).trans (by rw [Complex.div_ofNat_re]))

end Trace

theorem trace_cact (M : CM 2) :
    (bil_cact.right M).tr = 2 * M.trace.re := by
  have hbr (M N : CM 2) (a) :
      cact (M*N - N*M) a = cact M (cact N a) - cact N (cact M a) := by
    rw [(bil_cact.left a).map_sub, mul_cact, mul_cact]
  have hi : (bil_cact.right (Complex.I • 1)).tr = 0 := by
    refine Lin.tr_anti _ (lin_mirror true) (mirror_mirror true)
      (fun x ↦ asSpin_injective ?_)
    rw [lin_asSpin.map_neg, mirror_true, mirror_true, asSpin_flip,
      cact_scalar, asSpin_flip, star_smul, star_star, cact_scalar,
      Complex.star_def, Complex.conj_I, neg_smul]
  rw [bil_cact.tr_matrix hbr hi, (bil_cact.right _).tr_congr Lin.id one_cact, Lin.tr_id]
  have : Module.finrank ℝ (V 4) = 4 := by simp [V]
  rw [this]; norm_num; rarith

theorem trace_cpair (M : CM 2) :
    (bil_cpair.right M).tr = 4 * M.trace.re :=
  (Lin.tr_prod (bil_cact.right M) (bil_cact.right M)).trans (by
    rw [trace_cact]; rarith)

theorem trace_cquad (M : CM 2) :
    (bil_cquad.right M).tr = 8 * M.trace.re :=
  (Lin.tr_prod (bil_cpair.right M) (bil_cpair.right M)).trans (by
    rw [trace_cpair]; rarith)

theorem finrank_mom4 : Module.finrank ℝ Mom4 = 4 := by simp [Mom4, V]

namespace Lor

theorem trace_out (M : CM 2) :
    (bil_out.right M).tr = 4 * M.trace.re := by
  rw [bil_out.tr_matrix out_bracket ((bil_out.right _).tr_zero out_I),
    (bil_out.right _).tr_congr ((Lin.const_smul _).comp Lin.id) out_one,
    Lin.id.tr_smul, Lin.tr_id, finrank_mom4]
  norm_num
  rarith

/-! ## Independent phases -/

abbrev Ang := (ℝ × ℝ) × (ℝ × ℝ)

def tor (u : Ang) : Quad → Quad := quadPhases u.1 u.2

theorem ortho_tor (u) : Ortho (tor u) := ortho_quadPhases ..

@[simp] theorem tor_zero (X) : tor 0 X = X :=
  Prod.ext (phases_zero _) (phases_zero _)

theorem tor_add (u v X) : tor (u + v) X = tor u (tor v X) :=
  Prod.ext (phases_add ..) (phases_add ..)

@[simp] theorem fault_tor (u X) : fault (tor u X) = fault X := fault_quadPhases ..

@[simp] theorem radial_tor (u X) : radial (tor u X) = radial X := radial_quadPhases ..

theorem contDiff_tor {n : ℕ∞ω} : ContDiff ℝ n (uncurry tor) :=
  (contDiff_phases.comp (contDiff_fst.fst.prodMk contDiff_snd.fst)).prodMk
    (contDiff_phases.comp (contDiff_fst.snd.prodMk contDiff_snd.snd))

def vel1 (t : ℝ) (a : V 4) : V 4 := t • cact (Complex.I • 1) a
def vel2 (u : ℝ × ℝ) (C : Pr) : Pr := (vel1 u.1 C.1, vel1 u.2 C.2)
def vel (u : Ang) (X : Quad) : Quad := (vel2 u.1 X.1, vel2 u.2 X.2)

theorem bil_vel1 : Bil vel1 where
  left _ := ⟨fun _ _ ↦ add_smul .., fun _ _ ↦ mul_smul ..⟩
  right _ := (Lin.const_smul _).comp (bil_cact.right _)

theorem bil_vel2 : Bil vel2 :=
  (bil_vel1.pre Lin.fst Lin.fst).prod (bil_vel1.pre Lin.snd Lin.snd)

theorem bil_vel : Bil vel :=
  (bil_vel2.pre Lin.fst Lin.fst).prod (bil_vel2.pre Lin.snd Lin.snd)

theorem trace_vel1 (t) : (bil_vel1.right t).tr = 0 :=
  ((bil_cact.right _).tr_smul t).trans (by rw [trace_cact]; simp)

theorem trace_vel2 (u) : (bil_vel2.right u).tr = 0 :=
  (Lin.tr_prod (bil_vel1.right u.1) (bil_vel1.right u.2)).trans
    (by rw [trace_vel1, trace_vel1, add_zero])

theorem trace_vel (u) : (bil_vel.right u).tr = 0 :=
  (Lin.tr_prod (bil_vel2.right u.1) (bil_vel2.right u.2)).trans
    (by rw [trace_vel2, trace_vel2, add_zero])

theorem cact_vel1 (M u a) : cact M (vel1 u a) = vel1 u (cact M a) := by
  rw [vel1, vel1, cact_I, cact_I, bil_cact.smul_right, cact_phase]

theorem cpair_vel2 (M u C) : cpair M (vel2 u C) = vel2 u (cpair M C) :=
  Prod.ext (cact_vel1 ..) (cact_vel1 ..)

theorem cquad_vel (M u X) : cquad M (vel u X) = vel u (cquad M X) :=
  Prod.ext (cpair_vel2 ..) (cpair_vel2 ..)

theorem deriv_phase (t u : ℝ) (a : V 4) :
    HasDerivAt (fun s ↦ phase (s*u) a) (vel1 u (phase (t*u) a)) t := by
  have e : HasDerivAt (fun s ↦ asSpin (phase (s*u) a))
      (asSpin (vel1 u (phase (t*u) a))) t := by
    rw [vel1, asSpin_smul, cact_scalar, asSpin_phase_cis, smul_smul Complex.I,
      mul_comm Complex.I, ← smul_assoc]
    simp_rw [asSpin_phase_cis]
    have h : HasDerivAt (fun s ↦ s*u) u t := by
      simpa using (hasDerivAt_id' t).mul_const u
    exact ((hasDerivAt_cis _).scomp t h).smul_const _
  simpa only [Function.comp_def, Lin.clm_apply, asReal_asSpin] using
    lin_asReal.clm.hasFDerivAt.comp_hasDerivAt t e

theorem deriv_phases (t : ℝ) (u : ℝ × ℝ) (C : Pr) :
    HasDerivAt (fun s ↦ phases (s • u) C) (vel2 u (phases (t • u) C)) t :=
  (deriv_phase t u.1 C.1).prodMk (deriv_phase t u.2 C.2)

theorem deriv_tor (t : ℝ) (u : Ang) (X : Quad) :
    HasDerivAt (fun s ↦ tor (s • u) X) (vel u (tor (t • u) X)) t :=
  (deriv_phases t u.1 X.1).prodMk (deriv_phases t u.2 X.2)

theorem d_fault_vel (u X) :
    fderiv ℝ fault X (vel u X) = 0 := by
  have h := (qua_fault.differentiable _).hasFDerivAt.comp_hasDerivAt 0 (deriv_tor 0 u X)
  simp only [Function.comp_def, zero_smul, tor_zero, fault_tor] at h
  exact h.unique (hasDerivAt_const ..)

def gen (M : CM 2) (u : Ang) (X : Quad) : Quad :=
  cquad M X + vel u X

theorem lin_gen (M u) : Lin (gen M u) :=
  (bil_cquad.right M).add (bil_vel.right u)

theorem trace_gen (M u) : (lin_gen M u).tr = 8 * M.trace.re :=
  ((bil_cquad.right M).tr_add (bil_vel.right u)).trans
    (by rw [trace_cquad, trace_vel, add_zero])

theorem d_fault_gen (M u X) :
    fderiv ℝ fault X (gen M u X) = out M (fault X) := by
  rw [gen, map_add, d_fault_cquad, d_fault_vel, add_zero]

theorem deriv_path {G : ℝ → CM 2} {t G'} (hd : HasDerivAt G G' t)
    (hi : (G t).det ≠ 0) (u : Ang) (X : Quad) :
    HasDerivAt (fun s ↦ cquad (G s) (tor (s • u) X))
      (gen (G' * (G t)⁻¹) u (cquad (G t) (tor (t • u) X))) t := by
  rw [gen, ← mul_cquad, mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hi),
    mul_one, ← cquad_vel, add_comm]
  have h := (bil_cquad.bounded.hasFDerivAt _).comp_hasDerivAt t
    (show HasDerivAt (fun s ↦ (G s, tor (s • u) X)) (G', vel u (tor (t • u) X)) t
      from hd.prodMk (deriv_tor t u X))
  rw [IsBoundedBilinearMap.deriv_apply] at h
  exact h

/-! ## Splitting into real, imaginary traceless, phases -/

def realPart (M : CM 2) : Mat 2 2 := M.map Complex.re

def halfImag (M : CM 2) : ℝ := M.trace.im / 2

def imagPart (M : CM 2) : Mat 2 2 := M.map Complex.im - halfImag M • 1

def castMat (m : Mat 2 2) : CM 2 := m.map Complex.ofReal

theorem tr_real (M) : (realPart M).trace = M.trace.re := by
  simp [realPart, trace]

theorem tr_imag (M) : (imagPart M).trace = 0 := by
  simp [imagPart, halfImag, trace]
  rarith

theorem split (M) :
    castMat (realPart M) + castMat (imagPart M) * (Complex.I • 1) +
      halfImag M • (Complex.I • 1) = M := by
  rw [Matrix.mul_smul, mul_one]
  refine Matrix.ext fun i j ↦ ?_
  by_cases h : i = j <;> apply Complex.ext <;>
    simp [castMat, realPart, imagPart, h]

theorem cact_cast (m a) : cact (castMat m) a = act m a := by
  apply asSpin_injective
  rw [asSpin_cact]
  funext i
  apply Complex.ext <;>
    simp [castMat, mulVec, dotProduct, asSpin_re, asSpin_im]

theorem cquad_cast (m X) : cquad (castMat m) X = quadAct m X := by
  simp [cquad, cpair, cact_cast, quadAct]

def diagAngle (t : ℝ) : Ang := ((t,t),(t,t))

def adjust (M : CM 2) (u : Ang) : Ang := diagAngle (halfImag M) + u

theorem gen_split (M u X) :
    gen M u X = quadAct (realPart M) X + quadAct (imagPart M) (quadI X) +
      vel (adjust M u) X := by
  conv_lhs => rw [gen, ← split M]
  rw [bil_cquad.add_left, bil_cquad.add_left, mul_cquad,
    cquad_cast, cquad_cast, cquad_I, bil_cquad.smul_left, add_assoc,
    adjust, bil_vel.add_left]
  rfl

theorem lin_adjust : Lin (uncurry adjust) := by
  have hi : Lin halfImag := by
    constructor
    · intros; rw [halfImag, halfImag, halfImag, trace_add, Complex.add_im]; rarith
    · intros; simp only [halfImag, trace_smul, Complex.real_smul, smul_eq_mul,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; rarith
  exact ((((hi.prod hi).prod (hi.prod hi)).comp Lin.fst).add Lin.snd)

/-! ## The complex Ward identity -/

def turnAmount (s : Signs) (u : ℝ × ℝ) : ℝ :=
  4 * signAct s.1 u.1 + 4 * signAct s.2 u.2

def charge (s : Branch) (u : Ang) : ℝ :=
  turnAmount s.1 u.1 - turnAmount s.2 u.2

def rate (s : Branch) (k : ℕ) (M : CM 2) (u : Ang) : ℂ :=
  k * (M.trace.re : ℂ) + Complex.I * charge s (adjust M u)

theorem lin_turnAmount (s) : Lin (turnAmount s) :=
  ((Lin.const_smul 4).comp ((lin_signAct _).comp Lin.fst)).add
    ((Lin.const_smul 4).comp ((lin_signAct _).comp Lin.snd))

theorem lin_charge (s) : Lin (charge s) :=
  ((lin_turnAmount _).comp Lin.fst).sub ((lin_turnAmount _).comp Lin.snd)

theorem lin_rate (s k) : Lin (uncurry (rate s k)) := by
  have h : Lin (fun M : CM 2 ↦ M.trace.re) := by
    constructor
    · intros; rw [trace_add, Complex.add_re]
    · intros; simp [Complex.real_smul]
  have m (z : ℂ) : Lin (fun x : ℝ ↦ z * (x : ℂ)) := by
    constructor
    · intros; rw [Complex.ofReal_add, mul_add]
    · intros; rw [smul_eq_mul, Complex.ofReal_mul, Complex.real_smul, mul_left_comm]
  exact ((m _).comp (h.comp Lin.fst)).add ((m _).comp ((lin_charge _).comp lin_adjust))

theorem cis_turnAmount (s u) :
    cis (turnAmount s u) = character weights (signsAct s u) := by
  simp [character, weights, signsAct, turnAmount]

def flipKernel (K : PairOp) (s : Branch) (φ : Quad → ℂ) : ℂ :=
  kernel K (fun X ↦ φ (quadFlips s X))

variable [SchAPI] {K : PairOp} (h : IsPairOp K) (s : Branch) (k : ℕ) {φ : Quad → ℂ}

include h

theorem ward_flipKernel : WardSym (flipKernel K s) := h.wardSym.flips s

theorem flipKernel_tor (hφ : Rapid φ) (u) :
    cis (charge s u) * flipKernel K s (fun X ↦ φ (tor u X)) = flipKernel K s φ := by
  have e (X) :
      tor u (quadFlips s X) =
        quadFlips s (quadPhases (signsAct s.1 u.1) (signsAct s.2 u.2) X) :=
    Prod.ext (phases_flips ..) (phases_flips ..)
  simp only [flipKernel, e]
  rw [charge, sub_eq_add_neg, cis_add, ← conj_cis, cis_turnAmount, cis_turnAmount]
  exact h.kernel_phases ((ortho_quadFlips s).rapid hφ) _ _

theorem moment_tor (hφ : Rapid φ) (u) :
    moment (flipKernel K s) k (fun X ↦ φ (tor u X)) =
      cis (-charge s u) * moment (flipKernel K s) k φ := by
  rw [← inv_cis, eq_inv_mul_iff_mul_eq₀ (cis_ne_zero _)]
  simpa only [moment, Pi.pow_apply, radial_tor] using
    flipKernel_tor h s (rapid_weight (qua_radial.temp.pow k) hφ) u

theorem moment_vel (hφ : Rapid φ) (u) :
    moment (flipKernel K s) k (fun X ↦ fderiv ℝ φ X (vel u X)) =
      -(Complex.I * charge s u) * moment (flipKernel K s) k φ := by
  let f (t : ℝ) (X) := φ (tor (t • u) X)
  have hf : RapAt f 0 :=
    rapAt_pre (RapAt.const hφ 0) (fun t ↦ (ortho_tor (t • u)).toLin)
      (fun X ↦ contDiff_tor.comp ((contDiff_id.smul contDiff_const).prodMk contDiff_const))
      (ortho_tor _).injective
  have hd (X) : HasDerivAt (fun t ↦ f t X) (fderiv ℝ φ X (vel u X)) 0 := by
    have e := (hφ.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
      (deriv_tor 0 u X)
    rw [zero_smul, tor_zero] at e
    exact e
  have hw := ward_flipKernel h s
  refine (hasDerivAt_obs (hw.moment_obs k).toRapObs hf hd).unique ?_
  simp only [f, moment_tor h s k hφ, (lin_charge s).map_smul, smul_eq_mul]
  refine HasDerivAt.mul_const ?_ _
  have e := (hasDerivAt_cis _).scomp 0 (((hasDerivAt_id' 0).mul_const (charge s u)).neg)
  rw [one_mul, Pi.neg_apply, zero_mul, neg_zero, cis_zero, one_mul, Complex.real_smul,
    Complex.ofReal_neg, neg_mul, mul_comm] at e
  exact e

/-- Complex Ward identity on the leading radial moment of the kernel.

After Legendre flips, multiply the kernel by the `k`-th power of the
radial momentum fault. Suppose the next moment vanishes (we only need
this locally; here we need it on a family generated by the test). This
moment transforms by a scalar under simultaneous infinitesimal GL₂(ℂ)
and independent phases. When the moment is written as a coefficient times
the delta function of the fault, the coefficient will have derivative
equal to `rate` times itself, because the delta transforms on tests with
multiplier `-4 * re (tr M)`, the difference of traces
(`trace_out`, `trace_gen`). -/
theorem moment_gen (hφ : Rapid φ)
    (hz : ∀ v, moment (flipKernel K s) (k+1) (boxOp v φ) = 0) (M u) :
    moment (flipKernel K s) k (fun X ↦ fderiv ℝ φ X (gen M u X)) =
      (-4 * (M.trace.re : ℂ) - rate s k M u) * moment (flipKernel K s) k φ := by
  have e :
      (fun X ↦ fderiv ℝ φ X (gen M u X)) =
        (fun X ↦ fderiv ℝ φ X (quadAct (realPart M) X)) +
          (fun X ↦ fderiv ℝ φ X (quadAct (imagPart M) (quadI X))) +
          (fun X ↦ fderiv ℝ φ X (vel (adjust M u) X)) := by
    funext X
    rw [gen_split, map_add, map_add]
    rfl
  have hw := ward_flipKernel h s
  have ho := hw.moment_obs k
  have a := rapid_real (realPart M) hφ
  have b := rapid_imag (imagPart M) hφ
  have c := rapid_field (bil_vel.right (adjust M u)) hφ
  rw [e, ho.add (a.add b) c, ho.add a b, hw.moment_real k _ hφ, tr_real,
    hw.moment_imag k hφ hz (tr_imag M), add_zero, moment_vel h s k hφ,
    Complex.real_smul, rate]
  push_cast
  ring

end Lor

/-! ## Unitary mixing -/

namespace Sheet

open Spec

/-- The matrix taking output pair to input. -/
def via (X : Quad) : CM 2 := (asPairMat X.2)⁻¹ * asPairMat X.1

def Uni (U : CM 2) : Prop := U * Uᴴ = 1

theorem Uni.other {U} (h : Uni U) : Uᴴ * U = 1 := mul_eq_one_comm.mp h

theorem Uni.mul {U V} (h : Uni U) (g : Uni V) : Uni (U * V) := by
  rw [Uni, conjTranspose_mul, mul_assoc, ← mul_assoc V, g, one_mul, h]

theorem Uni.cis_smul {U} (h : Uni U) (x) : Uni (cis x • U) := by
  rw [Uni, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul,
    Complex.star_def, conj_cis, ← cis_add, add_neg_cancel, cis_zero, one_smul]

theorem Uni.ortho {U} (h : Uni U) : Ortho (fun C ↦ mix C U) :=
  ⟨bil_mix.left U, fun C D ↦ pairing_mix C D h⟩

theorem Uni.fault {U} (h : Uni U) (D) : fault (mix D U, D) = 0 :=
  (fault_zero_iff_density _).mpr (density_mix D h)

theorem Uni.norm_det {U} (h : Uni U) : ‖U.det‖ = 1 := by
  have e := congrArg (fun M : CM 2 ↦ ‖M.det‖) h
  rw [det_mul, det_conjTranspose, norm_mul, norm_star, det_one, norm_one] at e
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [sq, e, one_pow])

theorem Uni.det_ne {U} (h : Uni U) : U.det ≠ 0 := by
  rw [← norm_ne_zero_iff, h.norm_det]
  exact one_ne_zero

theorem via_mix {D} (h : (asPairMat D).det ≠ 0) (U) :
    via (mix D U, D) = U := by
  rw [via, asPairMat_mix, ← mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), one_mul]

theorem mix_via {X : Quad} (h : (asPairMat X.2).det ≠ 0) :
    mix X.2 (via X) = X.1 :=
  asPairMat_injective (by
    rw [asPairMat_mix, via, ← mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), one_mul])

theorem uni_via {X : Quad} (h : (asPairMat X.2).det ≠ 0) (h0 : fault X = 0) :
    Uni (via X) := by
  have e := (fault_zero_iff_density X).mp h0
  unfold density at e
  have hi := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)
  rw [Uni, via, conjTranspose_mul, mul_assoc, ← mul_assoc (asPairMat X.1), e,
    mul_assoc (asPairMat X.2), ← conjTranspose_mul, hi,
    conjTranspose_one, mul_one, hi]

theorem det_via {X} (h : Good X) : (via X).det ≠ 0 := by
  rw [via, det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
  exact mul_ne_zero (inv_ne_zero h.det_snd) h.det_fst

/-! ### Diagonal phases -/

def torM (u : ℝ × ℝ) : CM 2 := diagonal (arr2 (cis u.1) (cis u.2))

section

variable (u v : ℝ × ℝ) (t : ℝ) (C : Pr)

theorem torM_add : torM (u+v) = torM u * torM v := by
  rw [torM, torM, torM, diagonal_mul_diagonal]
  exact congrArg diagonal (ext2 (cis_add ..) (cis_add ..))

@[simp] theorem torM_zero : torM 0 = 1 := by
  rw [torM, ← diagonal_one]
  exact congrArg diagonal (ext2 cis_zero cis_zero)

theorem torM_neg : torM (-u) = (torM u)ᴴ := by
  rw [torM, torM, diagonal_conjTranspose]
  exact congrArg diagonal (ext2 (conj_cis _).symm (conj_cis _).symm)

theorem uni_torM : Uni (torM u) := by
  rw [Uni, ← torM_neg, ← torM_add, add_neg_cancel, torM_zero]

theorem det_torM : (torM u).det = cis (u.1+u.2) := by
  simp [torM, cis_add]

theorem torM_same : torM (t,t) = cis t • 1 := by
  rw [torM, ← diagonal_one, ← diagonal_smul]
  exact congrArg diagonal (ext2 (mul_one _).symm (mul_one _).symm)

theorem mix_torM : mix C (torM u) = phases u C := by
  rw [phases, torM]
  apply pr_ext
  · rw [mix_fst, asSpin_phase_cis]; simp
  · rw [mix_snd, asSpin_phase_cis]; simp

theorem asPairMat_phases : asPairMat (phases u C) = asPairMat C * torM u := by
  rw [← mix_torM, asPairMat_mix]

theorem via_phases (X : Quad) :
    via (quadPhases u v X) = torM (-v) * via X * torM u := by
  have h : (torM v)⁻¹ = torM (-v) := inv_eq_right_inv (by
    rw [← torM_add, add_neg_cancel, torM_zero])
  rw [via, via, quadPhases, asPairMat_phases, asPairMat_phases,
    Matrix.mul_inv_rev, h]
  simp only [mul_assoc]

end

/-! ### U(2) decomposition -/

def unitary (t : ℝ) (p : S3) : CM 2 := cis t • qmat p.1

theorem uni_unitary (t p) : Uni (unitary t p) :=
  (show Uni _ from qmat_unitary p).cis_smul t

theorem unitary_mul (s t : ℝ) (p q : S3) :
    unitary (s+t) (p*q) = unitary s p * unitary t q := by
  rw [unitary, unitary, unitary, cis_add, S3.val_mul, qmat_mulQ,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem det_unitary (t p) : (unitary t p).det = cis t ^ 2 := by
  rw [unitary, det_smul, det_qmat, show p.1 ⬝ᵥ p.1 = 1 from p.2, Complex.ofReal_one,
    mul_one, Fintype.card_fin]

theorem mix_unitary (D t p) : mix D (unitary t p) = phases (t,t) (rot false p D) := by
  rw [← mix_torM, rot_x, ← mix_mul, torM_same, Matrix.mul_smul, mul_one]
  rfl

private theorem Uni.special {U} (h : Uni U) (hd : U.det = 1) :
    ∃ p : S3, U = qmat p.1 := by
  have he : U.adjugate = Uᴴ := by
    calc _ = U.adjugate * (U * Uᴴ) := by rw [h, mul_one]
         _ = Uᴴ := by rw [← mul_assoc, adjugate_mul, hd, one_smul, one_mul]
  rw [adjugate_fin_two] at he
  let x := quat (U 0 0) (U 0 1)
  have e : U = qmat x := by
    rw [show qmat x = _ from qmat_quat ..]
    have ha : -U 1 0 = conj (U 0 1) := congrArg (fun M : CM 2 ↦ M 1 0) he
    exact mat2_ext rfl rfl (neg_eq_iff_eq_neg.mp ha)
      (congrArg (fun M : CM 2 ↦ M 0 0) he)
  rw [e, det_qmat, Complex.ofReal_eq_one] at hd
  exact ⟨⟨x, hd⟩, e⟩

theorem Uni.repr {U} (h : Uni U) : ∃ t p, U = unitary t p := by
  let t := U.det.arg / 2
  have h2 : cis t ^ 2 = U.det := by
    rw [sq, ← cis_add, show t+t=U.det.arg by unfold t; rarith, cis_arg h.norm_det]
  obtain ⟨p, hp⟩ := (h.cis_smul (-t)).special (by
    rw [det_smul, Fintype.card_fin, ← inv_cis, inv_pow, h2, inv_mul_cancel₀ h.det_ne])
  exact ⟨t,p,by rw [unitary, ← hp, smul_smul, ← cis_add, add_neg_cancel, cis_zero, one_smul]⟩

/-! ### Nonvanishing of the entries -/

private theorem coeff_ne {a b c : V 4} {x y : ℂ}
    (h : asSpin a = x • asSpin b + y • asSpin c)
    (hb : bracket a b ≠ 0) (hc : bracket a c ≠ 0) : x ≠ 0 ∧ y ≠ 0 := by
  have hz {a b : V 4} {t : ℂ} (e : asSpin a = t • asSpin b) :
      bracket a b = 0 := by
    simpa [bracket, e] using (wedge_smul t 1 (asSpin b) (asSpin b))
  constructor
  · rintro rfl; rw [zero_smul, zero_add] at h; exact hc (hz h)
  · rintro rfl; rw [zero_smul, add_zero] at h; exact hb (hz h)

theorem via_ne {X} (h : Good X) (i j) : via X i j ≠ 0 := by
  have h1 := mix_fst X.2 (via X)
  have h2 := mix_snd X.2 (via X)
  rw [mix_via h.det_snd] at h1 h2
  obtain ⟨a,b⟩ := coeff_ne h1
    (h.transverse (show 0 ≠ 2 by decide)).plain (h.transverse (show 0 ≠ 3 by decide)).plain
  obtain ⟨c,d⟩ := coeff_ne h2
    (h.transverse (show 1 ≠ 2 by decide)).plain (h.transverse (show 1 ≠ 3 by decide)).plain
  fin_cases i <;> fin_cases j
  · exact a
  · exact c
  · exact b
  · exact d

/-! ### Reducing a sheet point to a standard slope -/

def slope (t : ℝ) : CM 2 := qmat (arc (2 * Real.arctan t) 0).1

theorem uni_slope (t) : Uni (slope t) := qmat_unitary _

theorem det_slope (t) : (slope t).det = 1 :=
  (det_qmat _).trans (Complex.ofReal_eq_one.mpr (arc ..).2)

/-- Real rotation in terms of the tangent. -/
theorem slope_eq (t) :
    slope t = ((Real.sqrt (1+t^2))⁻¹ : ℝ) • mat2 1 t (-t) 1 := by
  rw [slope, qmat_ab, qa_arc, qb_arc, cis_zero, mul_one, mul_div_cancel_left₀ _
    (by norm_num : (2:ℝ) ≠ 0), Real.cos_arctan, Real.sin_arctan]
  apply mat2_ext <;> simp [mat2, Complex.real_smul, div_eq_mul_inv, mul_comm]

theorem continuous_qmat : Continuous (fun p : S3 ↦ qmat p.1) :=
  (Spin.contDiff_qmat (k := 1)).continuous.comp continuous_subtype_val

theorem continuous_unitary : Continuous (uncurry unitary) :=
  (continuous_cis.comp continuous_fst).smul (continuous_qmat.comp continuous_snd)

theorem continuous_slope : Continuous slope := by
  have h := continuous_qmat.comp (continuous_arc.comp
    (show Continuous (fun t ↦ (2 * Real.arctan t, (0:ℝ))) from
      (continuous_const.mul Real.continuous_arctan).prodMk continuous_const))
  simp only [Function.comp_def, uncurry] at h
  exact h

theorem unitary_euler (z a b θ : ℝ) :
    unitary z (turn a * arc θ 0 * turn b) =
      torM ((z,z) + (a,-a)) * qmat (arc θ 0).1 * torM (b,-b) := by
  rw [unitary, S3.val_mul, qmat_mulQ, S3.val_mul, qmat_mulQ,
    torM_add, torM_same, Matrix.smul_mul, one_mul, Matrix.smul_mul, Matrix.smul_mul,
    qmat_turn, qmat_turn]
  rfl

theorem sandwich_ne {a b U} {i j}
    (h : (torM a * U * torM b) i j ≠ 0) : U i j ≠ 0 := by
  rw [torM, torM, mul_diagonal, diagonal_mul] at h
  intro e; rw [e, mul_zero, zero_mul] at h
  exact h rfl

theorem Uni.standard {U} (h : Uni U) (hne : ∀ i j, U i j ≠ 0) :
    ∃ t, 0 < t ∧ ∃ a b, U = torM a * slope t * torM b := by
  obtain ⟨z, p, he⟩ := h.repr
  let θ := Real.arccos (height p)
  obtain ⟨a,b, hp⟩ := euler_angles p
  rw [hp, unitary_euler] at he
  rw [he] at hne
  have h0 : 0 < θ := by
    refine (Real.arccos_nonneg _).lt_of_ne fun e ↦ ?_
    have n : qb (arc θ 0) ≠ 0 := sandwich_ne (hne 0 1)
    exact n (by rw [qb_arc, (show θ = 0 from e.symm)]; simp)
  have h1 : θ < π := by
    refine (Real.arccos_le_pi _).lt_of_ne fun e ↦ ?_
    have n : qa (arc θ 0) ≠ 0 := sandwich_ne (hne 0 0)
    exact n (by rw [qa_arc, (show θ = π from e), Real.cos_pi_div_two, Complex.ofReal_zero])
  have hl : 0 < θ/2 := by positivity
  have hr : θ/2 < π/2 := by rarith [h1]
  refine ⟨_, Real.tan_pos_of_pos_of_lt_pi_div_two hl hr, (z,z)+(a,-a), (b,-b), ?_⟩
  rw [slope, Real.arctan_tan (by rarith [hl, hr]) hr, show 2*(θ/2)=θ by rarith]
  exact he

def seed (D : Pr) (t : ℝ) : Quad := (mix D (slope t), D)

theorem fault_seed (D t) : fault (seed D t) = 0 := (uni_slope t).fault D

theorem via_seed {D} (h : (asPairMat D).det ≠ 0) (t) :
    via (seed D t) = slope t := via_mix h _

theorem continuous_seed (D) : Continuous (seed D) :=
  ((bil_mix.right D).continuous.comp continuous_slope).prodMk continuous_const

theorem cquad_seed (M D t) :
    cquad M (seed D t) = seed (cpair M D) t :=
  Prod.ext (cpair_mix ..) rfl

theorem sheet_repr {X} (h : Good X) (h0 : fault X = 0) :
    ∃ t, 0 < t ∧ ∃ u D, (asPairMat D).det ≠ 0 ∧ X = Lor.tor u (seed D t) := by
  obtain ⟨t, ht, a, b, he⟩ := (uni_via h.det_snd h0).standard (via_ne h)
  refine ⟨t, ht, (b,-a), phases a X.2, ?_, ?_⟩
  · rw [asPairMat_phases, det_mul]
    exact mul_ne_zero h.det_snd (uni_torM _).det_ne
  · unfold Lor.tor seed quadPhases
    rw [phases_neg_phases, ← mix_torM, ← mix_torM, ← mix_mul, ← mix_mul, ← mul_assoc,
      ← he, mix_via h.det_snd]

/-- To check vanishing on the good sheet, one may start with a seed
for each generic positive `t`, apply a complex invertible left action
and phases, and check at such points (whenever good). The seed output
spinors are arbitrary provided they form an invertible matrix. -/
theorem sheet_vanish {f : Quad → ℂ} (hf : ContinuousOn f good)
    {P : ℝ → Prop} (hp : ∀ t : ℝ, 0 < t → ∃ᶠ r in 𝓝 t, P r)
    (hc : ∀ r, P r → ∃ C, (asPairMat C).det ≠ 0 ∧
      ∀ (M : CM 2) u, M.det ≠ 0 → Good (cquad M (Lor.tor u (seed C r))) →
        f (cquad M (Lor.tor u (seed C r))) = 0)
    {X} (h : Good X) (h0 : fault X = 0) : f X = 0 := by
  obtain ⟨t, ht, u, D, hD, rfl⟩ := sheet_repr h h0
  have htend := ((Lor.ortho_tor u).toLin.continuous.comp (continuous_seed D)).tendsto t
  by_contra hn
  have he := (hf.continuousAt (isOpen_good.mem_nhds h)).eventually_ne hn
  obtain ⟨r, hr, hg, hf⟩ := ((hp t ht).and_eventually
    (htend.eventually (h.eventually.and he))).exists
  obtain ⟨C, hC, hc⟩ := hc r hr
  specialize hc (asPairMat D * (asPairMat C)⁻¹) u (by
    rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero hD (inv_ne_zero hC))
  unfold Lor.tor at hc
  rw [cquad_phases, cquad_seed, cpair_between D hC] at hc
  exact hf (hc hg)

end Sheet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree
