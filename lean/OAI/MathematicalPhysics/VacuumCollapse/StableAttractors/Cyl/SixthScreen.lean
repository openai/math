module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkData
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Dilation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEquivariance

-- internal

/-!
# Screen frame and smooth formulas for the marked ODE

* `screenY`, `screenZ` form a slice orthonormal basis transverse in
  the sense of lying in the ray covector kernel (`screen_decomp`).
* Metric jet formulas (`spin_eq_coeff`, `Squad.field_eq_tape`)
  and joint regularity.
* Dilation identities, and `spin_eq`: angular rate is the screen connection
  coefficient (computed along scaled ray motion; pure dilations don't count).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Extensions
open scoped Est

open scoped Accelerate FastAdditive

open Ray Set _root_.Filter Topology

attribute [local est] CAt.bil CAt.matInv -- internal

/-! ## Gram frame -/

section Screen
variable {g : Mat 4} {p : X 3} {b : ℝ}

-- begin internal

private theorem screenW_time (g : Mat 4) (p : X 3) : screenW g p 0 = 0 := by
  simp only [screenW, Pi.sub_apply, Pi.smul_apply, screen, X.cons_zero, smul_zero, sub_zero]

private theorem screen_coord (p : X 3) (i : Fin 2) :
    screen p i i.succ.succ = 1 :=
  Pi.single_eq_same _ _

-- end internal

theorem screen_pos (hg : Temporal g) (p : X 3) (i : Fin 2) :
    0 < g.bil (screen p i) (screen p i) := /-impl-/ by
  apply hg.pos
  · intro h
    have he := screen_coord p i
    rw [h] at he
    exact zero_ne_one he
  · rw [dtCov_dot]; rfl

theorem screenW_pos (hg : Temporal g) (p : X 3) :
    0 < g.bil (screenW g p) (screenW g p) := /-impl-/ by
  apply hg.pos
  · intro h
    let j := (1 : Fin 2).succ.succ
    have h₀ : screen p 0 j = 0 := rfl
    have he := congrFun h j
    rw [screenW, Pi.sub_apply, Pi.smul_apply, h₀, smul_zero,
      sub_zero, screen_coord] at he
    exact one_ne_zero he
  · rw [dtCov_dot, screenW_time]

theorem screen_smul (hb : b ≠ 0) (p : X 3) : screen (b • p) = screen p := /-impl-/ by
  funext i
  rw [screen, screen, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, ← mul_neg, mul_div_mul_left _ _ hb]

theorem screen_cAt (hp : p 0 ≠ 0) : CAt ⊤ screen p := /-impl-/ by
  unfold screen
  est

theorem screenY_time (g : Mat 4) (p : X 3) : screenY g p 0 = 0 := /-impl-/ by
  rw [screenY, Pi.smul_apply, screen, X.cons_zero, smul_zero]

-- begin internal

private theorem screen_dot (hp : p 0 ≠ 0) (r : ℝ) (i : Fin 2) :
    X.cons r p ⬝ᵥ screen p i = 0 := by
  rw [screen, X.dot_cons, mul_zero, zero_add, X.dot_tail, X.tail_cons,
    dotProduct_single, X.tail_apply, X.cons_zero,
    mul_div_cancel₀ _ hp, mul_one, neg_add_cancel]

private theorem norm_bil {u : X 4} (h : 0 < g.bil u u) :
    let n := (Real.sqrt (g.bil u u))⁻¹
    g.bil (n • u) (n • u) = 1 := by
  dsimp only
  rw [Mat.bil_smul_left, Mat.bil_smul_right,
    smul_smul, smul_eq_mul, ← sq, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

-- end internal

theorem screenY_dot (g : Mat 4) (hp : p 0 ≠ 0) (r : ℝ) :
    X.cons r p ⬝ᵥ screenY g p = 0 := /-impl-/ by
  rw [screenY, dotProduct_smul, screen_dot hp, smul_zero]

theorem screenY_unit (hg : Temporal g) (p : X 3) :
    g.bil (screenY g p) (screenY g p) = 1 := /-impl-/
  norm_bil (screen_pos hg p 0)

theorem screenY_smul (g : Mat 4) (hb : b ≠ 0) (p : X 3) :
    screenY g (b • p) = screenY g p := /-impl-/ by
  rw [screenY, screen_smul hb]; rfl

-- begin internal

private def ynorm (q : Mat 4 × X 3) :=
  (Real.sqrt (q.1.bil (screen q.2 0) (screen q.2 0)))⁻¹

private theorem ynorm_cAt (hg : Temporal g) (hp : p 0 ≠ 0) :
    CAt ⊤ ynorm (g, p) := by
  have h := screen_pos hg p 0
  unfold ynorm
  est_core [screen_cAt hp]
  · exact (Real.sqrt_pos.mpr h).ne'
  · exact h.ne'

-- end internal

theorem screenY_cAt (hg : Temporal g) (hp : p 0 ≠ 0) :
    CAt ⊤ (Function.uncurry screenY) (g, p) := /-impl-/ by
  have h : CAt ⊤ (fun q : Mat 4 × X 3 => screen q.2 0) (g, p) := by est [screen_cAt hp]
  exact (ynorm_cAt hg hp).smul h

theorem screenZ_time (g : Mat 4) (p : X 3) : screenZ g p 0 = 0 := /-impl-/ by
  rw [screenZ, Pi.smul_apply, screenW_time, smul_zero]

theorem screenZ_dot (g : Mat 4) (hp : p 0 ≠ 0) (r : ℝ) :
    X.cons r p ⬝ᵥ screenZ g p = 0 := /-impl-/ by
  rw [screenZ, screenW, dotProduct_smul, dotProduct_sub, dotProduct_smul,
    screen_dot hp, screen_dot hp, smul_zero, sub_zero, smul_zero]

theorem screenZ_unit (hg : Temporal g) (p : X 3) :
    g.bil (screenZ g p) (screenZ g p) = 1 := /-impl-/
  norm_bil (screenW_pos hg p)

theorem screenZ_smul (g : Mat 4) (hb : b ≠ 0) (p : X 3) :
    screenZ g (b • p) = screenZ g p := /-impl-/ by
  unfold screenZ screenW
  rw [screen_smul hb]

theorem screenZ_cAt (hg : Temporal g) (hp : p 0 ≠ 0) :
    CAt ⊤ (Function.uncurry screenZ) (g, p) := /-impl-/ by
  have hw : CAt ⊤ (fun q => screenW q.1 q.2) (g, p) := by
    unfold screenW
    est_core [screen_cAt hp]
    exact (screen_pos hg p 0).ne'
  have h := screenW_pos hg p
  unfold Function.uncurry screenZ
  est_core
  · exact (Real.sqrt_pos.mpr h).ne'
  · exact h.ne'

-- begin internal

private theorem raw_orth (hg : Temporal g) (p : X 3) :
    g.bil (screen p 0) (screenZ g p) = 0 := by
  have h : g.bil (screen p 0) (screenW g p) = 0 := by
    rw [screenW, Mat.bil_sub_right, Mat.bil_smul_right, smul_eq_mul,
      div_mul_cancel₀ _ (screen_pos hg p 0).ne', sub_self]
  rw [screenZ, Mat.bil_smul_right, h, smul_zero]

-- end internal

theorem screen_orth (hg : Temporal g) (p : X 3) :
    g.bil (screenY g p) (screenZ g p) = 0 := /-impl-/ by
  rw [screenY, Mat.bil_smul_left, raw_orth hg, smul_zero]

-- begin internal

private theorem raw_decomp (hp : p 0 ≠ 0) {u : X 4} {r : ℝ} (ht : u 0 = 0)
    (hu : X.cons r p ⬝ᵥ u = 0) :
    ∃ a b : ℝ, u = a • screen p 0 + b • screen p 1 := by
  let v := X.tail (X.tail u)
  let w := v 0 • screen p 0 + v 1 • screen p 1
  have ew : w 0 = u 0 := by
    simp only [w, Pi.add_apply, Pi.smul_apply, screen, X.cons_zero,
      smul_zero, add_zero, ht]
  have tw : X.tail (X.tail w) = v := by
    simp only [w, X.tail_add, X.tail_smul, screen, X.tail_cons]
    rw [funext_iff, Fin.forall_fin_two]
    change v 0*1 + v 1*0 = v 0 ∧ v 0*0 + v 1*1 = v 1
    simp
  have e : X.cons r p ⬝ᵥ w = X.cons r p ⬝ᵥ u := by
    simp only [w, dotProduct_add, dotProduct_smul, screen_dot hp, smul_zero, add_zero, hu]
  rw [X.dot_tail, X.dot_tail (X.cons r p) u, ew, X.tail_cons,
    add_right_inj, X.dot_tail, X.dot_tail p (X.tail u), tw] at e
  exact ⟨_, _, (X.ext_tail ew (X.ext_tail
    (mul_left_cancel₀ hp (add_right_cancel e)) tw)).symm⟩

-- end internal

theorem screen_decomp (hg : Temporal g) (hp : p 0 ≠ 0)
    {u : X 4} {r : ℝ} (ht : u 0 = 0) (hu : X.cons r p ⬝ᵥ u = 0) :
    g.bil (screenY g p) u • screenY g p + g.bil (screenZ g p) u • screenZ g p = u := /-impl-/ by
  obtain ⟨a, b, e⟩ := raw_decomp hp ht hu
  let c := g.bil (screen p 0) (screen p 1) / g.bil (screen p 0) (screen p 0)
  have eu : u = (a + b*c) • screen p 0 + b • screenW g p := by
    change u = _ + b • (screen p 1 - c • screen p 0)
    rw [add_smul, add_assoc, smul_sub, smul_smul, add_sub_cancel, ← e]
  have normed : ∃ y z : ℝ, u = y • screenY g p + z • screenZ g p := by
    unfold screenY screenZ
    exact ⟨_, _, eu.trans (congrArg₂ (· + ·)
      (lift (screen_pos hg p 0)) (lift (screenW_pos hg p)))⟩
  obtain ⟨y, z, rfl⟩ := normed
  have ortho := screen_orth hg p
  simp only [Mat.bil_add_right, Mat.bil_smul_right, screenY_unit hg,
    screenZ_unit hg, hg.lorentz.symm.bil (screenZ g p) (screenY g p),
    ortho, mul_zero, zero_add, add_zero, smul_eq_mul, mul_one]
  where
    lift {v : X 4} {x : ℝ} (h : 0 < g.bil v v) :
        x • v = (x * Real.sqrt (g.bil v v)) • ((Real.sqrt (g.bil v v))⁻¹ • v) := by
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr h).ne', mul_one]

end Screen

/-! ## Local expressions via metric tapes

Obtain smooth dependence of all ODE right-hand sides on metric jets,
using the chain rule first for the Hamilton field then again to linearize.
`spinCoeff` extracts linear dependence of spin on metric derivatives.

We need true derivatives, not just constrained expressions on the
Lorentzian locus. Accordingly the tape identities work under an open
condition `HamOK` that gives differentiability of `ham` even off the
symmetric subspace. The `*_joint` results require this condition only by
way of temporality at the point in question. -/

section Tape

variable {k : ℕ∞} {g : GField} {t : ℝ} {z : Phase 3} {p : X 3}

-- begin internal
-- Inner argument first, to infer the composite left-to-right.

private theorem post {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E} {f : E → F} {g : F → G} (hf : CAt k f x) (hg : CAt k g (f x)) :
    CAt k (fun y => g (f y)) x := hg.chain hf

private theorem ham_null {A : Mat 4} (h : Temporal A) (hp : p ≠ 0) :
    CAt ⊤ (fun q => ham q.1 0 q.2) (A, p) := by
  have he : CAt ⊤ (fun q => (q.1, (0 : ℝ), q.2)) (A, p) := by est
  exact post he (ham_reg h ((radicand_zero_pos h).mpr hp))

-- end internal

theorem HamOK.temporal {A : Mat 4} (h : Temporal A) (hp : p ≠ 0) : HamOK A p := /-impl-/
  (ham_null h hp).lower le_top

theorem HamOK.eventually {A : Mat 4} (h : HamOK A p) :
    ∀ᶠ q in 𝓝 (A, p), HamOK q.1 q.2 := /-impl-/
  CAt.ev h (by simp)

-- begin internal

section Smooth

open Screen

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {A : E → Mat 4} {P : E → X 3} {d : E → Arr3 4}

private theorem rhs_reg (ha : CAt k A x) (hp : CAt k P x) (hd : CAt k d x)
    (hh : CAt (k+1) (fun q => ham q.1 0 q.2) (A x, P x)) :
    CAt k (fun y => dx (A y) (P y)) x ∧
    CAt k (fun y => dp (A y) (P y) (d y)) x := by
  have h : CAt k (fun y => hamDiff (A y) (P y)) x :=
    post (ha.prodMk hp) (hh.fderiv_c le_rfl)
  constructor
  · unfold dx
    est
  · unfold dp
    est

private theorem conn_reg (ha : CAt k A x) (hd : CAt k d x)
    (hne : (A x).det ≠ 0) : CAt k (fun y => Screen.conn (A y) (d y)) x := by
  unfold Screen.conn
  est [show (2 : ℝ) ≠ 0 by norm_num]

private theorem ne_head {p : X 3} (hp : p 0 ≠ 0) : p ≠ 0 := by
  rintro rfl
  exact hp rfl

private theorem rate_reg (ha : CAt ⊤ A x) (hp : CAt ⊤ P x) (hd : CAt ⊤ d x)
    (ht : Temporal (A x)) (hn : P x 0 ≠ 0) :
    CAt ⊤ (fun y => Screen.rate (A y) (P y) (d y)) x := by
  obtain ⟨hx, hv⟩ := rhs_reg ha hp hd ((ham_null ht (ne_head hn)).lower le_top)
  have hc := conn_reg ha hd ht.lorentz.det
  have hz : CAt ⊤ (fun y => screenZ (A y) (P y)) x :=
    post (ha.prodMk hp) (screenZ_cAt ht hn)
  have h₀ := CAt.pi_iff.mp (screen_cAt hn) 0
  have hy := post hp h₀
  have hder := post hp (h₀.fderiv_c (l := ⊤) le_top)
  have pos := screen_pos ht (P x) 0
  dsimp only [Screen.rate]
  est_core
  · exact (Real.sqrt_pos.mpr pos).ne'
  · exact pos.ne'

end Smooth

-- end internal

theorem spinCoeff_cAt {A : Mat 4} (h : Temporal A) (hp : p 0 ≠ 0) :
    CAt ⊤ (Function.uncurry spinCoeff) (A, p) := /-impl-/ by
  have h₁ : CAt ⊤ (Function.uncurry (fun q => Screen.rate q.1 q.2)) ((A, p), 0) :=
    rate_reg (by est) (by est) (by est) h hp
  exact h₁.fderiv contDiffAt_const (by simp)

-- begin internal

private theorem rate_smul (A : Mat 4) (p : X 3) (d) (c : ℝ) :
    Screen.rate A p (c • d) = c • Screen.rate A p d := by
  have dp : Screen.dp A p (c • d) = c • Screen.dp A p d := by
    funext i
    rw [Pi.smul_apply, Screen.dp, Screen.dp, smul_neg, ← map_smul,
      Prod.smul_mk, smul_zero]; rfl
  have conn : Screen.conn A (c • d) = c • Screen.conn A d := by
    funext k i j
    simp only [Pi.smul_apply, Screen.conn, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [← smul_add, ← smul_sub, mul_smul_comm, smul_div_assoc]
  dsimp only [Screen.rate]
  rw [dp, conn, map_smul]
  simp only [Pi.smul_apply, Mat.smul_bil]
  rw [← smul_div_assoc, smul_neg, ← Mat.bil_smul_right, smul_add]
  rfl

-- Linearity in metric derivatives: smooth and homogeneous of degree one.

private theorem coeff_apply (A : Mat 4) (p : X 3) (d) :
    spinCoeff A p d = Screen.rate A p d := by
  have hd : CAt 1 (Screen.rate A p) 0 := by
    unfold Screen.rate Screen.conn Screen.dp
    simp only [div_eq_mul_inv]
    est
  have h := hd.diff1.along_line d
  simp only [zero_add, rate_smul] at h
  have db := (hasDerivAt_id' (0 : ℝ)).smul_const (Screen.rate A p d)
  rw [one_smul] at db
  exact h.unique db

private def devent : Phase 3 →L[ℝ] X 4 :=
  (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((0 : Phase 3 →L[ℝ] ℝ).prod (ContinuousLinearMap.fst _ _ _))

private theorem event_der {z : Phase 3} : HasFDerivAt (event t) devent z := by
  exact (X.consEquiv 3).toContinuousLinearEquiv.hasFDerivAt.comp z
    ((hasFDerivAt_const t z).prodMk (ContinuousLinearMap.fst ..).hasFDerivAt)

private theorem event_axis (i : Fin 3) :
    devent (axis (Phase 3) (.inl i)) = axis (X 4) i.succ := by
  change X.cons 0 (Pi.single i 1) = Pi.single i.succ 1
  funext j
  cases j using Fin.cases <;> simp [Pi.single_apply]

private theorem rhs_formula (h : HamOK (g (event t z)) z.2)
    (hg : CAt 1 g (event t z)) :
    rhs g 0 t z =
      (Screen.dx (g (event t z)) z.2,
       Screen.dp (g (event t z)) z.2 (fun i => pd i g (event t z))) := by
  have h₁ := (hg.diff1.hasFDerivAt.comp z event_der).prodMk
    (ContinuousLinearMap.snd ℝ (X 3) (X 3)).hasFDerivAt
  have h₂ := (CAt.diff h (by norm_num)).hasFDerivAt
  have hh := h₂.comp (f := fun w => (g (event t w), w.2)) z h₁
  have eq (j) : pd j (H g 0 t) z =
      Screen.hamDiff (g (event t z)) z.2
        (fderiv ℝ g (event t z) (devent (axis _ j)), (axis (Phase 3) j).2) := by
    exact DFunLike.congr_fun hh.fderiv (axis _ j)
  unfold rhs hamil
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> dsimp only
  · have e : devent (axis _ (.inr i)) = 0 := X.cons_zero_zero
    rw [eq, e, map_zero]; rfl
  · rw [eq, event_axis]; rfl

-- end internal

theorem spin_eq_coeff (h : HamOK (g (event t z)) z.2) (hg : CAt 1 g (event t z)) :
    spin g t z = spinCoeff (g (event t z)) z.2 (fun i => pd i g (event t z)) := /-impl-/ by
  dsimp only [spin]
  rw [coeff_apply, rhs_formula h hg]; rfl

-- begin internal

private theorem dTape_reg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → MetricTape 1} {x : E} (hf : CAt k f x) :
    CAt k (fun y i => ((f y).slice i).value) x :=
  CAt.pi_iff.mpr fun i =>
    post (post hf (Tape.cAt_slice _ i)) (Tape.cAt_value _)

private theorem driveTape_reg {J : MetricTape 1}
    (hh : CAt (k+1) (fun q => ham q.1 0 q.2) (J.value, p)) (κ : ℝ) :
    CAt k (fun q => driveTape q.1 q.2.1 q.2.2) (J, p, κ) := by
  have ht : CAt k (fun q => q.1) (J, p, κ) := by est
  have hp : CAt k (fun q => q.2.1) (J, p, κ) := by est
  obtain ⟨hx, hp'⟩ := rhs_reg (post ht (Tape.cAt_value _)) hp (dTape_reg ht) hh
  unfold driveTape
  est

-- end internal

theorem spinTape_cAt {J : MetricTape 1} (h : Temporal J.value) (hp : p 0 ≠ 0) :
    CAt ⊤ (Function.uncurry spinTape) (J, p) := /-impl-/ by
  have ht : CAt ⊤ (fun q => q.1) (J, p) := by est
  exact rate_reg (post ht (Tape.cAt_value _)) (by est)
    (dTape_reg ht) h hp

theorem spin_eq_tape (h : HamOK (g (event t z)) z.2) (hg : CAt 1 g (event t z)) :
    spin g t z = spinTape (tape 1 g (event t z)) z.2 := /-impl-/ by
  rw [spin_eq_coeff h hg, coeff_apply]
  rfl

theorem driveTape_cAt {J : MetricTape 1} (h : Temporal J.value) (hp : p ≠ 0) (κ : ℝ) :
    CAt ⊤ (fun q => driveTape q.1 q.2.1 q.2.2) (J, p, κ) := /-impl-/
  driveTape_reg ((ham_null h hp).lower le_top) κ

theorem drive_eq_tape (h : HamOK (g (event t z)) z.2) (hg : CAt 1 g (event t z)) (κ : ℝ) :
    drive g κ t z = driveTape (tape 1 g (event t z)) z.2 κ := /-impl-/ by
  rw [drive, rhs_formula h hg, Prod.mk_add_mk, add_zero]
  rfl

variable {a : Squad}

theorem Squad.fieldTape_cAt {J : MetricTape 2} (h : Temporal J.value)
    (hp : a.1.2 0 ≠ 0) (v : Rates) :
    CAt ⊤ (fun q => Squad.fieldTape q.1 q.2.1 q.2.2) (J, v, a) := /-impl-/ by
  have one : 1 ≤ (2 : ℕ) := by decide
  have ht : CAt ⊤ (fun q => q.1) (J, v, a) := by est
  have hu := post ht (Tape.cAt_trunc _ one)
  have hm : CAt ⊤ (fun q => q.2.2.1.2) (J, v, a) := by est
  have hv : CAt ⊤ (fun q => Rates.κ q.2.1) (J, v, a) := by unfold Rates.κ; est
  have h' : Temporal (J.trunc one).value := h
  have hs := post (hu.prodMk hm) (spinTape_cAt h' hp)
  have hd := driveTape_cAt h' (ne_head hp) v.κ
  have hf := post (hu.prodMk (hm.prodMk hv)) (hd.fderiv_c (l := ⊤) le_top)
  have sl (i) := post ht (Tape.cAt_slice _ i)
  dsimp only [Squad.fieldTape]
  refine (post (hu.prodMk (hm.prodMk hv)) hd).prodMk
    (ContDiffAt.prodMk (CAt.pi_iff.mpr fun i => ?_) (hs.sub ?_))
  · unfold driveDiffTape event Rates.b
    est
  · change CAt ⊤ (fun q => q.2.1 3) (J, v, a)
    est

-- begin internal

private theorem diff_eq (h : HamOK (g (event t z)) z.2)
    (hg : CAt 2 g (event t z)) (κ : ℝ) (w : Phase 3) :
    fderiv ℝ (drive g κ t) z w = driveDiffTape (tape 2 g (event t z)) z.2 κ w := by
  have he := event_der (t := t) (z := z)
  let F u := (tape 1 g (event t u), u.2, κ)
  let D := fun q : MetricTape 1 × X 3 × ℝ => driveTape q.1 q.2.1 q.2.2
  have eq : drive g κ t =ᶠ[𝓝 z] D ∘ F := by
    have hc : ContinuousAt (fun u => (g (event t u), u.2)) z :=
      (hg.continuousAt.comp he.continuousAt).prodMk continuousAt_snd
    filter_upwards [hc.eventually h.eventually,
      he.continuousAt.eventually ((hg.lower (by norm_num : 1 ≤ (2 : ℕ∞))).ev (by simp))]
      with u hu hv
    exact drive_eq_tape hu hv κ
  have hf := ((hg.tape (l := 1) 1 le_rfl).diff1.hasFDerivAt.comp z he).prodMk
    ((ContinuousLinearMap.snd ℝ (X 3) (X 3)).hasFDerivAt.prodMk (hasFDerivAt_const κ z))
  have hd : CAt 1 D (F z) := by apply driveTape_reg; exact h
  rw [eq.fderiv_eq, (hd.diff1.hasFDerivAt.comp z hf).fderiv]
  change fderiv ℝ D (F z)
    (fderiv ℝ (tape 1 g) (event t z) (event 0 w), w.2, 0) = _
  unfold driveDiffTape
  rw [trunc_tape, fderiv_eq_sum (tape 1 g)]
  simp only [pd_tape (n := 1) hg]
  rfl

-- end internal

theorem Squad.field_eq_tape (h : HamOK (g (event t a.1)) a.1.2)
    (hg : CAt 2 g (event t a.1)) (v : Rates) :
    field g v t a = fieldTape (tape 2 g (event t a.1)) v a := /-impl-/ by
  have hg1 := hg.lower (l := 1) (by norm_num)
  dsimp only [field, fieldTape]
  simp only [diff_eq h hg, spin_eq_tape h hg1, trunc_tape]
  rw [drive_eq_tape h hg1]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {G : P → GField} {s : P}

-- begin internal

private theorem tape_prereq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : E} {f : E → P × X 4} {p : E → X 3}
    (n : ℕ) (hf : CAt k f y) (hp : CAt k p y)
    (hg : CAt (k+n) (Function.uncurry G) (f y))
    (ht : Temporal (G (f y).1 (f y).2)) (hn : p y ≠ 0) :
    CAt k (fun u => tape n (G (f u).1) (f u).2) y ∧
    (∀ᶠ u in 𝓝 y, HamOK (G (f u).1 (f u).2) (p u) ∧ CAt n (G (f u).1) (f u).2) := by
  refine ⟨post hf (hg.tape_joint n le_rfl), ?_⟩
  have hc := (hg.continuousAt.comp hf.continuousAt).prodMk hp.continuousAt
  filter_upwards [hc.eventually (HamOK.temporal ht hn).eventually,
    hf.continuousAt.eventually ((hg.lower le_add_self).ev_nat)] with u h₁ h₂
  have hi : CAt n (fun x => ((f u).1, x)) (f u).2 := by est
  have hc' := post hi h₂
  exact ⟨h₁, hc'⟩

-- end internal

theorem spin_cAt_joint (h : CAt (k+1) (Function.uncurry G) (s, event t z))
    (ht : Temporal (G s (event t z))) (hp : z.2 0 ≠ 0) :
    CAt k (fun q => spin (G q.1) q.2.1 q.2.2) (s, t, z) := /-impl-/ by
  have hf : CAt k (fun q => (q.1, event q.2.1 q.2.2)) (s, t, z) := by unfold event; est
  have hm : CAt k (fun q => q.2.2.2) (s, t, z) := by est
  obtain ⟨hj, he⟩ := tape_prereq 1 hf hm h ht (ne_head hp)
  have hs := spinTape_cAt (J := tape 1 (G s) (event t z)) ht hp
  apply (post (hj.prodMk hm) (hs.lower le_top)).congr
  exact he.mono fun _ hu => spin_eq_tape hu.1 hu.2

theorem drive_cAt_joint (h : CAt (k+1) (Function.uncurry G) (s, event t z))
    (ht : Temporal (G s (event t z))) (hp : z.2 ≠ 0) (κ : ℝ) :
    CAt k (fun q => drive (G q.1) q.2.1 q.2.2.1 q.2.2.2) (s, κ, t, z) := /-impl-/ by
  have hf : CAt k (fun q => (q.1, event q.2.2.1 q.2.2.2)) (s, κ, t, z) := by unfold event; est
  have hm : CAt k (fun q => q.2.2.2.2) (s, κ, t, z) := by est
  have hv : CAt k (fun q => q.2.1) (s, κ, t, z) := by est
  obtain ⟨hj, he⟩ := tape_prereq 1 hf hm h ht hp
  have hs := driveTape_cAt (J := tape 1 (G s) (event t z)) ht hp κ
  apply (post (hj.prodMk (hm.prodMk hv)) (hs.lower le_top)).congr
  exact he.mono fun _ hu => drive_eq_tape hu.1 hu.2 _

theorem Squad.field_cAt_joint (h : CAt (k+2) (Function.uncurry G) (s, event t a.1))
    (ht : Temporal (G s (event t a.1))) (hp : a.1.2 0 ≠ 0) (v : Rates) :
    CAt k (fun q => Squad.field (G q.1) q.2.1 q.2.2.1 q.2.2.2) (s, v, t, a) := /-impl-/ by
  have hf : CAt k (fun q => (q.1, event q.2.2.1 q.2.2.2.1)) (s, v, t, a) := by unfold event; est
  have hm : CAt k (fun q => q.2.2.2.1.2) (s, v, t, a) := by est
  have hv : CAt k (fun q => (q.2.1, q.2.2.2)) (s, v, t, a) := by est
  obtain ⟨hj, he⟩ := tape_prereq 2 hf hm h ht (ne_head hp)
  have hs := fieldTape_cAt (J := tape 2 (G s) (event t a.1)) ht hp v
  apply (post (hj.prodMk hv) (hs.lower le_top)).congr
  exact he.mono fun _ hu => field_eq_tape hu.1 hu.2 _

-- begin internal

private theorem extra_param {x : X 4} (h : CAt k g x) :
    CAt k (Function.uncurry (fun _ : ℝ => g)) (0, x) :=
  h.comp _ contDiffAt_snd

-- end internal

theorem spin_cAt (h : CAt (k+1) g (event t z)) (ht : Temporal (g (event t z)))
    (hp : z.2 0 ≠ 0) :
    CAt k (Function.uncurry (spin g)) (t, z) := /-impl-/ by
  have hf : CAt k (fun q => ((0 : ℝ), q)) (t, z) := by est
  have hh := post hf (spin_cAt_joint (extra_param h) ht hp)
  exact hh

theorem drive_cAt (h : CAt (k+1) g (event t z)) (ht : Temporal (g (event t z)))
    (hp : z.2 ≠ 0) (κ : ℝ) :
    CAt k (Function.uncurry (drive g κ)) (t, z) := /-impl-/ by
  have hf : CAt k (fun q => ((0 : ℝ), κ, q)) (t, z) := by est
  have hh := post hf (drive_cAt_joint (extra_param h) ht hp κ)
  exact hh

theorem Squad.field_cAt (h : CAt (k+2) g (event t a.1)) (ht : Temporal (g (event t a.1)))
    (hp : a.1.2 0 ≠ 0) (v : Rates) :
    CAt k (fun q => Squad.field g q.2.1 q.1 q.2.2) (t, v, a) := /-impl-/ by
  have hf : CAt k (fun q => ((0 : ℝ), q.2.1, q.1, q.2.2)) (t, v, a) := by est
  have hh := post hf (field_cAt_joint (extra_param h) ht hp v)
  exact hh

end Tape

/-! ## Homogeneity and the geometric interpretation of spin -/

section Identities
variable {g : GField} {t : ℝ} {z : Phase 3}

/-- The momentum dilation CLM in dimension 3. -/
def dilMap (b : ℝ) : Phase 3 →L[ℝ] Phase 3 := dilL b

def radialMap : Phase 3 →L[ℝ] Phase 3 :=
  (0 : Phase 3 →L[ℝ] X 3).prod (ContinuousLinearMap.snd _ _ _)

theorem dilMap_eq (b : ℝ) : ⇑(dilMap b) = dil b := rfl

theorem radialMap_eq (z : Phase 3) : radialMap z = (0, z.2) := rfl

theorem deriv_dilMap (b : ℝ) : HasDerivAt dilMap radialMap b := /-impl-/ by
  have eq : dilMap = fun b => dilMap 0 + b • radialMap := by
    funext b
    apply ContinuousLinearMap.ext
    intro z
    change (z.1, b • z.2) = (z.1, (0 : ℝ) • z.2) + b • (0, z.2)
    rw [zero_smul, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add]
  rw [eq]
  exact (hasDerivAt_affine (dilMap 0) radialMap b :)

theorem deriv_dil (z : Phase 3) (b : ℝ) :
    HasDerivAt (fun r => dil r z) (radialMap z) b := /-impl-/
  (ContinuousLinearMap.apply ℝ (Phase 3) z).hasFDerivAt.comp_hasDerivAt _
    (deriv_dilMap b)

theorem drive_eq_rhs (g : GField) (κ t : ℝ) (x : Phase 3) :
    drive g κ t x = rhs g 0 t x + κ • radialMap x := /-impl-/ by
  rw [drive, radialMap_eq, Prod.smul_mk, smul_zero]

theorem deriv_dil_path {v : ℝ → Phase 3} {t : ℝ} {w : Phase 3}
    (dv : HasDerivAt v w t) {b : ℝ → ℝ} {κ : ℝ}
    (db : HasDerivAt b (κ * b t) t) :
    HasDerivAt (fun s => dil (b s) (v s)) (dil (b t) (w + κ • radialMap (v t))) t := /-impl-/ by
  have h := ((deriv_dilMap _).scomp t db).clm_apply dv
  rw [← dilMap_eq (b t), map_add, add_comm]
  have eq (a) (x) : dilMap a (radialMap x) = a • radialMap x := by
    rw [dilMap_eq, radialMap_eq, Prod.smul_mk, smul_zero]; rfl
  rw [map_smul, eq, smul_smul]
  exact h

-- begin internal

private theorem raw_diff {p : X 3} (hp : p 0 ≠ 0) :
    DifferentiableAt ℝ (fun q => screen q 0) p :=
  (CAt.pi_iff.mp (screen_cAt hp) 0).diff le_top

private theorem raw_fderiv (hp : z.2 0 ≠ 0) (κ : ℝ) :
    let D := fderiv ℝ (fun q => screen q 0) z.2
    D (drive g κ t z).2 = D (rhs g 0 t z).2 := by
  intro D
  have h : D z.2 = 0 := by
    have he := (hasDerivAt_id' (1 : ℝ)).smul_const z.2
    rw [one_smul] at he
    refine ((raw_diff hp).along_path he (one_smul ..)).unique
      ((hasDerivAt_const _ (screen z.2 0)).congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)] with r hr
    exact congrFun (screen_smul (ne_of_gt hr) _) 0
  rw [drive, Prod.snd_add, map_add]
  change _ + D (κ • z.2) = _
  rw [map_smul, h, smul_zero, add_zero]

private theorem scale_entry {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : E → ℝ} {Y : E → X 4} {D : E →L[ℝ] X 4} {x : E} {A : Mat 4} {Z : X 4}
    (C : X 4 → X 4) (hc : ∀ b : ℝ, ∀ u, C (b • u) = b • C u)
    (hn : DifferentiableAt ℝ n x) (hy : HasFDerivAt Y D x)
    (hz : A.bil Z (Y x) = 0) (v : E) :
    n x * (- A.bil Z (D v + C (Y x))) =
    - A.bil Z (fderiv ℝ (n • Y) x v + C (n x • Y x)) := by
  rw [(hn.hasFDerivAt.smul hy).fderiv, hc]
  change _ = - A.bil Z (n x • D v + fderiv ℝ n x v • Y x + _)
  rw [add_right_comm, ← smul_add, Mat.bil_add_right A Z (_ • _),
    Mat.bil_smul_right, Mat.bil_smul_right, hz, smul_zero, add_zero, smul_eq_mul, mul_neg]

-- end internal

/-- Angular rate as screen connection coefficient. -/
theorem spin_eq (h : TemporalAt 1 g (event t z)) (hp : z.2 0 ≠ 0) (κ : ℝ) :
    let Y (w : ℝ × Phase 3) := screenY (g (event w.1 w.2)) w.2.2
    let Z := screenZ (g (event t z)) z.2
    let v := drive g κ t z
    spin g t z = - (g (event t z)).bil Z (fderiv ℝ Y (t, z) (1, v) +
      fun i => (christ g (event t z) i).bil (event 1 v) (Y (t, z))) := /-impl-/ by
  intro Y Z v
  let C u i := (christ g (event t z) i).bil (event 1 v) u
  have hc (b : ℝ) (u) : C (b • u) = b • C u := funext fun i => Mat.bil_smul_right ..
  have hx : CAt 1 (fun w => event w.1 w.2) (t, z) := by unfold event; est
  let π : ℝ × Phase 3 →L[ℝ] X 3 :=
    (ContinuousLinearMap.snd _ _ _).comp (ContinuousLinearMap.snd _ _ _)
  let n (w : ℝ × Phase 3) := ynorm (g (event w.1 w.2), w.2.2)
  have hn : DifferentiableAt ℝ n (t, z) := by
    have hpj : CAt 1 (fun w => w.2.2) (t, z) := by est
    have h' := post ((post hx h.smooth).prodMk hpj)
      ((ynorm_cAt h.temporal hp).lower le_top)
    exact h'.diff1
  have hy := (raw_diff hp).hasFDerivAt.comp (t, z) (f := ⇑π) π.hasFDerivAt
  have hz : (g (event t z)).bil Z (screen z.2 0) = 0 :=
    (h.temporal.lorentz.symm.bil ..).trans (raw_orth h.temporal _)
  have ev : X.cons 1 (rhs g 0 t z).1 = event 1 v := by
    simp only [event, v, drive, Prod.fst_add, add_zero]
  apply Eq.trans _ (scale_entry C hc hn hy hz (1, v))
  dsimp only [spin]
  rw [ev, div_eq_inv_mul, ← raw_fderiv hp κ]
  rfl

-- begin internal

private theorem raw_dil (p : X 3) {b : ℝ} (hb : b ≠ 0) (u : X 3) :
    fderiv ℝ (fun q => screen q 0) (b • p) (b • u) =
      fderiv ℝ (fun q => screen q 0) p u :=
  fderiv_intertwines (x := p) (f := fun q => screen q 0) (g := fun q => screen q 0)
    (.smulLeft (Units.mk0 b hb)) (.refl ℝ _)
    (Eventually.of_forall fun y => congrFun (screen_smul hb y) 0) u

-- end internal

/-- Stated on screen domain (hypothesis not needed with totalized derivatives). -/
theorem spin_dil (g : GField) (t : ℝ) (_hp : z.2 0 ≠ 0) {b : ℝ} (hb : 0 < b) :
    spin g t (dil b z) = spin g t z := /-impl-/ by
  dsimp only [spin]
  rw [rhs_dil _ hb]
  dsimp only [event, dil]
  rw [raw_dil _ hb.ne', screen_smul hb.ne', screenZ_smul _ hb.ne']

theorem drive_dil (g : GField) (κ t : ℝ) (z : Phase 3) {b : ℝ} (hb : 0 < b) :
    drive g κ t (dil b z) = dil b (drive g κ t z) := /-impl-/ by
  rw [drive, rhs_dil _ hb, drive]
  dsimp only [dil, Prod.fst_add, Prod.snd_add]
  rw [Prod.mk_add_mk, smul_add, smul_comm κ]

theorem drive_diff (h : TemporalAt 2 g (event t z)) (hp : z.2 ≠ 0) (κ : ℝ) :
    DifferentiableAt ℝ (drive g κ t) z := /-impl-/ by
  have hf : CAt 1 (fun u => (t, u)) z := by est
  exact (post hf (drive_cAt h.smooth h.temporal hp κ)).diff1

theorem fderiv_drive_dil {κ : ℝ} {w : Phase 3} {b : ℝ} (hb : 0 < b) :
    fderiv ℝ (drive g κ t) (dil b z) (dil b w) =
      dil b (fderiv ℝ (drive g κ t) z w) := /-impl-/
  fderiv_intertwines (x := z) (f := drive g κ t) (g := drive g κ t)
    (dilEquiv hb.ne') (dilEquiv hb.ne') (Eventually.of_forall fun u => drive_dil g κ t u hb) w

theorem fderiv_drive_radial (h : TemporalAt 2 g (event t z)) (hp : z.2 ≠ 0) (κ : ℝ) :
    fderiv ℝ (drive g κ t) z (0, z.2) = (0, (drive g κ t z).2) := /-impl-/ by
  refine ((drive_diff h hp κ).along_path (deriv_dil z 1) (dil_one z)).unique
    ((deriv_dil (drive g κ t z) 1).congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)] with b hb
  exact drive_dil _ _ _ _ hb

-- begin internal

private theorem periodic_christ {L : ℝ} (h : Periodic g L) :
    Periodic (christ g) L := by
  intro x
  unfold christ pd
  rw [h, Function.Periodic.fderiv_real h]

-- end internal

theorem Periodic.spin {L : ℝ} (h : Periodic g L) :
    Function.Periodic (Cyl.spin g) L := /-impl-/ by
  intro t
  funext z
  have he : event (t+L) z = event t z + X.cons L 0 := by
    rw [event, event, ← X.cons_add, add_zero]
  dsimp only [Cyl.spin]
  rw [he, h, periodic_christ h, rhs_periodic h]

theorem Periodic.drive {L : ℝ} (h : Periodic g L) (κ : ℝ) :
    Function.Periodic (Cyl.drive g κ) L := /-impl-/ by
  intro t
  funext z
  rw [Cyl.drive, rhs_periodic h]; rfl

theorem Periodic.field {L : ℝ} (h : Periodic g L) (v : Rates) :
    Function.Periodic (Squad.field g v) L := /-impl-/ by
  intro t
  funext a
  unfold Squad.field
  rw [h.drive, h.spin]

end Identities

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
