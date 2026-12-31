module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralDefs

/-!
# Joint-degree spectral algebra

Contract `JointAPI` for the tensor spectral multipliers, including the TT
projection. We deliberately allow arbitrary, need not be continuous, profiles
here. All formulas hold as matrix identities with no vector hypotheses;
these multipliers are row-finite and column-finite.

`jointDegree`: joint multiplier on space; `cjoint` on spacetime.
`joint_norm`: normalize an expression to these multipliers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro
open S3 (deg)
open scoped ComplexConjugate

/-- Allowed pairs of right and left degrees. Only a necessary condition. -/
def degreeOK (m k : ℕ) : Prop :=
  k ≤ m + 4 ∧ m ≤ k + 4 ∧ m % 2 = k % 2

theorem degreeOK_symm {m k : ℕ} (h : degreeOK m k) : degreeOK k m :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem one_le_waveFreq (m k : ℕ) : 1 ≤ waveFreq m k := by
  unfold waveFreq
  omega

theorem waveFreq_comm (m k : ℕ) : waveFreq m k = waveFreq k m := by
  unfold waveFreq
  rw [Nat.add_comm m]

theorem degreeOK_waveFreq {m k} (h : degreeOK m k) :
    2 * waveFreq m k = m + k + 2 ∧
    waveFreq m k ≤ m + 3 ∧ m ≤ waveFreq m k + 1 := by
  unfold degreeOK at h
  unfold waveFreq
  omega

/-- The projection for one sign and pair of degrees. -/
def jointProj (s : Sense) (m k : ℕ) : SOp WaveIx WaveIx :=
  jointDegree fun t i j => if (t, i, j) = (s, m, k) then 1 else 0

/-- Spacetime joint spectral multiplier: profile arguments are sign,
temporal frequency label, right degree, left degree. -/
def cjoint (f : Sense → ℤ → ℕ → ℕ → ℂ) : COp WaveIx WaveIx :=
  fiberOp fun l => jointDegree fun s => f s l

/-- The projection for one sign, temporal mode and pair of degrees. -/
def cjointProj (s : Sense) (l : ℤ) (m k : ℕ) : COp WaveIx WaveIx :=
  cjoint fun t n i j => if (t, n, i, j) = (s, l, m, k) then 1 else 0

theorem csp_eq (f : Sense → ℤ → ℕ → ℂ) :
    csp f = cjoint fun s l m k => f s l (waveFreq m k) := by
  unfold csp sp
  rfl

theorem sp_eq (f : Sense → ℕ → ℂ) :
    sp f = jointDegree fun s m k => f s (waveFreq m k) := by
  unfold sp
  rfl

theorem projectTT_eq :
    projectTT = cjoint fun _ _ m k => if m + 4 = k ∨ k + 4 = m then 1 else 0 :=
  rfl

theorem shelOp_eq (s : Sense) :
    shelOp s = jointDegree fun _ m k =>
      if (s = .pos ∧ m + 4 = k) ∨ (s = .neg ∧ k + 4 = m) then 1 else 0 := by
  cases s <;> simp [shelOp]

theorem helOp_eq (s : Sense) :
    helOp s = cjoint fun _ _ m k =>
      if (s = .pos ∧ m + 4 = k) ∨ (s = .neg ∧ k + 4 = m) then 1 else 0 := by
  unfold helOp cjoint
  rw [shelOp_eq]

theorem cjoint_def (f : Sense → ℤ → ℕ → ℕ → ℂ) :
    cjoint f = fiberOp fun l => jointDegree fun s => f s l := rfl

attribute [irreducible] cjoint

class JointAPI : Prop where
  continuous_jointDegree (f : ℝ → Sense → ℕ → ℕ → ℂ)
    (hf : ∀ s m k, degreeOK m k → Continuous (fun t => f t s m k)) (q p) :
    Continuous fun t => (jointDegree (f t)).get q p

  jointDegree_left (f : Sense → ℕ → ℂ) :
    (jointDegree fun s _ => f s) = leftDegree f

  jointDegree_congr {f g : Sense → ℕ → ℕ → ℂ}
    (h : ∀ s m k, degreeOK m k → f s m k = g s m k) :
    jointDegree f = jointDegree g
  jointDegree_right (f : Sense → ℕ → ℂ) :
    (jointDegree fun s m _ => f s m) =
      MatOp.diag fun p => f p.2.1 (deg p.1)
  jointDegree_zero : (jointDegree fun _ _ _ => 0) = 0
  jointDegree_one : (jointDegree fun _ _ _ => 1) = 1
  jointDegree_add (f g : Sense → ℕ → ℕ → ℂ) :
    jointDegree f + jointDegree g = jointDegree fun s m k => f s m k + g s m k
  jointDegree_sub (f g : Sense → ℕ → ℕ → ℂ) :
    jointDegree f - jointDegree g = jointDegree fun s m k => f s m k - g s m k
  jointDegree_neg (f : Sense → ℕ → ℕ → ℂ) :
    -jointDegree f = jointDegree fun s m k => -f s m k
  jointDegree_smul (z : ℂ) (f : Sense → ℕ → ℕ → ℂ) :
    z • jointDegree f = jointDegree fun s m k => z * f s m k
  jointDegree_sum {α : Type} (s' : Finset α) (f : α → Sense → ℕ → ℕ → ℂ) :
    ∑ i ∈ s', jointDegree (f i) = jointDegree fun s m k => ∑ i ∈ s', f i s m k
  jointDegree_mul (f g : Sense → ℕ → ℕ → ℂ) :
    jointDegree f ⊚ jointDegree g = jointDegree fun s m k => f s m k * g s m k
  dag_jointDegree (f : Sense → ℕ → ℕ → ℂ) :
    (jointDegree f)† = jointDegree fun s m k => conj (f s m k)
  sbarMat_jointDegree (f : Sense → ℕ → ℕ → ℂ) :
    sbarMat (jointDegree f) = jointDegree fun s m k => conj (f s m k)
  rowFin_jointDegree (f : Sense → ℕ → ℕ → ℂ) : (jointDegree f).RowFin
  colFin_jointDegree (f : Sense → ℕ → ℕ → ℂ) : (jointDegree f).ColFin
  jointDegree_support (f : Sense → ℕ → ℕ → ℂ) {q p} (h : (jointDegree f).get q p ≠ 0) :
    q.2.1 = p.2.1 ∧
    deg q.1 = deg p.1 ∧
    ∃ k, degreeOK (deg p.1) k ∧ f p.2.1 (deg p.1) k ≠ 0
  jointProj_ext {x y : SField WaveIx}
    (h : ∀ s m k, degreeOK m k → jointProj s m k x = jointProj s m k y) : x = y
  mbd_jointDegree {w v : Wt (S3.Freq × WaveIx)} {A : ℝ}
    (f : Sense → ℕ → ℕ → ℂ) (hA : 0 ≤ A)
    (h : ∀ (q p : S3.Freq × WaveIx) k, q.2.1 = p.2.1 →
      deg q.1 = deg p.1 → degreeOK (deg p.1) k →
      v q * ‖f p.2.1 (deg p.1) k‖ ≤ A * w p) :
    MBd w v (jointDegree f) A

  sreflectWave_sq (r) : sreflectWave r ⊚ sreflectWave r = 1
  dag_sreflectWave (r) : (sreflectWave r)† = sreflectWave r
  sbarMat_sreflectWave (r) : sbarMat (sreflectWave r) = sreflectWave r
  sreflectWave_cross :
    sreflectWave .inversion ⊚ sreflectWave .wall = soppositeOp
  rowFin_sreflectWave (r) : (sreflectWave r).RowFin
  colFin_sreflectWave (r) : (sreflectWave r).ColFin
  sreflectWave_mul_jointDegree (r) (f : Sense → ℕ → ℕ → ℂ) :
    sreflectWave r ⊚ jointDegree f = (jointDegree fun s m k => f s k m) ⊚ sreflectWave r
  sreflectWave_support (r) {q p} (h : (sreflectWave r).get q p ≠ 0) :
    q.2.1 = p.2.1 ∧ degreeOK (deg p.1) (deg q.1)
  mbd_sreflectWave {w v : Wt (S3.Freq × WaveIx)} {A : ℝ}
    (r) (hA : 0 ≤ A)
    (h : ∀ (q p : S3.Freq × WaveIx), q.2.1 = p.2.1 →
      degreeOK (deg p.1) (deg q.1) → v q ≤ A * w p) :
    MBd w v (sreflectWave r) A

  cjoint_congr {f g : Sense → ℤ → ℕ → ℕ → ℂ}
    (h : ∀ s l m k, degreeOK m k → f s l m k = g s l m k) :
    cjoint f = cjoint g
  cjoint_right (f : Sense → ℤ → ℕ → ℂ) :
    (cjoint fun s l m _ => f s l m) =
      MatOp.diag fun p => f p.2.1 p.1.1 (deg p.1.2)
  cjoint_zero : (cjoint fun _ _ _ _ => 0) = 0
  cjoint_one : (cjoint fun _ _ _ _ => 1) = 1
  cjoint_add (f g : Sense → ℤ → ℕ → ℕ → ℂ) :
    cjoint f + cjoint g = cjoint fun s l m k => f s l m k + g s l m k
  cjoint_sub (f g : Sense → ℤ → ℕ → ℕ → ℂ) :
    cjoint f - cjoint g = cjoint fun s l m k => f s l m k - g s l m k
  cjoint_neg (f : Sense → ℤ → ℕ → ℕ → ℂ) :
    -cjoint f = cjoint fun s l m k => -f s l m k
  cjoint_smul (z : ℂ) (f : Sense → ℤ → ℕ → ℕ → ℂ) :
    z • cjoint f = cjoint fun s l m k => z * f s l m k
  cjoint_sum {α : Type} (s' : Finset α) (f : α → Sense → ℤ → ℕ → ℕ → ℂ) :
    ∑ i ∈ s', cjoint (f i) = cjoint fun s l m k => ∑ i ∈ s', f i s l m k
  cjoint_mul (f g : Sense → ℤ → ℕ → ℕ → ℂ) :
    cjoint f ⊚ cjoint g = cjoint fun s l m k => f s l m k * g s l m k
  dag_cjoint (f : Sense → ℤ → ℕ → ℕ → ℂ) :
    (cjoint f)† = cjoint fun s l m k => conj (f s l m k)
  barMat_cjoint (f : Sense → ℤ → ℕ → ℕ → ℂ) :
    barMat (cjoint f) = cjoint fun s l m k => conj (f s (-l) m k)
  rowFin_cjoint (f : Sense → ℤ → ℕ → ℕ → ℂ) : (cjoint f).RowFin
  colFin_cjoint (f : Sense → ℤ → ℕ → ℕ → ℂ) : (cjoint f).ColFin
  cjoint_support (f : Sense → ℤ → ℕ → ℕ → ℂ) {q p} (h : (cjoint f).get q p ≠ 0) :
    q.1.1 = p.1.1 ∧ q.2.1 = p.2.1 ∧
    deg q.1.2 = deg p.1.2 ∧
    ∃ k, degreeOK (deg p.1.2) k ∧ f p.2.1 p.1.1 (deg p.1.2) k ≠ 0
  cjointProj_ext {x y : CField WaveIx}
    (h : ∀ s l m k, degreeOK m k → cjointProj s l m k x = cjointProj s l m k y) : x = y
  mbd_cjoint {w v : Wt (CIdx × WaveIx)} {A : ℝ}
    (f : Sense → ℤ → ℕ → ℕ → ℂ) (hA : 0 ≤ A)
    (h : ∀ (q p : CIdx × WaveIx) k, q.1.1 = p.1.1 → q.2.1 = p.2.1 →
      deg q.1.2 = deg p.1.2 → degreeOK (deg p.1.2) k →
      v q * ‖f p.2.1 p.1.1 (deg p.1.2) k‖ ≤ A * w p) :
    MBd w v (cjoint f) A

  reflectWave_sq (r) : reflectWave r ⊚ reflectWave r = 1
  dag_reflectWave (r) : (reflectWave r)† = reflectWave r
  barMat_reflectWave (r) : barMat (reflectWave r) = reflectWave r
  reflectWave_cross :
    reflectWave .inversion ⊚ reflectWave .wall = oppositeOp
  rowFin_reflectWave (r) : (reflectWave r).RowFin
  colFin_reflectWave (r) : (reflectWave r).ColFin
  reflectWave_mul_cjoint (r) (f : Sense → ℤ → ℕ → ℕ → ℂ) :
    reflectWave r ⊚ cjoint f = (cjoint fun s l m k => f s l k m) ⊚ reflectWave r
  reflectWave_support (r) {q p} (h : (reflectWave r).get q p ≠ 0) :
    q.1.1 = p.1.1 ∧ q.2.1 = p.2.1 ∧ degreeOK (deg p.1.2) (deg q.1.2)
  mbd_reflectWave {w v : Wt (CIdx × WaveIx)} {A : ℝ}
    (r) (hA : 0 ≤ A)
    (h : ∀ (q p : CIdx × WaveIx), q.1.1 = p.1.1 → q.2.1 = p.2.1 →
      degreeOK (deg p.1.2) (deg q.1.2) → v q ≤ A * w p) :
    MBd w v (reflectWave r) A

  cbarMat_reflectWave (r) : cbarMat (reflectWave r) = reflectWave r
  cbarMat_cjoint (f : Sense → ℤ → ℕ → ℕ → ℂ) :
    cbarMat (cjoint f) = cjoint fun s l m k => conj (f (-s) (-l) m k)

export JointAPI (continuous_jointDegree jointDegree_left jointDegree_congr jointDegree_right
  jointDegree_zero jointDegree_one jointDegree_add jointDegree_sub jointDegree_neg
  jointDegree_smul jointDegree_sum jointDegree_mul dag_jointDegree sbarMat_jointDegree
  rowFin_jointDegree colFin_jointDegree jointDegree_support jointProj_ext mbd_jointDegree
  sreflectWave_sq dag_sreflectWave sbarMat_sreflectWave sreflectWave_cross rowFin_sreflectWave
  colFin_sreflectWave sreflectWave_mul_jointDegree sreflectWave_support mbd_sreflectWave
  cjoint_congr cjoint_right cjoint_zero cjoint_one cjoint_add cjoint_sub cjoint_neg cjoint_smul
  cjoint_sum cjoint_mul dag_cjoint barMat_cjoint rowFin_cjoint colFin_cjoint cjoint_support
  cjointProj_ext mbd_cjoint reflectWave_sq dag_reflectWave barMat_reflectWave reflectWave_cross
  rowFin_reflectWave colFin_reflectWave reflectWave_mul_cjoint reflectWave_support
  mbd_reflectWave cbarMat_reflectWave cbarMat_cjoint)

open Lean.Parser.Tactic in
/-- Normalizes compound spectral multipliers, e.g. `projectTT ⊚ coneCut w`,
to `cjoint` (or the spatial counterpart `jointDegree`). Afterwards use e.g.
`apply cjoint_congr` on equality goals, `apply rowFin_cjoint`, `apply mbd_cjoint`.

Only handles the core definitions here; unfold other defs first if needed.
Uses `simp only`, so can also close trivial goals. Requires `[JointAPI]`. -/
scoped macro "joint_norm" loc:(location)? : tactic =>
  `(tactic|
    simp only [senseCut, spectralCut, coneCut, senseOp, senseTau, waveOp,
      projectTT_eq, helOp_eq, csp_eq, cjointProj,
      ← cjoint_zero, ← cjoint_one, cjoint_add, cjoint_sub, cjoint_mul, cjoint_neg,
      cjoint_smul, dag_cjoint, barMat_cjoint, cbarMat_cjoint, cjoint_sum,
      sprojectTT, shelOp_eq, sp_eq, jointProj, ← jointDegree_left,
      ← jointDegree_zero, ← jointDegree_one, jointDegree_add, jointDegree_sub,
      jointDegree_mul, jointDegree_neg, jointDegree_smul, dag_jointDegree,
      sbarMat_jointDegree, jointDegree_sum] $[$loc]?)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
