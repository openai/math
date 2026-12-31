module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Zoom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.FrameCalc -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.ShellRadial
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Match
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Common
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Geom

-- internal

/-!
# Scaling laws

Invariance under (length) scaling. See `Sol.rescale` and
`Matches.rescale` at end.

For the PDE and constraints:

* Evaluate on the jet of the rescaled field.
* This scales each formal variable homogeneously with a known
  weight (`degree`); see `rescale_rel`.
* Syntactic check that each equation itself has definite weight
  (`checked` + `weight_sound`), so zero stays zero.

See also Tetrad for the geometric transformation law.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN

set_option autoImplicit false

noncomputable section

-- begin internal

namespace Formal

open PolyProof PolyProof.Exp

/-! ## A syntactic homogeneity check -/

inductive Weight
  /-- Identically zero. -/
  | zero
  /-- Homogeneous. -/
  | of (k : ℤ)
  /-- No information. -/
  | unknown

namespace Weight

/-- Relation between two evaluations, based on homogeneity. -/
def Rel (c x y : ℝ) : Weight → Prop
  | zero => x = 0 ∧ y = 0
  | of k => x = c ^ k * y
  | unknown => True

def add : Weight → Weight → Weight
  | zero, b => b
  | a, zero => a
  | of i, of j => if i == j then of i else unknown
  | _, _ => unknown

def mul : Weight → Weight → Weight
  | zero, _ | _, zero => zero
  | of i, of j => of (i+j)
  | _, _ => unknown

variable {c x y x' y' : ℝ} {a b : Weight}

lemma Rel.neg (h : Rel c x y a) : Rel c (-x) (-y) a := by
  cases a with
  | zero | of _ => simpa [Rel] using h
  | unknown => trivial

lemma Rel.add (h : Rel c x y a) (k : Rel c x' y' b) :
    Rel c (x+x') (y+y') (a.add b) := by
  cases a with
  | zero => simpa [h.1, h.2, Weight.add]
  | of i =>
    cases b with
    | zero => simpa [k.1, k.2, Weight.add] using h
    | of j =>
      simp only [Weight.add, beq_iff_eq]
      split
      · subst j; exact (congrArg₂ (· + ·) h k).trans (mul_add ..).symm
      · trivial
    | unknown => trivial
  | unknown => cases b <;> trivial

lemma Rel.mul (h : Rel c x y a) (k : Rel c x' y' b) (hc : c ≠ 0) :
    Rel c (x*x') (y*y') (a.mul b) := by
  cases a with
  | zero => simp [h.1, h.2, Weight.mul, Rel]
  | of i =>
    cases b with
    | zero => simp [k.1, k.2, Weight.mul, Rel]
    | of j =>
      simpa only [Weight.mul, Rel, zpow_add₀ hc] using
        (congrArg₂ (· * ·) h k).trans (mul_mul_mul_comm ..)
    | unknown => trivial
  | unknown =>
    cases b with
    | zero => simp [k.1, k.2, Weight.mul, Rel]
    | _ => trivial

def ok : Weight → Bool
  | unknown => false
  | _ => true

lemma Rel.zero (h : Rel c x y a) (ha : ok a = true) (hy : y = 0) : x = 0 := by
  cases a with
  | zero => exact h.1
  | of i => simpa [Rel, hy] using h
  | unknown => contradiction

end Weight

def slotDeg : Slot → ℤ
  | .inl i => - i.p
  | .inr i => - i.p

def dirDeg : Dir → ℤ
  | .L => -1
  | .N => 1
  | _ => 0

def degree : First → ℤ
  | .y => 1
  | .f | .fi => 0
  | .slot i => slotDeg i
  | .d r i => dirDeg r + slotDeg i

def wt : Ex → Weight
  | .var i => .of (degree i)
  | .lit n => if n.pos == n.neg then .zero else .of 0
  | .neg p => wt p
  | .add p q => (wt p).add (wt q)
  | .mul p q => (wt p).mul (wt q)

variable {c : ℝ}

def JetRel (c : ℝ) (J I : Jet) : Prop :=
  ∀ v, J.env v = c ^ degree v * I.env v

lemma wt_rel (hc : c ≠ 0) {J I} (hj : JetRel c J I) (p : Ex) :
    Weight.Rel c (p.eval J.env) (p.eval I.env) (wt p) := by
  induction p with
  | var i => exact hj i
  | lit n =>
    simp only [eval_lit, wt, beq_iff_eq]
    split
    · rename_i h; simp [Weight.Rel, Lit.val, h]
    · simp [Weight.Rel]
  | neg _ ih => exact ih.neg
  | add _ _ ih j => exact ih.add j
  | mul _ _ ih j => exact ih.mul j hc

def checkTree : PolyProof.Tree Ex → Bool
  | .nil => true
  | .leaf p => (wt p).ok
  | .node a b => checkTree a && checkTree b

lemma checkTree_rel (hc : c ≠ 0) {J I} (hj : JetRel c J I) {t} (ok : checkTree t = true) :
    t.All (ZeroAt I.env) → t.All (ZeroAt J.env) := by
  induction t with
  | nil => exact id
  | leaf p => exact (wt_rel hc hj p).zero ok
  | node _ _ ih j =>
    obtain ⟨oa, ob⟩ := Bool.and_eq_true_iff.mp ok
    exact fun h => ⟨ih oa h.1, j ob h.2⟩

lemma weight_sound (hc : c ≠ 0) {J I} (hj : JetRel c J I) {Γ : Eqs First}
    (ok : checkTree Γ.tree = true) (h : Holds Γ I) : Holds Γ J :=
  (Γ.all _).mp (checkTree_rel hc hj ok ((Γ.all _).mpr h))

lemma checked :
    checkTree outFace.tree = true ∧
    checkTree inFace.tree = true ∧
    checkTree corner.tree = true ∧
    checkTree rowsL.tree = true ∧
    checkTree rowsN.tree = true := by decide +kernel

end Formal

/-! ## The rescaled jet -/

namespace Formal

open scoped Accelerate FastAdditive

variable (c : ℝ) (s : State)

lemma coord_scale (i) : coord (scale c s) i = c ^ slotDeg i * coord s i := by
  cases i <;> rfl

variable {c : ℝ} {v : Field} {x : Shell}

lemma rescale_fderiv (hv : CAt 1 v (zoomShell c x)) (t : Shell) :
    fderiv ℝ (rescale c v) x t =
      scaleL c (fderiv ℝ v (zoomShell c x) (zoomShellL c t)) := by
  have hv' : DifferentiableAt ℝ v (zoomShellL c x) :=
    hv.differentiableAt (by simp)
  exact DFunLike.congr_fun
    ((scaleL c).hasFDerivAt.comp x
      (hv'.hasFDerivAt.comp x (zoomShellL c).hasFDerivAt)).fderiv t

lemma zoom_vec (r) :
    zoomShellL c (vec (rescale c v) r x) = c ^ dirDeg r • vec v r (zoomShell c x) := by
  have he (i) : zoomShellL c (angVec i x) = angVec i (zoomShell c x) :=
    Prod.ext (Prod.ext (mul_zero _) (zero_div _)) rfl
  cases r with
  | L => simp [vec, dirDeg, zoomShell, zoomPlane, Prod.smul_mk, div_eq_mul_inv]
  | N =>
    have hu : zoomShellL c ((1, 0), 0) = c • (((1, 0), 0) : Shell) := by
      simp [zoomShell, zoomPlane, Prod.smul_mk]
    simp only [vec, dirDeg, zpow_one, rescale, b_scale, f_scale, map_smul, map_add,
      map_sum, hu, he]
    rw [smul_comm c, smul_add c, Finset.smul_sum]
    simp only [mul_smul]
  | e i =>
    simp only [vec, dirDeg, zpow_zero, one_smul, rescale, E_scale, map_sum, map_smul, he]
  | V => simp only [vec, dirDeg, zpow_zero, one_smul, he]

lemma rescale_op (hv : CAt 1 v (zoomShell c x)) (r) :
    op (rescale c v) r (rescale c v) x =
      c ^ dirDeg r • scaleL c (op v r v (zoomShell c x)) := by
  rw [op_eq, op_eq, rescale_fderiv hv, zoom_vec, map_smul, map_smul]

lemma coord_smul (c : ℝ) (s : State) (i) : coord (c • s) i = c * coord s i := by
  cases i <;> rfl

lemma rescale_rel (hc : c ≠ 0) (hv : CAt 1 v (zoomShell c x)) :
    JetRel c (actual (rescale c v) x) (actual v (zoomShell c x)) := by
  intro p
  cases p with
  | y =>
    simp only [Jet.env, actual, degree, zpow_one, zoomShell, zoomPlane]
    rw [mul_comm, div_mul_cancel₀ _ hc]
  | f | fi => simp [actual, Jet.env, degree, rescale, f_scale]
  | slot i => exact coord_scale ..
  | d r i =>
    simp only [actual, Jet.env, degree, rescale_op hv, scaleL_apply, coord_smul,
      coord_scale, zpow_add₀ hc, mul_assoc]

end Formal

open Formal

-- end internal

/-! ## Results -/

public section

variable {D : ℝ} {v : Field} {x : Shell}

theorem Sat.rescale (hD : 0 < D) (hv : CAt 1 v (zoomShell D x))
    (h : Sat v (zoomShell D x)) : Sat (rescale D v) x := /-impl-/
  sat_actual.mpr
    ⟨weight_sound hD.ne' (rescale_rel hD.ne' hv) checked.2.2.2.2 (sat_actual.mp h).1,
      weight_sound hD.ne' (rescale_rel hD.ne' hv) checked.2.2.2.1 (sat_actual.mp h).2⟩

theorem OutAt.rescale (hD : 0 < D) (hv : CAt 1 v (zoomShell D x))
    (h : OutAt v (zoomShell D x)) : OutAt (rescale D v) x := /-impl-/ by
  rw [out_actual] at h ⊢
  exact ⟨by rw [DN.rescale, det_scale]; exact h.1,
    weight_sound hD.ne' (rescale_rel hD.ne' hv) checked.1 h.2⟩

theorem InAt.rescale (hD : 0 < D) (hv : CAt 1 v (zoomShell D x))
    (h : InAt v (zoomShell D x)) : InAt (rescale D v) x := /-impl-/ by
  rw [in_actual] at h ⊢
  exact ⟨by rw [DN.rescale, det_scale]; exact h.1,
    weight_sound hD.ne' (rescale_rel hD.ne' hv) checked.2.1 h.2⟩

theorem CornerAt.rescale (hD : 0 < D) (hv : CAt 1 v (zoomShell D x))
    (h : CornerAt v (zoomShell D x)) : CornerAt (rescale D v) x := /-impl-/
  corner_actual.mpr
    (weight_sound hD.ne' (rescale_rel hD.ne' hv) checked.2.2.1 (corner_actual.mp h))

theorem Perfect.rescale (hD : 0 < D) (hv : CAt 1 v (zoomShell D x))
    (h : Perfect v (zoomShell D x)) : Perfect (rescale D v) x := /-impl-/
  ⟨h.out.rescale hD hv, h.inc.rescale hD hv, h.corner.rescale hD hv⟩

theorem project_zoom (hD : 0 < D) (x : Shell) :
    project (zoomShell D x) = zoom D (project x) := /-impl-/
  Geom.proj_zoom hD x

theorem metric_rescale (hD : 0 < D) (hx : x.1.1 < 0) (hx₁ : ‖x.2‖ = 1)
    {s : State} (hs : 0 < det s) :
    metric x (scale D s) = (metric (zoomShell D x) s).pull (jac (zoom D) (project x)) := /-impl-/
  Geom.Here.metric_scale ⟨hx, hx₁⟩ hD hs

theorem rescale_radial (D : ℝ) (hv : Radial v) : Radial (rescale D v) := by
  ext x : 1
  exact congrArg (scale D) (congrFun hv (zoomShell D x))

theorem sat_rescale_iff (hD : 0 < D) (hv : CAt 1 v (zoomShell D x)) :
    Sat (rescale D v) x ↔ Sat v (zoomShell D x) := by
  refine ⟨fun h => ?_, Sat.rescale hD hv⟩
  have hm := inv_mul_cancel₀ hD.ne'
  have hx : zoomShell D⁻¹ (zoomShell D x) = x := by rw [zoomShell_mul, hm, zoomShell_one]
  rw [← rescale_one v, ← hm, ← rescale_mul]
  exact Sat.rescale (inv_pos.mpr hD)
    (hx.symm ▸ cAt_rescale hv) (by simpa only [hx] using h)

open Set

variable {k : ℕ} {s t : Set Plane}

private theorem tube_maps (h : MapsTo (zoomPlane D) t s) (hx : x ∈ tube t) :
    zoomShell D x ∈ tube s := ⟨h hx.1, hx.2⟩

theorem Sol.rescale (hD : 0 < D) (hk : 1 ≤ k)
    (hv : Sol k v s) (h : MapsTo (zoomPlane D) t s) :
    Sol k (rescale D v) t := by
  refine ⟨fun x hx => cAt_rescale (hv.smooth _ (tube_maps h hx)), fun x hx => ?_⟩
  have hx' := tube_maps h hx
  exact (hv.perfect _ hx').rescale hD ((hv.smooth _ hx').of_le (by exact_mod_cast hk))

theorem Matches.rescale (hD : 0 < D) (hv : Sol k v s)
    {g : X 4 → Mat 4} (hm : Matches v g s)
    (h : MapsTo (zoomPlane D) t s) (ht : ∀ p ∈ t, p.1 < 0) :
    Matches (rescale D v) (pullMetric (zoom D) g) t := by
  intro x hx
  have hx' := tube_maps h hx
  have hd := (hv.perfect _ hx').out.det_pos
  rw [DN.rescale, metric_rescale hD (ht _ hx.1) hx.2 hd, ← hm _ hx', project_zoom hD]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN
