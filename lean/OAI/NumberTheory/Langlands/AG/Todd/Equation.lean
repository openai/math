module

public import OAI.NumberTheory.Langlands.AG.Todd.Bridge
public import OAI.NumberTheory.Langlands.AG.QC.Push
public import OAI.NumberTheory.Langlands.AG.ChowRat.ChowVouch
public import OAI.NumberTheory.Langlands.AG.ChowHomotopy

/-!
Functional equation for the Todd multiplier. Uses the grading calibration in terms of
the Frobenius action and the leading term of Riemann–Roch.
-/

public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Todd

open Space ChowRat PowerSeries

variable {k : Type} [Field k] {X : Space k} [QP X]

omit [QP X] in
private lemma fin : (QC.unit X).IsFinite :=
  fun R _ ↦ inferInstanceAs (Module.Finite R R)

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChowModelAPI k] {n : ℕ}

private lemma eval_smul (α : A X) (r : ℚ) :
    (r • α).eval (fundamental X) = r • α.eval (fundamental X) := by
  rw [Op.eval, Op.smul_act]; rfl

variable [FlatCyclesAPI k]

private lemma bound (h : BSmooth (toPt X) n) (x : X.Pt) : iDim x ≤ n := by
  simpa [iDim_pt] using FlatCyclesAPI.dim_le h.flat x

section
variable [ChowCharge k] [GComparison k]

private lemma proj_fr (v : AnchorRR k) (i : ℤ) (z : G.all X) :
    gradeProj (grade X) i (G.rr X (G.fr _ z)) =
      (ringChar k : ℚ)^i • gradeProj (grade X) i (G.rr X z) := by
  induction z using (G.split X).inductionOn with
  | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb, map_add, map_add, smul_add]
  | homog j z hz =>
    have hr := G.rr_grade_iff.mpr hz
    rw [(v.rr_char z j).mp hr, map_smul, map_smul, (CycleAPI.split X).proj_eq _ hr]
    split
    · subst i; rfl
    · simp

end

variable [FlatAPI k] [ChowPointAPI k]

lemma positive_of_smooth (h : BSmooth (toPt X) n) : Positive X :=
  positive h.duality fun _ hi ↦ grade_eq_bot (fun x ↦ ((bound h x).trans_lt hi).ne)

omit [FlatCyclesAPI k] in
private lemma eval (h : BSmooth (toPt X) n) :
    (multiplier X).eval (fundamental X) = rrClass X := h.duality.fromClass_eval ..

variable [HomogeneousSeeds (Space k)]

private lemma eval_part (h : BSmooth (toPt X) n) (α : A X) (i : ℤ) :
    (α.part i).eval (fundamental X) = gradeProj (grade X) (n-i) (α.eval (fundamental X)) :=
  α.part_action (.id _) _ (.id_vert _) h.duality.degree

variable [ChowCharge k]

private lemma init [QPCycleAPI k] (v : AnchorRR k) (h : BSmooth (toPt X) n) :
    (multiplier X).part 0 = 1 := by
  apply h.duality.ext
  have hc : (QC.unit X).CohOn (dimLE X n) := ⟨fin, fun x _ ↦ bound h x⟩
  rw [eval_part h, eval h, sub_zero, rrClass, (v.rr_top hc).2.2, ← fundamental_unit h.flat]
  rw [A.one_def, Op.unit_eval]
variable [GComparison k]
  (p : ℕ) [Fact p.Prime] (eqp : ringChar k = p)

include eqp

private lemma rescale_rr (v : AnchorRR k) (h : BSmooth (toPt X) n) (α : A X)
    (ha : α.eval (fundamental X) = G.rr X (G.fr _ (G.cl _ (QC.unit X)))) :
    rescale (p : A X) (record α) = p ^ n * record (multiplier X) := by
  apply ext
  intro i
  have e : (p : PowerSeries (A X)) ^ n = C ((p : A X) ^ n) := by rw [map_pow, map_natCast]
  have e' (m : ℕ) (a : A X) : p ^ m * a = (p : ℚ)^m • a := by
    rw [Algebra.smul_def, map_pow, map_natCast]
  rw [coeff_rescale, e, coeff_C_mul, coeff_record, coeff_record, e', e']
  apply h.duality.ext
  rw [eval_smul, eval_part h, ha, proj_fr v, eqp, eval_smul, eval_part h, eval h, rrClass]
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
  rw [smul_smul, ← zpow_natCast _ i, ← zpow_add₀ hp, add_sub_cancel, zpow_natCast]

variable [ZeroCast k p] [PerfectRing k p]
  [ChargeScale k] [ChargeRRAPI k] [QPCycleAPI k] [CapResolveAPI k] [GPushAPI k]

lemma equation (v : AnchorRR k) (h : BSmooth (toPt X) n)
    (E : Bund X) (he : E.obj = (QC.frobPush p X).obj (QC.unit X)) :
    Equation p n (multiplier X) (Fpull p E) := by
  refine ⟨init v h, ?_⟩
  rw [record_ch_Fpull, ← map_mul]
  have e : record (ch E) * record (multiplier X) = record (ch E * multiplier X) :=
    (map_mul (recordHom (positive_of_smooth h)) _ _).symm
  rw [e]
  apply rescale_rr p eqp v h
  rw [A.mul_def, Op.thenAs_eval _ _ _ (.id _), eval h, rr_ch, he, (v.fr (p := p) fin).2.2]
  rfl

end OAI.NumberTheory.Langlands.AG.Todd
