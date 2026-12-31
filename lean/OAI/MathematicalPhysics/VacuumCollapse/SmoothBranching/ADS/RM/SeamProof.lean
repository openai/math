module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsPairAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.PairCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsCbar

/-!
# Three flips

Symmetries of the rough calculus. Used in particular to respect reflections and
reality structures in the operator constructions of ADS.

There are three symmetries: physical mirror, antipodal action, and physical complex
conjugation. We handle them together, since each transports operator domains
of both lanes, preserves shift estimates, and induces a pullback on probes.
Thus they preserve the classes defined by commutators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.SeamProof

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise ContDiff ComplexConjugate

sb_fix_matrix

/-! ## Infinite matrices -/

inductive Reversal where
  | mir
  | opp

inductive Flip where
  | rev (r : Reversal)
  | bar

variable {I J K : Type}

namespace Reversal

def op : Reversal → COp I I
  | mir => mirrorOp
  | opp => oppositeOp

variable (r : Reversal)

theorem rowFin [BaseAPI] : (r.op (I := I)).RowFin := by
  cases r
  · exact rowFin_mirrorOp
  · rw [op, oppositeOp_diag]
    exact .diag _

theorem dag : (r.op (I := I))† = r.op := by
  cases r
  · exact dag_mirrorOp
  · exact dag_oppositeOp

theorem op_op (x : CField I) : r.op (r.op x) = x := by
  cases r
  · exact mirrorOp_mirrorOp x
  · exact oppositeOp_oppositeOp x

theorem mul_self : r.op (I := I) ⊚ r.op = 1 := by
  cases r
  · exact mirrorOp_mul_self
  · exact oppositeOp_mul_self

theorem colFin [BaseAPI] : (r.op (I := I)).ColFin := by
  rw [← dag]
  exact r.rowFin.dag

theorem mbd {w : Wt (CIdx × I)} (hw : CRadial w) : MBd w w r.op 1 := by
  cases r
  · exact mbd_mirrorOp hw
  · exact mbd_oppositeOp _

theorem conserve {x y : CField I} (hx : Fits 1 x) (hy : Fits 1 y) :
    pair (r.op x) (r.op y) = pair x y := by
  have hm := (r.mbd (I := I) ShellWt.one).maps
  rw [hm.law hx (show Fits _ (r.op y) by rw [inv_one]; exact hm.ap hy), dag, op_op]

end Reversal

namespace Flip

def act : Flip → COp I J → COp I J
  | .rev r, X => r.op ⊚ X ⊚ r.op
  | .bar, X => barMat X

variable (f : Flip)

theorem add (X Y : COp I J) : f.act (X + Y) = f.act X + f.act Y := by
  cases f
  · simp only [act, MatOp.add_mul, MatOp.mul_add]
  · exact map_add barMat X Y

theorem sub (X Y : COp I J) : f.act (X - Y) = f.act X - f.act Y := by
  cases f
  · simp only [act, MatOp.sub_mul, MatOp.mul_sub]
  · exact map_sub barMat X Y

theorem mul [BaseAPI] {X : COp I J} {Y : COp J K}
    (hy : ∀ k, Fits 1 (Y†.col k)) (hx : ∀ i, Fits 1 (X.col i)) :
    f.act (Y ⊚ X) = f.act Y ⊚ f.act X := by
  cases f with
  | bar => exact barMat_mul (.of_one hy hx)
  | rev r =>
    have h : (Y ⊚ r.op) ⊚ (r.op ⊚ X) = Y ⊚ X := by
      ext k i
      rw [MatOp.mul_get, MatOp.ap_eq, MatOp.dag_mul, r.dag, MatOp.mul_col, MatOp.mul_col,
        r.conserve (hy k) (hx i), MatOp.mul_get, MatOp.ap_eq]
    rw [act, act, act, r.rowFin.mul_assoc, ← r.rowFin.mul_assoc X,
      ← r.colFin.mul_assoc (Y ⊚ r.op), h]

theorem act_act [BaseAPI] (X : COp I J) : f.act (f.act X) = X := by
  cases f with
  | bar => exact barMat_barMat X
  | rev r =>
    rw [act, act, r.rowFin.mul_assoc, ← r.rowFin.mul_assoc (r.op (I := J)), r.mul_self,
      MatOp.one_mul, r.colFin.mul_assoc, r.mul_self, MatOp.mul_one]

theorem mbd [BaseAPI] {w : Wt (CIdx × I)} {z : Wt (CIdx × J)} {X : COp I J} {A : ℝ}
    (hw : CRadial w) (hz : CRadial z) (hx : MBd w z X A) : MBd w z (f.act X) A := by
  cases f with
  | bar => exact mbd_barMat hx hw hz
  | rev r =>
    rw [act]
    simpa only [mul_one, one_mul] using (r.mbd hz).mul (hx.mul (r.mbd hw))

private theorem radial_wt [Period] (i : Lane) (s : ℝ) : CRadial (i.wt (I := I) s) := by
  cases i
  · exact radial_full _
  · exact radial_temp _

theorem shift [HPeriod] [BaseAPI]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane} {X : Hy (COp I J)}
    (h : Shift b A m i j X) : Shift b A m i j (f.act X) where
  bound s := by
    obtain ⟨c,hc,hA⟩ := h.bound s
    refine ⟨c, ?_, hA⟩
    filter_upwards [hc] with _ hx
    exact f.mbd (radial_wt _ _) (radial_wt _ _) hx

end Flip

/-! ## Bars -/

section
variable [BaseAPI]

theorem bar_diffOp [Period] (v : ESU → V 4) :
    barMat (diffOp (I := I) v) = diffOp v := by
  rw [diffOp_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [barMat_mul (.of_colFin (colFin_frameOp _)), barMat_scalarOp, barMat_frameOp]
  simp only [Complex.conj_ofReal]

theorem bar_momOp [Period] (v : ESU → V 4) :
    barMat (momOp (I := I) v) = -momOp v := by
  rw [momOp, map_smulₛₗ, map_sub, ← dag_barMat, bar_diffOp, ← neg_smul]
  simp [neg_div, map_ofNat]

theorem bar_sidePower [Period] (s : Bool) (j : ℕ) :
    barMat (sidePower (I := I) s j) = sidePower s j := by
  rw [sidePower, barMat_scalarOp]
  simp [apply_ite (conj : ℂ → ℂ)]

theorem bar_wallOp [Period] : barMat (wallOp (I := I)) = wallOp := by
  rw [wallOp, barMat_scalarOp]
  simp

/-! ## Geometric action -/

namespace Reversal

def rev : Reversal → ESU → ESU
  | mir => ESU.mirror
  | opp => ESU.opposite

def field : Reversal → (ESU → V 4) → ESU → V 4
  | mir => vfMirror
  | opp => fun v p => v (ESU.opposite p)

open MeasureTheory

variable (r : Reversal)

theorem act_of_intertwine {X Y : COp I J} (h : r.op ⊚ X = Y ⊚ r.op) :
    (Flip.rev r).act X = Y := by
  rw [Flip.act, ← r.rowFin.mul_assoc, h, r.colFin.mul_assoc, r.mul_self, MatOp.mul_one]

variable [Period] [Fintype I]

theorem op_coeff {f : ESU → Arr I} (hf : Integrable f cylVol) :
    r.op (coeff f) = coeff (f ∘ r.rev) := by
  cases r
  · exact mirrorOp_coeff hf
  · exact oppositeOp_coeff hf

theorem comm_scalarOp {f : ESU → ℂ} (hf : Integrable f cylVol) :
    r.op ⊚ scalarOp (I := I) f = scalarOp (fun x => f (r.rev x)) ⊚ r.op := by
  cases r
  · exact mirrorOp_scalarOp hf
  · exact oppositeOp_scalarOp hf

theorem act_scalarOp {f : ESU → ℂ} (hf : Integrable f cylVol) :
    (Flip.rev r).act (scalarOp (I := I) f) = scalarOp (fun x => f (r.rev x)) :=
  r.act_of_intertwine (r.comm_scalarOp hf)

end Reversal
end

namespace Reversal

variable (r : Reversal) {E : Type}

theorem cd {k} : Cd ESU ESU k r.rev := by
  cases r
  · exact ESU.cd_mirror
  · exact ESU.cd_opposite

theorem per [Period] {f : ESU → E} (h : Per f) : Per (f ∘ r.rev) := by
  intro x
  have h := h (r.rev x)
  cases r <;> exact h

theorem invol (p : ESU) : r.rev (r.rev p) = p := by
  cases r
  · exact ESU.mirror_mirror p
  · exact ESU.opposite_opposite p

theorem z_rev (p : ESU) : ESU.z (r.rev p) = -ESU.z p := by
  cases r
  · exact ESU.z_mirror p
  · exact ESU.z_opposite p

theorem vf_invol (v : ESU → V 4) : vfMirror (vfMirror v) = v := by
  funext p
  rw [vfMirror, vfMirror, ESU.mirrorRot_mirror, Matrix.transpose_transpose,
    ESU.mirror_mirror, Matrix.mulVec_mulVec, ESU.mirrorRot_transpose_mul, Matrix.one_mulVec]

theorem field_continuous {v : ESU → V 4} (h : Continuous v) : Continuous (r.field v) := by
  have h := h.comp (r.cd (k := 0)).continuous
  cases r
  · exact (ESU.cm_mirrorRot (k := 0)).continuous.matrix_transpose.matrix_mulVec h
  · exact h

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem der (v : ESU → V 4) (f : ESU → E) (p : ESU) :
    vfDer (r.field v) f p = vfDer v (f ∘ r.rev) (r.rev p) := by
  cases r
  · simp only [field, rev, vfMirror, vfDer, Function.comp_def, Ederiv_mirror,
      ESU.mirrorRot_mirror, ESU.mirror_mirror, Matrix.mulVec, dotProduct,
      Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [mul_comm]
  · simp only [vfDer, field, rev, Function.comp_def, Ederiv_opposite, ESU.opposite_opposite]

theorem der_comp (v : ESU → V 4) (f : ESU → E) :
    vfDer (r.field v) (f ∘ r.rev) = vfDer v f ∘ r.rev := by
  funext p
  simp only [r.der, Function.comp_def, invol]

variable [RoughAPI]

theorem field_tangent {v : ESU → V 4} (h : IsTangent v) : IsTangent (r.field v) := by
  have hw : ∀ p, ESU.z p = 0 → ESU.z (r.rev p) = 0 :=
    fun p hp => by rw [z_rev, hp, neg_zero]
  intro p hp
  change vfDer (r.field v) ESU.z p = 0
  rw [der]
  exact h.der (ESU.cm_z.comp r.cd) hw (hw p hp)

section
variable [HPeriod] {b : Budget} {A : Hy ℝ}

theorem rot : Coeff b 1 ESU.mirrorRot := by
  have ha : Cd S3 ESU ∞ (fun q => (0,q)) := cd_const.prodMk S3.reg.id
  exact .of_spatial (ESU.cm_mirrorRot.comp ha)

-- Any frame derivative of a pulled coefficient can itself be written
-- as a pullback (the rotation multipliers may be moved inside).

private theorem jet {a : Hy (ESU → E)} (h : Coeff b A a) (l : List (Fin 4)) :
    ∃ d : Hy (ESU → E), Coeff b A d ∧ Ev (Ederivs l (a ∘ r.rev) = d ∘ r.rev) := by
  induction l with
  | nil => exact ⟨_, h, .of_forall rfl⟩
  | cons i l ih =>
    obtain ⟨d, hd, he⟩ := ih
    cases r with
    | mir =>
      have hsum := Coeff.sum (s := Finset.univ) (fun j _ => (rot.entry i j).smul (hd.ederiv j))
      simp only [one_mul] at hsum
      refine ⟨_, hsum, ?_⟩
      filter_upwards [he] with _ he
      rw [Ederivs_cons, he]
      simp only [Function.comp_def, rev]
      funext p
      rw [Ederiv_mirror, ESU.mirrorRot_mirror]
      rfl
    | opp =>
      refine ⟨_, hd.ederiv i, ?_⟩
      filter_upwards [he] with _ he
      rw [Ederivs_cons, he]
      exact funext (Ederiv_opposite i d)

theorem revCoeff {a : Hy (ESU → E)} (h : Coeff b A a) :
    Coeff b A (fun x => a (r.rev x)) where
  per := h.per.mono fun hf => r.per hf
  cm k := (h.cm k).mono fun hf => hf.comp r.cd
  bound l p := by
    obtain ⟨d, hd, he⟩ := r.jet h l
    refine Budget.Bound.trans ?_ (hd.bound [] (r.rev p))
    exact .of_abs_le (he.mono fun h => le_of_eq (congrArg (fun f => |‖f p‖|) h))

theorem field_coeff {v : Hy (ESU → V 4)} (h : Coeff b A v) :
    Coeff b A (r.field v) := by
  cases r with
  | mir => simpa only [one_mul] using! rot.transpose.mulVec (mir.revCoeff h)
  | opp => exact opp.revCoeff h
end

section
variable [Period] [BaseAPI] [Fintype I]
open MeasureTheory

theorem diff {v : ESU → V 4} (hv : Continuous v) :
    r.op (I := I) ⊚ diffOp v = diffOp (r.field v) ⊚ r.op := by
  apply MatOp.ext_col
  intro p
  have hc := cm_cWave p
  have hc₁ := hc.of_le (by decide : (1 : ℕ∞ω) ≤ ∞)
  have hp := (CRep.wave p).per
  have hd : Continuous (vfDer v (cWave p)) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hv).smul
      (hc.Ederiv i).continuous
  rw [MatOp.mul_col, MatOp.mul_col, ← MatOp.ap_unit, ← MatOp.ap_unit, ← coeff_cWave,
    diffOp_coeff hv hp hc₁, r.op_coeff (memLp_one_iff_integrable.mp (memLp_cylVol hd)),
    r.op_coeff (memLp_one_iff_integrable.mp (memLp_cylVol hc.continuous)),
    diffOp_coeff (r.field_continuous hv) (r.per hp) (hc₁.comp r.cd)]
  exact congrArg _ (r.der_comp v _).symm

theorem mom {v : ESU → V 4} (hv : Continuous v) :
    r.op (I := I) ⊚ momOp v = momOp (r.field v) ⊚ r.op := by
  have hf : r.field (r.field v) = v := by
    cases r
    · exact vf_invol v
    · simp [field, ESU.opposite_opposite]
  have hd := congrArg MatOp.dag (r.diff (I := I) (r.field_continuous hv))
  rw [hf, MatOp.dag_mul, MatOp.dag_mul, r.dag] at hd
  rw [momOp, momOp, MatOp.mul_smul, MatOp.smul_mul, MatOp.mul_sub, MatOp.sub_mul, r.diff hv, hd]

end
end Reversal

section
variable [BaseAPI] [HPeriod] [RoughAPI] {b : Budget} {t : Bool}

/-! ## Transforming probes -/

namespace Flip

def pull : Flip → Probe → Probe
  | .bar, .scalar a => .scalar (fun x => conj (a x))
  | .bar, .clock d => .clock (!d)
  | .bar, .vector v => .vector (-v)
  | .rev r, .scalar a => .scalar (fun x => a (r.rev x))
  | .rev _, .clock d => .clock d
  | .rev r, .vector v => .vector (r.field v)

variable (f : Flip)

omit [BaseAPI] [HPeriod] [RoughAPI] in
theorem gain (p : Probe) : (f.pull p).gain = p.gain := by cases f <;> cases p <;> rfl

omit [BaseAPI] in
theorem valid {p : Probe} (hp : p.Valid t b) : (f.pull p).Valid t b := by
  rcases f with r | _
  · cases p with
    | scalar a => exact r.revCoeff hp
    | clock _ => trivial
    | vector v =>
      rcases hp with ⟨hv,ht⟩
      exact ⟨r.field_coeff hv, fun e => (ht e).mono fun h => r.field_tangent h⟩
  · cases p with
    | scalar a => exact Coeff.«conj» hp
    | clock _ => trivial
    | vector v =>
      rcases hp with ⟨hv,ht⟩
      refine ⟨hv.neg, fun e => ?_⟩
      filter_upwards [ht e] with _ h
      simpa only [neg_one_smul, Pi.neg_def] using h.smul (fun _ => -1)

variable [Fintype I] [Fintype J] [Fintype K]

theorem act_probe {p : Probe} (hp : p.Valid t b) :
    Ev (f.act (p.op (I := I)) = (f.pull p).op) := by
  rcases f with r | _
  · cases p with
    | scalar a =>
      filter_upwards [Coeff.memLp (p := 1) hp] with _ h
      exact r.act_scalarOp (MeasureTheory.memLp_one_iff_integrable.mp h)
    | clock d =>
      filter_upwards [(coeff_clockFn (b := b) d).memLp (p := 1)] with _ h
      simp only [pull, Probe.op_clock]
      rw [r.act_scalarOp (MeasureTheory.memLp_one_iff_integrable.mp h)]
      cases r <;> rfl
    | vector v =>
      obtain ⟨hv,_⟩ := hp
      exact hv.cont.mono fun h => r.act_of_intertwine (r.mom h)
  · cases p with
    | scalar a => exact .of_forall (barMat_scalarOp _)
    | clock d =>
      apply Ev.of_forall
      intro
      change barMat (scalarOp (I := I) (clockFn d)) = scalarOp (clockFn (!d))
      rw [barMat_scalarOp, funext (conj_clockFn d)]
    | vector v =>
      apply Ev.of_forall
      intro
      change barMat (momOp (I := I) v) = momOp (-v)
      rw [bar_momOp]
      simpa only [neg_one_smul] using (momOp_smul (I := I) (-1) v).symm

theorem pull_op {p : Probe} (hp : p.Valid t b) :
    Ev (f.act ((f.pull p).op (I := I)) = p.op) := by
  filter_upwards [f.act_probe (I := I) hp] with _ h
  rw [← h, f.act_act]

variable {i j : Lane} {X : Hy (COp I J)}

-- No matching of lanes needed! Only exploit the L² property of columns.

omit [Fintype I] [Fintype K] in
theorem mul_ev {u v : Lane} {Y : Hy (COp J K)}
    (hy : Ready u.dom v.dom Y) (hx : Ready i.dom j.dom X) :
    Ev (f.act (Y ⊚ X) = f.act Y ⊚ f.act X) := by
  have cy : Ev (∀ k, Fits 1 (Y†.col k)) := ev_forall.mpr fun k => (hy.dag.col k).l2
  have cx : Ev (∀ l, Fits 1 (X.col l)) := ev_forall.mpr fun l => (hx.col l).l2
  filter_upwards [cy, cx] with _ hy hx
  exact f.mul hy hx

theorem ad {p : Probe} (hp : p.Valid t b) (hx : Ready i.dom j.dom X) :
    Ev (f.act ((f.pull p).ad X) = p.ad (f.act X)) := by
  have hq := f.valid hp
  filter_upwards [f.pull_op (I := I) hp, f.pull_op (I := J) hp,
    f.mul_ev (u := .F) (v := .F) hq.ready_full hx, f.mul_ev (i := .F) (j := .F) hx hq.ready_full]
    with _ h₁ h₂ h₃ h₄
  rw [Probe.ad, f.sub, h₃, h₄, h₁, h₂, Probe.ad]

theorem adic {A : Hy ℝ} {m : ℝ} (h : Adic t b A m i j X) : Adic t b A m i j (f.act X) := by
  refine Adic.of_stable (fun c n Y => ∃ Z : Hy (COp I J), Adic t c A n i j Z ∧ Ev (f.act Z = Y))
      ?_ ?_ (fun h' => ⟨X, h.mono_budget h', .of_forall rfl⟩)
  · rintro _ _ _ _ ⟨_, hz, he⟩
    exact (f.shift hz.shift).congr he
  · rintro _ _ _ _ ⟨_, hz, he⟩ p hp
    rw [← f.gain p]
    refine ⟨_, hz.ad (f.valid hp), ?_⟩
    filter_upwards [he, f.ad hp hz.ready] with _ he ha
    rw [ha, he]

end Flip

/-! ## Conormal domain -/

namespace Flip

def field : Flip → CField I → CField I
  | .rev r, x => r.op x
  | .bar, x => barOp x

variable (f : Flip)

omit [BaseAPI] [HPeriod] [RoughAPI] in
theorem field_fits {w} (hw : CRadial w) {x : CField I} (hx : Fits w x) : Fits w (f.field x) := by
  cases f with
  | rev r => exact (r.mbd hw).maps.ap hx
  | bar =>
    obtain ⟨c,hc⟩ := hx
    exact ⟨c, bar_ball hw hc⟩

-- Transport of row-finite operators is exact, on all fields.

omit [HPeriod] [RoughAPI] in
theorem ap {T : COp I J} (hT : T.RowFin) (x : CField I) :
    T (f.field x) = f.field (f.act T x) := by
  cases f with
  | rev r =>
    rw [field, field, act, r.rowFin.mul_ap, r.op_op, hT.mul_ap]
  | bar =>
    have h := barMat_ap_barOp (u := barOp x) (.of_rowFin hT)
    rw [barOp_barOp] at h
    rw [field, field, act, h, barOp_barOp]

variable {x : Hy (CField I)}

omit [BaseAPI] [RoughAPI] in
theorem full (hx : Full x) : Full (f.field x) :=
  fun s => (hx s).mono fun h => f.field_fits (radial_full s) h

variable [Fintype I]

theorem conorm (hx : Conorm x) : Conorm (f.field x) := by
  have step (a : Omega) :
      Ready (Conorm (I := I)) Conorm (f.act (omegaOp a)) :=
    let hp : (omegaProbe a).Valid true .base := valid_omegaProbe a
    ((f.valid hp).ready .T).congr ((f.act_probe hp).mono fun h => h.symm)

  intro l
  -- Push the whole word through, keeping conormality on the inside.
  suffices ∃ z : Hy (CField I), Conorm z ∧
      Ev (wordsOp (l.map omegaOp) (f.field x) = f.field z) by
    obtain ⟨_, hz, h⟩ := this
    filter_upwards [h, hz.l2] with _ e hz'
    rw [e]
    exact f.field_fits .one hz'
  induction l with
  | nil =>
    exact ⟨x, hx, .of_forall (by simp)⟩
  | cons a l ih =>
    obtain ⟨_, hz, h⟩ := ih
    refine ⟨_, (step a).ap hz, ?_⟩
    filter_upwards [h] with _ e
    rw [List.map_cons, wordsOp_cons, (rowFin_omegaOp a).mul_ap, e, f.ap (rowFin_omegaOp a)]

theorem dom {i : Lane} (hx : i.dom x) : i.dom (f.field x) := by
  cases i
  · exact f.full hx
  · exact f.conorm hx

end Flip

theorem Reversal.ready [Fintype I] (r : Reversal) (i : Lane) :
    Ready (i.dom (I := I)) i.dom r.op where
  left := Lane.dom.testDom _
  right := Lane.dom.testDom _
  ap hx := (Flip.rev r).dom hx
  adj hy := by
    simp only [r.dag]
    exact (Flip.rev r).dom hy
  law hx hy :=
    (Ready.of_mmaps (.of_forall (r.mbd ShellWt.one).maps)).law hx.l2 hy.l2

end

/-! ## Paired algebra -/

attribute [local instance] SeamFloorAPI.powers SeamFloorAPI.commute SeamFloorAPI.crossing
  seam opp paired sewn multipliers

section
variable [BaseAPI]
open MeasureTheory
variable [SeamFloorAPI] [Period] [Fintype I]

theorem Reversal.power (r : Reversal) (s : Bool) (l : ℕ) :
    r.op (I := I) ⊚ sidePower s l = ((-1 : ℂ)^l) • (sidePower (!s) l ⊚ r.op) := by
  rw [sidePower_eq, sidePower_eq,
    r.comm_scalarOp (memLp_one_iff_integrable.mp (memLp_sidePowerFn ..)),
    ← MatOp.smul_mul, ← map_smul]
  congr 1
  apply scalarOp_congr
  filter_upwards [cylVol_ae_z_ne] with p h
  have e : onSide s (r.rev p) ↔ onSide (!s) p := by
    cases s <;> simp [onSide, r.z_rev] <;> grind
  simp only [sidePowerFn, Pi.smul_apply, smul_eq_mul]
  split
  next h => rw [ite_eq_left (e.mp h), ← mul_pow, r.z_rev, Complex.ofReal_neg, neg_one_mul]
  next h => rw [ite_eq_right (e.not.mp h), mul_zero]

theorem Reversal.wall (r : Reversal) : r.op (I := I) ⊚ wallOp = -(wallOp ⊚ r.op) := by
  have h := sidePower_sum (I := I) 1
  rw [MatOp.pow_one] at h
  rw [← h, MatOp.add_mul, MatOp.mul_add, r.power, r.power]
  simp only [Bool.not_false, Bool.not_true, pow_one, neg_one_smul]
  abel

end

namespace Flip

def side : Flip → Bool → Bool
  | .rev _, s => !s
  | .bar, s => s

theorem side_side (f : Flip) (s : Bool) : f.side (f.side s) = s := by cases f <;> simp [side]

theorem side_not (f : Flip) (s : Bool) : f.side (!s) = !(f.side s) := by cases f <;> rfl

def sign : Flip → ℂ
  | .rev _ => -1
  | .bar => 1

theorem norm_sign (f : Flip) : ‖f.sign‖ = 1 := by cases f <;> simp [sign]

variable [Fintype I] [Fintype J] [HPeriod] [BaseAPI] [SeamFloorAPI]
  {b : Budget} {A : Hy ℝ} {m : ℝ} {X : Hy (COp I J)}
  (f : Flip)

theorem wall : Ev (f.act (wallOp (I := I)) = f.sign • wallOp) := by
  apply Ev.of_forall
  intro
  cases f with
  | rev r =>
    apply r.act_of_intertwine
    rw [r.wall, sign, neg_one_smul, MatOp.neg_mul]
  | bar => rw [act, bar_wallOp, sign, one_smul]

theorem power (s : Bool) (l : ℕ) :
    Ev (f.act (sidePower (I := I) s l) = (f.sign ^ l) • sidePower (f.side s) l) := by
  apply Ev.of_forall
  intro
  cases f with
  | rev r =>
    apply r.act_of_intertwine
    rw [r.power, sign, side, MatOp.smul_mul]
  | bar => rw [act, bar_sidePower, sign, one_pow, one_smul, side]

variable [RoughAPI]

theorem seam (h : SeamErr b A m @X) : SeamErr b A m (f.act X) := by
  induction h with
  | remainder h => exact .remainder (f.adic h)
  | mul h ih =>
    have hp := (SeamErr.mul ih).smul f.sign
    simp only [norm_sign, one_mul] at hp
    refine hp.congr ?_
    filter_upwards [f.mul_ev (i := .F) (j := .F) (u := .F) (v := .F)
      (Smooth.wallOp (b := b)).ready h.ready, f.wall (I := J)] with _ h₁ h₂
    rw [h₁, h₂, MatOp.smul_mul]
  | add _ _ h k => simp only [add]; exact h.add k
  | congr _ e h => exact h.congr (e.mono fun he => congrArg f.act he)

variable {s : Bool} {i j : Lane}

theorem opp (h : OppErr s b A m i j @X) : OppErr (f.side s) b A m i j (f.act X) := by
  induction h with
  | remainder h => exact .remainder (f.adic h)
  | @power K _ _ _ _ _ _ _ l hy hz ho hc =>
    have hp := (OppErr.power (s := f.side s) l (f.adic hy) (f.adic hz) ho hc).smul (f.sign ^ l)
    simp only [norm_pow, norm_sign, one_pow, one_mul] at hp
    have hw := (rough_sidePower (I := K) (b := b) (!s) l).ready
    refine hp.congr ?_
    filter_upwards [f.mul_ev hy.ready (hw.mul hz.ready), f.mul_ev hw hz.ready,
      f.power (I := K) (!s) l] with _ h₁ h₂ hp'
    rw [h₁, h₂, hp', side_not, MatOp.smul_mul, MatOp.mul_smul]
  | add _ _ h k => simp only [add]; exact h.add k
  | congr _ e h => exact h.congr (e.mono fun he => congrArg f.act he)

variable {k : ℕ} {Y : Hy (Bool → COp I J)}

theorem paired (h : Paired b A m i j k X Y) :
    Paired b A m i j k (f.act X) (fun u => f.act (Y (f.side u))) where
  rough := f.adic h.rough
  rough_side _ := f.adic (h.rough_side _)
  smooth _ := f.adic (h.smooth _)
  opposite u := by
    simpa only [sub, side_side] using f.opp (h.opposite (f.side u))

theorem sewn (h : Sewn b A m i j k X Y) :
    Sewn b A m i j k (f.act X) (fun u => f.act (Y (f.side u))) where
  toPaired := f.paired h.toPaired
  seam := by
    simp only [← sub]
    apply f.seam
    cases f with
    | rev r => simpa [side] using h.seam.neg
    | bar => exact h.seam

end Flip

/-! ## Conjugation with swap -/

section

theorem rev_inj [Swap I] {i j : I} : Swap.rev i = Swap.rev j ↔ i = j :=
  (Function.Involutive.injective Swap.involutive).eq_iff

variable [Swap I] [Period] [BaseAPI]

theorem cbar_scalar (f : ESU → ℂ) :
    cbarMat (scalarOp (I := I) f) = scalarOp (fun p => conj (f p)) := by
  classical
  ext q p
  rw [cbarMat_get, barMat_scalarOp, scalarOp_eq]
  simp [matrixOp, Modes.mop_get, scalarMat_apply, unit_apply, rev_inj]

theorem cbar_frame (i : Fin 4) : cbarMat (frameOp (I := I) i) = frameOp i := by
  classical
  ext q p
  rw [cbarMat_get, barMat_frameOp, frameOp_eq, fiberOp_get, fiberOp_get]
  cases i using Fin.cases
  · simp only [sliceFrame_zero, MatOp.smul_get, MatOp.one_get, Prod.mk.injEq, unit_apply, rev_inj]
  · simp [sliceFrame_succ, sframeOp_get, unit_apply, rev_inj]

theorem cbar_diffOp (v : ESU → V 4) :
    cbarMat (diffOp (I := I) v) = diffOp v := by
  rw [diffOp_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cbarMat_mul (.of_colFin (colFin_frameOp _)), cbar_scalar, cbar_frame]
  simp only [Complex.conj_ofReal]

theorem cbar_momOp (v : ESU → V 4) :
    cbarMat (momOp (I := I) v) = -momOp v := by
  rw [momOp, map_smulₛₗ, map_sub, ← dag_cbarMat, cbar_diffOp, ← neg_smul]
  simp [neg_div, map_ofNat]

end

section
variable [HPeriod] [Fintype I] [Fintype J] [Swap I] [Swap J]
variable [RoughAPI] [BaseAPI] [SeamFloorAPI]
variable {b : Budget} {A : Hy ℝ} {m : ℝ} {i j : Lane} {k : ℕ} {s : Bool}
variable {X : Hy (COp I J)} {Y : Hy (Bool → COp I J)}

-- The cbar operations need no separate algebra: compose with swaps.

theorem sewn_swap :
    Sewn b 1 0 i i k (swapOp (I := I)) (fun _ => swapOp) :=
  (Sewn.matrix (Coeff.const (Budget.Bound.const _))).congr
    (.of_forall swapOp_eq.symm)
    (.of_forall (funext fun _ => swapOp_eq.symm))

theorem rough_swap : Rough b 1 0 i i (swapOp (I := I)) := (sewn_swap (k := 0)).rough
theorem smooth_swap : Smooth b 1 0 (swapOp (I := I)) :=
  (sewn_swap (i := .F) (k := 0)).smooth true

theorem shift_cbar (h : Shift b A m i j X) : Shift b A m i j (cbarMat X) := by
  simpa [cbarMat_eq, Flip.act] using
    rough_swap.shift.mul ((Flip.bar.shift h).mul rough_swap.shift)

theorem rough_cbar (h : Rough b A m i j X) : Rough b A m i j (cbarMat X) := by
  simpa [cbarMat_eq, Flip.act] using rough_swap.mul (Rough.mul (Flip.bar.adic h) rough_swap)

theorem smooth_cbar (h : Smooth b A m X) : Smooth b A m (cbarMat X) := by
  simpa [cbarMat_eq, Flip.act] using smooth_swap.mul (Smooth.mul (Flip.bar.adic h) smooth_swap)

theorem seam_cbar (h : SeamErr b A m X) : SeamErr b A m (cbarMat X) := by
  simpa [cbarMat_eq, Flip.act] using
    ((Flip.bar.seam h).right_mul smooth_swap).left_mul smooth_swap

theorem opp_cbar (h : OppErr s b A m i j X) : OppErr s b A m i j (cbarMat X) := by
  simpa [cbarMat_eq, Flip.act, Flip.side] using
    ((Flip.bar.opp h).right_mul rough_swap).left_mul rough_swap

theorem paired_cbar (h : Paired b A m i j k X Y) :
    Paired b A m i j k (cbarMat X) (fun s => cbarMat (Y s)) := by
  simpa [cbarMat_eq, Flip.act, Flip.side] using
    sewn_swap.toPaired.mul ((Flip.bar.paired h).mul sewn_swap.toPaired)

theorem sewn_cbar (h : Sewn b A m i j k X Y) :
    Sewn b A m i j k (cbarMat X) (fun s => cbarMat (Y s)) := by
  simpa [cbarMat_eq, Flip.act, Flip.side] using sewn_swap.mul ((Flip.bar.sewn h).mul sewn_swap)

theorem dom_cbar {x : Hy (CField I)} (h : i.dom x) : i.dom (cbar x) := by
  simpa [cbar_eq, Flip.field] using (rough_swap (b := .base)).ready.ap (Flip.bar.dom h)

end

/-! ## Assembly -/

theorem Reversal.shift [HPeriod] {b : Budget} {i : Lane} (r : Reversal) :
    Shift (I := I) b 1 0 i i r.op where
  bound s := by
    rw [add_zero]
    exact ⟨_, .of_forall (r.mbd (Flip.radial_wt _ _)), .rfl⟩

variable [BaseAPI] [RoughAPI] [SeamFloorAPI]

theorem tangents : SeamCore.TangentMirrors where
  mirror := Reversal.mir.field_tangent
  opposite := Reversal.opp.field_tangent
  vfMirror_vfMirror := Reversal.vf_invol
  mirrorOp_diffOp := Reversal.mir.diff
  mirrorOp_momOp := Reversal.mir.mom
  oppositeOp_diffOp := Reversal.opp.diff
  oppositeOp_momOp := Reversal.opp.mom
  mirrorOp_sidePower := Reversal.mir.power
  oppositeOp_sidePower := Reversal.opp.power
  mirrorOp_wallOp := Reversal.mir.wall
  oppositeOp_wallOp := Reversal.opp.wall
  barMat_diffOp := bar_diffOp
  barMat_momOp := bar_momOp
  barMat_sidePower := bar_sidePower
  barMat_wallOp := bar_wallOp
  cbarMat_diffOp := cbar_diffOp
  cbarMat_momOp := cbar_momOp
  cbarMat_sidePower _ _ := by
    rw [sidePower, cbar_scalar]
    simp [apply_ite (conj : ℂ → ℂ)]
  cbarMat_wallOp := by
    intros
    rw [wallOp, cbar_scalar]; simp

public theorem seamAPI : SeamAPI where
  powers := SeamFloorAPI.powers
  commute := SeamFloorAPI.commute
  crossing := SeamFloorAPI.crossing
  opp := opp
  seam := seam
  pairedTheory := paired
  sewnTheory := sewn
  multipliers := multipliers
  vectorMirrors := {
    mirror := Reversal.mir.revCoeff
    opposite := Reversal.opp.revCoeff
    vfMirror := Reversal.mir.field_coeff }
  tangentMirrors := tangents
  mirrorReady := {
    shift_mirrorOp := Reversal.mir.shift
    shift_oppositeOp := Reversal.opp.shift
    ready_mirrorOp := Reversal.mir.ready
    ready_oppositeOp := Reversal.opp.ready }
  fullMirrors := {
    mirror := (Flip.rev .mir).full
    opposite := (Flip.rev .opp).full
    bar := Flip.bar.full
    cbar := dom_cbar (i := .F) }
  conormMirrors := {
    mirror := (Flip.rev .mir).conorm
    opposite := (Flip.rev .opp).conorm
    bar := Flip.bar.conorm
    cbar := dom_cbar (i := .T) }
  shiftMirrors := {
    mirror := (Flip.rev .mir).shift
    opposite := (Flip.rev .opp).shift
    bar := Flip.bar.shift
    cbar := shift_cbar }
  smoothMirrors := {
    mirror := (Flip.rev .mir).adic
    opposite := (Flip.rev .opp).adic
    bar := Flip.bar.adic
    cbar := smooth_cbar }
  roughMirrors := {
    mirror := (Flip.rev .mir).adic
    opposite := (Flip.rev .opp).adic
    bar := Flip.bar.adic
    cbar := rough_cbar }
  oppErrMirrors := {
    mirror := (Flip.rev .mir).opp
    opposite := (Flip.rev .opp).opp
    bar := Flip.bar.opp
    cbar := opp_cbar }
  seamErrMirrors := {
    mirror := (Flip.rev .mir).seam
    opposite := (Flip.rev .opp).seam
    bar := Flip.bar.seam
    cbar := seam_cbar }
  pairedMirrors := {
    mirror := (Flip.rev .mir).paired
    antipode := (Flip.rev .opp).paired
    bar := Flip.bar.paired
    cbar := paired_cbar }
  sewnMirrors := {
    mirror := (Flip.rev .mir).sewn
    antipode := (Flip.rev .opp).sewn
    bar := Flip.bar.sewn
    cbar := sewn_cbar }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.SeamProof.seamAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.SeamProof
