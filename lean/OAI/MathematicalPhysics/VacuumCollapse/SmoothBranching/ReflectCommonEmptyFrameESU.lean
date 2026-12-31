module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameSpheres
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVolume

/-!
# Cylinder frame calculus

Product frames; then cylinder `ESU` and wall cylinder `line ×ᵐ S2`. Slices,
brackets, and transformations under empty symmetries. Follows the ADS
right-invariant convention with brackets −2 on S³ and −1 on S².
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Set Filter Matrix
open scoped ContDiff Matrix.Norms.Elementwise Topology

sb_fix_matrix

namespace ADS

variable {l m n p q : ℕ} {L : Mfd l} {M : Mfd m} {N : Mfd n}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞ω}

/-! ### Block matrices -/

section

def prodMat (A : Mat m p) (B : Mat n q) : Mat (m+n) (p+q) :=
  vstack (A * fstMat p q) (B * sndMat p q)

variable (A : Mat m p) (B : Mat n q)

lemma prodMat_mulVec_vprod (v : V p × V q) :
    prodMat A B *ᵥ vprod p q v = vprod m n (A *ᵥ v.1, B *ᵥ v.2) := by
  rw [prodMat, vstack_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    fstMat_mulVec_vprod, sndMat_mulVec_vprod]

lemma prodMat_col_left (i : Fin p) :
    (prodMat A B).col (i.castAdd q) = vprod m n (A.col i, 0) := by
  rw [← mulVec_single_one, ← vprod_single_fst, prodMat_mulVec_vprod, mulVec_single_one, mulVec_zero]

lemma prodMat_col_right (j : Fin q) :
    (prodMat A B).col (j.natAdd p) = vprod m n (0, B.col j) := by
  rw [← mulVec_single_one, ← vprod_single_snd, prodMat_mulVec_vprod, mulVec_single_one, mulVec_zero]

lemma prodMat_left_left (i : Fin m) (j : Fin p) :
    prodMat A B (i.castAdd n) (j.castAdd q) = A i j := by
  rw [← col_apply (A := prodMat A B), prodMat_col_left, vprod_castAdd]
  rfl

lemma prodMat_left_right (i : Fin m) (j : Fin q) :
    prodMat A B (i.castAdd n) (j.natAdd p) = 0 := by
  rw [← col_apply (A := prodMat A B), prodMat_col_right, vprod_castAdd]
  rfl

lemma prodMat_right_left (i : Fin n) (j : Fin p) :
    prodMat A B (i.natAdd m) (j.castAdd q) = 0 := by
  rw [← col_apply (A := prodMat A B), prodMat_col_left, vprod_natAdd]
  rfl

lemma prodMat_right_right (i : Fin n) (j : Fin q) :
    prodMat A B (i.natAdd m) (j.natAdd p) = B i j := by
  rw [← col_apply (A := prodMat A B), prodMat_col_right, vprod_natAdd]
  rfl

lemma mat_ext_vprod {C D : Mat m (p+q)}
    (h : ∀ v, C *ᵥ vprod p q v = D *ᵥ vprod p q v) : C = D := by
  apply ext_of_mulVec_single
  intro j
  rw [← (vprod p q).apply_symm_apply (Pi.single j (1 : ℝ)), h]

lemma prodMat_mul {p' q' : ℕ} (C : Mat p p') (D : Mat q q') :
    prodMat A B * prodMat C D = prodMat (A * C) (B * D) := by
  apply mat_ext_vprod
  intro v
  rw [← mulVec_mulVec, prodMat_mulVec_vprod, prodMat_mulVec_vprod,
    prodMat_mulVec_vprod, mulVec_mulVec, mulVec_mulVec]

lemma prodMat_one : prodMat (1 : Mat m m) (1 : Mat n n) = 1 := by
  apply mat_ext_vprod
  intro v
  rw [one_mulVec, prodMat_mulVec_vprod, one_mulVec, one_mulVec]

lemma prodMat_det (A : Mat m m) (B : Mat n n) :
    (prodMat A B).det = A.det * B.det :=
  det_of_vprod_mulVec _ _ _ (prodMat_mulVec_vprod A B)

lemma prodMat_transpose : (prodMat A B)ᵀ = prodMat Aᵀ Bᵀ := by
  ext i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [transpose_apply, prodMat_left_left, prodMat_left_right,
      prodMat_right_left, prodMat_right_right]

end

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CmAt.prodMat {A : L → Mat m p} {B : L → Mat n q} {x : L}
    (hA : CmAt L k A x) (hB : CmAt L k B x) :
    CmAt L k (fun y => prodMat (A y) (B y)) x := by
  refine cmAt_matrix.mpr fun i j => ?_
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · simp_rw [prodMat_left_left]
    exact hA.matrix_elem ..
  · simp_rw [prodMat_left_right]
    exact cmAt_const
  · simp_rw [prodMat_right_left]
    exact cmAt_const
  · simp_rw [prodMat_right_right]
    exact hB.matrix_elem ..

lemma jac_prodMap {P : Mfd p} {Q : Mfd q} {f : M → P} {g : N → Q} (z : M × N)
    (hf : CdAt M P 1 f z.1) (hg : CdAt N Q 1 g z.2) :
    jac (M ×ᵐ N) (P ×ᵐ Q) (Prod.map f g) z = prodMat (jac M P f z.1) (jac N Q g z.2) := by
  unfold prodMat
  apply HasJacAt.jac
  exact ((hf.hasJacAt le_rfl).comp (M := M ×ᵐ N) z hasJacAt_fst).prodMk
    ((hg.hasJacAt le_rfl).comp (M := M ×ᵐ N) z hasJacAt_snd)

lemma jac_vprod (v : V m × V n) :
    jac (flat m ×ᵐ flat n) (flat (m+n)) (vprod m n) v = 1 :=
  jac_chart (M := flat m ×ᵐ flat n)

lemma jac_vprod_symm (v : V (m+n)) :
    jac (flat (m+n)) (flat m ×ᵐ flat n) (vprod m n).symm v = 1 := by
  rw [← (vprod m n).apply_symm_apply v]
  exact jac_chart_symm (M := flat m ×ᵐ flat n) (x := (vprod m n).symm v)

variable {e : OpenPartialHomeomorph M (V m)} {d : OpenPartialHomeomorph N (V n)}

lemma jac_prodChart (he : IsChart M 1 e) (hd : IsChart N 1 d) {z : M × N}
    (hz : z ∈ (prodChart M N e d).source) :
    jac (M ×ᵐ N) (flat (m+n)) (prodChart M N e d) z =
    prodMat (jac M (flat m) e z.1) (jac N (flat n) d z.2) := by
  change jac (M ×ᵐ N) (flat (m+n)) (vprod m n ∘ Prod.map e d) z = _
  rw [jac_comp (M := M ×ᵐ N) z cd_vprod.cdAt ((he.cdAt hz.1.1).prodMap _ (hd.cdAt hz.1.2)),
    jac_vprod, Matrix.one_mul, jac_prodMap z (he.cdAt hz.1.1) (hd.cdAt hz.1.2)]

lemma jac_prodChart_symm (he : IsChart M 1 e) (hd : IsChart N 1 d) {v : V (m+n)}
    (hv : v ∈ (prodChart M N e d).target) :
    jac (flat (m+n)) (M ×ᵐ N) (prodChart M N e d).symm v =
    prodMat (jac (flat m) M e.symm ((vprod m n).symm v).1)
      (jac (flat n) N d.symm ((vprod m n).symm v).2) := by
  change jac (flat (m+n)) (M ×ᵐ N) (Prod.map e.symm d.symm ∘ (vprod m n).symm) v = _
  rw [jac_comp (M := flat (m+n)) v ((he.symm_cdAt hv.2.1).prodMap _ (hd.symm_cdAt hv.2.2))
    cd_vprod_symm.cdAt, jac_vprod_symm, Matrix.mul_one]
  exact jac_prodMap _ (he.symm_cdAt hv.2.1) (hd.symm_cdAt hv.2.2)

/-! ### Product frames -/

def prodFrame {X Y : Type} (A : X → Mat m p) (B : Y → Mat n q) (z : X × Y) :
    Mat (m+n) (p+q) :=
  prodMat (A z.1) (B z.2)

section

variable {A : M → Mat m p} {A' : M → Mat p m} {B : N → Mat n q} {B' : N → Mat q n}
  {f : M × N → E} {z : M × N} {x : M} {y : N}

lemma IsDFrame.prod (ha : IsDFrame M A A') (hb : IsDFrame N B B') :
    IsDFrame (M ×ᵐ N) (prodFrame A B) (prodFrame A' B') where
  regular := ha.reg.prod hb.reg
  fr_co z := by rw [prodFrame, prodFrame, prodMat_mul, ha.fr_co, hb.fr_co, prodMat_one]
  chart_fr z := by
    dsimp only
    apply (((ha.chart_fr z.1).comp z (cd_fst ha.reg z)).prodMat
      ((hb.chart_fr z.2).comp z (cd_snd hb.reg z))).congr_of_eventuallyEq
    filter_upwards [((M ×ᵐ N).chart z).open_source.mem_nhds ((M ×ᵐ N).mem z)] with w hw
    rw [jac_prodChart (M.isChart _) (N.isChart _) hw, prodFrame, prodMat_mul]
    rfl
  chart_co z := by
    dsimp only
    apply (((ha.chart_co z.1).comp z (cd_fst ha.reg z)).prodMat
      ((hb.chart_co z.2).comp z (cd_snd hb.reg z))).congr_of_eventuallyEq
    filter_upwards [((M ×ᵐ N).chart z).open_source.mem_nhds ((M ×ᵐ N).mem z)] with w hw
    rw [jac_prodChart_symm (M.isChart _) (N.isChart _)
      ((prodChart M N (M.chart z.1) (N.chart z.2)).map_source hw), prodFrame, prodMat_mul,
      show prodChart M N (M.chart z.1) (N.chart z.2) = (M ×ᵐ N).chart z from rfl,
      chart_prod_apply, ContinuousLinearEquiv.symm_apply_apply]
    rfl

/-! ### Slicing -/

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CmAt.slice_left (hf : CmAt (M ×ᵐ N) k f (x, y)) (hM : Reg M k) :
    CmAt M k (fun x => f (x, y)) x :=
  hf.comp x ((hM.prodMk cd_const) x)

lemma jac_slice_col_left (A : M → Mat m p) (B : N → Mat n q) (x : M) (y : N)
    (i : Fin p) :
    jac M (M ×ᵐ N) (fun x => (x, y)) x *ᵥ (A x).col i =
    (prodFrame A B (x, y)).col (i.castAdd q) := by
  change jac M (M ×ᵐ N) (fun x => (id x, y)) x *ᵥ (A x).col i = _
  rw [(hasJacAt_id.prodMk hasJacAt_const).jac, vstack_mulVec, one_mulVec, zero_mulVec,
    prodFrame, prodMat_col_left]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CmAt.slice_right (hf : CmAt (M ×ᵐ N) k f (x, y)) (hM : Reg N k) :
    CmAt N k (fun y => f (x, y)) y :=
  hf.comp y ((cd_const.prodMk hM) y)

lemma jac_slice_col_right (A : M → Mat m p) (B : N → Mat n q) (x : M) (y : N)
    (i : Fin q) :
    jac N (M ×ᵐ N) (fun y => (x, y)) y *ᵥ (B y).col i =
    (prodFrame A B (x, y)).col (i.natAdd p) := by
  change jac N (M ×ᵐ N) (fun y => (x, id y)) y *ᵥ (B y).col i = _
  rw [(hasJacAt_const.prodMk hasJacAt_id).jac, vstack_mulVec, one_mulVec, zero_mulVec,
    prodFrame, prodMat_col_right]

lemma frD_prod_left (A : M → Mat m p) (B : N → Mat n q) (hM : Reg M 1)
    (hf : CmAt (M ×ᵐ N) 1 f (x, y)) (i : Fin p) :
    frD (M ×ᵐ N) (prodFrame A B) (i.castAdd q) f (x, y) =
    frD M A i (fun x => f (x, y)) x :=
  (frD_comp_of_col (M := M) (N := M ×ᵐ N) (fr := A) (fr' := prodFrame A B)
    (P := fun x => (x, y)) hf ((hM.prodMk cd_const) _)
    (jac_slice_col_left A B x y i)).symm

lemma frDs_prod_left (ha : IsDFrame M A A') (hb : IsDFrame N B B')
    (is : List (Fin p)) (hf : CmAt (M ×ᵐ N) is.length f (x, y)) :
    frDs (M ×ᵐ N) (prodFrame A B) (is.map (Fin.castAdd q)) f (x, y) =
    frDs M A is (fun x => f (x, y)) x :=
  ((ha.prod hb).frDs_comp_of_cols (N := M ×ᵐ N) (fr' := prodFrame A B)
    (x := x) (h := f) (M := M)
     (fr := A) (P := fun x => (x, y)) (Fin.castAdd q)
    (ha.reg.prodMk cd_const) (fun x => jac_slice_col_left A B x y) is hf).symm

lemma frD_prod_right (A : M → Mat m p) (B : N → Mat n q) (hM : Reg N 1)
    (hf : CmAt (M ×ᵐ N) 1 f (x, y)) (i : Fin q) :
    frD (M ×ᵐ N) (prodFrame A B) (i.natAdd p) f (x, y) =
    frD N B i (fun y => f (x, y)) y :=
  (frD_comp_of_col (M := N) (N := M ×ᵐ N) (fr := B) (fr' := prodFrame A B)
    (P := fun y => (x, y)) hf ((cd_const.prodMk hM) _)
    (jac_slice_col_right A B x y i)).symm

lemma frDs_prod_right (ha : IsDFrame M A A') (hb : IsDFrame N B B')
    (is : List (Fin q)) (hf : CmAt (M ×ᵐ N) is.length f (x, y)) :
    frDs (M ×ᵐ N) (prodFrame A B) (is.map (Fin.natAdd p)) f (x, y) =
    frDs N B is (fun y => f (x, y)) y :=
  ((ha.prod hb).frDs_comp_of_cols (N := M ×ᵐ N) (fr' := prodFrame A B)
    (x := y) (h := f) (M := N)
     (fr := B) (P := fun y => (x, y)) (Fin.natAdd p)
    (cd_const.prodMk hb.reg) (fun y => jac_slice_col_right A B x y) is hf).symm

private lemma frD_prod_chart_left (A : M → Mat m p) (B : N → Mat n q)
    {w : M × N} (hw : w ∈ ((M ×ᵐ N).chart z).source) (i : Fin p) :
    frD (M ×ᵐ N) (prodFrame A B) (i.castAdd q) ((M ×ᵐ N).chart z) w =
    vprod m n (frD M A i (M.chart z.fst) w.fst, 0) := by
  rw [frD, ← jac_mulVec_flat, frD, ← jac_mulVec_flat, mulVec_col, mulVec_col,
    show (M ×ᵐ N).chart z = prodChart M N (M.chart z.1) (N.chart z.2) from rfl]
  rw [jac_prodChart (M.isChart _) (N.isChart _) (show w ∈ (prodChart M N _ _).source from hw),
    prodFrame, prodMat_mul, prodMat_col_left]

private lemma frD_prod_chart_right (A : M → Mat m p) (B : N → Mat n q)
    {w : M × N} (hw : w ∈ ((M ×ᵐ N).chart z).source) (i : Fin q) :
    frD (M ×ᵐ N) (prodFrame A B) (i.natAdd p) ((M ×ᵐ N).chart z) w =
    vprod m n (0, frD N B i (N.chart z.snd) w.snd) := by
  rw [frD, ← jac_mulVec_flat, frD, ← jac_mulVec_flat, mulVec_col, mulVec_col,
    show (M ×ᵐ N).chart z = prodChart M N (M.chart z.1) (N.chart z.2) from rfl]
  rw [jac_prodChart (M.isChart _) (N.isChart _) (show w ∈ (prodChart M N _ _).source from hw),
    prodFrame, prodMat_mul, prodMat_col_right]

lemma frBracket_prod_mixed (ha : IsDFrame M A A') (hb : IsDFrame N B B')
    (i : Fin p) (j : Fin q) (z : M × N) :
    frBracket (M ×ᵐ N) (prodFrame A B) (i.castAdd q) (j.natAdd p) z = 0 := by
  obtain ⟨x, y⟩ := z
  let e := (M ×ᵐ N).chart (x, y)
  have hx : (x, y) ∈ e.source := (M ×ᵐ N).mem _
  have h := ha.prod hb
  have hc (k) : CmAt (M ×ᵐ N) 1 (frD (M ×ᵐ N) (prodFrame A B) k e) (x, y) :=
    ((h.reg.isChart _).cdAt hx).cmAt.frD h k le_rfl
  rw [frBracket, frD_prod_left A B ha.reg (hc _), frD_prod_right A B hb.reg (hc _)]
  refine sub_eq_zero.mpr (Eq.trans (b := 0) ?_ (Eq.symm ?_) : _ = _)
  · exact (frD_congr A i (f' := fun _ => vprod m n (0, frD N B j (N.chart y) y)) (by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const) (e.open_source.mem_nhds hx)]
        with w hw
      exact frD_prod_chart_right A B hw j)).trans (frD_const ..)
  · exact (frD_congr B j (f' := fun _ => vprod m n (frD M A i (M.chart x) x, 0)) (by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id) (e.open_source.mem_nhds hx)]
        with w hw
      exact frD_prod_chart_left A B hw i)).trans (frD_const ..)

lemma frD_prod_comm (ha : IsDFrame M A A') (hb : IsDFrame N B B')
    (hf : CmAt (M ×ᵐ N) 2 f z) (i : Fin p) (j : Fin q) :
    let d := frD (M ×ᵐ N) (prodFrame A B) (E := E)
    d (i.castAdd q) (d (j.natAdd p) f) z = d (j.natAdd p) (d (i.castAdd q) f) z := by
  dsimp only
  rw [← sub_eq_zero, (ha.prod hb).commutator hf, frBracket_prod_mixed ha hb, map_zero]

end

/-! ### Temporal direction -/

abbrev lineFrame (_ : ℝ) : Mat 1 1 := 1

lemma jac_line_chart (s t : ℝ) : jac line (flat 1) (line.chart s) t = 1 :=
  jac_chart (M := line) (x := t)

lemma jac_line_chart_symm (s t : ℝ) :
    jac (flat 1) line (line.chart s).symm (line.chart s t) = 1 :=
  jac_chart_symm (M := line) (x := t)

lemma isDFrame_line : IsDFrame line lineFrame lineFrame where
  regular := reg_line
  fr_co _ := Matrix.one_mul _
  chart_fr s := by
    have hj : jac line (flat 1) (line.chart s) = fun _ => 1 := funext (jac_line_chart s)
    change CmAt line ω (fun t => jac line (flat 1) (line.chart s) t * (1 : Mat 1 1)) s
    rw [hj]
    exact cmAt_const
  chart_co s := by
    have hj : (fun t => (1 : Mat 1 1) * jac (flat 1) line (line.chart s).symm (line.chart s t))
        = fun _ => (1 : Mat 1 1) * (1 : Mat 1 1) :=
      funext fun t => by rw [jac_line_chart_symm]
    exact cmAt_const.congr_of_eventuallyEq (Eventually.of_forall (congrFun hj))

lemma frD_line (i : Fin 1) (f : ℝ → E) : frD line lineFrame i f = deriv f := by
  funext t
  have : i = 0 := Subsingleton.elim ..
  subst i
  rw [frD, mderiv_eq_fderiv, linChart_symm_line, col_apply, lineFrame, one_apply_eq]
  rfl

lemma frDs_line (is : List (Fin 1)) (f : ℝ → E) :
    frDs line lineFrame is f = iteratedDeriv is.length f := by
  induction is with
  | nil => rw [List.length_nil, iteratedDeriv_zero, frDs_nil]
  | cons i is ih => rw [frDs_cons, ih, List.length_cons, iteratedDeriv_succ, frD_line]

lemma jac_line_add (s t : ℝ) : jac line line (fun u => u + s) t = 1 := by
  apply ext_of_mulVec_single
  intro
  have hd : HasFDerivAt (fun u => u + s) (.id ℝ ℝ) t := (hasFDerivAt_id t).add_const s
  rw [jac_mulVec, hd.fderiv,
    ContinuousLinearMap.id_apply, ContinuousLinearEquiv.apply_symm_apply, one_mulVec]

/-! ### Cylinders -/

structure IsCylFrame (M : Mfd m) (A : M → Mat m 3) (A' : M → Mat 3 m)
    (R : ℝ × M → Mat (1+m) 4) : Prop where
  spatial : IsDFrame M A A'
  eq : R = prodFrame lineFrame A

lemma cyl_succ (i : Fin 3) : i.natAdd 1 = i.succ :=
  Fin.ext (Nat.add_comm ..)

def prodTimeShift {X : Type} (s : ℝ) (z : ℝ × X) : ℝ × X := (z.1 + s, z.2)

lemma cd_prodTimeShift (hM : Reg M k) (s : ℝ) :
    Cd (line ×ᵐ M) (line ×ᵐ M) k (prodTimeShift s) :=
  fun z => (((cd_iff_contDiff line line).mpr
    (contDiff_id.add contDiff_const)) _).prodMap z (hM _)

lemma jac_prodTimeShift (s : ℝ) (z : ℝ × M) :
    jac (line ×ᵐ M) (line ×ᵐ M) (prodTimeShift s) z = 1 := by
  have hs : Cd line line 1 (fun u => u + s) :=
    (cd_iff_contDiff line line).mpr (contDiff_id.add contDiff_const)
  change jac (line ×ᵐ M) (line ×ᵐ M) (Prod.map (fun u => u + s) id) z = 1
  rw [jac_prodMap z (hs _) (M.reg_one _), jac_line_add, jac_id, prodMat_one]

namespace IsCylFrame

variable {A : M → Mat m 3} {A' : M → Mat 3 m} {R : ℝ × M → Mat (1+m) 4}
  {f : ℝ × M → E} {z : ℝ × M} {t : ℝ} {x : M}
  (h : IsCylFrame M A A' R)

include h

lemma frame : IsDFrame (line ×ᵐ M) R (prodFrame lineFrame A') := by
  rw [h.eq]
  exact isDFrame_line.prod h.spatial

lemma frD_time (hf : CmAt (line ×ᵐ M) 1 f (t, x)) :
    frD (line ×ᵐ M) R 0 f (t, x) = deriv (fun t => f (t, x)) t := by
  rw [h.eq]
  exact (frD_prod_left (M := line) (N := M) lineFrame A reg_line hf 0).trans (by rw [frD_line])

lemma hasDerivAt_time (hf : CmAt (line ×ᵐ M) 1 f (t, x)) :
    HasDerivAt (fun t => f (t, x)) (frD (line ×ᵐ M) R 0 f (t, x)) t := by
  rw [h.frD_time hf]
  exact (((cmAt_iff_contDiffAt line).mp
    (hf.slice_left reg_line)).differentiableAt (by simp)).hasDerivAt

lemma frD_space (hf : CmAt (line ×ᵐ M) 1 f (t, x)) (i : Fin 3) :
    frD (line ×ᵐ M) R i.succ f (t, x) = frD M A i (fun x => f (t, x)) x := by
  rw [h.eq, ← cyl_succ]
  exact frD_prod_right (M := line) (N := M) lineFrame A h.spatial.reg hf i

lemma frDs_time (l : ℕ) (hf : CmAt (line ×ᵐ M) l f (t, x)) :
    frDs (line ×ᵐ M) R (List.replicate l 0) f (t, x) =
    iteratedDeriv l (fun t => f (t, x)) t := by
  have h0 := frDs_prod_left isDFrame_line h.spatial (List.replicate l 0)
    (by rw [List.length_replicate]; exact hf : CmAt (line ×ᵐ M) _ f (t, x))
  rw [h.eq]
  rw [List.map_replicate, frDs_line, List.length_replicate] at h0
  exact h0

lemma frDs_space (is : List (Fin 3)) (hf : CmAt (line ×ᵐ M) is.length f (t, x)) :
    frDs (line ×ᵐ M) R (is.map Fin.succ) f (t, x) =
    frDs M A is (fun x => f (t, x)) x := by
  rw [h.eq, ← show (Fin.natAdd 1 : Fin 3 → Fin 4) = Fin.succ from funext cyl_succ]
  exact frDs_prod_right isDFrame_line h.spatial is hf

lemma time_comm (hf : CmAt (line ×ᵐ M) 2 f z) (i : Fin 4) :
    frD (line ×ᵐ M) R 0 (frD (line ×ᵐ M) R i f) z =
    frD (line ×ᵐ M) R i (frD (line ×ᵐ M) R 0 f) z := by
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
      rw [h.eq, ← cyl_succ]
      exact frD_prod_comm isDFrame_line h.spatial hf 0 j

lemma commutator_space (hf : CmAt (line ×ᵐ M) 2 f z)
    {i j : Fin 3} {b : V 3} (hb : frBracket M A i j z.2 = A z.2 *ᵥ b) :
    frD (line ×ᵐ M) R i.succ (frD (line ×ᵐ M) R j.succ f) z -
    frD (line ×ᵐ M) R j.succ (frD (line ×ᵐ M) R i.succ f) z =
    ∑ k, b k • frD (line ×ᵐ M) R k.succ f z := by
  obtain ⟨t, x⟩ := z
  exact (congrArg₂ (· - ·) (h.frDs_space [i, j] hf) (h.frDs_space [j, i] hf)).trans
    ((h.spatial.commutator_of_bracket (hf.slice_right h.spatial.reg) hb).trans
      (Finset.sum_congr rfl fun k _ => congrArg (b k • ·)
        (h.frD_space (hf.of_le (by norm_num)) k).symm))

lemma time_comm_frDs (is : List (Fin 4)) (hf : CmAt (line ×ᵐ M) (is.length + 1) f z) :
    frD (line ×ᵐ M) R 0 (frDs (line ×ᵐ M) R is f) z =
    frDs (line ×ᵐ M) R is (frD (line ×ᵐ M) R 0 f) z := by
  induction is generalizing z with
  | nil => rfl
  | cons i is ih =>
    have he : (2 + is.length : ℕ∞ω) = (i :: is).length + 1 := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [add_comm 2, add_assoc]
      rfl
    rw [frDs_cons, frDs_cons, h.time_comm (hf.frDs h.frame is he.le)]
    apply frD_congr
    have hl : (is.length : ℕ∞ω) + 1 ≤ (i :: is).length + 1 := by simp
    filter_upwards [(hf.of_le hl).eventually h.frame.reg (by simp)] with w hw
    exact ih hw

end IsCylFrame

/-! ### Temporal normal ordering -/

/-- Spatial indices of a spacetime word, omitting temporal derivatives. -/
def spaceWord (is : List (Fin 4)) : List (Fin 3) :=
  is.filterMap (Fin.cases none some)

lemma spaceWord_zero (is : List (Fin 4)) :
    spaceWord (0 :: is) = spaceWord is := rfl

lemma spaceWord_succ (i : Fin 3) (is : List (Fin 4)) :
    spaceWord (i.succ :: is) = i :: spaceWord is := by
  simp [spaceWord]

lemma spaceWord_length (is : List (Fin 4)) :
    (spaceWord is).length + is.count 0 = is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    cases i using Fin.cases <;> simp [spaceWord_zero, spaceWord_succ] <;> omega

lemma spaceWord_map (is : List (Fin 3)) : spaceWord (is.map Fin.succ) = is := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [List.map_cons, spaceWord_succ, ih]

lemma spaceWord_append (is js : List (Fin 4)) :
    spaceWord (is ++ js) = spaceWord is ++ spaceWord js := List.filterMap_append

lemma spaceWord_replicate (n : ℕ) : spaceWord (List.replicate n 0) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, spaceWord_zero, ih]

namespace IsCylFrame

variable {A : M → Mat m 3} {A' : M → Mat 3 m} {R : ℝ × M → Mat (1+m) 4}
  {f : ℝ × M → E} {z : ℝ × M} {t : ℝ} {x : M}
  (h : IsCylFrame M A A' R)

include h

local notation "C" => line ×ᵐ M

lemma frDs_normal (is : List (Fin 4)) (hf : CmAt (C) is.length f z) :
    frDs (C) R is f z = frDs (C) R ((spaceWord is).map Fin.succ)
      (frDs (C) R (List.replicate (is.count 0) 0) f) z := by
  induction is generalizing f z with
  | nil => rfl
  | cons i is ih =>
    cases i using Fin.cases with
    | zero =>
      have hf' : CmAt (C) (is.length + 1) f z := by simpa using hf
      rw [spaceWord_zero, List.count_cons_self, frDs_cons, h.time_comm_frDs is hf',
        ih (hf'.frD h.frame 0 le_rfl), List.replicate_succ', frDs_snoc]
    | succ i =>
      rw [spaceWord_succ, show (i.succ :: is).count 0 = is.count 0 by simp,
        List.map_cons, frDs_cons, frDs_cons]
      apply frD_congr
      filter_upwards [hf.eventually h.frame.reg (by simp)] with y hy
      exact ih (hy.of_le (by simp))

lemma frDs_reorder {is js : List (Fin 4)} (hf : CmAt (C) is.length f z)
    (hlen : is.length = js.length) (he : spaceWord is = spaceWord js) :
    frDs (C) R is f z = frDs (C) R js f z := by
  have hc : is.count 0 = js.count 0 := by
    have a := spaceWord_length is
    rw [he, hlen, ← spaceWord_length js] at a
    exact Nat.add_left_cancel a
  rw [h.frDs_normal is hf, h.frDs_normal js (by rwa [← hlen]), hc, he]

lemma frDs_time_outer (is : List (Fin 4)) (hf : CmAt (C) is.length f z) :
    frDs (C) R is f z = frDs (C) R (List.replicate (is.count 0) 0)
      (frDs (C) R ((spaceWord is).map Fin.succ) f) z := by
  rw [← frDs_append]
  exact h.frDs_reorder hf (by simp; rw [add_comm, spaceWord_length])
    (by rw [spaceWord_append, spaceWord_map, spaceWord_replicate, List.nil_append])

lemma frDs_slice (is : List (Fin 4)) (hf : CmAt (C) is.length f (t, x)) :
    frDs (C) R is f (t, x) = frDs M A (spaceWord is)
      (fun y => frDs (C) R (List.replicate (is.count 0) 0) f (t, y)) x := by
  rw [h.frDs_normal is hf]
  refine h.frDs_space _ (hf.frDs h.frame _ ?_)
  rw [List.length_replicate, ← Nat.cast_add, spaceWord_length]

lemma frDs_iteratedDeriv (is : List (Fin 4)) (hf : CmAt (C) is.length f (t, x)) :
    frDs (C) R is f (t, x) = frDs M A (spaceWord is)
      (fun y => iteratedDeriv (is.count 0) (fun t => f (t, y)) t) x := by
  rw [h.frDs_slice is hf]
  apply frDs_congr
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
    (hf.eventually h.frame.reg (by simp))] with y hy
  exact h.frDs_time _ (hy.of_le (by rw [← spaceWord_length is]; simp))

end IsCylFrame

/-! ### Invariance for arbitrary fields -/

lemma mderiv_zero_of_not_has {f : M → E} {x : M} (h : ¬ ∃ A, HasMDerivAt M f A x) :
    mderiv M f x = 0 := by
  rw [mderiv]
  exact fderiv_zero_of_not_differentiableAt fun hd =>
    h ⟨_, hasMDerivAt_iff_chart.mpr hd.hasFDerivAt⟩

lemma mderiv_comp_of_right_inverse (f : N → E) {P : M → N} {Q : N → M} {x : M}
    (hP : CdAt M N 1 P x) (hQ : CdAt N M 1 Q (P x)) (hx : Q (P x) = x)
    (he : P ∘ Q =ᶠ[𝓝 (P x)] id) (v : V m) :
    mderiv M (f ∘ P) x v = mderiv N f (P x) (jac M N P x *ᵥ v) := by
  by_cases h : ∃ B, HasMDerivAt N f B (P x)
  · obtain ⟨B, hb⟩ := h
    rw [hb.mderiv, (hb.comp x (hP.hasJacAt le_rfl)).mderiv]
    rfl
  rw [mderiv_zero_of_not_has h]
  have hn : ¬ ∃ A, HasMDerivAt M (f ∘ P) A x := by
    rintro ⟨A, ha⟩
    rw [← hx] at ha
    refine h ⟨_, (ha.comp (P x) (hQ.hasJacAt le_rfl)).congr_of_eventuallyEq ?_⟩
    exact he.mono fun _ hh => congrArg f hh.symm
  rw [mderiv_zero_of_not_has hn]
  rfl

lemma frDs_comp_equiv (f : N → E) {A : M → Mat m p} {B : N → Mat n p}
    {P : M → N} {Q : N → M}
    (hP : Cd M N 1 P) (hQ : Cd N M 1 Q) (hL : Function.LeftInverse Q P)
    (hR : Function.RightInverse Q P) (hj : ∀ x, jac M N P x * A x = B (P x))
    (is : List (Fin p)) :
    frDs M A is (f ∘ P) = frDs N B is f ∘ P := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [frDs_cons, frDs_cons, ih]
    funext x
    rw [frD, mderiv_comp_of_right_inverse _ (hP x) (hQ _) (hL x)
      (Eventually.of_forall hR), mulVec_col, hj]
    rfl

lemma IsCylFrame.frDs_shift {A : M → Mat m 3} {A' : M → Mat 3 m}
    {R : ℝ × M → Mat (1+m) 4} (h : IsCylFrame M A A' R)
    (s : ℝ) (is : List (Fin 4)) (f : ℝ × M → E) (z : ℝ × M) :
    frDs (line ×ᵐ M) R is (fun z => f (prodTimeShift s z)) z =
    frDs (line ×ᵐ M) R is f (prodTimeShift s z) := by
  refine congrFun (frDs_comp_equiv f (A := R) (B := R) (cd_prodTimeShift h.spatial.reg s)
    (cd_prodTimeShift h.spatial.reg (-s)) (fun w => ?_) (fun w => ?_) (fun w => ?_) is) z
  · simp [prodTimeShift]
  · simp [prodTimeShift]
  · rw [jac_prodTimeShift, Matrix.one_mul, h.eq]
    rfl

/-! ### ESU frame -/

namespace ESU

section

variable (A B : Mat 3 3)

lemma spatialBlock_zero_zero : spatialBlock A 0 0 = 1 := rfl
lemma spatialBlock_zero_succ (i : Fin 3) : spatialBlock A 0 i.succ = 0 := by
  simp [spatialBlock, vecT_succ]
lemma spatialBlock_succ_zero (i : Fin 3) : spatialBlock A i.succ 0 = 0 := by
  simp [spatialBlock, vecT_succ]
lemma spatialBlock_succ_succ (i j : Fin 3) :
    spatialBlock A i.succ j.succ = A i j := by
  simp [spatialBlock, vecT_succ]

lemma spatialBlock_eq : spatialBlock A = prodMat (1 : Mat 1 1) A := by
  have hz : (0 : Fin 4) = Fin.castAdd 3 (0 : Fin 1) := rfl
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · rw [spatialBlock_zero_zero, hz, prodMat_left_left, one_apply_eq]
  · rw [spatialBlock_zero_succ, hz, ← cyl_succ, prodMat_left_right]
  · rw [spatialBlock_succ_zero, hz, ← cyl_succ, prodMat_right_left]
  · rw [spatialBlock_succ_succ, ← cyl_succ, ← cyl_succ, prodMat_right_right]

lemma spatialBlock_one : spatialBlock 1 = 1 := by
  rw [spatialBlock_eq, prodMat_one]

lemma spatialBlock_mul : spatialBlock (A * B) = spatialBlock A * spatialBlock B := by
  rw [spatialBlock_eq, spatialBlock_eq, spatialBlock_eq, prodMat_mul, Matrix.one_mul]

lemma spatialBlock_transpose : spatialBlock Aᵀ = (spatialBlock A)ᵀ := by
  rw [spatialBlock_eq, spatialBlock_eq, prodMat_transpose, transpose_one]

lemma spatialBlock_det : (spatialBlock A).det = A.det := by
  rw [spatialBlock_eq, prodMat_det, det_one, one_mul]

lemma spatialBlock_mulVec (v : V 4) :
    spatialBlock A *ᵥ v = vecT (v 0) (A *ᵥ space v) := by
  calc
    _ = spatialBlock A *ᵥ vprod 1 3 ((vprod 1 3).symm v) := by
      rw [ContinuousLinearEquiv.apply_symm_apply]
    _ = _ := by
      rw [spatialBlock_eq, vprod13_symm, prodMat_mulVec_vprod, one_mulVec, vprod13]

lemma spatialBlock_mulVec_vecT (t : ℝ) (v : V 3) :
    spatialBlock A *ᵥ vecT t v = vecT t (A *ᵥ v) := by
  rw [spatialBlock_mulVec, vecT_zero, space_vecT]

end

lemma frame_eq : frame = prodFrame lineFrame S3.frame :=
  funext fun _ => spatialBlock_eq _

lemma coframe_eq : coframe = prodFrame lineFrame S3.coframe :=
  funext fun _ => spatialBlock_eq _

lemma isCylFrame : IsCylFrame S3 S3.frame S3.coframe frame :=
  ⟨S3.isDFrame, frame_eq⟩

lemma isDFrame : IsDFrame ESU frame coframe := by
  rw [coframe_eq]
  exact isCylFrame.frame

lemma frame_mul_coframe (p : ESU) : frame p * coframe p = 1 :=
  isDFrame.fr_co p

lemma coframe_mul_frame (p : ESU) : coframe p * frame p = 1 :=
  isDFrame.co_fr p

lemma cd_shift (s : ℝ) : Cd ESU ESU k (shift s) :=
  cd_prodTimeShift S3.reg s

lemma jac_shift (s : ℝ) (p : ESU) : jac ESU ESU (shift s) p = 1 :=
  jac_prodTimeShift (M := S3) s p

end ESU

/-! ### Wall cylinder -/

/-- The wall cylinder. -/
abbrev BCyl := line ×ᵐ S2

namespace BCyl

def frame : BCyl → Mat 3 4 := prodFrame lineFrame S2.frame
def coframe : BCyl → Mat 4 3 := prodFrame lineFrame S2.coframe

lemma isCylFrame : IsCylFrame S2 S2.frame S2.coframe frame :=
  ⟨S2.isDFrame, rfl⟩

lemma isDFrame : IsDFrame BCyl frame coframe := isCylFrame.frame

def shift (s : ℝ) : BCyl → BCyl := prodTimeShift s

lemma cd_shift (s : ℝ) : Cd BCyl BCyl k (shift s) :=
  cd_prodTimeShift S2.isDFrame.reg s

lemma jac_shift (s : ℝ) (p : BCyl) : jac BCyl BCyl (shift s) p = 1 :=
  jac_prodTimeShift (M := S2) s p

end BCyl

abbrev Bderiv (i : Fin 4) (f : BCyl → E) : BCyl → E := frD BCyl BCyl.frame i f
abbrev Bderivs (is : List (Fin 4)) (f : BCyl → E) : BCyl → E :=
  frDs BCyl BCyl.frame is f

@[simp]
lemma Bderivs_nil (f : BCyl → E) : Bderivs [] f = f := rfl

lemma Bderivs_cons (i : Fin 4) (is : List (Fin 4)) (f : BCyl → E) :
    Bderivs (i :: is) f = Bderiv i (Bderivs is f) := rfl

/-! ### Slices and regularity -/

section

variable {f : ESU → E} {z : ESU} {t : ℝ} {x : S3}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CmAt.Ederiv (hf : CmAt ESU ∞ f z) (i : Fin 4) :
    CmAt ESU ∞ (Ederiv i f) z :=
  hf.frD ESU.isDFrame i (by simp)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CmAt.Ederivs (hf : CmAt ESU ∞ f z) (is : List (Fin 4)) :
    CmAt ESU ∞ (Ederivs is f) z :=
  hf.frDs_infty ESU.isDFrame is

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cm.Ederiv (hf : Cm ESU ∞ f) (i : Fin 4) :
    Cm ESU ∞ (Ederiv i f) :=
  hf.frD ESU.isDFrame i (by simp)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cm.Ederivs (hf : Cm ESU ∞ f) (is : List (Fin 4)) :
    Cm ESU ∞ (Ederivs is f) :=
  hf.frDs_infty ESU.isDFrame is

lemma Ederiv_time (hf : CmAt ESU 1 f (t, x)) :
    Ederiv 0 f (t, x) = deriv (fun t => f (t, x)) t :=
  ESU.isCylFrame.frD_time hf

lemma hasDerivAt_Ederiv (hf : CmAt ESU 1 f (t, x)) :
    HasDerivAt (fun t => f (t, x)) (Ederiv 0 f (t, x)) t :=
  ESU.isCylFrame.hasDerivAt_time hf

lemma Ederiv_space (hf : CmAt ESU 1 f (t, x)) (i : Fin 3) :
    Ederiv i.succ f (t, x) = Qderiv i (fun x => f (t, x)) x :=
  ESU.isCylFrame.frD_space hf i

lemma Ederivs_time (l : ℕ) (hf : CmAt ESU l f (t, x)) :
    Ederivs (List.replicate l 0) f (t, x) = iteratedDeriv l (fun t => f (t, x)) t :=
  ESU.isCylFrame.frDs_time l hf

lemma Ederivs_space (is : List (Fin 3)) (hf : CmAt ESU is.length f (t, x)) :
    Ederivs (is.map Fin.succ) f (t, x) = Qderivs is (fun x => f (t, x)) x :=
  ESU.isCylFrame.frDs_space is hf

lemma Ederivs_slice (is : List (Fin 4)) (hf : CmAt ESU is.length f (t, x)) :
    Ederivs is f (t, x) = Qderivs (spaceWord is)
      (fun y => Ederivs (List.replicate (is.count 0) 0) f (t, y)) x :=
  ESU.isCylFrame.frDs_slice is hf

lemma Ederiv_time_comm (hf : CmAt ESU 2 f z) (i : Fin 4) :
    Ederiv 0 (Ederiv i f) z = Ederiv i (Ederiv 0 f) z :=
  ESU.isCylFrame.time_comm hf i

lemma Ederiv_time_comm_word (is : List (Fin 4)) (hf : CmAt ESU (is.length + 1) f z) :
    Ederiv 0 (Ederivs is f) z = Ederivs is (Ederiv 0 f) z :=
  ESU.isCylFrame.time_comm_frDs is hf

lemma Ederivs_shift (s : ℝ) (is : List (Fin 4)) (f : ESU → E) (z : ESU) :
    Ederivs is (fun z => f (ESU.shift s z)) z = Ederivs is f (ESU.shift s z) :=
  ESU.isCylFrame.frDs_shift s is f z

lemma Ederiv_shift (s : ℝ) (i : Fin 4) (f : ESU → E) (z : ESU) :
    Ederiv i (fun z => f (ESU.shift s z)) z = Ederiv i f (ESU.shift s z) :=
  Ederivs_shift s [i] f z

end

section

variable {f : BCyl → E} {z : BCyl} {t : ℝ} {x : S2}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CmAt.Bderiv (hf : CmAt BCyl ∞ f z) (i : Fin 4) :
    CmAt BCyl ∞ (Bderiv i f) z :=
  hf.frD BCyl.isDFrame i (by simp)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CmAt.Bderivs (hf : CmAt BCyl ∞ f z) (is : List (Fin 4)) :
    CmAt BCyl ∞ (Bderivs is f) z :=
  hf.frDs_infty BCyl.isDFrame is

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cm.Bderiv (hf : Cm BCyl ∞ f) (i : Fin 4) :
    Cm BCyl ∞ (Bderiv i f) :=
  hf.frD BCyl.isDFrame i (by simp)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cm.Bderivs (hf : Cm BCyl ∞ f) (is : List (Fin 4)) :
    Cm BCyl ∞ (Bderivs is f) :=
  hf.frDs_infty BCyl.isDFrame is

lemma Bderiv_time (hf : CmAt BCyl 1 f (t, x)) :
    Bderiv 0 f (t, x) = deriv (fun t => f (t, x)) t :=
  BCyl.isCylFrame.frD_time hf

lemma hasDerivAt_Bderiv (hf : CmAt BCyl 1 f (t, x)) :
    HasDerivAt (fun t => f (t, x)) (Bderiv 0 f (t, x)) t :=
  BCyl.isCylFrame.hasDerivAt_time hf

lemma Bderiv_space (hf : CmAt BCyl 1 f (t, x)) (i : Fin 3) :
    Bderiv i.succ f (t, x) = Rderiv i (fun x => f (t, x)) x :=
  BCyl.isCylFrame.frD_space hf i

lemma Bderivs_time (l : ℕ) (hf : CmAt BCyl l f (t, x)) :
    Bderivs (List.replicate l 0) f (t, x) = iteratedDeriv l (fun t => f (t, x)) t :=
  BCyl.isCylFrame.frDs_time l hf

lemma Bderivs_space (is : List (Fin 3)) (hf : CmAt BCyl is.length f (t, x)) :
    Bderivs (is.map Fin.succ) f (t, x) = Rderivs is (fun x => f (t, x)) x :=
  BCyl.isCylFrame.frDs_space is hf

lemma Bderivs_slice (is : List (Fin 4)) (hf : CmAt BCyl is.length f (t, x)) :
    Bderivs is f (t, x) = Rderivs (spaceWord is)
      (fun y => Bderivs (List.replicate (is.count 0) 0) f (t, y)) x :=
  BCyl.isCylFrame.frDs_slice is hf

lemma Bderiv_time_comm (hf : CmAt BCyl 2 f z) (i : Fin 4) :
    Bderiv 0 (Bderiv i f) z = Bderiv i (Bderiv 0 f) z :=
  BCyl.isCylFrame.time_comm hf i

lemma Bderiv_time_comm_word (is : List (Fin 4)) (hf : CmAt BCyl (is.length + 1) f z) :
    Bderiv 0 (Bderivs is f) z = Bderivs is (Bderiv 0 f) z :=
  BCyl.isCylFrame.time_comm_frDs is hf

lemma Bderivs_shift (s : ℝ) (is : List (Fin 4)) (f : BCyl → E) (z : BCyl) :
    Bderivs is (fun z => f (BCyl.shift s z)) z = Bderivs is f (BCyl.shift s z) :=
  BCyl.isCylFrame.frDs_shift s is f z

lemma Bderiv_shift (s : ℝ) (i : Fin 4) (f : BCyl → E) (z : BCyl) :
    Bderiv i (fun z => f (BCyl.shift s z)) z = Bderiv i f (BCyl.shift s z) :=
  Bderivs_shift s [i] f z

end

/-! ### Brackets -/

lemma Ederiv_bracket {f : ESU → E} {z : ESU}
    (hf : CmAt ESU 2 f z) (i j : Fin 4) :
    Ederiv i (Ederiv j f) z - Ederiv j (Ederiv i f) z =
    ∑ k, bracketE i j k • Ederiv k f z := by
  cases i using Fin.cases with
  | zero => rw [Ederiv_time_comm hf]; simp [bracketE_zero_left]
  | succ i =>
    cases j using Fin.cases with
    | zero => rw [Ederiv_time_comm hf]; simp [bracketE_zero_mid]
    | succ j =>
      rw [Fin.sum_univ_succ, bracketE_zero_right, zero_smul, zero_add]
      simp only [bracketE_succ]
      exact ESU.isCylFrame.commutator_space hf (S3.frBracket_formula ..)

lemma ESU.frBracket_formula (i j : Fin 4) (z : ESU) :
    frBracket ESU ESU.frame i j z = ESU.frame z *ᵥ bracketE i j := by
  have hc : CmAt ESU 2 (ESU.chart z) z :=
    ((ESU.isDFrame.reg.isChart z).cdAt (ESU.mem z)).cmAt
  calc
    _ = mderiv ESU (ESU.chart z) z (ESU.frame z *ᵥ bracketE i j) := by
      rw [mderiv_mulVec_fr]
      exact Ederiv_bracket hc i j
    _ = _ := by rw [← jac_mulVec_flat, jac_chart, one_mulVec]

lemma Bderiv_bracket {f : BCyl → E} {z : BCyl}
    (hf : CmAt BCyl 2 f z) (i j : Fin 3) :
    Bderiv i.succ (Bderiv j.succ f) z - Bderiv j.succ (Bderiv i.succ f) z =
    ∑ k, -eps3 i j k • Bderiv k.succ f z :=
  BCyl.isCylFrame.commutator_space hf (S2.frBracket_formula ..)

/-! ### Ambient coordinates -/

namespace ESU

def incl (p : ESU) : ℝ × V 4 := (p.1, p.2.1)

lemma cm_fst : Cm ESU k Prod.fst := (cd_fst reg_line).cm

lemma cm_incl : Cm ESU k incl :=
  cm_fst.prodMk (sph.cm_incl.comp (cd_snd S3.reg))

lemma cdAt_iff_cm_incl {P : M → ESU} {x : M} :
    CdAt M ESU k P x ↔ CmAt M k (incl ∘ P) x := by
  refine ⟨fun h => cm_incl.cmAt.comp x h, fun h => ?_⟩
  have h₁ : CdAt M line k (fun x => (P x).1) x := h.fst.cdAt line
  have h₂ : CdAt M S3 k (fun x => (P x).2) x := sph.cdAt_iff_cm_incl.mpr h.snd
  exact h₁.prodMk h₂

lemma mderiv_fst (p : ESU) (v : V 4) : mderiv ESU Prod.fst p v = v 0 := by
  rw [← jac_mulVec_line v 0, jac_fst, fstMat_mulVec, vprod13_symm]

lemma mderiv_incl (p : ESU) (v : V 4) :
    mderiv ESU incl p v = (v 0, sph.frame p.2 *ᵥ space v) := by
  have h := mderiv_prodMk (cm_fst p)
    (sph.cm_incl.cmAt.comp p (cd_snd S3.reg p)) v
  rw [mderiv_fst, mderiv_comp p sph.cm_incl.cmAt (cd_snd S3.reg p), jac_snd,
    sndMat_mulVec, vprod13_symm, sph.mderiv_incl] at h
  exact h

lemma mderiv_incl_fr (p : ESU) (v : V 4) :
    mderiv ESU incl p (frame p *ᵥ v) = (v 0, S3.basisAt p.2 (space v)) := by
  rw [mderiv_incl, frame, spatialBlock_mulVec, vecT_zero, space_vecT, S3.sph_frame_mulVec]

lemma frJac_incl {P : M → ESU} {x : M} (hP : CdAt M ESU 1 P x)
    (fr : M → Mat m p) (v : V p) :
    let w := frJac M ESU fr coframe P x *ᵥ v
    mderiv M (incl ∘ P) x (fr x *ᵥ v) = (w 0, S3.basisAt (P x).2 (space w)) := by
  dsimp only
  rw [mderiv_comp x cm_incl.cmAt hP, mulVec_mulVec, ← isDFrame.frJ,
    ← mulVec_mulVec, mderiv_incl_fr]

lemma cm_z : Cm ESU k z := S3.cm_z.comp (cd_snd S3.reg)

end ESU

lemma Ederiv_incl (p : ESU) (i : Fin 4) :
    Ederiv i ESU.incl p =
    ((Pi.single i 1 : V 4) 0, S3.basisAt p.2 (space (Pi.single i 1))) := by
  rw [Ederiv, frD, ← mulVec_single_one, ESU.mderiv_incl_fr]

lemma Ederiv_fst (p : ESU) (i : Fin 4) : Ederiv i Prod.fst p = if i = 0 then 1 else 0 := by
  rw [Ederiv, frD, ESU.mderiv_fst, ESU.frame, col_apply]
  cases i using Fin.cases <;>
    simp [ESU.spatialBlock_zero_zero, ESU.spatialBlock_zero_succ]

lemma Ederiv_z (p : ESU) (i : Fin 4) :
    Ederiv i ESU.z p = vecT 0 (-S3.xyz p.2) i := by
  obtain ⟨t, x⟩ := p
  cases i using Fin.cases with
  | zero =>
      rw [Ederiv_time ESU.cm_z.cmAt, vecT_zero]
      exact deriv_const (x := t) (c := S3.z x)
  | succ i =>
      rw [Ederiv_space ESU.cm_z.cmAt, vecT_succ]
      exact Qderiv_z i x

/-! ### Mirror reflection and other empty symmetries -/

namespace ESU

lemma cd_spatial {P : S3 → S3} (hP : Cd S3 S3 k P) :
    Cd ESU ESU k (Prod.map id P) :=
  fun p => (reg_line _).prodMap p (hP _)

lemma cd_mirror : Cd ESU ESU k mirror := cd_spatial S3.cd_mirror
lemma cd_opposite : Cd ESU ESU k opposite := cd_spatial S3.cd_neg
lemma cd_inversion : Cd ESU ESU k inversion := cd_spatial S3.cd_inv

lemma jac_spatial {P : S3 → S3} {p : ESU} {A : Mat 3 3} (hP : CdAt S3 S3 1 P p.2)
    (hj : jac S3 S3 P p.2 * S3.frame p.2 = S3.frame (P p.2) * A) :
    jac ESU ESU (Prod.map id P) p * frame p = frame (p.1, P p.2) * spatialBlock A := by
  rw [jac_prodMap p (reg_line _) hP, jac_id, frame, frame, ← spatialBlock_eq,
    ← spatialBlock_mul, ← spatialBlock_mul, hj]

lemma jac_mirror (p : ESU) :
    jac ESU ESU mirror p * frame p = frame (mirror p) * mirrorRot p :=
  jac_spatial (S3.cd_mirror _) (S3.jac_mirror _)

lemma jac_inversion (p : ESU) :
    jac ESU ESU inversion p * frame p = frame (inversion p) * mirrorRot p :=
  jac_spatial (S3.cd_inv _) (S3.jac_inv _)

lemma jac_opposite (p : ESU) :
    jac ESU ESU opposite p * frame p = frame (opposite p) := by
  have h : jac ESU ESU opposite p * frame p = frame (opposite p) * spatialBlock 1 :=
    jac_spatial (S3.cd_neg _) ((S3.jac_neg _).trans (Matrix.mul_one _).symm)
  rw [h, spatialBlock_one, Matrix.mul_one]

lemma mirror_mirror (p : ESU) : mirror (mirror p) = p :=
  Prod.ext rfl (S3.mirror_mirror _)

lemma inversion_inversion (p : ESU) : inversion (inversion p) = p :=
  Prod.ext rfl (inv_inv p.2)

lemma opposite_opposite (p : ESU) : opposite (opposite p) = p :=
  Prod.ext rfl (Subtype.ext (neg_neg p.2.1))

def mirrorO (p : ESU) : Mat 3 3 := -(S3.rotate p.2⁻¹)

lemma mirrorRot_eq (p : ESU) : mirrorRot p = spatialBlock (mirrorO p) := rfl

lemma mirrorO_eq (p : ESU) : mirrorO p = -(S3.rotate p.2)ᵀ := by
  rw [mirrorO, S3.rotate_inv]

lemma mirrorO_transpose_mul (p : ESU) : (mirrorO p)ᵀ * mirrorO p = 1 := by
  rw [mirrorO, transpose_neg, neg_mul_neg, S3.rotate_transpose_mul]

lemma mirrorO_det (p : ESU) : (mirrorO p).det = -1 := by
  rw [mirrorO, Matrix.det_neg, S3.rotate_det]
  norm_num

lemma mirrorRot_transpose_mul (p : ESU) : (mirrorRot p)ᵀ * mirrorRot p = 1 := by
  rw [mirrorRot_eq, ← spatialBlock_transpose, ← spatialBlock_mul,
    mirrorO_transpose_mul, spatialBlock_one]

lemma mirrorRot_det (p : ESU) : (mirrorRot p).det = -1 := by
  rw [mirrorRot_eq, spatialBlock_det, mirrorO_det]

lemma cm_mirrorO : Cm ESU k mirrorO :=
  ((S3.cm_rotate.comp S3.cd_inv).comp (cd_snd S3.reg)).neg

lemma cm_mirrorRot : Cm ESU k mirrorRot := by
  have he (p : ESU) : mirrorRot p = prodMat (1 : Mat 1 1) (mirrorO p) :=
    spatialBlock_eq _
  rw [funext he]
  exact fun p => cmAt_const.prodMat (cm_mirrorO p)

end ESU

namespace S3

lemma xyz_equator (u : S2) : xyz (equator u) = u.1 := imQ_packQ ..
lemma z_equator (u : S2) : z (equator u) = 0 := reQ_packQ ..

lemma xyz_inv (q : S3) : xyz q⁻¹ = -xyz q := imQ_packQ ..
lemma z_inv (q : S3) : z q⁻¹ = z q := reQ_packQ ..

lemma xyz_mirror (q : S3) : xyz (mirror q) = xyz q := by
  change -xyz q⁻¹ = _
  rw [xyz_inv, neg_neg]

lemma z_mirror (q : S3) : z (mirror q) = -z q :=
  congrArg Neg.neg (z_inv q)

lemma mirror_eq_self_iff {q : S3} : mirror q = q ↔ z q = 0 :=
  ⟨fun he => by linarith [z_mirror q, congrArg z he],
   fun hz => ext_xyz_z (xyz_mirror q) (by rw [z_mirror, hz, neg_zero])⟩

lemma mirror_equator (u : S2) : mirror (equator u) = equator u :=
  mirror_eq_self_iff.mpr (z_equator _)

lemma exists_equator {q : S3} (hz : z q = 0) : ∃ u, q = equator u := by
  have hr := sq_xyz_add_sq_z q
  rw [hz, sq (0 : ℝ), zero_mul, add_zero] at hr
  have hu : xyz q ⬝ᵥ xyz q = 1 := by rw [← rad_sq]; exact hr
  exact ⟨⟨xyz q, hu⟩, ext_xyz_z (xyz_equator ⟨xyz q, hu⟩).symm (hz.trans (z_equator _).symm)⟩

lemma rotate_neg (q : S3) : rotate (-q) = rotate q := by
  have hn : (-q).1 = -q.1 := rfl
  apply ext_of_mulVec_single
  intro
  rw [rotate_mulVec, rotate_mulVec, adj, adj, val_inv, val_inv, hn, conjQ_neg,
    neg_mulQ, neg_mulQ, mulQ_neg, neg_neg]

lemma rotate_equator (u : S2) (v : V 3) :
    rotate (equator u) *ᵥ v = (2 * (u.1 ⬝ᵥ v)) • u.1 - v := by
  have hn : (equator u)⁻¹.1 = packQ (-u.1) 0 := by
    rw [val_inv, equator]
    dsimp only
    rw [conjQ, imQ_packQ, reQ_packQ]
  rw [rotate_mulVec, adj, hn, show (equator u).1 = packQ u.1 0 from rfl,
    mulQ_mul_pure, mulQ_im, imQ_packQ, imQ_packQ, reQ_packQ, reQ_packQ, zero_smul,
    add_zero, neg_smul, smul_neg, neg_neg, cross3_neg,
    cross3_swap (cross3 _ _), neg_neg, cross3_cross3, u.2, one_smul, two_mul,
    add_smul, ← add_sub_assoc]

lemma rotate_mirror (q : S3) : rotate (mirror q) = (rotate q)ᵀ := by
  rw [mirror, rotate_neg, rotate_inv]

end S3

namespace ESU

lemma z_mirror (p : ESU) : z (mirror p) = -z p := S3.z_mirror _
lemma z_inversion (p : ESU) : z (inversion p) = z p := S3.z_inv _
lemma z_opposite (p : ESU) : z (opposite p) = -z p := rfl
lemma z_shift (s : ℝ) (p : ESU) : z (shift s p) = z p := rfl

lemma mirror_eq_self_iff {p : ESU} : mirror p = p ↔ z p = 0 :=
  ⟨fun h => S3.mirror_eq_self_iff.mp (congrArg Prod.snd h),
    fun h => Prod.ext rfl (S3.mirror_eq_self_iff.mpr h)⟩

lemma mirrorO_mirror (p : ESU) : mirrorO (mirror p) = (mirrorO p)ᵀ := by
  rw [mirrorO_eq, mirrorO_eq, transpose_neg,
    show (mirror p).2 = S3.mirror p.2 from rfl, S3.rotate_mirror]

lemma mirrorRot_mirror (p : ESU) : mirrorRot (mirror p) = (mirrorRot p)ᵀ := by
  rw [mirrorRot_eq, mirrorRot_eq, mirrorO_mirror, spatialBlock_transpose]

lemma mirrorO_wall {p : ESU} (hp : z p = 0) (v : V 3) :
    mirrorO p *ᵥ v = v - (2 * (S3.xyz p.2 ⬝ᵥ v)) • S3.xyz p.2 := by
  obtain ⟨u, hu⟩ := S3.exists_equator hp
  rw [mirrorO_eq, hu, ← S3.rotate_mirror, S3.mirror_equator, neg_mulVec,
    S3.rotate_equator, S3.xyz_equator, neg_sub]

end ESU

section
open ESU

lemma Ederivs_opposite (is : List (Fin 4)) (f : ESU → E) (p : ESU) :
    Ederivs is (fun p => f (opposite p)) p = Ederivs is f (opposite p) :=
  congrFun (frDs_comp_equiv f cd_opposite cd_opposite opposite_opposite
    opposite_opposite jac_opposite is) p

lemma Ederiv_opposite (i : Fin 4) (f : ESU → E) (p : ESU) :
    Ederiv i (fun p => f (opposite p)) p = Ederiv i f (opposite p) :=
  Ederivs_opposite [i] f p

private lemma Ederiv_involution {P : ESU → ESU} (hP : Cd ESU ESU 1 P)
    (h : Function.Involutive P) (i : Fin 4) (f : ESU → E) (p : ESU) (A : Mat 4 4)
    (hj : jac ESU ESU P p * frame p = frame (P p) * A) :
    Ederiv i (f ∘ P) p = ∑ j, A j i • Ederiv j f (P p) := by
  rw [Ederiv, frD, mderiv_comp_of_right_inverse f (hP _) (hP _) (h p)
    (Eventually.of_forall h), mulVec_col, hj, ← mulVec_col, mderiv_mulVec_fr]
  rfl

lemma Ederiv_mirror (i : Fin 4) (f : ESU → E) (p : ESU) :
    Ederiv i (fun p => f (mirror p)) p =
    ∑ j, mirrorRot p j i • Ederiv j f (mirror p) :=
  Ederiv_involution cd_mirror mirror_mirror i f p _ (jac_mirror p)

lemma Ederiv_inversion (i : Fin 4) (f : ESU → E) (p : ESU) :
    Ederiv i (fun p => f (inversion p)) p =
    ∑ j, mirrorRot p j i • Ederiv j f (inversion p) :=
  Ederiv_involution cd_inversion inversion_inversion i f p _ (jac_inversion p)

end

/-! ### Derivative of the mirror matrix -/

def cross3Mat (u : V 3) : Mat 3 3 :=
  Matrix.of fun i j => cross3 u (Pi.single j 1) i

lemma cross3Mat_mulVec (u v : V 3) : cross3Mat u *ᵥ v = cross3 u v :=
  mulVec_of_cols (cross3 u) (cross3_add u) (fun _ _ => cross3_smul ..) v

section
open ESU

lemma Ederiv_mirrorO_zero (p : ESU) : Ederiv 0 mirrorO p = 0 := by
  obtain ⟨t, q⟩ := p
  rw [Ederiv_time cm_mirrorO.cmAt]
  exact deriv_const (x := t) (c := -S3.rotate q⁻¹)

lemma Ederiv_mirrorO_entry (p : ESU) (i j k : Fin 3) :
    Ederiv i.succ (fun p => mirrorO p j k) p =
    -2 * (mirrorO p *ᵥ cross3 (Pi.single i 1) (Pi.single k 1)) j := by
  obtain ⟨t, q⟩ := p
  rw [Ederiv_space (cm_mirrorO.cmAt.matrix_elem j k)]
  simp only [mirrorO_eq]
  have he : Qderiv i (fun q => -S3.rotate q k j) q =
      -Qderiv i (fun q => S3.rotate q k j) q :=
    frD_neg _ (S3.cm_rotate.cmAt.matrix_elem k j) i
  apply he.trans
  rw [Qderiv_rotate_entry, neg_mul, neg_mulVec, Pi.neg_apply]
  congr 2
  change _ = -((S3.rotate q).col j ⬝ᵥ cross3 _ _)
  rw [← cross3_dot, dotProduct_single, mul_one, cross3_swap]
  rfl

lemma Ederiv_mirrorO (p : ESU) (i : Fin 3) :
    Ederiv i.succ mirrorO p =
    (-2 : ℝ) • (mirrorO p * cross3Mat (Pi.single i 1)) := by
  ext j k
  rw [Ederiv, ← frD_matrix_elem _ cm_mirrorO.cmAt]
  exact Ederiv_mirrorO_entry p i j k

lemma Ederiv_mirrorRot (p : ESU) (i : Fin 4) :
    Ederiv i mirrorRot p = prodMat (0 : Mat 1 1) (Ederiv i mirrorO p) := by
  have hz : (0 : Fin 4) = Fin.castAdd 3 (0 : Fin 1) := rfl
  ext j k
  rw [Ederiv, ← frD_matrix_elem _ cm_mirrorRot.cmAt]
  simp_rw [mirrorRot_eq]
  cases j using Fin.cases <;> cases k using Fin.cases
  · simp_rw [spatialBlock_zero_zero]
    rw [frD_const, hz, prodMat_left_left, Matrix.zero_apply]
  · simp_rw [spatialBlock_zero_succ]
    rw [frD_const, hz, ← cyl_succ, prodMat_left_right]
  · simp_rw [spatialBlock_succ_zero]
    rw [frD_const, hz, ← cyl_succ, prodMat_right_left]
  · simp_rw [spatialBlock_succ_succ]
    rw [frD_matrix_elem _ cm_mirrorO.cmAt, ← cyl_succ, ← cyl_succ, prodMat_right_right]

end

/-! ### Wall inclusion -/

namespace S3

lemma basisAt_equator_coframe (u : S2) (v : V 2) :
    basisAt (equator u) (S2.coframe u *ᵥ v) = packQ (sph.frame u *ᵥ v) 0 := by
  have h : (S2.coframe u *ᵥ v) ⬝ᵥ u.1 = 0 := by
    rw [dotProduct_comm, S2.coframe_mulVec, dot_cross3_self]
  rw [basisAt, show (equator u).1 = packQ u.1 0 from rfl, mulQ_mul_pure,
    h, neg_zero, ← S2.sph_frame_mulVec, S2.frame_coframe]

lemma jac_equator (u : S2) :
    jac S2 S3 equator u = frame (equator u) * S2.coframe u := by
  apply ext_of_mulVec_single
  intro
  apply sph.frame_injective (equator u)
  rw [← mulVec_mulVec, sph_frame_mulVec, basisAt_equator_coframe]
  exact sph.frame_jac_clm (P := equator) pureQL (fun _ => rfl) _ _

end S3

lemma Rderiv_equator {f : S3 → E} {u : S2} (hf : CmAt S3 1 f (S3.equator u)) (i : Fin 3) :
    Rderiv i (fun u => f (S3.equator u)) u =
    ∑ j, (S2.coframe u * S2.frame u) j i • Qderiv j f (S3.equator u) :=
  frD_comp_of_mat hf (S3.cd_equator u) (by rw [S3.jac_equator, Matrix.mul_assoc]) i

namespace BCyl

def embed (p : BCyl) : ESU := (p.1, S3.equator p.2)

lemma cd_embed : Cd BCyl ESU k embed :=
  fun p => (reg_line _).prodMap p (S3.cd_equator _)

lemma z_embed (p : BCyl) : ESU.z (embed p) = 0 := S3.z_equator _

lemma jac_embed (p : BCyl) :
    jac BCyl ESU embed p = ESU.frame (embed p) * coframe p := by
  have he : jac BCyl ESU embed p =
      prodMat (jac line line id p.1) (jac S2 S3 S3.equator p.2) :=
    jac_prodMap (M := line) (N := S2) (P := line) (Q := S3)
      (f := id) (g := S3.equator) p (reg_line _) (S3.cd_equator _)
  rw [he, jac_id, S3.jac_equator, ESU.frame_eq, prodFrame, coframe, prodFrame,
    prodMat_mul, lineFrame, Matrix.one_mul]
  rfl

lemma coframe_mul_frame (p : BCyl) :
    coframe p * frame p = ESU.spatialBlock (S2.coframe p.2 * S2.frame p.2) := by
  rw [coframe, frame, prodFrame, prodFrame, prodMat_mul, ESU.spatialBlock_eq,
    lineFrame, Matrix.one_mul]

end BCyl

lemma Bderiv_embed {f : ESU → E} {p : BCyl} (hf : CmAt ESU 1 f (BCyl.embed p)) (i : Fin 4) :
    Bderiv i (fun p => f (BCyl.embed p)) p =
    ∑ j, (BCyl.coframe p * BCyl.frame p) j i • Ederiv j f (BCyl.embed p) :=
  frD_comp_of_mat hf (BCyl.cd_embed p) (by rw [BCyl.jac_embed, Matrix.mul_assoc]) i

end ADS

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
