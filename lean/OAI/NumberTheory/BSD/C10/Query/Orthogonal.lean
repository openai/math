module
public import OAI.NumberTheory.BSD.C10.Query.Matrix
public import OAI.NumberTheory.BSD.C10.DSL.PConfig
public import OAI.NumberTheory.BSD.C10.DSL.Squares
public import OAI.NumberTheory.BSD.C09.Quaternion.SchurDefs
import OAI.NumberTheory.BSD.C09.Quaternion.Det
import OAI.NumberTheory.BSD.C09.Quaternion.Schur

set_option autoImplicit false
open scoped Quaternion Matrix

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C10.Query

/-- Orthogonality with given cost. `y` is on anchors only. -/
structure Orthogonal (c : Cfg) (q y : QCol c.A) (m : ℝ) : Prop where
  solve : c.precision.m * y = q
  ortho : c.Qᴴ * y = 0
  nonneg : 0 ≤ m
  cost : qᴴ * y = (QHerm.scalar m).m

/-- Invisibility on displayed anchors. Throughout a zero-link query,
this lifts `Orthogonal` to an invariant of formula syntax. -/
structure Invisible {C c : Cfg} (g : C.Hom c) (q y : QCol c.A) (m : ℝ)
    : Prop extends Orthogonal c q y m where
  vanish : y.submatrix g.anc id = 0

private theorem pd (c : Cfg) : c.D.PD :=
  QHerm.pd_diagonal c.auxDiag_pos

theorem orthogonal (p : PConfig) (q : QCol p.A) :
    Orthogonal p.cfg q (p.floor.m * q) (p.floor.eval q) where
  solve := by rw [PConfig.floor, ← Matrix.mul_assoc, p.good.mul_inv, Matrix.one_mul]
  ortho := Matrix.ext fun v => nomatch p.pure.false v.1
  nonneg := QHerm.nonneg_iff.mp p.good.inv.nonneg q
  cost := by
    ext ⟨⟩ ⟨⟩ : 1
    rw [QHerm.scalar_apply, QHerm.coe_eval, Matrix.mul_assoc]

/-- The full spread solution used in volume computations. -/
theorem Orthogonal.exists_full {c : Cfg} {q y : QCol c.A} {m}
    (h : Orthogonal c q y m) :
    ∃ z : QCol c.Spd,
      c.spread.m * z = c.extendSpd q ∧
      (Matrix.fromCols c.Qᴴ 0 : Matrix c.Vert c.Spd ℍ) * z = 0 ∧
      (c.extendSpd q)ᴴ * z = (QHerm.scalar m).m := by
  refine ⟨Matrix.fromRows y (-((c.D⁻¹).m * (c.Rᴴ * y))), ?_, ?_, ?_⟩
  · rw [Config.spread, QHerm.block_m, Matrix.fromBlocks_mul_fromRows, Config.extendSpd,
      Matrix.mul_neg c.D.m, ← Matrix.mul_assoc c.D.m, (pd c).mul_inv, Matrix.one_mul,
      add_neg_cancel, ← h.solve]
    simp only [Config.precision, QHerm.sub_m, QHerm.cong_m, Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.mul_neg, ← sub_eq_add_neg]
  · rw [Matrix.fromCols_mul_fromRows, h.ortho, Matrix.zero_mul, zero_add]
  · rw [Config.extendSpd, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromRows, h.cost, Matrix.conjTranspose_zero, Matrix.zero_mul, add_zero]

section

variable {C D c d : Cfg} {r : Pack palette} {f : Face C D r} {F : Face c d r}
  {g : C.Hom c} {h : D.Hom d}

private theorem ext_query {I J K : Type} [Fintype I] [Fintype J]
    (u : I ↪ J) (v : K ↪ J)
    (cover : ∀ j, j ∈ Set.range u ∨ j ∈ Set.range v)
    {A : Matrix c.A I ℍ} {B : Matrix d.A J ℍ} {T : Matrix D.A K ℍ}
    (hu : B * qpush u = qpush F.anc * A)
    (hv : B * qpush v = qpush h.anc * T)
    {y : QCol c.A} (hy : (qpush F.anc * y).submatrix h.anc id = 0) :
    Bᴴ * (qpush F.anc * y) = qpush u * (Aᴴ * y) := by
  have old : (Bᴴ * (qpush F.anc * y)).submatrix u id = Aᴴ * y := by
    rw [← qpushH_mul, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hu,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (qpush F.anc),
      qpushH_mul_qpush F.anc.injective, Matrix.one_mul]
  have zero : (Bᴴ * (qpush F.anc * y)).submatrix v id = 0 := by
    rw [← qpushH_mul, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hv,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, qpushH_mul, hy, Matrix.mul_zero]
  refine Matrix.ext fun j k => ?_
  by_cases hj : j ∈ Set.range u
  · obtain ⟨i,rfl⟩ := hj
    rw [qpush_mul_apply u.injective, ← old]; rfl
  · rw [qpush_mul_apply_of_notMem hj]
    obtain ⟨l,rfl⟩ := (cover _).resolve_left hj
    exact congrArg (fun M => M l k) zero

private theorem D_push (g : C.Hom c) :
    c.D.m * qpush g.aux.emb = qpush g.aux.emb * C.D.m := by
  rw [Pack.D, Pack.D, QHerm.diagonal_m, QHerm.diagonal_m]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, qpush_apply]
  split_ifs with h
  · subst i; rw [mul_one, one_mul, Pack.Hom.auxDiag_aux]
  · rw [mul_zero, zero_mul]

private theorem D_inv_push (g : C.Hom c) :
    (c.D⁻¹).m * qpush g.aux.emb = qpush g.aux.emb * (C.D⁻¹).m := by
  calc
    _ = ((c.D⁻¹).m * (qpush g.aux.emb * C.D.m)) * (C.D⁻¹).m := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc (qpush _), (pd C).mul_inv, Matrix.mul_one]
    _ = _ := by
      rw [← D_push, ← Matrix.mul_assoc (c.D⁻¹).m, (pd c).inv_mul, Matrix.one_mul]

private theorem Q_push (g : C.Hom c) :
    c.Q * qpush g.vert = qpush g.anc * C.Q := by
  rw [mul_qpush]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.submatrix_apply, id_eq]
  by_cases hi : i ∈ Set.range g.anc
  · obtain ⟨i,rfl⟩ := hi
    rw [qpush_mul_apply g.anc.injective, g.Q_in]
  · rw [qpush_mul_apply_of_notMem hi, g.Q_out hi]

private theorem precision_stable (s : f.Sq F g h)
    {y : QCol c.A} (hy : (qpush F.anc * y).submatrix h.anc id = 0) :
    d.precision.m * (qpush F.anc * y) = qpush F.anc * (c.precision.m * y) := by
  have eq := ext_query _ _ s.aux_cover F.R_mul_qpush h.R_mul_qpush hy
  simp only [Config.precision, QHerm.sub_m, QHerm.cong_m, QHerm.one_m, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
  rw [eq, ← Matrix.mul_assoc (d.D⁻¹).m, D_inv_push, Matrix.mul_assoc,
    ← Matrix.mul_assoc d.R, F.R_mul_qpush, Matrix.mul_assoc]

private theorem Q_stable (s : f.Sq F g h)
    {y : QCol c.A} (hy : (qpush F.anc * y).submatrix h.anc id = 0) :
    d.Qᴴ * (qpush F.anc * y) = qpush F.vert * (c.Qᴴ * y) := by
  refine ext_query _ _ (fun j => ?_) (Q_push _) (Q_push _) hy
  rw [Pack.Hom.range_vert, Pack.Hom.range_vert]
  exact s.ord_cover _

private theorem cancel {I J : Type} [Fintype I] (u : I ↪ J) {a b : QCol I}
    (h : qpush u * a = qpush u * b) : a = b := by
  refine Matrix.ext fun i j => ?_
  rw [← qpush_mul_apply u.injective a, h, qpush_mul_apply u.injective]

theorem invisible_iff (s : f.Sq F g h) {q y : QCol c.A} {m} :
    Invisible g q y m ↔ Invisible h (qpush F.anc * q) (qpush F.anc * y) m := by
  have v (i j) : (qpush F.anc * y) (h.anc (f.anc i)) j = y (g.anc i) j := by
    rw [s.anc, qpush_mul_apply F.anc.injective]
  have cost : (qpush F.anc * q)ᴴ * (qpush F.anc * y) = qᴴ * y := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (qpush F.anc),
      qpushH_mul_qpush F.anc.injective, Matrix.one_mul]
  constructor
  · intro H
    have vanish : (qpush F.anc * y).submatrix h.anc id = 0 := by
      refine Matrix.ext fun i j => ?_
      obtain ⟨i,rfl⟩ := f.surj i
      exact (v i j).trans (congrArg (fun M => M i j) H.vanish)
    refine ⟨⟨?_, ?_, H.nonneg, cost.trans H.cost⟩, vanish⟩
    · rw [precision_stable s vanish, H.solve]
    · rw [Q_stable s vanish, H.ortho, Matrix.mul_zero]
  · intro H
    refine ⟨⟨cancel F.anc ?_, cancel F.vert ?_, H.nonneg, cost.symm.trans H.cost⟩, ?_⟩
    · rw [← precision_stable s H.vanish, H.solve]
    · rw [← Q_stable s H.vanish, H.ortho, Matrix.mul_zero]
    · exact Matrix.ext fun i j =>
        (v i j).symm.trans (congrArg (fun M => M (f.anc i) j) H.vanish)

theorem Invisible.push {q y : QCol c.A} {m} (H : Invisible g q y m)
    (f : Face C D r) : Invisible (f.pushHom g) q y m := by
  have h : Invisible (f.pushHom g)
      (qpush (id : c.A → c.A) * q) (qpush (id : c.A → c.A) * y) m :=
    (invisible_iff (f.push_sq g)).mp H
  rwa [qpush_id, Matrix.one_mul, Matrix.one_mul] at h

theorem Invisible.pull {q y : QCol d.A} {m} (H : Invisible h q y m)
    (f : Face C D r) : Invisible (f.pullHom h) q y m := by
  apply (invisible_iff (f.pull_sq h)).mpr
  change Invisible h (qpush (id : d.A → d.A) * q) (qpush (id : d.A → d.A) * y) m
  rwa [qpush_id, Matrix.one_mul, Matrix.one_mul]

end

/-! ### Schur calculations -/

namespace Orthogonal

open QHerm Sum

section

variable {I : Type} [Fintype I] [DecidableEq I]
  {D : QHerm I} {q z : QCol I} {m s : ℝ}

private theorem solve_inv (hp : D.PD) (hz : D.m * z = q) :
    D⁻¹.m * q = z := by
  rw [← hz, ← Matrix.mul_assoc, hp.inv_mul, Matrix.one_mul]

private theorem eval_inv (hp : D.PD) (hz : D.m * z = q)
    (hm : qᴴ * z = (scalar m).m) :
    D⁻¹.eval q = m := by
  apply Quaternion.coe_injective
  rw [coe_eval, Matrix.mul_assoc, solve_inv hp hz, hm, scalar_apply]

private theorem pd_before
    (hs : 0 < s) (hp : (D + s • rankOne q).PD) (hz : D.m * z = q)
    (hm : qᴴ * z = (scalar m).m) (hn : 0 ≤ m) : D.PD := by
  have e : (D + s • rankOne q).m * z = (1 + s*m) • q := by
    rw [add_m, smul_m, rankOne_m, Matrix.add_mul, hz, Matrix.smul_mul, Matrix.mul_assoc,
      hm, scalar_eq_smul]
    rw [smul_m, one_m, Matrix.mul_smul, Matrix.mul_one, add_smul, one_smul, mul_smul]
  have hpos : 0 < 1 + s*m := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hs.le hn)
  have aug_pos : ((D + s • rankOne q).aug q s⁻¹).PD := by
    rw [aug_pd_iff_left]
    refine ⟨hp, ?_⟩
    rw [eval_inv hp (z := (1 + s*m)⁻¹ • z) (m := (1 + s*m)⁻¹ * m)]
    · rw [← div_eq_inv_mul, ← one_div]
      exact (div_lt_div_iff₀ hpos hs).mpr (by
        rw [one_mul, mul_comm m]; exact lt_add_of_pos_left _ one_pos)
    · rw [Matrix.mul_smul, e, inv_smul_smul₀ hpos.ne']
    · rw [Matrix.mul_smul, hm, scalar_eq_smul, scalar_eq_smul, smul_m, smul_m, mul_smul]
  rw [aug_pd_iff_right, inv_inv, add_sub_cancel_right] at aug_pos
  exact aug_pos.2

private theorem inv_invariant {J : Type} {B : Matrix J I ℍ}
    (hp : D.PD) (hp' : (D + s • rankOne q).PD)
    (hz : D.m * z = q) (hB : B * z = 0) :
    (D + s • rankOne q)⁻¹.cong B = D⁻¹.cong B := by
  have h : B * D⁻¹.m * (D + s • rankOne q).m = B := by
    rw [add_m, Matrix.mul_add, Matrix.mul_assoc, hp.inv_mul, Matrix.mul_one,
      smul_m, rankOne_m, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_assoc B, solve_inv hp hz, hB, Matrix.zero_mul, smul_zero, add_zero]
  have h := congrArg (· * (D + s • rankOne q)⁻¹.m) h
  rw [Matrix.mul_assoc, hp'.mul_inv, Matrix.mul_one] at h
  apply QHerm.ext
  rw [cong_m, cong_m, h]

end

variable {c : Cfg} {y : QCol c.A} {m : ℝ}

section

variable {q : QCol c.A} (h : Orthogonal c q y m)

private theorem upd_block (s : ℝ) :
    c.mat + s • rankOne (c.extendAxis q) =
      block (.diagonal c.ordDiag) (Matrix.fromCols c.Qᴴ 0)
        (c.spread + s • rankOne (c.extendSpd q)) := by
  rw [Config.mat, Config.extendAxis, ← block_rankOne, ← block_smul, ← block_add]
  simp

theorem upd_spread (s : ℝ) :
    (c.mat + s • rankOne (c.extendAxis q)).submatrix inr =
      c.spread + s • rankOne (c.extendSpd q) := by
  rw [upd_block]; rfl

include h

theorem upd_pd_iff {s : ℝ} (hs : 0 < s) :
    (c.spread + s • rankOne (c.extendSpd q)).PD ↔ c.spread.PD := by
  obtain ⟨_,hz,_,hm⟩ := h.exists_full
  exact ⟨fun hp => pd_before hs hp hz hm h.nonneg,
    fun hp => hp.add_nonneg (smul_nonneg hs.le (rankOne_nonneg _))⟩

theorem upd_data (hp : c.spread.PD) {s : ℝ} (hs : 0 < s) :
    (c.mat + s • rankOne (c.extendAxis q)).schur inr inl = c.mat.schur inr inl ∧
    (c.spread + s • rankOne (c.extendSpd q)).det = c.spread.det * (1 + s * m) := by
  obtain ⟨_,hz,hB,hm⟩ := h.exists_full
  constructor
  · rw [upd_block, schur_block_inr, inv_invariant hp ((h.upd_pd_iff hs).mpr hp) hz hB,
      Config.mat, schur_block_inr]
  · rw [hp.det_add_smul_rankOne, eval_inv hp hz hm,
      abs_of_nonneg (add_nonneg zero_le_one (mul_nonneg hs.le h.nonneg))]

end

theorem shot_spread (q : Shot.At c.A) (d : ℝ) :
    (q.add c d).mat.submatrix inr = c.spread := rfl

theorem shot_schur {q : Shot.At c.A} (h : Orthogonal c q.col y m)
    (hp : c.spread.PD) {d : ℝ} (hd : 0 < d) :
    ((q.add c d).mat.schur inr inl).submatrix (q.vertEquiv c d) =
      (c.mat.schur inr inl).aug 0 (d - m) := by
  let D := (q.add c d).mat
  let S := D.schur inr inl
  let f := q.face c d
  let j : c.Vert → (q.add c d).Vert := f.vert
  let k : Unit → (q.add c d).Vert := fun _ => q.vert c d
  have same (i : c.Spd) : f.axis (inr i) = inr i := by cases i <;> rfl
  obtain ⟨z,hz,hB,hm⟩ := h.exists_full
  have ask : D.off inr (inl ∘ k) = c.extendSpd q.col := by
    refine Matrix.ext fun i _ => ?_
    rw [off_apply, ← same]
    exact q.mat_vert c d _
  have inq : (D.submatrix inr)⁻¹.m * D.off inr (inl ∘ k) = z := by
    rw [ask]
    exact solve_inv hp hz
  have left : S.submatrix j = c.mat.schur inr inl := by
    rw [← f.mat_submatrix, schur_submatrix,
      show f.axis ∘ inr = inr from funext same]
    exact submatrix_schur D _ _ _
  have cross : S.off j k = 0 := by
    have B : D.off (inl ∘ j) inr = Matrix.fromCols c.Qᴴ 0 := by
      refine Matrix.ext fun v i => ?_
      rw [off_apply, ← same]
      exact f.mat_axis (inl v) (inr i)
    unfold S
    rw [off_schur, Matrix.mul_assoc, inq, B, hB, sub_zero]
    exact Matrix.ext fun v _ => q.mat_vert c d (inl v)
  have last : S.submatrix k = scalar (d - m) := by
    apply QHerm.ext
    change (D.schur inr inl).off k k = _
    rw [off_schur, Matrix.mul_assoc, inq, ← off_conjTranspose D inr, ask, hm]
    ext ⟨⟩ ⟨⟩ : 1
    rw [Matrix.sub_apply, off_apply, scalar_apply, scalar_apply, Quaternion.coe_sub]
    exact congrArg (· - (m : ℍ)) (q.mat_vert_vert c hd)
  change S.submatrix (Sum.elim j k) = _
  rw [submatrix_elim, left, cross, last]
  rfl

end Orthogonal
end OAI.NumberTheory.BSD.C10.Query
