module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Probe
public import OAI.NumberTheory.BSD.RADCOM.EC.RR.API
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Scalar
import OAI.NumberTheory.BSD.RADCOM.HMat.Positive

/-!
Bridge to RR width theory. Width `B` here is width in the ordinary system
after embedding `B` into Hermitian matrices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

variable {F : Type} [Field F]
variable [Fintype I] [Fintype J]

/-- Translate of θ along the indicated probe. -/
def shifted (t : X ⟶ M) {φ : KB →+* F} (y : pt F ⟶ M.base φ) :=
  (theta.base φ).pull (t.base φ ≫ translate y)

lemma theta_point {φ : KB →+* F} (y : pt F ⟶ M.base φ) :
    (theta.base φ).pull y = 0 :=
  Curve.theta_pt y

lemma fiber_family (t : X ⟶ mp I) (L : Line X) (q : FiberPt (mp I) F) :
    q.fiber (family t L) = L.base q.φ + ∑ i,
      (shifted (t ≫ axis i) (q.y ≫ (axis i).base q.φ) -
        (theta.pull (t ≫ axis i)).base q.φ) := by
  let g : Line (X.prod (mp I)) →+ Line (X.base q.φ) :=
    ⟨⟨q.fiber,rfl⟩,fun _ _ => rfl⟩
  change g _ = _
  rw [family, Psum, map_add, map_sum]
  refine congrArg (L.base q.φ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [P, map_sub, map_add]
  have : g (theta.pull (snd X _ ≫ axis i)) = 0 := by
    change ((theta.base q.φ).pull (q.y ≫ (axis i).base q.φ)).pull (toPt _) = _
    rw [theta_point, Line.pull_zero]
  rw [this, add_zero]
  rfl

lemma shifted_zero (t : X ⟶ M) (φ : KB →+* F) :
    shifted t (φ := φ) 0 = (theta.pull t).base φ := by
  rw [shifted, translate_zero]; rfl

/-- Ordinary RR width on a power of the auxiliary elliptic curve. -/
def Wide (φ : KB →+* F) (L : Line ((mp I).base φ)) (B : Matrix I I ℤ) : Prop :=
  let := Curve.aux.smooth_map φ
  ∃ W : HMat I, W.mat = QMat.ofInt B ∧
    Curve.aux.HasWidth .none (fun _ => .E) L W

namespace Wide

variable {φ : KB →+* F}
variable {L L' : Line ((mp I).base φ)} {B B' : Matrix I I ℤ}

lemma zero : Wide φ (I := I) 0 0 :=
  let := Curve.aux.smooth_map φ
  ⟨0, by simp, .zero⟩

lemma add (h : Wide φ L B) (k : Wide φ L' B') : Wide φ (L+L') (B+B') := by
  let := Curve.aux.smooth_map φ
  obtain ⟨_,e,h⟩ := h
  obtain ⟨_,f,k⟩ := k
  exact ⟨_, by simp [e, f], h.add k⟩

lemma neg (h : Wide φ L B) : Wide φ (-L) (-B) := by
  let := Curve.aux.smooth_map φ
  obtain ⟨_,e,h⟩ := h
  exact ⟨_, by simp [e], h.neg⟩

lemma sub_same (h : Wide φ L B) (k : Wide φ L' B) : Wide φ (L-L') 0 := by
  simpa [sub_eq_add_neg] using h.add k.neg

lemma sum_zero {α : Type*} (s : Finset α) (L : α → Line ((mp I).base φ))
    (h : ∀ i, Wide φ (L i) 0) :
    Wide φ (∑ i ∈ s, L i) 0 := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; simpa using (h i).add ih

private def qrow (v : I → ℤ) : QRow I :=
  QMat.ofInt (Matrix.of fun _ => v)

private lemma qrow_sq (v : I → ℤ) :
    (qrow v).sq.mat = QMat.ofInt (outer v) := by
  rw [qrow, HMat.mat_sq, QMat.adj_ofInt, ← QMat.ofInt_mul]
  congr 1
  ext
  simp [Matrix.mul_apply, outer_apply]

private lemma qrow_int (v : I → ℤ) {p : Prop} :
    (qrow v).Integral p (fun _ => .E) (fun _ => .E) :=
  ⟨fun _ _ _ => rfl, fun _ i => intCast_mem _ (v i)⟩

private lemma row_bridge [Curve.aux.Smooth F] (φ : KB →+* F) (v : I → ℤ) :
    Curve.aux.row (A := F) .none .E (fun _ => .E) (qrow v) =
      ∑ i, v i • (axis i).base φ := by
  rw [Curve.row_eq, finsum_eq_sum_of_fintype]
  simp only [qrow, QMat.ofInt_apply, Matrix.of_apply, Curve.scalar_intCast,
    Curve.colorId_self, Hom.comp_zsmul, Category.comp_id]
  rfl

lemma row_shifted (b : Γ) (v : I → ℤ) (y : pt F ⟶ M.base φ) :
    Wide φ (shifted (row b v) y) (outer v) := by
  let := Curve.aux.smooth_map φ
  let t : pt F ⟶ M.base φ := (tor (X := pt KB) b).base φ
  let z : (mp I).base φ ⟶ M.base φ := ∑ i, v i • (axis i).base φ
  have e : (row b v).base φ ≫ translate y = z ≫ translate (t+y) := by
    rw [row, Hom.base_add, Hom.base_sum, add_comm ((tor b).base φ), translate_add]
    rfl
  unfold shifted
  rw [e]
  refine ⟨_,qrow_sq v,?_⟩
  have h := Curve.HasWidth.theta_affine (E := Curve.aux) (I := .none) (qrow_int v) (t+y)
  rw [row_bridge φ] at h
  exact h

lemma row_theta (φ : KB →+* F) (b : Γ) (v : I → ℤ) :
    Wide φ ((theta.pull (row b v)).base φ) (outer v) := by
  rw [← shifted_zero]
  exact row_shifted ..

end Wide

lemma IsMat.wide {L : Line (mp I)} {B} (h : IsMat L B) (φ : KB →+* F) :
    Wide φ (L.base φ) B := by
  induction h with
  | zero => exact .zero
  | row => exact .row_theta ..
  | add _ _ ih ik => exact ih.add ik
  | neg _ ih => exact ih.neg

lemma IsMat.wide_aff {L : Line (mp I)} {B} (h : IsMat L B)
    (a : J → Γ) (A : Matrix J I ℤ) (q : FiberPt (mp J) F) :
    Wide q.φ (q.fiber (family (aff a A) L)) B := by
  rw [fiber_family, ← add_zero B]
  refine (h.wide _).add (Wide.sum_zero _ _ fun i => ?_)
  rw [aff_axis]
  exact (Wide.row_shifted ..).sub_same (Wide.row_theta ..)

lemma IsMat.wide_family {L : Line (mp I)} {B} (h : IsMat L B)
    (q : FiberPt (mp I) F) :
    Wide q.φ (q.fiber (family (𝟙 _) L)) B := by
  classical
  rw [← aff_id]
  exact h.wide_aff ..

namespace Wide

variable {B : BMat} {W : HMat (Fin 2)}

private lemma symm (he : W.mat = QMat.ofInt B) : B.IsSymm := by
  have h := W.adj_mat
  rwa [he, QMat.adj_ofInt, QMat.ofInt_inj] at h

private lemma det (he : W.mat = QMat.ofInt B) :
    W.det = |(B.det : ℝ)| := by
  rw [HMat.det, he, QMat.gdet_ofInt]

private lemma complexDet (he : W.mat = QMat.ofInt B) :
    W.complexDet = (B.det : ℝ) := by
  rw [HMat.complexDet, he, QMat.complexDet_ofInt, Complex.intCast_re]

private lemma int_smul (B : BMat) (c : ℤ) :
    (c : ℝ) • QMat.ofInt B = QMat.ofInt (c • B) :=
  let f : BMat →+ QMat (Fin 2) (Fin 2) :=
    ⟨⟨QMat.ofInt,QMat.ofInt_zero⟩,QMat.ofInt_add⟩
  (Int.cast_smul_eq_zsmul ℝ c _).trans (map_zsmul f _ _).symm

private lemma decomp (hs : B.IsSymm) :
    B 0 0 • B = outer (B 0) + B.det • outer ![0,1] := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.det_fin_two, outer_apply, hs.apply 0 1]
  ring

private lemma pd (he : W.mat = QMat.ofInt B) (h : BinPos B) : W.PosDef := by
  have hd : 0 < (B.det : ℝ) := by exact_mod_cast h.det_pos
  have hb : 0 < (B 0 0 : ℝ) := by exact_mod_cast h.1
  have k : (B 0 0 : ℝ) • W =
      (qrow (B 0)).sq + (B.det : ℝ) • (qrow ![0,1]).sq := by
    apply HMat.ext
    rw [HMat.mat_add, HMat.mat_smul, HMat.mat_smul, qrow_sq, qrow_sq, he,
      int_smul, int_smul, ← QMat.ofInt_add, decomp (symm he)]
  rw [HMat.posDef_iff_nonneg_and_det_pos, det he]
  refine ⟨?_, abs_pos.mpr hd.ne'⟩
  rw [← inv_smul_smul₀ hb.ne' W, k]
  exact smul_nonneg (inv_nonneg.mpr hb.le) (add_nonneg (QMat.sq_nonneg _)
    (smul_nonneg hd.le (QMat.sq_nonneg _)))

variable [Curve.RR]
variable {φ : KB →+* F} {L : Line (surf.base φ)} (h : Wide φ L B)
include h

lemma pos (hp : BinPos B) :
    L.Acyclic ∧ Module.finrank F (L.H 0) = B.det.toNat := by
  let := Curve.aux.smooth_map φ
  obtain ⟨W,he,hw⟩ := h
  refine ⟨hw.acyclic (pd he hp), ?_⟩
  have hk := hw.finrank_case (.pos (pd he hp))
  rw [det he, abs_of_pos (by exact_mod_cast hp.det_pos)] at hk
  have : (Module.finrank F (L.H 0) : ℤ) = B.det := by exact_mod_cast hk
  rw [← this, Int.toNat_natCast]

lemma negDef (hn : BinPos (-B)) : L.Concentrated 2 := by
  let := Curve.aux.smooth_map φ
  obtain ⟨W,he,hw⟩ := h
  have hpd : (-W).PosDef := pd (by rw [HMat.mat_neg, he, QMat.ofInt_neg]) hn
  simpa using! hw.concentrated_case (.neg hpd)

lemma indefinite (hn : B.det < 0) :
    L.Concentrated 1 ∧ Module.finrank F (L.H 1) = (-B.det).toNat := by
  let := Curve.aux.smooth_map φ
  obtain ⟨W,he,hw⟩ := h
  have hc : Curve.RRCase W 1 := .surface (by simp) (by rw [complexDet he]; exact_mod_cast hn)
  refine ⟨hw.concentrated_case hc, ?_⟩
  have hk := hw.finrank_case hc
  rw [det he, abs_of_neg (by exact_mod_cast hn)] at hk
  have : (Module.finrank F (L.H 1) : ℤ) = -B.det := by exact_mod_cast hk
  rw [← this, Int.toNat_natCast]

end Wide

lemma IsMat.pos [Curve.RR] {L : Line surf} {B} (h : IsMat L B) (hp : BinPos B) :
    L.Acyclic ∧ Module.finrank KB (L.H 0) = B.det.toNat :=
  (h.wide (.id KB)).pos hp

end OAI.NumberTheory.BSD.RADCOM.C11EC
