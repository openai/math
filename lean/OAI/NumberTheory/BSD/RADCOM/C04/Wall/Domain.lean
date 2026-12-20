module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Defs
public import OAI.NumberTheory.BSD.RADCOM.HMat.Support

/-!
# Walls and domains
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

variable {J : Type} {R : Type} [SMul R ℝ]
  {p q r : Wall J} {t u : ℝ} {D D' : WallDom} {A B : HMat ℕ}

namespace Wall

@[simp] theorem v_add (p q : Wall J) : (p + q).v = p.v := rfl
@[simp] theorem j_add (p q : Wall J) : (p + q).j = p.j := rfl
@[simp] theorem t_add (p q : Wall J) : (p + q).t = p.t + q.t := rfl

@[simp] theorem v_sub (p q : Wall J) : (p - q).v = p.v := rfl
@[simp] theorem j_sub (p q : Wall J) : (p - q).j = p.j := rfl
@[simp] theorem t_sub (p q : Wall J) : (p - q).t = p.t - q.t := rfl

@[simp] theorem v_smul (a : R) (p : Wall J) : (a • p).v = p.v := rfl
@[simp] theorem j_smul (a : R) (p : Wall J) : (a • p).j = p.j := rfl
@[simp] theorem t_smul (a : R) (p : Wall J) : (a • p).t = a • p.t := rfl

@[simp] theorem v_setT (p : Wall J) (t : ℝ) : (p.setT t).v = p.v := rfl
@[simp] theorem j_setT (p : Wall J) (t : ℝ) : (p.setT t).j = p.j := rfl
@[simp] theorem t_setT (p : Wall J) (t : ℝ) : (p.setT t).t = t := rfl

@[simp] theorem wt_mk (v : QRow ℕ) (j : J) (t : ℝ) :
    (Wall.mk v j t).wt = t • v.sq := rfl

theorem wt_add (h : p.v = q.v) : (p + q).wt = p.wt + q.wt := by
  simp [wt, h, add_smul]

theorem wt_sub (h : p.v = q.v) : (p - q).wt = p.wt - q.wt := by
  simp [wt, h, sub_smul]

@[simp] theorem wt_smul [SMul R (HMat ℕ)] [IsScalarTower R ℝ (HMat ℕ)]
    (a : R) (p : Wall J) : (a • p).wt = a • p.wt :=
  smul_assoc ..

@[simp] theorem wt_setT (p : Wall J) (t : ℝ) : (p.setT t).wt = t • p.v.sq := rfl

theorem wt_zero (h : p.t = 0) : p.wt = 0 := by simp [wt, h]

@[simp] theorem same_refl (p : Wall J) : p.Same p := ⟨rfl, rfl⟩

@[symm] theorem Same.symm (h : p.Same q) : q.Same p := ⟨h.1.symm, h.2.symm⟩
@[symm] theorem Alt.symm (h : p.Alt q) : q.Alt p := ⟨h.1.symm, h.2.symm⟩

theorem Same.trans (h : p.Same q) (g : q.Same r) : p.Same r :=
  ⟨h.1.trans g.1, h.2.trans g.2⟩

theorem Same.eq (h : p.Same q) (ht : p.t = q.t) : p = q := Wall.ext h.1 h.2 ht
theorem Same.wt_add (h : p.Same q) : (p + q).wt = p.wt + q.wt := Wall.wt_add h.1

@[simp] theorem setT_self (p : Wall J) : p.setT p.t = p := rfl

@[simp] theorem sub_add (p q : Wall J) : p - q + q = p :=
  Wall.ext rfl rfl (sub_add_cancel p.t q.t)

theorem Same.add_comm (h : p.Same q) : p + q = q + p := Wall.ext h.1 h.2 (_root_.add_comm p.t q.t)

theorem Same.add_sub (h : p.Same q) : p + (q - p) = q :=
  Wall.ext h.1 h.2 (add_sub_cancel p.t q.t)

/-- Change label element. -/
def retag {K : Type} (p : Wall J) (k : K) : Wall K := ⟨p.v, k, p.t⟩

section
variable {K : Type} (p : Wall J) (k : K)
@[simp] theorem v_retag : (p.retag k).v = p.v := rfl
@[simp] theorem j_retag : (p.retag k).j = k := rfl
@[simp] theorem t_retag : (p.retag k).t = p.t := rfl
@[simp] theorem wt_retag : (p.retag k).wt = p.wt := rfl
@[simp] theorem retag_self : p.retag p.j = p := rfl
end

end Wall
namespace WallDom

theorem Step.retag (h : D.Step p) {K : Type} (k : K) : D.Step (p.retag k) :=
  ⟨h.ray, h.scalar, h.nonneg⟩

theorem Step.setT (h : D.Step p) (ht : D.Scalar t) (ht' : 0 ≤ t) : D.Step (p.setT t) :=
  ⟨h.ray, ht, ht'⟩

namespace Closed

variable (dc : D.Closed)
include dc

theorem step (hA : D.Valid A) (h : D.Step p) : D.Valid (A + p.wt) :=
  dc.step' hA h.ray h.scalar

theorem back' (hA : D.Valid A) {v : QRow ℕ} (hv : D.Ray v) (ht : D.Scalar t) :
    D.Valid (A - t • v.sq) := by
  simpa [sub_eq_add_neg] using dc.step' hA hv (dc.neg ht)

theorem back (hA : D.Valid A) (h : D.Step p) : D.Valid (A - p.wt) :=
  dc.back' hA h.ray h.scalar

theorem step_iff (h : D.Step p) : D.Valid (A + p.wt) ↔ D.Valid A :=
  ⟨fun e => by simpa using dc.back e h, fun e => dc.step e h⟩

theorem back_iff (h : D.Step p) : D.Valid (A - p.wt) ↔ D.Valid A :=
  ⟨fun e => by simpa using dc.step e h, fun e => dc.back e h⟩

theorem zero : D.Scalar 0 := dc.rat .zero
theorem one : D.Scalar 1 := dc.rat .one

theorem sub (ht : D.Scalar t) (hu : D.Scalar u) : D.Scalar (t - u) := by
  rw [sub_eq_add_neg]
  exact dc.add ht (dc.neg hu)

theorem nsmul (ht : D.Scalar t) (n : ℕ) : D.Scalar (n • t) := by
  induction n with
  | zero => simpa using dc.zero
  | succ n ih => rw [succ_nsmul]; exact dc.add ih ht

theorem step_add (hp : D.Step p) (hq : D.Step q) : D.Step (p + q) :=
  ⟨hp.ray, dc.add hp.scalar hq.scalar, add_nonneg hp.nonneg hq.nonneg⟩

theorem step_sub (hp : D.Step p) (hq : D.Step q) (h : q.t ≤ p.t) : D.Step (p - q) :=
  ⟨hp.ray, dc.sub hp.scalar hq.scalar, sub_nonneg.mpr h⟩

theorem step_nsmul (h : D.Step p) (n : ℕ) : D.Step (n • p) :=
  ⟨h.ray, dc.nsmul h.scalar n, nsmul_nonneg h.nonneg n⟩

end Closed

@[refl] theorem Subdom.refl (D : WallDom) : D.Subdom D := ⟨id, id, id⟩

theorem Subdom.trans {D'' : WallDom} (h : D.Subdom D') (h' : D'.Subdom D'') : D.Subdom D'' :=
  ⟨fun w => h'.valid (h.valid w), fun w => h'.ray (h.ray w), fun w => h'.scalar (h.scalar w)⟩

instance : Preorder WallDom where
  le_refl := Subdom.refl
  le_trans _ _ _ := Subdom.trans

theorem Subdom.step (h : D.Subdom D') (hp : D.Step p) : D'.Step p :=
  ⟨h.ray hp.ray, h.scalar hp.scalar, hp.nonneg⟩

/-! ## Standard domains -/

open scoped Quaternion

variable {s s' : Finset ℕ} {rw : Bool} {v : QRow ℕ}

theorem scalar_iff (rw : Bool) (t : ℝ) : scalar rw t ↔ (t : ℍ) ∈ field rw := by
  cases rw
  · rw [field, eq_qRatH_inf]
    change RatReal t ↔ (t : ℍ) ∈ qRatH ∧ (t : ℍ) ∈ qReal
    rw [coe_mem_qRatH, and_iff_left (coe_mem_qReal _)]
    rfl
  · simp [field, scalar]

theorem Scalar.mem (h : (axes s rw).Scalar t) : (t : ℍ) ∈ field rw :=
  (scalar_iff ..).mp h

theorem Ray.cols (h : (axes s rw).Ray v) : v.Cols s := h.1
theorem Ray.entries (h : (axes s rw).Ray v) : v.EntriesIn qRat := h.2.1
theorem Ray.ne (h : (axes s rw).Ray v) : v ≠ 0 := h.2.2

theorem Valid.on (h : (axes s rw).Valid A) : A.On s := h.1
theorem Valid.entries (h : (axes s rw).Valid A) : A.EntriesIn (field rw) := h.2

@[simp] theorem valid_zero (s : Finset ℕ) (rw : Bool) : (axes s rw).Valid 0 :=
  ⟨HMat.on_zero _, HMat.entriesIn_zero _⟩

@[simp] theorem valid_diagId (s : Finset ℕ) (rw : Bool) : (axes s rw).Valid (.diagId s) :=
  ⟨HMat.on_diagId _, HMat.entriesIn_diagId _ _⟩

theorem Valid.add (h : (axes s rw).Valid A) (g : (axes s rw).Valid B) :
    (axes s rw).Valid (A + B) :=
  ⟨h.1.add g.1, h.2.add g.2⟩

theorem Valid.sub (h : (axes s rw).Valid A) (g : (axes s rw).Valid B) :
    (axes s rw).Valid (A - B) :=
  ⟨h.1.sub g.1, h.2.sub g.2⟩

theorem Valid.neg (h : (axes s rw).Valid A) : (axes s rw).Valid (-A) :=
  ⟨h.1.neg, h.2.neg⟩

theorem Valid.smul (h : (axes s rw).Valid A) (ht : (axes s rw).Scalar t) :
    (axes s rw).Valid (t • A) :=
  ⟨h.1.smul _, h.2.smul ht.mem⟩

theorem Ray.sq (h : (axes s rw).Ray v) : (axes s rw).Valid v.sq :=
  ⟨h.cols.sq, h.entries.sq.mono (qRat_le _)⟩

theorem Step.wt (h : (axes s rw).Step p) : (axes s rw).Valid p.wt :=
  h.ray.sq.smul h.scalar

theorem Valid.step (h : (axes s rw).Valid A) (hp : (axes s rw).Step p) :
    (axes s rw).Valid (A + p.wt) := h.add hp.wt

theorem Valid.back (h : (axes s rw).Valid A) (hp : (axes s rw).Step p) :
    (axes s rw).Valid (A - p.wt) := h.sub hp.wt

@[simp] theorem axes_closed (s : Finset ℕ) (rw : Bool) : (axes s rw).Closed where
  rat h := by cases rw; exact h; trivial
  add h k := by cases rw; exact RatReal.add h k; trivial
  neg h := by cases rw; exact RatReal.neg h; trivial
  step' h k l := h.add (k.sq.smul l)

theorem rat_closed (s : Finset ℕ) : (rat s).Closed := axes_closed ..
theorem real_closed (s : Finset ℕ) : (real s).Closed := axes_closed ..

theorem axes_mono (rw : Bool) (h : s ⊆ s') : (axes s rw).Subdom (axes s' rw) :=
  ⟨fun g => ⟨g.on.mono h, g.entries⟩,
   fun g => ⟨g.cols.mono h, g.entries, g.ne⟩,
   fun g => g⟩

theorem rat_sub (s : Finset ℕ) (rw : Bool) : (rat s).Subdom (axes s rw) :=
  ⟨fun g => ⟨g.on, g.entries.mono (qRat_le _)⟩,
   fun g => g, fun g => (axes_closed _ _).rat g⟩

theorem Valid.mono (h : (axes s rw).Valid A) (hs : s ⊆ s') : (axes s' rw).Valid A :=
  (axes_mono _ hs).valid h

theorem Ray.mono (h : (axes s rw).Ray v) (hs : s ⊆ s') : (axes s' rw).Ray v :=
  (axes_mono _ hs).ray h

theorem Step.mono (h : (axes s rw).Step p) (hs : s ⊆ s') : (axes s' rw).Step p :=
  (axes_mono _ hs).step h

theorem Valid.lift (h : (rat s).Valid A) (rw : Bool) : (axes s rw).Valid A :=
  (rat_sub ..).valid h

theorem Step.lift (h : (rat s).Step p) (rw : Bool) : (axes s rw).Step p :=
  (rat_sub ..).step h

theorem Ray.neg (h : (axes s rw).Ray v) : (axes s rw).Ray (-v) :=
  ⟨QMat.cols_neg.mpr h.cols, h.entries.neg, neg_ne_zero.mpr h.ne⟩

theorem ray_unitRow (rw : Bool) {i : ℕ} (hi : i ∈ s) :
    (axes s rw).Ray (QMat.unitRow i) :=
  ⟨QMat.cols_unitRow hi, QMat.entriesIn_unitRow _ _, by
    intro h
    simpa [QMat.unitRow_apply] using congrArg (fun x : QRow ℕ => x () i) h⟩

theorem ray_unitRow_add (rw : Bool) {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) :
    (axes s rw).Ray (QMat.unitRow i + QMat.unitRow j) :=
  ⟨(QMat.cols_unitRow hi).add (QMat.cols_unitRow hj),
    (QMat.entriesIn_unitRow _ _).add (QMat.entriesIn_unitRow _ _), by
    intro h
    have := congrArg (fun x : QRow ℕ => x () i) h
    by_cases e : i = j <;> norm_num [QMat.unitRow_apply, e] at this⟩

theorem ray_unitRow_sub (rw : Bool) {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    (axes s rw).Ray (QMat.unitRow i - QMat.unitRow j) :=
  ⟨(QMat.cols_unitRow hi).sub (QMat.cols_unitRow hj),
    (QMat.entriesIn_unitRow _ _).sub (QMat.entriesIn_unitRow _ _), by
    intro h
    simpa [QMat.unitRow_apply, hij] using congrArg (fun x : QRow ℕ => x () i) h⟩

end WallDom
end OAI.NumberTheory.BSD.RADCOM
