module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Walls
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Price
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.WallDomain
import OAI.NumberTheory.BSD.RADCOM.HMat.Cross

/-!
# The three plane widths

Two summands, δ and η, to be added to low width. Rational depths.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Reed

def pair : Finset ℕ := {0,2}

def x : QRow ℕ := QMat.unitRow 0
def y : QRow ℕ := QMat.unitRow 2
def δ := x - y
def η := x + y

def diag (a c : ℝ) : HMat ℕ := a • HMat.diagId {0} + c • HMat.diagId {2}
def mid (a c L : ℝ) := diag a c + L • δ.sq

abbrev Ray (v : QRow ℕ) := v.HorizontalRay .E pair
abbrev Valid (A : HMat ℕ) := A.Width pair
abbrev PD (A : HMat ℕ) := A.PD pair
abbrev dom := WallDom.horizontal .E pair

lemma closedDom : dom.Closed := WallDom.horizontal_closed ..

lemma axes : ∀ i ∈ pair, color i = .E := by
  simp only [pair, Finset.mem_insert, Finset.mem_singleton]
  rintro i (rfl | rfl) <;> rfl

lemma rayX : Ray x := QMat.HorizontalRay.unitRow (by simp [pair]) rfl
lemma rayY : Ray y := QMat.HorizontalRay.unitRow (by simp [pair]) rfl

lemma rayδ : Ray δ :=
  ⟨rayX.integral.sub rayY.integral, rayX.cols.sub rayY.cols, fun h => by
    simpa [δ,x,y,QMat.unitRow_apply] using congrArg (fun v : QRow ℕ => v () 0) h⟩
lemma rayη : Ray η :=
  ⟨rayX.integral.add rayY.integral, rayX.cols.add rayY.cols, fun h => by
    simpa [η,x,y,QMat.unitRow_apply] using congrArg (fun v : QRow ℕ => v () 0) h⟩

structure Thin (t : ℝ) : Prop where
  rat : RatReal t
  nn : 0 ≤ t
structure Bulk (t : ℝ) : Prop where
  rat : RatReal t
  pos : 0 < t

variable {a c L h t : ℝ} {A : HMat ℕ} {v : QRow ℕ}

lemma Bulk.thin (a : Bulk t) : Thin t := ⟨a.rat,a.pos.le⟩

lemma Thin.zero : Thin 0 := ⟨.zero,le_rfl⟩

lemma Thin.add (ha : Thin a) (hc : Thin c) : Thin (a+c) :=
  ⟨ha.rat.add hc.rat,add_nonneg ha.nn hc.nn⟩

lemma Thin.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, Thin (f i)) :
    Thin (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert _ _ h ih =>
    rw [Finset.sum_insert h]
    exact (hf _ (by simp)).add (ih fun i hi => hf i (by simp [hi]))

lemma Thin.step {J : Type} (ht : Thin t) (hv : Ray v) (j : J) :
    dom.Step ⟨v,j,t⟩ := ⟨hv,ht.rat,ht.nn⟩

lemma Thin.add_pd (ht : Thin t) (hv : Ray v) (hA : PD A) :
    PD (A + t • v.sq) :=
  (ht.step hv ()).add_pd hA

lemma Bulk.sub (ha : Bulk a) (ht : Thin t) (h : t < a) : Bulk (a-t) :=
  ⟨ha.rat.sub ht.rat, sub_pos.mpr h⟩

lemma Bulk.high (ha : Bulk a) (hl : Thin L) : Bulk (a+2*L) :=
  ⟨ha.rat.add ((RatReal.ofNat _).mul hl.rat), add_pos_of_pos_of_nonneg ha.pos
    (mul_nonneg (by norm_num) hl.nn)⟩

lemma Bulk.axis (ha : Bulk a) (i : ℕ) :
    (a • HMat.diagId {i}).DP {i} := by
  obtain ⟨q,rfl⟩ := ha.rat
  rw [Rat.cast_smul_eq_qsmul]
  exact (HMat.DP.diagId _).rat_smul (Rat.cast_pos.mp ha.pos)

lemma Bulk.both (ha : Bulk a) (hc : Bulk c) : (diag a c).DP pair :=
  (ha.axis 0).add_union (hc.axis 2)

lemma Bulk.medium (ha : Bulk a) (hc : Bulk c) (hl : Thin L) : PD (mid a c L) :=
  hl.add_pd rayδ (ha.both hc).toPD

lemma diag_left (a c : ℝ) : (diag a c).diagonal 0 = a := by
  simp [diag,HMat.diagonal_add,HMat.diagonal_smul,HMat.diagonal_diagId]

lemma diag_right (a c : ℝ) : (diag a c).diagonal 2 = c := by
  simp [diag,HMat.diagonal_add,HMat.diagonal_smul,HMat.diagonal_diagId]

lemma diag_sq (a c : ℝ) : diag a c = a • x.sq + c • y.sq := by
  rw [x,y,QMat.sq_unitRow,QMat.sq_unitRow,diag]

lemma mid_add (a c L : ℝ) :
    mid a c L + L • η.sq = diag (a+2*L) (c+2*L) := by
  rw [mid,diag_sq,diag_sq,δ,η,QMat.sq_add,QMat.sq_sub]
  module

lemma sub_diagX (a c t : ℝ) : diag a c - t • x.sq = diag (a-t) c := by
  rw [diag_sq,diag_sq]
  module

private lemma harm_le (u v : QRow ℕ) (ha : 0 < a) (hc : 0 < c) :
    harm a c • (u+v).sq ≤ a • u.sq + c • v.sq := by
  rw [← sub_nonneg, harm]
  have n := (a • u - c • v).sq_nonneg
  rw [QMat.sq_sub,QMat.sq_smul,QMat.sq_smul,QMat.smul_cross,QMat.cross_smul] at n
  rw [QMat.sq_add]
  have hp := add_pos ha hc
  rw [← inv_smul_smul₀ hp.ne' (_ - _)]
  refine smul_nonneg (inv_nonneg.mpr hp.le) ?_
  rw [smul_sub, smul_smul, mul_div_cancel₀ _ hp.ne']
  exact n.trans_eq (by module)

private lemma PD.back (ha : PD A) (hv : Ray v) (ht : Thin t)
    {b : ℝ} (hb : b • v.sq ≤ A) (hlt : t < b) : PD (A - t • v.sq) := by
  have hp := ht.nn.trans_lt hlt
  have valid := closedDom.back ha.toWidth (ht.step hv ())
  rw [Wall.wt_mk] at valid
  refine ⟨valid,?_⟩
  apply (ha.pd.smul (sub_pos.mpr ((div_lt_one hp).mpr hlt))).of_le
  rw [sub_smul,one_smul,sub_le_sub_iff_left]
  have f := smul_le_smul_of_nonneg_left hb (div_nonneg ht.nn hp.le)
  rwa [smul_smul, div_mul_cancel₀ _ hp.ne'] at f

lemma Bulk.backη (ha : Bulk a) (hc : Bulk c) (ht : Thin t) (hlt : t < harm a c) :
    PD (diag a c - t • η.sq) := by
  refine PD.back (ha.both hc).toPD rayη ht ?_ hlt
  rw [diag_sq]
  exact harm_le x y ha.pos hc.pos

lemma Bulk.backδ (ha : Bulk a) (hc : Bulk c) (ht : Thin t) (hlt : t < harm a c) :
    PD (diag a c - t • δ.sq) := by
  refine PD.back (ha.both hc).toPD rayδ ht ?_ hlt
  rw [diag_sq, δ, sub_eq_add_neg, ← QMat.sq_neg y]
  exact harm_le x (-y) ha.pos hc.pos

/-- At mid width the effective first span approaches a+c as L grows. -/
lemma Bulk.choose_mid (ha : Bulk a) (hc : Bulk c) (ht : Thin t) (hlt : t < a+c) :
    ∃ L, Thin L ∧ PD (mid a c L - t • x.sq) := by
  obtain ⟨q,hq⟩ := exists_rat_gt (max 0 ((t-a)*c / (a+c-t)))
  let L : ℝ := q
  have hl : Bulk L := ⟨.cast q,(le_max_left ..).trans_lt hq⟩
  have hb : t < a + harm L c := by
    rw [← sub_lt_iff_lt_add', harm, lt_div_iff₀ (add_pos hl.pos hc.pos)]
    have : _ < L * _ := (div_lt_iff₀ (sub_pos.mpr hlt)).mp
      ((le_max_right ..).trans_lt hq)
    linarith only [this]
  refine ⟨L, hl.thin, PD.back (ha.medium hc hl.thin) rayX ht ?_ hb⟩
  rw [mid, diag_sq, add_assoc, add_comm (c • _) _, add_smul]
  have h := harm_le δ y hl.pos hc.pos
  rw [show δ+y = x from sub_add_cancel x y] at h
  exact add_le_add le_rfl h

end OAI.NumberTheory.BSD.RADCOM.Cones.Reed
