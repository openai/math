module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Precision
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Reach
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMWeight.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Interpolate

/-!
# Scalar phase in the PM precision category

We compare this to compressed scalar phase from PCat. See
`Precision.cut_comp_time`.

Also includes Kronecker and reindex laws.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Log

variable {I J : Type*} {C : Type*} [Category* C] [Preadditive C] [Linear ℝ C] {W : C}

namespace BSD.P3.Vol.PMBase

variable {n m k n' m' : I → Shape}

/-- Left multiplication by the constant scalar exponential
`exp(-tz)` on all entries. -/
def translate (t : ℝ) (F : PMMF W n m) : PMMF W n m :=
  fun i => Matrix.of fun a b => Formal.time W t * F i a b

lemma translate_apply (t : ℝ) (F : PMMF W n m) (i a b) :
    translate t F i a b = Formal.time W t * F i a b := rfl

lemma translate_zero (F : PMMF W n m) : translate 0 F = F := by
  ext i a b : 3
  rw [translate_apply, Formal.time_zero, one_mul]

lemma translate_translate (s t : ℝ) (F : PMMF W n m) :
    translate t (translate s F) = translate (s+t) F := by
  ext i a b : 3
  rw [translate_apply, translate_apply, translate_apply, add_comm s,
    Formal.time_add, mul_assoc]

lemma translate_sub (t : ℝ) (F G : PMMF W n m) :
    translate t (F - G) = translate t F - translate t G := by
  ext i a b : 3
  exact mul_sub _ _ _

lemma translate_mul (t : ℝ) (F : PMMF W n k) (G : PMMF W k m) :
    translate t F * G = translate t (F * G) := by
  ext i a b : 3
  simp only [MF.mul_apply, Matrix.mul_apply, translate_apply, Finset.mul_sum, mul_assoc]

lemma mul_translate (t : ℝ) (F : PMMF W n k) (G : PMMF W k m) :
    F * translate t G = translate t (F * G) := by
  ext i a b : 3
  simp only [MF.mul_apply, Matrix.mul_apply, translate_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (Formal.time_commute ..).symm.left_comm _

lemma translate_kron (t : ℝ) (F : PMMF W n m) (G : PMMF W n' m') :
    (translate t F).kron G = translate t (F.kron G) := by
  ext i a b : 3
  exact mul_assoc _ _ _

lemma kron_translate (t : ℝ) (F : PMMF W n m) (G : PMMF W n' m') :
    F.kron (translate t G) = translate t (F.kron G) := by
  ext i a b : 3
  exact (Formal.time_commute ..).symm.left_comm _

variable (A : PMBase W I)

/-- Time `t` is allowed (in the respective time intervals, up to
a uniform constant). -/
def Allows (t : ℝ) : Prop :=
  ∃ K, 0 < K ∧ (∀ i, -K * A.neg i ≤ t) ∧ ∀ i, t ≤ K * A.pos i

lemma allows_zero : A.Allows 0 :=
  ⟨1, zero_lt_one, fun i => by simpa using A.neg_nonneg i, fun i => by simpa using A.pos_nonneg i⟩

variable {A} {s t : ℝ}

lemma Allows.add (hs : A.Allows s) (ht : A.Allows t) : A.Allows (s+t) := by
  obtain ⟨K,hK,a,b⟩ := hs
  obtain ⟨L,hL,c,d⟩ := ht
  refine ⟨K+L,add_pos hK hL,fun i => ?_,fun i => ?_⟩
  · rw [neg_add, add_mul]; exact add_le_add (a _) (c _)
  · rw [add_mul]; exact add_le_add (b _) (d _)

lemma Allows.pull (ht : A.Allows t) (r : J → I) : (A.pull r).Allows t :=
  let ⟨K,p,a,b⟩ := ht; ⟨K,p,fun _ => a _,fun _ => b _⟩

variable [CostCat C] [CostLinear ℝ C] {F G : PMMF W n m}

lemma Allows.envelope (ht : A.Allows t) {w : I → ℝ}
    (hf : Envelope A.u A.neg A.pos w F) :
    Envelope A.u A.neg A.pos w (translate t F) := by
  obtain ⟨K,hK,a,b⟩ := ht
  obtain ⟨L,hL,hf⟩ := hf
  have h := PMWeight.mul (PMWeight.time (fun _ => t)) hf
  simp only [zero_add] at h
  refine ⟨K+L,add_pos hK hL,h.relax (fun e => ?_) (fun e => ?_)⟩
  all_goals dsimp only
  · rw [neg_add, add_mul]
    exact add_le_add (a _) le_rfl
  · rw [add_mul]; exact add_le_add (b _) le_rfl

lemma Allows.good (ht : A.Allows t) (hf : A.Good F) : A.Good (translate t F) :=
  ⟨hf.row, hf.col,
    fun _ _ _ => (Formal.support _).mul_mem (Formal.time_mem_support _) (hf.mem _ _ _),
    ht.envelope hf.wt⟩

lemma Allows.small (ht : A.Allows t) (hf : A.Small F) : A.Small (translate t F) :=
  let ⟨c,hc,w⟩ := hf.wt
  ⟨ht.good hf.good,c,hc,ht.envelope w⟩

lemma Allows.rel (ht : A.Allows t) (h : A.ctrl.Rel F G) :
    A.ctrl.Rel (translate t F) (translate t G) := by
  rw [Control.Rel, ← translate_sub]
  exact ht.small h

open Proj

variable (A) {X Y : A.Cat}

/-- Scalar phase applied to an arrow, on representatives. -/
def translateRep (ht : A.Allows t) (a : X.Rep Y) : X.Rep Y where
  mat := translate t a.mat
  good := ht.good a.good
  right := by rw [translate_mul]; exact ht.rel a.right
  left := by rw [mul_translate]; exact ht.rel a.left

lemma translateRep_mat (ht : A.Allows t) (a : X.Rep Y) :
    (A.translateRep ht a).mat = translate t a.mat := rfl

abbrev timeRep (X : A.Cat) (ht : A.Allows t) : X.Rep X :=
  A.translateRep ht (.id X)

lemma timeRep_mat (X : A.Cat) (ht : A.Allows t) : (A.timeRep X ht).mat = translate t X.e := rfl

/-- Scalar exponential `exp(-tz)`. -/
def time (X : A.Cat) (ht : A.Allows t) : X ⟶ X :=
  (A.timeRep X ht).arrow

lemma time_arrow (ht : A.Allows t) (a : X.Rep Y) :
    A.time X ht ≫ a.arrow = (A.translateRep ht a).arrow := by
  rw [time, Rep.arrow_comp_arrow, Rep.arrow_eq_iff]
  change A.ctrl.Rel (a.mat * translate t X.e) _
  rw [mul_translate]
  exact ht.rel a.right

lemma arrow_time (a : X.Rep Y) (ht : A.Allows t) :
    a.arrow ≫ A.time Y ht = (A.translateRep ht a).arrow := by
  rw [time, Rep.arrow_comp_arrow, Rep.arrow_eq_iff]
  change A.ctrl.Rel (translate t Y.e * a.mat) _
  rw [translate_mul]
  exact ht.rel a.left

@[reassoc]
lemma time_natural (ht : A.Allows t) (f : X ⟶ Y) :
    A.time X ht ≫ f = f ≫ A.time Y ht := by
  induction f using Proj.Hom.induction
  rw [time_arrow, arrow_time]

lemma time_congr (X : A.Cat) (hs : A.Allows s) (ht : A.Allows t) (h : s = t) :
    A.time X hs = A.time X ht := by subst s; rfl

@[simp]
lemma time_zero (X : A.Cat) : A.time X A.allows_zero = 𝟙 X := by
  change (A.timeRep _ _).arrow = (Rep.id X).arrow
  exact congrArg Rep.arrow (Rep.ext (translate_zero _))

@[reassoc]
lemma time_comp_time (X : A.Cat) (hs : A.Allows s) (ht : A.Allows t) :
    A.time X hs ≫ A.time X ht = A.time X (hs.add ht) := by
  rw [time, arrow_time, time]
  exact congrArg Rep.arrow (Rep.ext (translate_translate ..))

lemma isIso_time (X : A.Cat) (ht : A.Allows t) (hneg : A.Allows (-t)) :
    IsIso (A.time X ht) :=
  ⟨A.time X hneg,
    by rw [time_comp_time, A.time_congr X _ A.allows_zero (add_neg_cancel t), time_zero],
    by rw [time_comp_time, A.time_congr X _ A.allows_zero (neg_add_cancel t), time_zero]⟩

lemma reindex_time {B : PMBase W J} {r : J → I} (h : Reindex A.ctrl r B.ctrl)
    (X : A.Cat) (ha : A.Allows t) (hb : B.Allows t) :
    h.functor.map (A.time X ha) = B.time (h.functor.obj X) hb := rfl

variable {A} {B D : PMBase W I}

lemma kronecker_time_left (K : Kronecker A.ctrl B.ctrl D.ctrl)
    (X : A.Cat) (Y : B.Cat) (ha : A.Allows t) (hd : D.Allows t) :
    K.map (A.time X ha) (𝟙 Y) = D.time (K.obj X Y) hd := by
  change K.map (A.timeRep _ _).arrow (Rep.id Y).arrow = (D.timeRep _ _).arrow
  rw [K.map_arrow]
  exact congrArg Rep.arrow (Rep.ext (translate_kron ..))

lemma kronecker_time_right (K : Kronecker A.ctrl B.ctrl D.ctrl)
    (X : A.Cat) (Y : B.Cat) (hb : B.Allows t) (hd : D.Allows t) :
    K.map (𝟙 X) (B.time Y hb) = D.time (K.obj X Y) hd := by
  change K.map (Rep.id X).arrow (B.timeRep _ _).arrow = (D.timeRep _ _).arrow
  rw [K.map_arrow]
  exact congrArg Rep.arrow (Rep.ext (kron_translate ..))

end BSD.P3.Vol.PMBase

namespace BSD.P6.Precision

open P3.Vol
variable [CostCat C] {b : PBase W I} (p : Precision b) {t : ℝ}

/-- Any scalar time if bilateral; nonnegative time otherwise. -/
def Allows (t : ℝ) : Prop := p.bi = false → 0 ≤ t

lemma allows_of_nonneg (ht : 0 ≤ t) : p.Allows t := fun _ => ht

lemma allows_of_bi (h : p.bi = true) (t : ℝ) : p.Allows t := fun h' => by simp [h] at h'

variable {p}

lemma Allows.add {s : ℝ} (hs : p.Allows s) (ht : p.Allows t) : p.Allows (s+t) :=
  fun h => add_nonneg (hs h) (ht h)

lemma Allows.base (ht : p.Allows t) : p.base.Allows t := by
  have M i : |t| ≤ (|t|+1) * b.roof i :=
    (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (b.one_le_roof _))
  refine ⟨|t|+1,by positivity,fun i => ?_,fun i => (le_abs_self _).trans (M i)⟩
  change -_ * (if p.bi then b.roof i else 0) ≤ t
  split
  · rw [neg_mul, neg_le]; exact (neg_le_abs t).trans (M _)
  · rw [mul_zero]; exact ht (Bool.eq_false_iff.mpr ‹¬_›)

variable [CostLinear ℝ C] {X Y : PCat b} (p)

lemma ok_time (X : PCat b) (ht : p.Allows t) : p.Ok (X.time t) :=
  fun h => (X.forward_time (ht h)).del

lemma cut_comp_time (d e : PLevel b.u) {f : X ⟶ Y} (hf : p.Ok f) (ht : p.Allows t) :
    p.cut d e (f ≫ Y.time t) (hf.comp (p.ok_time Y ht)) =
      p.cut d e f hf ≫ p.base.time _ ht.base := by
  rw [cut, cut, PMBase.arrow_time]
  apply congrArg Proj.Rep.arrow
  refine Proj.Rep.ext ?_
  change (f ≫ Y.time t).mat.cut d e = _
  rw [PCat.mat_comp_time]
  rfl

lemma cut_time_comp (d e : PLevel b.u) (ht : p.Allows t) {f : X ⟶ Y} (hf : p.Ok f) :
    p.cut d e (X.time t ≫ f) ((p.ok_time X ht).comp hf) =
      p.base.time _ ht.base ≫ p.cut d e f hf := by
  rw [PMBase.time_natural, ← p.cut_comp_time d e hf ht]
  simp only [PCat.time_natural t f]

lemma cut_time (X : PCat b) (d e : PLevel b.u) (ht : p.Allows t) :
    p.cut d e (X.time t) (p.ok_time X ht) = p.π X d e ≫ p.base.time _ ht.base := by
  simpa using p.cut_comp_time d e (f := 𝟙 X) p.ok_id ht

lemma cut_time_self (X : PCat b) (d : PLevel b.u) (ht : p.Allows t) :
    p.cut d d (X.time t) (p.ok_time X ht) = p.base.time _ ht.base := rfl

variable {p} {c : PBase W J} {q : Precision c} {r : J → I}

lemma Allows.change (ht : p.Allows t) (hr : p.Change q r) : q.Allows t :=
  fun h => ht (Bool.eq_false_iff.mpr (fun h' => by simpa [h] using hr.bi h'))

lemma Change.time (hr : p.Change q r) (X : p.Cat) (ht : p.Allows t) :
    hr.functor.map (p.base.time X ht.base) =
      q.base.time (hr.functor.obj X) (ht.change hr).base := rfl

end BSD.P6.Precision

end OAI.NumberTheory.BirchSwinnertonDyer
