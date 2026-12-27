module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Derived
import OAI.NumberTheory.BirchSwinnertonDyer.TollHigh

/-!
# Passing coupons

Between words with coordinates matched by a bijection, ask for
permutation matrices to lift (`Cross`). On a fixed slot, ask
for this map (in arbitrary word context) to furthermore be
invertible up to toll (`Coupon`). These coupons compose
(multiplying the tolls), and have a two-out-of-six-style property
on regular slots. A coupon on the paying line lets us transfer
coupons to any liftable crossing with compensated reverse.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory P2 SharedCat Log
namespace Station

variable {I α : Type}
variable {x y z v u w : α → Wrd I}

@[ext]
structure Crosswalk (x y : α → Wrd I) where
  e (i : α) : (x i).ι ≃ (y i).ι

namespace Crosswalk

def refl (x : α → Wrd I) : Crosswalk x x := ⟨fun _ => .refl _⟩
def symm (f : Crosswalk x y) : Crosswalk y x := ⟨fun i => (f.e i).symm⟩
def trans (f : Crosswalk x y) (g : Crosswalk y z) : Crosswalk x z :=
  ⟨fun i => (f.e i).trans (g.e i)⟩

def ofWeave (w : ∀ i, WW.Weave (x i) (y i)) : Crosswalk x y :=
  ⟨fun i => (w i).e⟩


def prod (f : Crosswalk x y) (g : Crosswalk u v) : Crosswalk (x * u) (y * v) :=
  ⟨fun i => (f.e i).prodCongr (g.e i)⟩

def right (f : Crosswalk x y) (w : α → Wrd I) : Crosswalk (x * w) (y * w) :=
  f.prod (.refl w)

def left (f : Crosswalk x y) (w : α → Wrd I) : Crosswalk (w * x) (w * y) :=
  prod (.refl w) f

variable (f : Crosswalk x y)

lemma trans_symm : f.trans f.symm = refl x := by
  ext; exact Equiv.symm_apply_apply ..

lemma symm_trans : f.symm.trans f = refl y := by
  ext; exact Equiv.apply_symm_apply ..

variable (i : α)

def mat : Matrix (y i).ι (x i).ι ℤ := (MIso.perm ℤ (f.e i).symm).val

lemma mat_apply (k j) : f.mat i k j = if k = f.e i j then 1 else 0 := by
  rw [mat, MIso.val_perm, Matrix.submatrix_apply, Matrix.one_apply]
  simp only [id_eq, Equiv.symm_apply_eq]

lemma trans_mat (g : Crosswalk y z) : (f.trans g).mat i = g.mat i * f.mat i := by
  rw [show g.mat i = (MIso.perm ℤ (g.e i).symm).val from rfl, MIso.val_perm_mul]
  ext
  simp only [Matrix.submatrix_apply, mat_apply, Equiv.symm_apply_eq]
  rfl

open scoped Kronecker in
lemma prod_mat (g : Crosswalk u v) : (f.prod g).mat i = f.mat i ⊗ₖ g.mat i := by
  ext ⟨k,l⟩ ⟨a,b⟩
  rw [mat_apply]
  change (if (k,l) = (f.e i a, g.e i b) then 1 else 0) = f.mat i k a * g.mat i l b
  simp [mat_apply, ← ite_and, and_comm]

end Crosswalk

variable [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable {D : Dial b I T}


variable (S : Station R B D)

def Cross (f : Crosswalk x y) : Prop := S.WorksCoeff x y f.mat

abbrev cross (ps : List (Cut T)) (f : Crosswalk x y) :=
  QSlot.map ps (S.ofMatrix x y f.mat)

/-- Inverse up to toll. -/
structure Won (ps : List (Cut T)) (q : Toll b) (f : Crosswalk x y) : Prop where
  invertible : q.sh.Invertible (S.cross ps f)

/-- Coupon: crossing and scaled inverse in arbitrary background. -/
structure Coupon (ps : List (Cut T)) (q : Toll b) (f : Crosswalk x y) : Prop where
  path : S.Cross f
  rightWin {w : _} (hw : S.Valid w) : S.Won ps q (f.right w)

variable {S} {ps : List (Cut T)} {q r : Toll b}
variable {f : Crosswalk x y} {g : Crosswalk y z} {h : Crosswalk u v}

namespace Cross

lemma src (a : S.Cross f) : S.Valid x := Works.src a
lemma tgt (a : S.Cross f) : S.Valid y := Works.tgt a

lemma trans (a : S.Cross f) (b : S.Cross g) :
    S.Cross (f.trans g) := by
  unfold Cross
  rw [funext (f.trans_mat · g)]
  exact WorksCoeff.mul b a

lemma cross_trans (a : S.Cross f) (b : S.Cross g) (ps) :
    S.cross ps (f.trans g) = S.cross ps f ≫ S.cross ps g := by
  unfold cross
  rw [funext (f.trans_mat · g),WorksCoeff.ofMatrix_mul b a, QSlot.map_comp]

variable [S.Standard]

lemma refl (hx : S.Valid x) : S.Cross (.refl x) := WorksCoeff.one hx


lemma cross_refl (hx : S.Valid x) (ps) : S.cross ps (.refl x) = 𝟙 _ := by
  change QSlot.map ps (S.ofMatrix x x 1) = _
  rw [WorksCoeff.ofMatrix_one hx,QSlot.map_id]

lemma prod (a : S.Cross f) (b : S.Cross h) :
    S.Cross (f.prod h) := by
  unfold Cross
  rw [funext (f.prod_mat · h)]
  exact WorksCoeff.kron a b

lemma left (a : S.Cross f) (hw : S.Valid w) :
    S.Cross (f.left w) := (refl hw).prod a

lemma right (a : S.Cross f) (hw : S.Valid w) :
    S.Cross (f.right w) := a.prod (refl hw)

lemma ofWeave (hx : S.Valid x) (hy : S.Valid y) (t : ∀ i, WW.Weave (x i) (y i)) :
    S.Cross (.ofWeave t) :=
  S.weave hx hy t

end Cross

namespace Won

private lemma factor_aux {C : Type*} [Category* C]
    {A B X Y : C} (f : A ⟶ B) (g : B ⟶ X) (h : X ⟶ Y) (q : CatCenter C)
    (a : q.Invertible (f ≫ g)) (b : q.Invertible (g ≫ h)) (reg : q.Regular X B) :
    q.Invertible h := by
  obtain ⟨i,_,ei⟩ := a
  obtain ⟨j,ej,dj⟩ := b
  have sq : h ≫ j = i ≫ f := reg.square ei ej (Category.assoc ..).symm
  exact ⟨j ≫ g, by rw [← Category.assoc, sq, Category.assoc, ei],
    by rw [Category.assoc,dj]⟩

lemma factor {h : Crosswalk z u} (a : S.Cross f) (b : S.Cross g) (c : S.Cross h)
    (r : S.Won ps q (f.trans g)) (s : S.Won ps q (g.trans h))
    (nz : ∀ i, q.val i ≠ 0) (slot : ∀ {v}, S.Valid v → S.Slot ps v) :
    S.Won ps q h := by
  constructor
  obtain ⟨r⟩ := r
  obtain ⟨s⟩ := s
  rw [a.cross_trans b] at r
  rw [b.cross_trans c] at s
  exact factor_aux _ _ _ _ r s (q.regular nz (slot b.tgt).scan.pm (slot b.src).scan.pm)

lemma trans (a : S.Cross f) (b : S.Cross g) (w : S.Won ps q f) (v : S.Won ps r g) :
    S.Won ps (q*r) (f.trans g) := by
  constructor
  rw [map_mul, a.cross_trans b]
  exact CatCenter.Invertible.comp w.invertible v.invertible

variable [S.Standard]

lemma of_both (a : S.Cross f) (b : S.Cross f.symm) :
    S.Won ps 1 f := by
  constructor
  rw [map_one]
  refine ⟨_, ?_, by rw [← b.cross_trans a, f.symm_trans, Cross.cross_refl a.tgt]; rfl⟩
  rw [← a.cross_trans b, f.trans_symm, Cross.cross_refl a.src]
  rfl

lemma ofWeave (hx : S.Valid x) (hy : S.Valid y) (t : ∀ i, WW.Weave (x i) (y i)) :
    S.Won ps 1 (.ofWeave t) :=
  of_both (.ofWeave hx hy _) (.ofWeave hy hx (fun i => (t i).symm))

lemma reweave (a : S.Cross f) (w : S.Won ps q f)
    (hu : S.Valid u) (hv : S.Valid v)
    (i : ∀ k, WW.Weave (u k) (x k)) (j : ∀ k, WW.Weave (y k) (v k)) :
    S.Won ps q (((Crosswalk.ofWeave i).trans f).trans (.ofWeave j)) := by
  have i' := Cross.ofWeave hu a.src i
  simpa only [one_mul, mul_one] using
    trans (i'.trans a) (.ofWeave a.tgt hv j)
      (trans i' a (.ofWeave hu a.src i) w) (.ofWeave a.tgt hv j)

end Won

variable [S.Standard]

lemma Cross.coupon (a : S.Cross f) (b : S.Cross f.symm) :
    S.Coupon ps 1 f :=
  ⟨a, fun hw => .of_both (a.right hw) (b.right hw)⟩

namespace Coupon

lemma factor {h : Crosswalk z u} (a : S.Cross f) (b : S.Cross g) (c : S.Cross h)
    (r : S.Coupon ps q (f.trans g)) (s : S.Coupon ps q (g.trans h))
    (nz : ∀ i, q.val i ≠ 0) (slot : ∀ {v}, S.Valid v → S.Slot ps v) :
    S.Coupon ps q h :=
  ⟨c,fun hw => Won.factor (a.right hw) (b.right hw) (c.right hw)
    (r.rightWin hw) (s.rightWin hw) nz slot⟩

lemma trans (w : S.Coupon ps q f) (v : S.Coupon ps r g) :
    S.Coupon ps (q*r) (f.trans g) :=
  ⟨w.path.trans v.path, fun hw => Won.trans (w.path.right hw) (v.path.right hw)
    (w.rightWin hw) (v.rightWin hw)⟩

lemma trans_one (w : S.Coupon ps q f) (v : S.Coupon ps 1 g) :
    S.Coupon ps q (f.trans g) := by simpa using w.trans v

lemma one_trans (w : S.Coupon ps 1 f) (v : S.Coupon ps r g) :
    S.Coupon ps r (f.trans g) := by simpa using w.trans v

lemma ofWeave (hx : S.Valid x) (hy : S.Valid y) (t : ∀ i, WW.Weave (x i) (y i)) :
    S.Coupon ps 1 (.ofWeave t) :=
  Cross.coupon (.ofWeave hx hy _) (.ofWeave hy hx (fun i => (t i).symm))

lemma refl (hx : S.Valid x) : S.Coupon ps 1 (.refl x) :=
  Cross.coupon (.refl hx) (.refl hx)

variable (a : S.Coupon ps q f)
include a

lemma right (hu : S.Valid u) : S.Coupon ps q (f.right u) :=
  ⟨a.path.right hu,fun hw =>
    let uw := S.valid_mul hu hw
    (a.rightWin uw).reweave (a.path.right uw)
      (S.valid_mul (a.path.right hu).src hw) (S.valid_mul (a.path.right hu).tgt hw)
      (fun _ => .assoc ..) (fun _ => .symm (.assoc ..))⟩

lemma won : S.Won ps q f :=
  let hu := S.valid_one a.path.src
  (a.rightWin hu).reweave (a.path.right hu) a.path.src a.path.tgt
    (fun _ => .symm (.rUnit ..)) (fun _ => .rUnit ..)


lemma reweave (hu : S.Valid u) (hv : S.Valid v)
    (i : ∀ k, WW.Weave (u k) (x k)) (j : ∀ k, WW.Weave (y k) (v k)) :
    S.Coupon ps q (((Crosswalk.ofWeave i).trans f).trans (.ofWeave j)) :=
  (one_trans (.ofWeave hu a.path.src i) a).trans_one (.ofWeave a.path.tgt hv j)

lemma left (hu : S.Valid u) : S.Coupon ps q (f.left u) :=
  (a.right hu).reweave (a.path.left hu).src (a.path.left hu).tgt
    (fun _ => .swap ..) (fun _ => .swap ..)

lemma prod (b : S.Coupon ps r h) : S.Coupon ps (q*r) (f.prod h) :=
  (a.right b.path.src).trans (b.left a.path.tgt)

omit a

/-- Strip off a trivially invertible line. -/
lemma strip {k : Crosswalk w 1} (kw : S.Cross k) (ik : S.Cross k.symm)
    (hx : S.Valid x) (hy : S.Valid y) (fw : S.Coupon ps q (f.right w)) :
    S.Coupon ps q f :=
  (((ik.coupon kw).left hx).one_trans fw |>.trans_one ((kw.coupon ik).left hy)).reweave
    hx hy (fun _ => .symm (.rUnit ..)) (fun _ => .rUnit ..)


/-- Strip off an invertible line by tensoring with inverse. -/
lemma cancel {k : Crosswalk (v*w) 1} (kw : S.Cross k) (ik : S.Cross k.symm)
    (hw : S.Valid w) (hx : S.Valid x) (hy : S.Valid y)
    (fw : S.Coupon ps q (f.right v)) :
    S.Coupon ps q f :=
  strip kw ik hx hy ((fw.right hw).reweave
    (S.valid_mul hx kw.src) (S.valid_mul hy kw.src)
    (fun _ => .symm (.assoc ..)) (fun _ => .assoc ..))

/-- Transfer a coupon via compensated reverse. -/
lemma transfer (hpay : S.Coupon ps q h)
    (cf : S.Cross f) (compensation : S.Cross (f.symm.prod h))
    {k : Crosswalk (v*w) 1} (kw : S.Cross k) (ik : S.Cross k.symm)
    (hw : S.Valid w)
    (nz : ∀ i, q.val i ≠ 0) (slot : ∀ {z}, S.Valid z → S.Slot ps z) :
    S.Coupon ps q f := by
  have e : (f.symm.prod h).trans (f.right v) = h.left y := by
    ext i t
    exact Prod.ext ((f.e i).apply_symm_apply _) rfl
  apply cancel kw ik hw cf.src cf.tgt
  refine factor (cf.right hpay.path.src) compensation (cf.right hpay.path.tgt)
    ?_ ?_ nz slot
  · have e : (f.right u).trans (f.symm.prod h) = h.left x := by
      ext i t
      exact Prod.ext ((f.e i).symm_apply_apply _) rfl
    rw [e]
    exact hpay.left cf.src
  · rw [e]
    exact hpay.left cf.tgt

end Coupon
end Station
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
