module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CxBasic
public import Mathlib.Algebra.Group.PUnit

/-! # Elementary operations -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

namespace Cx

open Function

variable {A B C : Cx}

namespace Hom

lemma id_qi : A.id.QI := fun _ => by rw [id_H]; exact bijective_id

lemma QI.comp {f : A.Hom B} {g : B.Hom C} (hg : g.QI) (hf : f.QI) : (g.comp f).QI :=
  fun n => by rw [comp_H]; exact (hg n).comp (hf n)

lemma QI.of_comp {f : A.Hom B} {g : B.Hom C} (hg : g.QI) (h : (g.comp f).QI) : f.QI :=
  fun n => by
    specialize h n
    rw [comp_H] at h
    exact ((hg n).of_comp_iff' _).mp h

lemma QI.of_comp' {f : A.Hom B} {g : B.Hom C} (hf : f.QI) (h : (g.comp f).QI) : g.QI :=
  fun n => by
    specialize h n
    rw [comp_H] at h
    exact ((hf n).of_comp_iff _).mp h

lemma leftInverse_H {f : A.Hom B} {g : B.Hom A}
    (h : ∀ i, LeftInverse (g.f i) (f.f i)) (n) :
    LeftInverse (g.H n) (f.H n) := by
  intro c
  induction c using Cx.induction with
  | cls x hx => rw [H_cls, H_cls]; exact A.cls_congr (h n x)

def inv (f : A.Hom B) (h : ∀ i, Bijective (f.f i)) : B.Hom A where
  f i := (AddEquiv.ofBijective _ (h i)).symm
  comm i x := by
    apply (AddEquiv.ofBijective _ (h _)).injective
    refine Eq.trans ?_ ((AddEquiv.ofBijective _ (h _)).apply_symm_apply _).symm
    change f.f _ (A.d i _) = _
    rw [← comm]
    exact congrArg _ ((AddEquiv.ofBijective _ (h i)).apply_symm_apply _)

@[simp]
lemma inv_f (f : A.Hom B) (h) (i) (x) : (f.inv h).f i (f.f i x) = x :=
  (AddEquiv.ofBijective _ (h i)).symm_apply_apply _

@[simp]
lemma f_inv (f : A.Hom B) (h) (i) (x) : f.f i ((f.inv h).f i x) = x :=
  (AddEquiv.ofBijective _ (h i)).apply_symm_apply _

lemma qi_of_bijective (f : A.Hom B) (h : ∀ i, Bijective (f.f i)) : f.QI :=
  fun i => bijective_iff_has_inverse.mpr
    ⟨_, leftInverse_H (f.inv_f h) i, leftInverse_H (f.f_inv h) i⟩

end Hom

lemma subsingleton (A : Cx) (i : ℕ) [Subsingleton (A.X i)] : Subsingleton (A.H i) where
  allEq x y := by
    induction x using Cx.induction
    induction y using Cx.induction
    exact A.cls_congr (Subsingleton.elim _ _)

abbrev nil : Cx where
  X _ := .of PUnit
  d _ := 0
  d_d _ _ := rfl

/-! ## Concentrated at zero -/

variable {M N P : Ab}

@[instance_reducible]
def here (M : Ab) : ℕ → Ab
  | 0 => M
  | _+1 => .of PUnit

@[instance_reducible]
def one (M : Ab) : Cx where
  X := here M
  d _ := 0
  d_d _ _ := rfl

@[simp] lemma one_d (i) : (one M).d i = 0 := rfl

def augment (f : M →+ A.X 0) (h : ∀ x, A.d 0 (f x) = 0) : (one M).Hom A where
  f
    | 0 => f
    | _+1 => 0
  comm _ _ := by cases ‹ℕ› <;> simp [h]

@[simp] lemma augment_zero (f : M →+ A.X 0) (h) : (augment f h).f 0 = f := rfl
@[simp] lemma augment_succ (f : M →+ A.X 0) (h) (i) : (augment f h).f (i+1) = 0 := rfl

def oneMap (f : M →+ N) : (one M).Hom (one N) :=
  augment f fun _ => rfl

instance (i : ℕ) : Subsingleton ((one M).X (i+1)) := inferInstanceAs (Subsingleton PUnit)
instance (i : ℕ) : Subsingleton ((one M).H (i+1)) := subsingleton _ _

def H0 (A : Cx) : A.H 0 →+ A.X 0 :=
  A.lift (A.cycles 0).subtype trivial

@[simp] lemma H0_cls (A : Cx) (x) (hx) : A.H0 (A.cls x hx) = x := rfl

lemma H0_inj (A : Cx) : Injective A.H0 := by
  intro x y
  induction x using Cx.induction
  induction y using Cx.induction
  exact A.cls_congr

lemma H0_range (A : Cx) (x) : x ∈ A.H0.range ↔ A.d 0 x = 0 :=
  ⟨by rintro ⟨c, rfl⟩; induction c using Cx.induction; exact ‹A.d 0 _ = 0›,
   fun h => ⟨A.cls x h, rfl⟩⟩

lemma one_H0 : Bijective (one M).H0 :=
  ⟨H0_inj _, fun x => ⟨(one M).cls x rfl, rfl⟩⟩

lemma Hom.H0 (f : A.Hom B) (c) : B.H0 (f.H 0 c) = f.f 0 (A.H0 c) := by
  induction c using Cx.induction
  rfl

lemma qi_augment (f : (one M).Hom A)
    (hinj : Injective (f.f 0))
    (h₀ : ∀ x, A.d 0 x = 0 → ∃ y, f.f 0 y = x)
    (h : ∀ i x, A.d (i+1) x = 0 → ∃ y, A.d i y = x) :
    f.QI := by
  rintro (_|i)
  · constructor
    · intro x y e
      exact H0_inj _ (hinj (by rw [← f.H0, ← f.H0, e]))
    · intro c
      induction c using Cx.induction with
      | cls x hx =>
        obtain ⟨y, rfl⟩ := h₀ x hx
        exact ⟨(one M).cls y rfl, rfl⟩
  · refine ⟨fun _ _ _ => Subsingleton.elim _ _, ?_⟩
    intro c
    refine ⟨0, ?_⟩
    induction c using Cx.induction with
    | cls x hx =>
      obtain ⟨y, rfl⟩ := h i x hx
      rw [map_zero, cls_d]

def oneCup (p : M →+ N →+ P) : {i j k : ℕ} → i+j=k →
    ((one M).X i →+ (one N).X j →+ (one P).X k)
  | 0, 0, 0, _ => p
  | _, _, _, _ => 0

def onePair (p : M →+ N →+ P) : (one M).Pair (one N) (one P) where
  cup := oneCup p
  d_cup _ _ _ := Subsingleton.elim _ _

/-! ## Pairings -/

namespace Pair

variable {A' B' C' : Cx}

@[simps]
def pre (p : Pair A' B' C) (f : A.Hom A') (g : B.Hom B') : Pair A B C where
  cup e := bi (fun x y => p.cup e (f.f _ x) (g.f _ y)) (by simp) (by simp)
  d_cup _ _ _ := by simp [d_cup, Hom.comm]

@[simps]
def post (p : Pair A B C) (h : C.Hom C') : Pair A B C' where
  cup e := bi (fun x y => h.f _ (p.cup e x y)) (by simp) (by simp)
  d_cup _ _ _ := by simp [d_cup, Hom.comm, map_zsmul]

def Comm (p : Pair A B C) (p' : Pair A' B' C')
    (f : A.Hom A') (g : B.Hom B') (h : C.Hom C') : Prop :=
  ∀ ⦃i j k : ℕ⦄ (e : i+j=k) x y,
    h.f k (p.cup e x y) = p'.cup e (f.f i x) (g.f j y)

lemma Comm.H {p : Pair A B C} {p' : Pair A' B' C'}
    {f : A.Hom A'} {g : B.Hom B'} {h : C.Hom C'} (hc : Comm p p' f g h)
    {i j k : ℕ} (e : i+j=k) (x y) :
    h.H k (p.H e x y) = p'.H e (f.H i x) (g.H j y) := by
  induction x using Cx.induction
  induction y using Cx.induction
  rw [H_cls, Hom.H_cls, Hom.H_cls, Hom.H_cls, H_cls]
  exact C'.cls_congr (hc e _ _)

@[simps]
def opp (p : Pair A B C) : Pair B A C where
  cup {i j k} e := bi (fun y x => sgn (i*j) • p.cup (by omega) x y)
    (by simp [smul_add]) (by simp [smul_add])
  d_cup {i j k} e y x := by
    simp only [bi_apply_apply, map_zsmul, d_cup, smul_add, smul_smul,
      Nat.succ_mul, Nat.mul_succ, sgn_add]
    rw [mul_left_comm (sgn i), sgn_mul_self, mul_one]
    exact add_comm ..

end Pair

lemma cls_zsmul (A : Cx) {i} (x : A.X i) (hx : A.d i x = 0) (s : ℤ) :
    A.cls (s • x) (by rw [map_zsmul, hx, smul_zero]) = s • A.cls x hx :=
  map_zsmul (A.π i) s ⟨x,hx⟩

namespace Pair

lemma opp_H (p : Pair A B C) {i j k : ℕ} (e : i+j=k) (y : B.H i) (x : A.H j) :
    p.opp.H e y x = sgn (i*j) • p.H (by omega) x y := by
  induction x using Cx.induction
  induction y using Cx.induction
  rw [H_cls, H_cls, ← cls_zsmul]
  rfl

end Pair
end Cx
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
