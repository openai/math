module

public import OAI.CategoryTheory.Bigraded.TriangleCategory

/-!
The coend of a right and a left cohomological module is a filtered colimit indexed by degree-zero
elements of the right module. Balanced bilinear maps descend to this quotient.
-/

namespace OAI.CategoryTheory.Bigraded.TriangleCategory

@[expose] public section
noncomputable section

namespace Coend

open RightModule RightModule.DegreeZeroElement

universe u
variable {T : TriangleCategory.{u}}

/-- Pair an element at a frame. -/
structure Representative (M : RightModule T) (L : LeftModule T) where
  index : DegreeZeroElement M
  val : L.obj index.obj

variable {M : RightModule T} {L : LeftModule T}

def EventuallyEqual (a b : Representative M L) : Prop :=
  ∃ (r : M.DegreeZeroElement) (i : Transition a.index r) (j : Transition b.index r),
    L.act a.val i.hom = L.act b.val j.hom

namespace EventuallyEqual

variable {a b c : Representative M L}

theorem refl (a : Representative M L) : EventuallyEqual a a :=
  ⟨a.index, id a.index, id a.index, rfl⟩

theorem symm (h : EventuallyEqual a b) : EventuallyEqual b a := by
  obtain ⟨r, i, j, e⟩ := h
  exact ⟨r, j, i, e.symm⟩

theorem trans (h : EventuallyEqual a b) (h' : EventuallyEqual b c) :
    EventuallyEqual a c := by
  obtain ⟨_, i, j, e⟩ := h
  obtain ⟨_, k, l, e'⟩ := h'
  obtain ⟨t, m, n, h⟩ := exists_comm_square j k
  refine ⟨t, i.trans m, l.trans n, ?_⟩
  rw [Transition.trans_hom, ← L.left_act_act, e, L.left_act_act, h,
      ← L.left_act_act, e', Transition.trans_hom, L.left_act_act]

end EventuallyEqual

def setoid (M : RightModule T) (L : LeftModule T) : Setoid (Representative M L) where
  r := EventuallyEqual
  iseqv := ⟨EventuallyEqual.refl, EventuallyEqual.symm, EventuallyEqual.trans⟩

def Colimit (M : RightModule T) (L : LeftModule T) :=
  Quotient (setoid M L)

/-- Value at a frame. -/
def mk (L : LeftModule T) (p : DegreeZeroElement M) (x : L.obj p.obj) : Colimit M L :=
  Quotient.mk (setoid M L) ⟨p, x⟩

theorem exists_repr (x : Colimit M L) :
    ∃ (p : DegreeZeroElement M) (k : L.obj p.obj), mk L p k = x :=
  Quotient.inductionOn x fun a => ⟨a.index, a.val, rfl⟩

variable {p q r s : M.DegreeZeroElement}

theorem exact {v w} (h : mk L p v = mk L q w) :
    EventuallyEqual (M := M) (L := L) ⟨p, v⟩ ⟨q, w⟩ := Quotient.exact h

theorem mk_eq_of_common_target {v w} (i : Transition p r) (j : Transition q r)
    (h : L.act v i.hom = L.act w j.hom) :
    mk L p v = mk L q w :=
  Quotient.sound (show EventuallyEqual _ _ from ⟨r, i, j, h⟩)

theorem mk_transition (i : Transition p q) (L : LeftModule T) (v) :
    mk L p v = mk L q (L.act v i.hom) :=
  mk_eq_of_common_target i (DegreeZeroElement.id q) (L.act_ident _).symm

theorem exists_common_repr (x y : Colimit M L) :
    ∃ (p : DegreeZeroElement M) (a b : L.obj p.obj), mk L p a = x ∧ mk L p b = y := by
  obtain ⟨p, u, rfl⟩ := exists_repr x
  obtain ⟨q, v, rfl⟩ := exists_repr y
  obtain ⟨r, i, j⟩ := exists_common_target p q
  exact ⟨r, _, _, (mk_transition i L u).symm, (mk_transition j L v).symm⟩

theorem exists_triple_repr (x y z : Colimit M L) :
    ∃ (p : DegreeZeroElement M) (a b c : L.obj p.obj), mk L p a = x ∧ mk L p b = y ∧ mk L p c =
      z := by
  obtain ⟨p, u, v, rfl, rfl⟩ := exists_common_repr x y
  obtain ⟨q, w, rfl⟩ := exists_repr z
  obtain ⟨r, i, j⟩ := exists_common_target p q
  exact ⟨r, _, _, _, (mk_transition i L u).symm, (mk_transition i L v).symm,
      (mk_transition j L w).symm⟩

instance : Zero (Colimit M L) :=
  ⟨mk L Classical.ofNonempty 0⟩

theorem mk_zero (p : M.DegreeZeroElement) (L : LeftModule T) : mk L p 0 = 0 := by
  obtain ⟨_, i, j⟩ := exists_common_target p (Classical.ofNonempty)
  exact mk_eq_of_common_target i j (by rw [L.zero_act, L.zero_act])

theorem mk_add_congr {u v w t}
    (h : mk L p u = mk L q w) (h' : mk L p v = mk L q t) :
    mk L p (u+v) = mk L q (w+t) := by
  have e₁ : ∃ (r : M.DegreeZeroElement) (i : Transition p r) (j : Transition q r),
      L.act u i.hom = L.act w j.hom := Coend.exact h
  have e₂ : ∃ (s : M.DegreeZeroElement) (m : Transition p s) (n : Transition q s),
      L.act v m.hom = L.act t n.hom := Coend.exact h'
  obtain ⟨_, i, j, e⟩ := e₁
  obtain ⟨_, m, n, e'⟩ := e₂
  obtain ⟨_, a, b, em, en⟩ := exists_joint_refinement i j m n
  apply mk_eq_of_common_target (i.trans a) (j.trans a)
  rw [Transition.trans_hom, Transition.trans_hom, L.add_act, L.add_act]
  apply congrArg₂ (· + ·)
  · rw [← L.left_act_act, e, L.left_act_act]
  · rw [em, en, ← L.left_act_act, e', L.left_act_act]

theorem exists_add (x y : Colimit M L) :
    ∃ z, ∀ (p : M.DegreeZeroElement) (v w : L.obj p.obj), mk L p v = x →
      mk L p w = y → mk L p (v+w) = z := by
  obtain ⟨p, v, w, rfl, rfl⟩ := exists_common_repr x y
  exact ⟨mk L p (v+w), fun _ _ _ h h' => mk_add_congr h h'⟩

instance : Add (Colimit M L) :=
  ⟨fun x y => (exists_add x y).choose⟩

theorem mk_add (p : M.DegreeZeroElement) (L : LeftModule T) (u v) :
    mk L p (u+v) = mk L p u + mk L p v :=
  (exists_add _ _).choose_spec p u v rfl rfl

def mapColimit (f : ∀ (p : M.DegreeZeroElement), L.obj p.obj → L.obj p.obj)
    (h : ∀ p q (i : Transition p q) v, L.act (f p v) i.hom = f q (L.act v i.hom)) :
    Colimit M L → Colimit M L :=
  Quotient.lift (s := setoid M L) (fun a => mk L a.index (f a.index a.val)) (by
    intro a b e
    have : EventuallyEqual a b := e
    obtain ⟨r, i, j, eq⟩ := this
    exact mk_eq_of_common_target i j (by rw [h, eq, h]))

instance : Neg (Colimit M L) :=
  ⟨mapColimit (fun _ x => -x) (fun _ _ i v => L.neg_act v i.hom)⟩

theorem mk_neg (p : M.DegreeZeroElement) (L : LeftModule T) (u) :
    mk L p (-u) = -mk L p u :=
  rfl

instance : SMul ℂ (Colimit M L) :=
  ⟨fun c => mapColimit (fun _ x => c • x) (fun _ _ i v => L.smul_act c v i.hom)⟩

theorem mk_smul (p : M.DegreeZeroElement) (L : LeftModule T) (c : ℂ) (u) :
    mk L p (c • u) = c • mk L p u :=
  rfl

instance : AddCommGroup (Colimit M L) where
  add_assoc x y z := by
    obtain ⟨p, u, v, w, rfl, rfl, rfl⟩ := exists_triple_repr x y z
    rw [← mk_add, ← mk_add, ← mk_add p L v w, ← mk_add, add_assoc]
  zero_add x := by
    obtain ⟨p, u, rfl⟩ := Coend.exists_repr x
    rw [← mk_zero p L, ← mk_add, zero_add]
  add_zero x := by
    obtain ⟨p, u, rfl⟩ := Coend.exists_repr x
    rw [← mk_zero p L, ← mk_add, add_zero]
  neg_add_cancel x := by
    obtain ⟨p, u, rfl⟩ := Coend.exists_repr x
    rw [← mk_neg, ← mk_add, ← mk_zero p L, neg_add_cancel]
  add_comm x y := by
    obtain ⟨p, u, v, rfl, rfl⟩ := exists_common_repr x y
    rw [← mk_add, ← mk_add, add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℂ (Colimit M L) where
  one_smul x := by
    obtain ⟨p, u, rfl⟩ := Coend.exists_repr x
    rw [← mk_smul, one_smul]
  mul_smul a b x := by
    obtain ⟨p, u, rfl⟩ := Coend.exists_repr x
    rw [← mk_smul, ← mk_smul, ← mk_smul, mul_smul]
  zero_smul x := by
    obtain ⟨p, u, rfl⟩ := Coend.exists_repr x
    rw [← mk_smul, zero_smul, mk_zero]
  add_smul a b x := by
    obtain ⟨p, u, rfl⟩ := Coend.exists_repr x
    rw [← mk_smul, ← mk_smul, ← mk_smul, ← mk_add, add_smul]
  smul_zero c := by
    let p : M.DegreeZeroElement := Classical.ofNonempty
    rw [← mk_zero p L, ← mk_smul, smul_zero]
  smul_add c x y := by
    obtain ⟨p, u, v, rfl, rfl⟩ := exists_common_repr x y
    rw [← mk_add, ← mk_smul, ← mk_smul, ← mk_smul, ← mk_add, smul_add]

/-- Grade along the left module, since our frames are in degree zero. -/
def gradingFun (M : RightModule T) (L : LeftModule T) : Colimit M L → Colimit M L := mapColimit
  (fun p v => (L.obj p.obj).grading v) (by
    intro p q i v
    have h := (L.isHomogeneous_pullback i.degree_zero).grading_apply v
    rw [weight_zero, one_smul] at h
    exact h.symm)

theorem gradingFun_mk (v : L.obj p.obj) :
    gradingFun M L (mk L p v) = mk L p ((L.obj p.obj).grading v) := rfl

def grading (M : RightModule T) (L : LeftModule T) : Colimit M L →ₗ[ℂ] Colimit M L where
  toFun := gradingFun M L
  map_add' x y := by
    obtain ⟨p, u, v, rfl, rfl⟩ := exists_common_repr x y
    rw [← mk_add, gradingFun_mk, map_add, mk_add]; rfl
  map_smul' a x := by
    obtain ⟨p, u, rfl⟩ := Coend.exists_repr x
    rw [← mk_smul, gradingFun_mk, map_smul, mk_smul]; rfl

theorem grading_mk (v : L.obj p.obj) :
    grading M L (mk L p v) = mk L p ((L.obj p.obj).grading v) := rfl

theorem spanned (M : RightModule T) (L : LeftModule T) : SpannedByWeightVectors (grading M L) := by
  intro S h x
  obtain ⟨p, v, rfl⟩ := Coend.exists_repr x
  refine GradedSpace.homogeneous_induction _ ?_ ?_ v
  · intro i u hu
    exact h i _ (by rw [grading_mk, hu, mk_smul])
  · intro _ _ ha hb
    rw [mk_add]
    exact S.add_mem ha hb

end Coend

variable {T : TriangleCategory}

def Coend (M : RightModule T) (L : LeftModule T) : GradedSpace where
  carrier := Coend.Colimit M L
  grading := Coend.grading M L
  spanned := Coend.spanned M L

open RightModule RightModule.DegreeZeroElement

theorem Coend.exists_pair_value (M : RightModule T) (L : LeftModule T) (x : T) (m : M.obj x)
    (k : L.obj x) :
    ∃ v : Coend M L, ∀ (p : M.DegreeZeroElement) (f : T.hom x p.obj),
      M.act p.val f = m → Coend.mk L p (L.act k f) = v := by
  obtain ⟨p, f, rfl⟩ := exists_factorization m
  refine ⟨Coend.mk L p (L.act k f), fun q g e => ?_⟩
  obtain ⟨_, i, j, h⟩ := exists_common_factor q p e
  exact Coend.mk_eq_of_common_target i j (by rw [L.left_act_act, h, L.left_act_act])

def pair (M : RightModule T) (L : LeftModule T) (x : T) (m : M.obj x) (k : L.obj x) :
    Coend M L :=
  (Coend.exists_pair_value M L x m k).choose

theorem Coend.mk_eq_pair {M : RightModule T} {L : LeftModule T} {x : T} {m k}
    (p : M.DegreeZeroElement)
    (f : T.hom x p.obj) (e : M.act p.val f = m) :
    Coend.mk L p (L.act k f) = pair M L x m k :=
  (Coend.exists_pair_value M L x m k).choose_spec p f e

end

end

end OAI.CategoryTheory.Bigraded.TriangleCategory

/-! ## Pairing -/

namespace OAI.CategoryTheory.Bigraded.TriangleCategory.Coend

@[expose] public section
noncomputable section

open RightModule RightModule.DegreeZeroElement

universe u

variable {T : TriangleCategory.{u}} (M : RightModule T) (L : LeftModule T)
variable {x y : T}

theorem pair_eq_mk (p : M.DegreeZeroElement) (m : M.obj x) (k : L.obj x)
    (f : T.hom x p.obj) (e : M.act p.val f = m) :
    pair M L x m k = mk L p (L.act k f) :=
  (mk_eq_pair p f e).symm

theorem pair_degreeZeroElement (p : M.DegreeZeroElement) (k) :
    pair M L p.obj p.val k = mk L p k := by
  rw [pair_eq_mk M L p p.val k (T.ident _) (M.act_ident _)]
  exact congrArg _ (L.act_ident _)

theorem balance (m : M.obj y) (f : T.hom x y) (k : L.obj x) :
    pair M L x (M.act m f) k = pair M L y m (L.act k f) := by
  obtain ⟨p, g, rfl⟩ := exists_factorization m
  rw [M.act_act, pair_eq_mk M L p _ k (T.comp g f) rfl,
    pair_eq_mk M L p _ _ g rfl, L.left_act_act]

theorem isBilinear (x : T) : IsBilinear (pair M L x) where
  add₁ m n k := by
    obtain ⟨p, f, g, rfl, rfl⟩ := exists_common_factorization m n
    rw [← M.act_add, balance, balance, balance,
        pair_degreeZeroElement M L p, pair_degreeZeroElement M L p, pair_degreeZeroElement M L p, L.act_add, mk_add]
    rfl
  smul₁ c m k := by
    obtain ⟨p, f, rfl⟩ := exists_factorization m
    rw [← M.act_smul, balance, balance,
        pair_degreeZeroElement M L p, pair_degreeZeroElement M L p, L.act_smul, mk_smul]
    rfl
  add₂ m k l := by
    obtain ⟨p, f, rfl⟩ := exists_factorization m
    rw [balance, balance, balance, pair_degreeZeroElement M L p, pair_degreeZeroElement M L p,
        pair_degreeZeroElement M L p, L.add_act, mk_add]
    rfl
  smul₂ m c k := by
    obtain ⟨p, f, rfl⟩ := exists_factorization m
    rw [balance, balance, pair_degreeZeroElement M L p, pair_degreeZeroElement M L p, L.smul_act,
        mk_smul]
    rfl

theorem exists_pair_degree_zero (v : Coend M L) :
    ∃ (x : T) (m : M.obj x) (k : L.obj x), (M.obj x).HasDegree 0 m ∧
      pair M L x m k = v := by
  obtain ⟨p, k, h⟩ := Coend.exists_repr v
  exact ⟨_, _, _, p.degree_zero, (pair_degreeZeroElement M L p k).trans h⟩

variable {M L}

variable {Z : Type*} [AddCommGroup Z] [Module ℂ Z]

structure Balanced (μ : ∀ (x : T), M.obj x → L.obj x → Z) : Prop where
  isBilinear (x : T) : IsBilinear (μ x)
  balance {x y : T} (m : M.obj y) (f : T.hom x y) (k : L.obj x) :
    μ x (M.act m f) k = μ y m (L.act k f)

variable {μ : ∀ x, M.obj x → L.obj x → Z}

namespace Balanced

variable (b : Balanced μ)

def liftFun : Coend M L → Z :=
  Quotient.lift (s := setoid M L) (fun a => μ a.index.obj a.index.val a.val) (by
    intro a c e
    have : EventuallyEqual a c := e
    obtain ⟨r, i, j, h⟩ := this
    rw [← i.act_eq, ← j.act_eq, b.balance, b.balance, h])

def lift : Coend M L →ₗ[ℂ] Z where
  toFun := b.liftFun
  map_add' x y := by
    obtain ⟨w, k, l, ek, el⟩ := exists_common_repr x y
    subst x
    subst y
    change b.liftFun ((Coend.mk L w k + Coend.mk L w l : Colimit M L)) = _
    rw [← mk_add]
    exact (b.isBilinear _).add₂ ..
  map_smul' c x := by
    obtain ⟨w, k, rfl⟩ := Coend.exists_repr x
    change b.liftFun ((c • Coend.mk L w k : Colimit M L)) = _
    rw [← mk_smul]
    exact (b.isBilinear _).smul₂ ..

theorem lift_pair (x : T) (m k) :
    b.lift (pair M L x m k) = μ x m k := by
  obtain ⟨p, f, rfl⟩ := exists_factorization m
  rw [Coend.balance, pair_degreeZeroElement M L p]
  exact (b.balance ..).symm

end Balanced

end

end

end OAI.CategoryTheory.Bigraded.TriangleCategory.Coend
