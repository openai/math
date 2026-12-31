module

public import OAI.NumberTheory.Langlands.FRep.FRepFactors

/-!
# Grothendieck ring of finite-dimensional representations

`K k G` is a commutative ring with ℤ-basis the irreducibles. The map `X ↦ X.Kcl`
is the universal invariant additive on short exact sequences (`K.lift`).
-/

@[expose] public section

set_option autoImplicit false

universe u

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k l : Type} {G : Type u} {H : Type*} [Field k] [Field l] [Group G] [Group H]
  (X Y Z : FRep k G)
  {M : Type*} [AddCommGroup M]

variable (k G) in
/-- Grothendieck group. -/
def K : Type u := Irr k G →₀ ℤ
deriving AddCommGroup

namespace K

/-- Coordinates. -/
def repr : K k G ≃+ (Irr k G →₀ ℤ) := AddEquiv.refl _

@[ext] theorem ext {x y : K k G} (h : ∀ i, x.repr i = y.repr i) : x = y :=
  repr.injective (Finsupp.ext h)

/-- Class of an irreducible; basis element. -/
def of (i : Irr k G) : K k G := repr.symm (Finsupp.single i 1)

@[simp] theorem repr_of (i : Irr k G) : (of i).repr = Finsupp.single i 1 :=
  repr.apply_symm_apply _

theorem sum_repr (x : K k G) : (∑ i ∈ x.repr.support, x.repr i • of i) = x := by
  apply repr.injective
  simp only [map_sum, map_zsmul, repr_of, Finsupp.smul_single, zsmul_eq_mul, mul_one,
    Int.cast_id]
  exact x.repr.sum_single

def liftIrr (f : Irr k G → M) : K k G →+ M :=
  (Finsupp.linearCombination ℤ f).toAddMonoidHom.comp repr.toAddMonoidHom

@[simp] theorem liftIrr_of (f : Irr k G → M) (i) : liftIrr f (of i) = f i := by
  change Finsupp.linearCombination ℤ f ((of i).repr) = _
  rw [repr_of, Finsupp.linearCombination_single, one_smul]

@[elab_as_elim] theorem induction {motive : K k G → Prop} (x : K k G)
    (of : ∀ i, motive (K.of i)) (sub : ∀ a b, motive a → motive b → motive (a - b)) : motive x := by
  let M := AddSubgroup.ofSub {a | motive a} ⟨_, of 1⟩ (fun a ha b hb => by
    rw [← sub_eq_add_neg]; exact sub a b ha hb)
  change x ∈ M
  rw [← sum_repr x]
  exact M.sum_mem (fun i _ => M.zsmul_mem (of i) _)

def ofFactors : Multiset (Irr k G) →+ K k G where
  toFun m := (m.map of).sum
  map_zero' := by simp
  map_add' := by simp

@[simp] theorem ofFactors_singleton (i : Irr k G) : ofFactors {i} = of i := by
  change (({i} : Multiset _).map of).sum = _
  simp

theorem repr_ofFactors [DecidableEq (Irr k G)] (m : Multiset (Irr k G)) (i) :
    (ofFactors m).repr i = m.count i := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons j m ih =>
    rw [← Multiset.singleton_add, map_add, ofFactors_singleton, map_add, Finsupp.add_apply, ih,
      repr_of, Multiset.count_add, Multiset.count_singleton, Finsupp.single_apply]
    by_cases h : i = j
    · subst i; simp
    · simp [h, Ne.symm h]

theorem ofFactors_injective : Function.Injective (@ofFactors k G _ _) := by
  classical
  intro m n h
  rw [Multiset.ext]
  intro i
  rw [← Int.ofNat_inj, ← repr_ofFactors, ← repr_ofFactors, h]

end K

/-- Class of a representation. -/
def Kcl : K k G := K.ofFactors X.factors

@[simp] theorem Kcl_zero : (0 : FRep k G).Kcl = 0 := by simp [Kcl]

theorem Kcl_eq_iff : X.Kcl = Y.Kcl ↔ X.factors = Y.factors :=
  K.ofFactors_injective.eq_iff

@[simp] theorem Kcl_eq_zero : X.Kcl = 0 ↔ X.dim = 0 := by
  rw [← Kcl_zero, Kcl_eq_iff, factors_zero, factors_eq_zero]

@[simp] theorem Irr.Kcl_out (i : Irr k G) : i.out.Kcl = K.of i := by simp [Kcl]

theorem K.repr_Kcl [DecidableEq (Irr k G)] (i : Irr k G) :
    X.Kcl.repr i = X.factors.count i := K.repr_ofFactors _ _

variable {X Y} in
theorem Iso.Kcl (e : X.Iso Y) : X.Kcl = Y.Kcl := (Kcl_eq_iff ..).mpr e.factors

variable {X Y Z} in
theorem SES.Kcl (e : X.SES Y Z) : Y.Kcl = X.Kcl + Z.Kcl := by simp [FRep.Kcl, e.factors]

@[simp] theorem Kcl_prod : (X.prod Y).Kcl = X.Kcl + Y.Kcl := (X.ses_prod Y).Kcl

@[simp] theorem Kcl_pi {ι : Type} [Fintype ι] (A : ι → FRep k G) :
    (pi A).Kcl = ∑ i, (A i).Kcl := by simp [Kcl]

@[simp] theorem Kcl_copies (n : ℕ) : (X.copies n).Kcl = n • X.Kcl := by simp [Kcl]

@[simp] theorem Kcl_ss : X.ss.Kcl = X.Kcl := (Kcl_eq_iff ..).mpr X.factors_ss

namespace K

@[elab_as_elim] theorem induction_Kcl {motive : K k G → Prop} (x : K k G)
    (Kcl : ∀ X : FRep k G, motive X.Kcl)
    (sub : ∀ a b, motive a → motive b → motive (a - b)) : motive x :=
  induction x (fun i => i.Kcl_out ▸ Kcl i.out) sub

theorem exists_sub (x : K k G) : ∃ X Y : FRep k G, x = X.Kcl - Y.Kcl := by
  induction x using induction_Kcl with
  | Kcl X => exact ⟨X, 0, by simp⟩
  | sub a b ha hb =>
    obtain ⟨X, Y, rfl⟩ := ha
    obtain ⟨X', Y', rfl⟩ := hb
    exact ⟨X.prod Y', Y.prod X', by rw [Kcl_prod, Kcl_prod]; abel⟩

theorem hom_ext {f g : K k G →+ M} (h : ∀ X : FRep k G, f X.Kcl = g X.Kcl) : f = g := by
  ext x
  obtain ⟨X, Y, rfl⟩ := exists_sub x
  rw [map_sub, map_sub, h, h]

def lift (f : FRep k G → M) : K k G →+ M := liftIrr (fun i => f i.out)

theorem lift_Kcl (f : FRep k G → M)
    (h : ∀ {X Y Z : FRep k G}, X.SES Y Z → f Y = f X + f Z) :
    lift f X.Kcl = f X := by
  have h0 : f 0 = 0 :=
    add_left_cancel ((h ((ses_prod 0 0).congr (.refl _) (prod_zero _) (.refl _))).symm.trans
      (add_zero _).symm)
  rw [X.eq_sum_factors f h0 h]
  change liftIrr _ (X.factors.map of).sum = _
  rw [map_multiset_sum, Multiset.map_map]
  simp only [Function.comp_def, liftIrr_of]

/-! ### Ring structure -/

def mulHom' (X : FRep k G) : K k G →+ K k G :=
  lift (fun Y => (X.tensor Y).Kcl)

private theorem mulHom'_Kcl : mulHom' X Y.Kcl = (X.tensor Y).Kcl :=
  lift_Kcl _ _ (fun e => (e.lTensor X).Kcl)

def mulHom : K k G →+ K k G →+ K k G := lift mulHom'

private theorem mulHom_Kcl : mulHom X.Kcl = mulHom' X :=
  lift_Kcl _ _ fun {A B C} e => hom_ext fun Y => by
    rw [AddMonoidHom.add_apply, mulHom'_Kcl, mulHom'_Kcl, mulHom'_Kcl]
    exact (e.rTensor Y).Kcl

instance : One (K k G) := ⟨(1 : FRep k G).Kcl⟩

instance : NonUnitalNonAssocRing (K k G) where
  mul x y := mulHom x y
  left_distrib x := map_add (mulHom x)
  right_distrib x y z := congrArg (· z) (map_add mulHom x y)
  mul_zero x := map_zero (mulHom x)
  zero_mul x := congrArg (· x) (map_zero mulHom)

end K

@[simp] theorem Kcl_one : (1 : FRep k G).Kcl = 1 := rfl

@[simp] theorem Kcl_tensor : (X.tensor Y).Kcl = X.Kcl * Y.Kcl := by
  change _ = K.mulHom X.Kcl Y.Kcl
  rw [K.mulHom_Kcl, K.mulHom'_Kcl]

namespace K

private theorem comm (x y : K k G) : x * y = y * x := by
  induction x using induction_Kcl with
  | sub _ _ h h' => rw [sub_mul, mul_sub, h, h']
  | Kcl X =>
    induction y using induction_Kcl with
    | sub _ _ h h' => rw [sub_mul, mul_sub, h, h']
    | Kcl Y =>
      rw [← Kcl_tensor, ← Kcl_tensor]
      exact (X.tensor_comm Y).Kcl

private theorem oneMul (x : K k G) : 1 * x = x := by
  induction x using induction_Kcl with
  | sub _ _ h h' => rw [mul_sub, h, h']
  | Kcl X =>
    rw [← Kcl_one, ← Kcl_tensor]
    exact (one_tensor X).Kcl

instance : CommRing (K k G) where
  mul_assoc x y z := by
    induction x using induction_Kcl with
    | sub _ _ h h' => rw [sub_mul, sub_mul, sub_mul, h, h']
    | Kcl X =>
      induction y using induction_Kcl with
      | sub _ _ h h' => rw [mul_sub, sub_mul, sub_mul, mul_sub, h, h']
      | Kcl Y =>
        induction z using induction_Kcl with
        | sub _ _ h h' => rw [mul_sub, mul_sub, mul_sub, h, h']
        | Kcl Z =>
          simp only [← Kcl_tensor]
          exact (X.tensor_assoc Y Z).Kcl
  mul_comm := by exact comm
  one_mul := by exact oneMul
  mul_one x := by exact (comm x _).trans (oneMul x)

@[simp] theorem of_one : of (1 : Irr k G) = 1 := by
  rw [← Kcl_one]
  simp [Kcl]

variable {R : Type*} [Ring R] (f : FRep k G → R)
  (h : ∀ {X Y Z : FRep k G}, X.SES Y Z → f Y = f X + f Z)
  (h₁ : f 1 = 1) (hm : ∀ X Y, f (X.tensor Y) = f X * f Y)

def liftRing : K k G →+* R where
  __ := lift f
  map_one' := (lift_Kcl _ f h).trans h₁
  map_mul' x y := by
    change lift f _ = lift f _ * lift f _
    induction x using induction_Kcl with
    | sub _ _ a b => rw [sub_mul, map_sub, map_sub, sub_mul, a, b]
    | Kcl X =>
      induction y using induction_Kcl with
      | sub _ _ a b => rw [mul_sub, map_sub, map_sub, mul_sub, a, b]
      | Kcl Y =>
        rw [← Kcl_tensor, lift_Kcl _ _ h, lift_Kcl _ _ h, lift_Kcl _ _ h, hm]

@[simp] theorem liftRing_Kcl : liftRing f @h h₁ hm X.Kcl = f X := lift_Kcl _ _ h

end K

namespace Class

def Kcl : Class k G →+* K k G where
  __ := K.ofFactors.comp factorsHom
  map_one' := by change K.ofFactors (1 : Class k G).factors = _; simp
  map_mul' x y := by
    exact (x.out.tensor y.out).out_cl.Kcl.trans (FRep.Kcl_tensor ..)

@[simp] theorem Kcl_cl : X.cl.Kcl = X.Kcl := X.out_cl.Kcl

variable (x y : Class k G)

@[simp] theorem Kcl_out : x.out.Kcl = x.Kcl := rfl

theorem Kcl_eq_iff : x.Kcl = y.Kcl ↔ x.factors = y.factors :=
  K.ofFactors_injective.eq_iff

@[simp] theorem Kcl_eq_zero : x.Kcl = 0 ↔ x = 0 := by
  rw [← map_zero Kcl, Kcl_eq_iff, factors_zero, factors_eq_zero]

@[simp] theorem Kcl_ss : x.ss.Kcl = x.Kcl := (Kcl_eq_iff ..).mpr x.factors_ss

@[simp] theorem Kcl_irr (i : Irr k G) : i.val.Kcl = K.of i := i.Kcl_out

end Class

end OAI.NumberTheory.Langlands.FRep
