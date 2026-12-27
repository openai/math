module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistGeometry
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod

/-!
# Scaling twists
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

variable {I J P S W R : Type*}

/-- Linearity of the seam flip. -/
class SMulFlip (R S : Type*) [AddCommGroup S] [PartialOrder S] [SeamFlip S] [SMul R S] :
    Prop where
  rev_smul (r : R) (s : S) : rev (r • s) = r • rev s

/-- Linearity of mass. -/
class SMulMass (R S : Type*) {W : outParam (Type*)}
    [AddCommGroup S] [PartialOrder S] [AddCommGroup W] [PartialOrder W] [Mass S W]
    [SMul R S] [SMul R W] : Prop where
  mass_smul (r : R) (s : S) : mass (r • s) = r • mass s

/-- Scaling preserves packet-zero. -/
class SMulNulls (R S : Type*) [AddCommGroup S] [Nulls S] [SMul R S] : Prop where
  smul_mem_nulls (r : R) {s : S} : s ∈ nulls S → r • s ∈ nulls S

export SMulFlip (rev_smul)
export SMulMass (mass_smul)
export SMulNulls (smul_mem_nulls)
attribute [simp] rev_smul mass_smul

variable [Semiring R]
  [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Module R S] [SMulFlip R S]

namespace SeamTuple

instance (priority := low) : SMul R (SeamTuple I S) where
  smul r s := ⟨r • s.atPair, by simp, by simp⟩

instance (priority := low) : Module R (SeamTuple I S) :=
  Function.Injective.module R ⟨⟨atPair, rfl⟩, fun _ _ => rfl⟩ inj fun _ _ => rfl

instance [Preorder R] [IsOrderedModule R S] : IsOrderedModule R (SeamTuple I S) where
  smul_le_smul_of_nonneg_left _ h _ _ e i j := smul_le_smul_of_nonneg_left (e i j) h
  smul_le_smul_of_nonneg_right _ h _ _ e i j := smul_le_smul_of_nonneg_right e (h i j)

@[simp]
theorem atPair_smul (r : R) (s : SeamTuple I S) (i j) :
    (r • s) i j = r • s i j := rfl

theorem Null.smul [Nulls S] [SMulNulls R S] {s : SeamTuple I S}
    (h : s.Null) (r : R) : (r • s).Null :=
  fun i j => smul_mem_nulls _ (h i j)

theorem pair_smul (r : R) (i j : I) (s : S) :
    pair i j (r • s) = r • pair i j s := by
  ext a b
  simp only [atPair_smul, pair]
  split_ifs <;> simp

@[simp]
theorem restrict_smul (r : R) (s : SeamTuple I S) (f : J → I) :
    (r • s).restrict f = r • s.restrict f := rfl

@[simp]
theorem extend_smul (r : R) (s : SeamTuple I S) (f : I ↪ J) :
    (r • s).extend f = r • s.extend f := by
  ext
  simp only [atPair_smul, extend]
  split_ifs <;> simp

theorem offset_smul [AddCommGroup W] [PartialOrder W] [Mass S W]
    [Module R W] [SMulMass R S] [Finite I] (r : R) (s : SeamTuple I S) (i : I) :
    (r • s).offset i = r • s.offset i := by
  cases nonempty_fintype I
  simp [offset, finsum_eq_sum_of_fintype]
  exact (map_sum (DistribSMul.toAddMonoidHom W r) _ _).symm

end SeamTuple

namespace Twist

variable [AddCommGroup P] [Module R P]

instance (priority := low) : SMul R (Twist I P S) where
  smul r x := ⟨r • x.pole, r • x.seam⟩

instance (priority := low) : Module R (Twist I P S) :=
  Function.Injective.module R ⟨⟨fun x => (x.pole, x.seam), rfl⟩, fun _ _ => rfl⟩
    (fun _ _ h => Twist.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2) fun _ _ => rfl

instance [Preorder R] [PartialOrder P] [IsOrderedModule R P] [IsOrderedModule R S] :
    IsOrderedModule R (Twist I P S) where
  smul_le_smul_of_nonneg_left _ h _ _ e :=
    ⟨fun i => smul_le_smul_of_nonneg_left (e.1 i) h, smul_le_smul_of_nonneg_left e.2 h⟩
  smul_le_smul_of_nonneg_right _ h _ _ e :=
    ⟨fun i => smul_le_smul_of_nonneg_right e (h.1 i), smul_le_smul_of_nonneg_right e h.2⟩

@[simp]
theorem pole_smul (r : R) (x : Twist I P S) : (r • x).pole = r • x.pole := rfl

@[simp]
theorem seam_smul (r : R) (x : Twist I P S) : (r • x).seam = r • x.seam := rfl

theorem rectangle_smul (r : R) (p : I → P) :
    rectangle (S := S) (r • p) = r • rectangle p := by
  exact Twist.ext rfl (smul_zero r).symm

theorem unary_smul (r : R) (i : I) (p : P) :
    unary (S := S) i (r • p) = r • unary i p := by
  rw [unary, unary, ← rectangle_smul]
  congr
  ext
  simp only [Pi.smul_apply]
  split <;> simp

theorem pair_smul (r : R) (i j : I) (s : S) :
    pair (P := P) i j (r • s) = r • pair i j s :=
  Twist.ext (smul_zero r).symm (SeamTuple.pair_smul ..)

@[simp]
theorem restrict_smul (r : R) (x : Twist I P S) (f : J → I) :
    (r • x).restrict f = r • x.restrict f := rfl

@[simp]
theorem extend_smul (r : R) (x : Twist I P S) (f : I ↪ J) :
    (r • x).extend f = r • x.extend f := by
  refine Twist.ext ?_ (SeamTuple.extend_smul ..)
  ext
  simp only [pole_smul, extend, Pi.smul_apply]
  split <;> simp

theorem Null.smul [Nulls S] [SMulNulls R S] {x : Twist I P S}
    (h : x.Null) (r : R) : (r • x).Null :=
  SeamTuple.Null.smul h r

theorem width_smul [PartialOrder P] [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
    [Module R W] [SMulMass R P] [SMulMass R S] [Finite I]
    (r : R) (x : Twist I P S) (i : I) :
    (r • x).width i = r • x.width i := by
  simp [width, SeamTuple.offset_smul, smul_add]

end Twist

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
