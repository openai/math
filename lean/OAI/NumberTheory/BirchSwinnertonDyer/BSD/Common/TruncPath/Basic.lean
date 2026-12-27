module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Loop
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.IsTensorProduct


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath

variable {X : Type} [TopologicalSpace X]

open Path.Homotopic.Quotient

variable {a b : X}

section
variable {M : Type*} [AddCommGroup M]

/-- Evaluating f on (g₁−1)⋯(gₙ−1)p. -/
def diff (f : Arc a b → M) : List (Arc a a) → Arc a b → M
  | [] => f
  | g :: l => diff (fun p => f (g.trans p) - f p) l

/-- Killed by I^n, for I the augmentation ideal. -/
def Order (n : ℕ) (f : Arc a b → M) : Prop :=
  ∀ l : List (Arc a a), l.length = n → ∀ p, diff f l p = 0

@[simp]
theorem order_zero {f : Arc a b → M} :
    Order 0 f ↔ ∀ p, f p = 0 := by simp [Order, diff]

theorem order_succ (n : ℕ) {f : Arc a b → M} :
    Order (n+1) f ↔ ∀ g : Arc a a, Order n (fun p => f (g.trans p) - f p) := by
  constructor
  · rintro h g l hl p; simpa [diff] using h (g::l) (by simp [hl]) p
  · rintro h (_ | ⟨g,l⟩) hl p
    · simp at hl
    · simpa [diff] using h g l (by simpa using hl) p

theorem diff_post {N : Type*} [AddCommGroup N] {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    (u : F) (f : Arc a b → M) (l) (p) :
    diff (fun p => u (f p)) l p = u (diff f l p) := by
  induction l generalizing f with
  | nil => rfl
  | cons g l ih =>
    rw [diff, diff, ← ih]; simp only [map_sub]

theorem Order.post {N : Type*} [AddCommGroup N] {F : Type*} [FunLike F M N]
    [AddMonoidHomClass F M N] (u : F) {n} {f : Arc a b → M} (h : Order n f) :
    Order n (fun p => u (f p)) :=
  fun l hl p => by rw [diff_post, h l hl p, map_zero]

theorem Order.pullback {Y : Type} [TopologicalSpace Y] {c d : Y}
    (u : Arc c d → Arc a b)
    (hu : ∀ g : Arc c c, ∃ g' : Arc a a, ∀ p, u (g.trans p) = g'.trans (u p))
    {n} {f : Arc a b → M} (h : Order n f) :
    Order n (fun p => f (u p)) := by
  induction n generalizing f with
  | zero => rw [order_zero] at *; exact fun _ => h _
  | succ n ih =>
    rw [order_succ] at h ⊢; intro g
    obtain ⟨g',hg⟩ := hu g
    simp only [hg]
    exact ih (h g')

theorem Order.mono {n m} {f : Arc a b → M} (h : Order n f) (le : n ≤ m) : Order m f := by
  induction m generalizing n f with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero le; exact h
  | succ m ih =>
    rw [order_succ]; intro g
    cases n with
    | zero =>
      rw [order_zero] at h
      exact ih (n:=0) (by simp [h]) (Nat.zero_le m)
    | succ n => rw [order_succ] at h; exact ih (h g) (Nat.le_of_succ_le_succ le)

theorem order_const (n : ℕ) (x : M) :
    Order (n+1) (fun _ : Arc a b => x) := by
  apply Order.mono _ (Nat.succ_le_succ (Nat.zero_le n))
  simp [order_succ]

end

variable (R : Type*) [CommRing R] (d : ℕ)

def relations (a b : X) : Submodule R (Arc a b →₀ R) :=
  Submodule.span R {x | ∃ l : List (Arc a a), l.length = d+1 ∧ ∃ p,
    x = diff (fun q => Finsupp.single q (1:R)) l p}

def P (a b : X) := (Arc a b →₀ R) ⧸ relations R d a b

section
variable {R d}

/-- Keep the integer action transparent (quotient zsmul diamonds). -/
@[instance_reducible]
def P.smul (S : Type*) [Semiring S] [Module S R] [IsScalarTower S R R] :
    S → P R d a b → P R d a b :=
  fun r (x : (_ →₀ R) ⧸ relations R d a b) => r • x

instance : AddCommGroup (P R d a b) :=
  { (inferInstance : AddCommGroup ((_ →₀ R) ⧸ relations R d a b)) with
    nsmul := P.smul ℕ
    zsmul := P.smul ℤ }

instance (priority := low) P.instModule
    (S : Type*) [Semiring S] [Module S R] [IsScalarTower S R R] :
    Module S (P R d a b) where
  smul := P.smul S
  __ := ((inferInstance : Module S ((_ →₀ R) ⧸ relations R d a b)))

instance : Module R (P R d a b) := P.instModule R

end

/-- Class of a path. -/
def cls (p : Arc a b) : P R d a b :=
  (relations R d a b).mkQ (Finsupp.single p 1)

theorem order_cls : Order (d+1) (cls (a:=a) (b:=b) R d) := by
  unfold cls
  intro l hl p
  refine (diff_post (relations R d a b).mkQ (fun q => Finsupp.single q 1) l p).trans ?_
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨l,hl,p,rfl⟩)

variable {R d}

@[elab_as_elim, induction_eliminator]
theorem P.inductionOn {motive : P R d a b → Prop} (x : P R d a b)
    (cls : ∀ p, motive (TruncPath.cls R d p)) (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (smul : ∀ (r:R) x, motive x → motive (r • x)) : motive x := by
  let q : (_ →₀ R) →ₗ[R] P R d a b := (relations R d a b).mkQ
  obtain ⟨x,rfl⟩ := (show Function.Surjective q from Submodule.mkQ_surjective _) x
  induction x using Finsupp.induction_linear with
  | zero => simpa using zero
  | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy
  | single p r =>
    rw [show Finsupp.single p r = r • (Finsupp.single p (1:R)) by simp, map_smul]
    exact smul _ _ (cls p)

section
variable {M : Type*} [AddCommGroup M] [Module R M]

@[ext high]
theorem ext {f g : P R d a b →ₗ[R] M}
    (h : ∀ p, f (cls _ _ p) = g (cls _ _ p)) : f = g := by
  apply LinearMap.ext; intro x; induction x <;> simp_all

variable (R d)

/-- Universal property. -/
def lift (f : Arc a b → M) (h : Order (d+1) f) : P R d a b →ₗ[R] M :=
  (relations R d a b).liftQ (Finsupp.linearCombination R f) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,hl,p,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [← diff_post]; simp only [Finsupp.linearCombination_single, one_smul]
    exact h l hl p)

@[simp]
theorem lift_cls (f : Arc a b → M) (h) (p) :
    lift R d f h (cls R d p) = f p := by
  change Finsupp.linearCombination R f (Finsupp.single p 1) = f p
  simp

end

theorem span_cls : Submodule.span R (Set.range (cls (a:=a) (b:=b) R d)) = ⊤ := by
  apply top_unique
  rintro x -
  induction x with
  | cls => exact Submodule.subset_span (Set.mem_range_self _)
  | zero => exact zero_mem _
  | add _ _ hx hy => exact add_mem hx hy
  | smul _ _ hx => exact Submodule.smul_mem _ _ hx

section
variable (S : Type*) [Semiring S] [Module S R] [IsScalarTower S R R]

instance : IsScalarTower S R (P R d a b) :=
  inferInstanceAs (IsScalarTower _ _ ((_ →₀ R) ⧸ relations R d a b))

instance (priority := low) (T : Type*) [Semiring T] [SMul S T] [Module T R]
    [IsScalarTower T R R] [IsScalarTower S T R] :
    IsScalarTower S T (P R d a b) :=
  inferInstanceAs (IsScalarTower _ _ ((_ →₀ R) ⧸ relations R d a b))

end

section
variable (S : Type*) [CommRing S] [Algebra R S]

def extend : P R d a b →ₗ[R] P S d a b := lift R d (cls S d) (order_cls S d)

@[simp]
theorem extend_cls (p : Arc a b) : extend S (cls R d p) = cls S d p := lift_cls ..

@[simp]
theorem extend_id (x : P R d a b) : extend R x = x := by induction x <;> simp_all

open scoped TensorProduct in
variable (R d) in
theorem isBaseChange (a b : X) :
    IsBaseChange S (extend S (R:=R) (a:=a) (b:=b) (d:=d)) := by
  let l := extend S (R:=R) (a:=a) (b:=b) (d:=d)
  let i := TensorProduct.mk R S (P R d a b) 1
  let g := lift S d (fun p => i (cls R d p)) ((order_cls R d).post i)
  refine IsBaseChange.of_equiv (_root_.LinearEquiv.ofLinearMap (l.liftBaseChange S) g ?_ ?_) ?_
  · ext; simp [l,g,i]
  · have h : (g.restrictScalars R).comp l = i := by ext; simp [g,l]
    apply TensorProduct.AlgebraTensorModule.ext
    intro s x
    have hx : g (l x) = i x := LinearMap.congr_fun h x
    simp [hx,i, TensorProduct.smul_tmul']
  · simp [l]

end

variable {c : X}

/-- Composition in travel order. -/
def comp : P R d a b →ₗ[R] P R d b c →ₗ[R] P R d a c :=
  lift R d (fun p => lift R d (fun q => cls R d (p.trans q))
    ((order_cls R d).pullback _ fun g => ⟨p.trans (g.trans p.symm), fun q => by simp [trans_assoc]⟩))
    (by
      intro l hl p
      apply ext
      intro q
      change LinearMap.applyₗ (cls R d q) (diff _ l p) = (0:P R d a c)
      rw [← diff_post]; simp only [LinearMap.applyₗ_apply_apply, lift_cls]
      exact (order_cls R d).pullback (fun p : Arc a b => p.trans q)
        (fun g => ⟨g, fun p => trans_assoc ..⟩) l hl p)

@[simp]
theorem comp_cls (p : Arc a b) (q : Arc b c) :
    comp (cls R d p) (cls R d q) = cls R d (p.trans q) := by simp [comp]

instance : One (P R d a a) := ⟨cls R d (.refl a)⟩

theorem cls_refl : cls R d (.refl a) = 1 := rfl

@[simp]
theorem one_comp (x : P R d a b) : comp (1:P R d a a) x = x := by
  rw [← cls_refl]; induction x <;> simp_all

@[simp]
theorem comp_one (x : P R d a b) : comp x (1:P R d b b) = x := by
  rw [← cls_refl]; induction x <;> simp_all

theorem comp_assoc {e} (x : P R d a b) (y : P R d b c) (z : P R d c e) :
    comp (comp x y) z = comp x (comp y z) := by
  induction x <;> try simp_all
  induction y <;> try simp_all
  induction z <;> simp_all [trans_assoc]

instance : Ring (P R d a a) where
  mul x y := comp x y
  left_distrib x y z := map_add (comp x) y z
  right_distrib x y z := congr($(map_add comp x y) z)
  zero_mul x := congr($(map_zero comp) x)
  mul_zero x := map_zero (comp x)
  mul_assoc := comp_assoc
  one_mul := one_comp
  mul_one := comp_one

instance : Algebra R (P R d a a) :=
  Algebra.ofModule smul_comp comp_smul where
    smul_comp := fun r x y => congr($(map_smul comp r x) y)
    comp_smul := fun r x y => map_smul (comp x) r y

theorem mul_def (x y : P R d a a) : x * y = comp x y := rfl

/-- The augmentation. -/
def aug : P R d a b →ₗ[R] R := lift R d (fun _ => 1) (order_const _ _)

@[simp]
theorem aug_cls (p : Arc a b) : aug (cls R d p) = 1 := lift_cls ..

@[simp]
theorem aug_comp (x : P R d a b) (y : P R d b c) :
    aug (comp x y) = aug x * aug y := by
  induction x <;> try simp_all [add_mul, mul_assoc]
  induction y <;> simp_all

section
variable (S : Type*) [CommRing S] [Algebra R S]

theorem extend_comp (x : P R d a b) (y : P R d b c) :
    extend S (comp x y) = comp (extend S x) (extend S y) := by
  induction x <;> try simp_all
  induction y <;> simp_all

@[simp]
theorem extend_one : extend S (1:P R d a a) = 1 := by simp [← cls_refl]

@[simp]
theorem aug_extend (x : P R d a b) :
    aug (extend S x) = algebraMap R S (aug x) := by
  induction x <;> simp_all [Algebra.smul_def]

theorem extend_extend (T : Type*) [CommRing T] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] (x : P R d a b) :
    extend T (extend S x) = extend T x := by induction x <;> simp_all

end

def append (p : Arc b c) : P R d a b ≃ₗ[R] P R d a c :=
  _root_.LinearEquiv.ofLinearMap (comp.flip (cls R d p)) (comp.flip (cls R d p.symm))
    (by ext; simp [trans_assoc]) (by ext; simp [trans_assoc])

theorem append_apply (p : Arc b c) (x : P R d a b) :
    append p x = comp x (cls R d p) := rfl

@[simp]
theorem append_cls (p : Arc a b) (q : Arc b c) :
    append q (cls R d p) = cls R d (p.trans q) := comp_cls ..

@[simp]
theorem append_symm (p : Arc b c) :
    (append (R:=R) (d:=d) (a:=a) p).symm = append p.symm := by ext; rfl

def trunc {e} (h : e ≤ d) : P R d a b →ₗ[R] P R e a b :=
  lift R d (cls R e) ((order_cls R e).mono (by omega))

@[simp]
theorem trunc_cls {e} (h : e ≤ d) (p : Arc a b) : trunc h (cls R d p) = cls R e p :=
  lift_cls ..

section
variable {Y : Type} [TopologicalSpace Y]

def map (f : C(X,Y)) : P R d a b →ₗ[R] P R d (f a) (f b) :=
  lift R d (fun p => cls R d (p.map f)) ((order_cls R d).pullback _
    fun g => ⟨g.map f, fun _ => map_trans ..⟩)

@[simp]
theorem map_cls (p : Arc a b) (f : C(X,Y)) :
    map f (cls R d p) = cls R d (p.map f) := lift_cls ..

theorem map_comp (x : P R d a b) (y : P R d b c) (f : C(X,Y)) :
    map f (comp x y) = comp (map f x) (map f y) := by
  induction x <;> try simp_all
  induction y <;> simp_all [map_trans]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath
