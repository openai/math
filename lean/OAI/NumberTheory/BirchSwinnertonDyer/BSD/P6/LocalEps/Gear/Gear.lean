module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Drift

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Module
open scoped TensorProduct

namespace Gear

variable {K : Base p}

abbrev Slots (K : Base p) := Fin (finrank ℚ_[p] K)

def letter (K : Base p) : Basis (Slots K) ℚ_[p] K := Module.finBasis ..

/-! ## Scalar bookkeeping -/

variable {R : Type} [CommRing R] [Algebra ℚ_[p] R] (ρ : K →ₐ[ℚ_[p]] R)
  {E : Type} [AddCommMonoid E] [Module R E]
  [Module ℚ_[p] E] [IsScalarTower ℚ_[p] R E]

lemma dot (a : K) (x : E) :
    ρ a • x = ∑ m, ρ (letter K m) • ((letter K).coord m a • x) := by
  have h : ∑ m, (letter K).coord m a • letter K m = a := (letter K).sum_repr a
  conv_lhs => rw [← h,map_sum,Finset.sum_smul]
  exact Finset.sum_congr rfl fun m _ => by
    rw [map_smul,smul_assoc, smul_comm]

lemma shuffle {I J : Type} [Fintype I] [Fintype J]
    {X : Type} [AddCommMonoid X] [Module ℚ_[p] X]
    (t : X →ₗ[ℚ_[p]] E)
    {a : I → K} {b : J → K} {x : I → X} {y : J → X}
    (h : ∀ τ : Dual ℚ_[p] K,
      ∑ i, τ (a i) • x i = ∑ j, τ (b j) • y j) :
    ∑ i, ρ (a i) • t (x i) = ∑ j, ρ (b j) • t (y j) := by
  conv_lhs => arg 2; ext i; rw [dot]
  conv_rhs => arg 2; ext i; rw [dot]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum, ← map_smul, ← map_sum]
  simp_rw [h]

variable {I J : Type} [Fintype I] [Fintype J]

section Law

variable [DecidableEq I]
  {X : I → Type} {Y : J → Type}
  [∀ i, AddCommMonoid (X i)] [∀ i, Module ℚ_[p] (X i)]

abbrev Entries (K : Base p) {I J : Type} (X : I → Type) (Y : J → Type) :=
  ∀ i j, Slots K → X i → Y j

/-- The second block matrix is a left inverse of the first,
coefficient by coefficient (the field multiplication table). -/
def Law (f : Entries K X Y) (g : Entries K Y X) : Prop :=
  ∀ (τ : Dual ℚ_[p] K) i k (x : X i),
    ∑ j, ∑ m, ∑ n, τ (letter K m * letter K n) • g j k m (f i j n x) =
      τ 1 • Pi.single (M:=X) i x k

omit [Fintype I] in
lemma map_single
    {X' : I → Type} [∀ i, AddCommMonoid (X' i)] [∀ i, Module ℚ_[p] (X' i)]
    (s : ∀ i, X i →ₗ[ℚ_[p]] X' i) (i k : I) (x : X i) :
    s k (Pi.single (M:=X) i x k) = Pi.single (M:=X') i (s i x) k := by
  by_cases h : k = i
  · subst k; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

omit [Fintype I] in
lemma Law.test {X' : I → Type} {Y' : J → Type}
    [∀ i, AddCommMonoid (X' i)] [∀ i, Module ℚ_[p] (X' i)]
    {f : Entries K X Y} {g : Entries K Y X}
    {f' : Entries K X' Y'} {g' : Entries K Y' X'}
    (s : ∀ i, X i →ₗ[ℚ_[p]] X' i) (t : ∀ j, Y j → Y' j)
    (hf : ∀ i j m x, t j (f i j m x) = f' i j m (s i x))
    (hg : ∀ j k m y, s k (g j k m y) = g' j k m (t j y))
    (hs : ∀ i, Function.Injective (s i)) (l : Law f' g') :
    Law f g := by
  intro τ i k x
  apply hs
  simp only [map_sum,map_smul,hg,hf]
  rw [l,map_single]

variable {X' : I → Type} {Y' : J → Type}
    [∀ i, AddCommMonoid (X' i)] [∀ i, Module ℚ_[p] (X' i)]
    [∀ i, Module R (X' i)] [∀ i, IsScalarTower ℚ_[p] R (X' i)]
    [∀ j, AddCommMonoid (Y' j)] [∀ j, Module R (Y' j)]

omit [Fintype I] in
lemma Law.step {f : Entries K X Y} {g : Entries K Y X}
    (l : Law f g)
    (f' : ∀ i j, X' i →ₗ[R] Y' j) (g' : ∀ j k, Y' j →ₗ[R] X' k)
    (s : ∀ i, X i →ₗ[ℚ_[p]] X' i) (t : ∀ j, Y j → Y' j)
    (hf : ∀ i j x, f' i j (s i x) = ∑ m, ρ (letter K m) • t j (f i j m x))
    (hg : ∀ j k y, g' j k (t j y) = ∑ m, ρ (letter K m) • s k (g j k m y))
    (i k) (x) :
    ∑ j, g' j k (f' i j (s i x)) = Pi.single (M:=X') i (s i x) k := by
  have h (j) : g' j k (f' i j (s i x)) =
      ∑ m, ∑ n, ρ (letter K m * letter K n) • s k (g j k m (f i j n x)) := by
    rw [hf,map_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul,hg,Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [map_mul,mul_smul,smul_comm]
  simp_rw [h]
  rw [← map_single]
  simpa [Fintype.sum_prod_type] using (shuffle ρ (s k)
    (a:=fun p : J × Slots K × Slots K => letter K p.2.1 * letter K p.2.2)
    (x:=fun p => g p.1 k p.2.1 (f i p.1 p.2.2 x))
    (b:=fun _ : Unit => 1)
    (y:=fun _ => Pi.single (M:=X) i x k)
    (fun τ => by simpa [Fintype.sum_prod_type] using l τ i k x))

end Law

section

variable {X : I → Type} {Y : J → Type}
  [∀ i, AddCommMonoid (X i)] [∀ i, Module R (X i)]
  [∀ j, AddCommMonoid (Y j)] [∀ j, Module R (Y j)]

/-- Apply a block matrix. -/
def roll (f : ∀ i j, X i →ₗ[R] Y j) : (∀ i, X i) →ₗ[R] (∀ j, Y j) where
  toFun x j := ∑ i, f i j (x i)
  map_add' x y := by ext; simp [Finset.sum_add_distrib]
  map_smul' a x := by ext; simp [Finset.smul_sum]

omit [Fintype J] in
lemma roll_apply (f : ∀ i j, X i →ₗ[R] Y j) (x) (j) :
    roll f x j = ∑ i, f i j (x i) := rfl

omit [Algebra ℚ_[p] R] in
lemma unroll [DecidableEq I]
    (f : ∀ i j, X i →ₗ[R] Y j) (g : ∀ j k, Y j →ₗ[R] X k)
    (h : ∀ i k x, ∑ j, g j k (f i j x) = Pi.single (M:=X) i x k) :
    Function.LeftInverse (roll g) (roll f) := by
  intro x
  funext k
  simp_rw [roll_apply,map_sum]
  rw [Finset.sum_comm]
  simp_rw [h]
  rw [Finset.sum_eq_single k (fun i _ h => Pi.single_eq_of_ne h.symm ..)
    (by simp), Pi.single_eq_same]

end

lemma Law.tensor
    [DecidableEq I]
    {X : I → Type} {Y : J → Type}
    [∀ i, AddCommMonoid (X i)] [∀ i, Module ℚ_[p] (X i)]
    [∀ j, AddCommMonoid (Y j)] [∀ j, Module ℚ_[p] (Y j)]
    {f : Entries K X Y} {g : Entries K Y X}
    (l : Law f g)
    (f' : ∀ i j, R ⊗[ℚ_[p]] X i →ₗ[R] R ⊗[ℚ_[p]] Y j)
    (g' : ∀ j k, R ⊗[ℚ_[p]] Y j →ₗ[R] R ⊗[ℚ_[p]] X k)
    (hf : ∀ i j r x, f' i j (r ⊗ₜ x) = ∑ m, ρ (letter K m) • (r ⊗ₜ f i j m x))
    (hg : ∀ j k r y, g' j k (r ⊗ₜ y) = ∑ m, ρ (letter K m) • (r ⊗ₜ g j k m y)) :
    Function.LeftInverse (roll g') (roll f') := by
  refine unroll _ _ fun i k x => ?_
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ a b =>
    simp only [map_add, Finset.sum_add_distrib,a,b, Pi.single_add,Pi.add_apply]
  | tmul r x =>
    exact l.step ρ f' g' (fun _ => TensorProduct.mk ℚ_[p] R _ r) (fun _ y => r ⊗ₜ y)
      (fun i j => hf i j _) (fun j k => hg j k _) i k x

lemma Law.cloud
    {S : Type} [NormedCommRing S] [NormedAlgebra ℚ_[p] S]
  [IsUltrametricDist S] (ρ : K →ₐ[ℚ_[p]] S)
    [DecidableEq I]
    {X : I → Type} {Y : J → Type}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℚ_[p] (X i)]
    [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℚ_[p] (Y j)]
    {f : Entries K X Y} {g : Entries K Y X}
    (l : Law f g)
    (f' : ∀ i j, Box S (X i) →L[S] Box S (Y j))
    (g' : ∀ j k, Box S (Y j) →L[S] Box S (X k))
    (hf : ∀ i j r x, f' i j (Box.tmul r x) = ∑ m, ρ (letter K m) • Box.tmul r (f i j m x))
    (hg : ∀ j k r y, g' j k (Box.tmul r y) = ∑ m, ρ (letter K m) • Box.tmul r (g j k m y)) :
    Function.LeftInverse (roll fun j k => (g' j k).toLinearMap)
      (roll fun i j => (f' i j).toLinearMap) := by
  refine unroll _ _ fun i k x => ?_
  change ∑ j, g' j k (f' i j x) = _
  induction x using Box.induction with
  | closed =>
    exact isClosed_eq (by fun_prop)
      ((continuous_apply k).comp (continuous_single (A:=fun i => Box S (X i)) i))
  | add _ _ a b => simp only [map_add, Finset.sum_add_distrib,a,b, Pi.single_add,Pi.add_apply]
  | tmul r x =>
    exact l.step ρ (fun i j => f' i j) (fun j k => g' j k)
      (fun _ => (Box.mkL p r).toLinearMap) (fun _ => Box.tmul r)
      (fun i j => hf i j _) (fun j k => hg j k _) i k x

end Gear
end BSD.P6.LocalEps

namespace BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Module
open scoped TensorProduct

namespace Gear

open Filter Box
open scoped Topology

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R]
  {K : Base p} (ρ : K →ₐ[ℚ_[p]] R)

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace ℚ_[p] X] [NormedSpace ℚ_[p] Y]

def winglet (f : Slots K → (X →L[ℚ_[p]] Y)) :
    Box R X →L[R] Box R Y :=
  ∑ m, ρ (letter K m) • right p R (f m)

lemma winglet_tmul (f : Slots K → (X →L[ℚ_[p]] Y)) (r x) :
    winglet ρ f (tmul r x) = ∑ m, ρ (letter K m) • tmul r (f m x) := by
  simp [winglet, right_tmul]

lemma winglet_drift (f : Slots K → (X →L[ℚ_[p]] Y)) (s : X →L[ℚ_[p]] X)
    (t : Y →L[ℚ_[p]] Y) (h : ∀ m x, f m (s x) = t (f m x)) (v : R) (z) :
    winglet ρ f (drift v s z) = drift v t (winglet ρ f z) := by
  simp only [winglet, sum_apply, smul_apply,
    map_sum, map_smul]
  exact Finset.sum_congr rfl fun m _ => congrArg (_ • ·) (Drift.map _ (h m) _)

end

variable {I J : Type} [Fintype I] [Fintype J]
    {X : I → Type} {Y : J → Type}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℚ_[p] (X i)]
    [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℚ_[p] (Y j)]
    (f : ∀ i j, Slots K → (X i →L[ℚ_[p]] Y j))
    (g : ∀ j i, Slots K → (Y j →L[ℚ_[p]] X i))

def spool := roll fun i j => (winglet ρ (f i j)).toLinearMap

omit [Fintype J] in
lemma spool_apply (x j) : spool ρ f x j = ∑ i, winglet ρ (f i j) (x i) := rfl

omit [Fintype J] in
lemma spool_drift (s : ∀ i, X i →L[ℚ_[p]] X i) (t : ∀ j, Y j →L[ℚ_[p]] Y j)
    (h : ∀ i j m x, f i j m (s i x) = t j (f i j m x)) (v : R) (x j) :
    spool ρ f (fun i => drift v (s i) (x i)) j = drift v (t j) (spool ρ f x j) := by
  rw [spool_apply,spool_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ => winglet_drift _ _ _ _ (h i j) _ _

variable [DecidableEq I]
    (l : Law (fun i j m => f i j m) (fun j i m => g j i m))

include l
lemma unspool : Function.LeftInverse (spool ρ g) (spool ρ f) :=
  l.cloud ρ _ _ (fun _ _ => winglet_tmul _ _) (fun _ _ => winglet_tmul _ _)

omit [Fintype I]

private lemma reconstruct (i) :
    ∃ a : Slots K → Slots K → ℚ_[p], ∀ x : X i,
      ∑ j, ∑ m, ∑ n, a m n • g j i m (f i j n x) = x := by
  obtain ⟨τ,h⟩ := (Algebra.linearMap ℚ_[p] K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ_[p] K).injective)
  have e := DFunLike.congr_fun h 1
  change τ (algebraMap _ _ 1) = 1 at e
  rw [map_one] at e
  exact ⟨_,fun x => (l τ i i x).trans (by rw [e,Pi.single_eq_same,one_smul])⟩

lemma spindle_complete [∀ j, CompleteSpace (Y j)] (i) : CompleteSpace (X i) := by
  constructor
  intro v cv
  obtain ⟨a,h⟩ := reconstruct f g l i
  have one (j n) : ∃ y, Tendsto (f i j n) v (𝓝 y) :=
    CompleteSpace.complete (cv.map (f i j n).uniformContinuous)
  choose y hy using one
  refine ⟨∑ j, ∑ m, ∑ n, a m n • g j i m (y j n), ?_⟩
  have t : Tendsto (fun x => ∑ j, ∑ m, ∑ n, a m n • g j i m (f i j n x)) v
      (𝓝 (∑ j, ∑ m, ∑ n, a m n • g j i m (y j n))) :=
    tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun m _ => tendsto_finsetSum _ fun n _ =>
      (((g j i m).continuous.tendsto _).comp (hy j n)).const_smul _
  simp only [h] at t
  exact tendsto_id'.mp t

lemma spindle_continuous {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℚ_[p] Z]
    {i} (u : X i →ₗ[ℚ_[p]] Z) (h : ∀ j m, Continuous (fun y => u (g j i m y))) :
    Continuous u := by
  obtain ⟨a,e⟩ := reconstruct f g l i
  have b : Continuous (fun x => ∑ j, ∑ m, ∑ n, a m n • u (g j i m (f i j n x))) :=
    continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun n _ =>
      continuous_const.smul ((h j m).comp (f i j n).continuous)
  simp only [← map_smul u, ← map_sum u,e] at b
  exact b

end Gear
end BSD.P6.LocalEps

end OAI.NumberTheory.BirchSwinnertonDyer
