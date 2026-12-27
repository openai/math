module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft.Bend

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft

open _root_.CategoryTheory CategoryTheory Log

variable {C : Context} {I : Type} {b : Budget I} {s t : I → Set ℝ}
variable {U : Nat.Primes → Type}
  [∀ p, AddCommGroup (U p)] [∀ p : Nat.Primes, Module ℚ_[p] (U p)]
variable {d : Nat.Primes → Log.Shape} (e : ∀ p, Module.Basis (d p) ℚ_[p] (U p))
variable {X Y : I → Raw C.R.W.AQ}

abbrev Tuned (C : Context) (U : Nat.Primes → Type)
    [∀ p, AddCommGroup (U p)] [∀ p : Nat.Primes, Module ℚ_[p] (U p)]
    (s : I → Set ℝ) (X : I → Raw C.R.W.AQ) :=
  Pitch C U s (Ground C) X

lemma over_finite {a : ∀ i, X i ⟶ Y i} (g : Sight C b s a) (i p) :
    ((a i).toFinite p).over (Plus C p (s i)) :=
  fun y x => C.R.le_paletteFPlus_live p _ ((C.R.af_mem_paletteF p _).mpr (g.over i y x))

section
variable (A : Tuned C U s X) {a : ∀ i, X i ⟶ Y i}

abbrev above (g : Sight C b s a) : Profile C d s where
  slot i := (Y i).shape
  vec i y p k := ((A.cols i p).col (e p k) ≫ (a i).toFinite p).matrix y ()
  over i _ p _ := ((A.over i p).col _).comp (over_finite g i p) _ _


lemma Laced.above_left {B : Profile C d t} (h : Laced b (A.high e) B) (g : Sight C b s a) :
    Laced b (above e A g) B := by
  intro _ r y z
  let r' (j : Σ j, (X (r j)).shape) := r j.1
  let F (j) (x : (X (r j)).shape) p :=
    ((a (r j)).toFinite p).matrix (y j) x *
    (∑ k, (A.high e).vec (r j) (x, ()) p k * B.vec (r j) (z j) p k)
  refine (Drops.sum (s := fun j => s (r j) ∪ t (r j)) (g.good.col.comp r) F
    (((sight_drops (g.reindex r') (fun j => y j.1) (·.2)).mono
      (fun _ => Set.subset_union_left)).mul
        (h r' (fun j => (j.2, ())) (fun j => z j.1)))).congr fun j p => ?_
  unfold F
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  rfl

end

section
variable (A : Tuned C U s X) {a : ∀ i, Y i ⟶ X i}

abbrev below (g : Sight C b s a) : Profile C d s where
  slot i := (Y i).shape
  vec i y p k := ((a i).toFinite p ≫ (A.cols i p).row ((e p).coord k)).matrix () y
  over i _ p _ := (over_finite g i p).comp ((A.over i p).row _) _ _

lemma Laced.below_right {B : Profile C d t} (h : Laced b B (A.low e)) (g : Sight C b s a) :
    Laced b B (below e A g) := by
  intro _ r z y
  let r' (j : Σ j, (X (r j)).shape) := r j.1
  let F (j) (x : (X (r j)).shape) p :=
    (∑ k, B.vec (r j) (z j) p k * (A.low e).vec (r j) ((), x) p k) *
    ((a (r j)).toFinite p).matrix x (y j)
  refine (Drops.sum (s := fun j => t (r j) ∪ s (r j)) (g.good.row.comp r) F
    ((h r' (fun j => z j.1) (fun j => ((), j.2))).mul
      ((sight_drops (g.reindex r') (·.2) (fun j => y j.1)).mono
      (fun _ => Set.subset_union_right)))).congr fun j p => ?_
  unfold F
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rfl

end

open Module

section
variable {K D₀ D₁ R : Type*} [Field K] [AddCommGroup D₀] [AddCommGroup D₁]
  [Module K D₀] [Module K D₁] [Ring R] [Algebra K R]

lemma coend {m n : Type*} [Fintype m] [Fintype n]
    (b : Module.Basis m K D₀) (c : Module.Basis n K D₁)
    (f : D₀ →ₗ[K] D₁) (F : D₁ →ₗ[K] R) (G : Dual K D₀ →ₗ[K] R) :
    ∑ i, F (f (b i)) * G (b.coord i) = ∑ j, F (c j) * G (f.dualMap (c.coord j)) := by
  classical
  have h j : ∑ i, (c.repr (f (b i))) j • b.coord i = f.dualMap (c.coord j) := by
    apply b.ext
    intro i
    simp [Finsupp.single_apply]
  simp_rw [← h, map_sum, map_smul, Finset.mul_sum, mul_smul_comm, ← smul_mul_assoc]
  symm
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← map_smul, ← map_sum, c.sum_repr]


variable {S X₀ X₁ Y₀ Y₁ : Raw R}

def peek (x : X₁.shape) (y : X₀.shape) : (X₀ ⟶ X₁) →ₗ[K] R where
  toFun f := f.matrix x y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable (b : Module.Basis m K D₀) (c : Module.Basis n K D₁)
variable (P : Columns K D₀ S X₀) (P' : Columns K D₁ S X₁)
variable (Q : Columns K (Dual K D₀) S Y₀) (Q' : Columns K (Dual K D₁) S Y₁)

variable (f : D₀ →ₗ[K] D₁) (p : X₀ ⟶ X₁) (q : Y₁ ⟶ Y₀)
variable (a : ∀ v, P.col v ≫ p = P'.col (f v))
variable (h : ∀ l, Q'.col l ≫ q = Q.col (f.dualMap l))

include a h

lemma capDown (r : X₁ ⟶ X₀) (hr : r ≫ p = 𝟙 _) (s : S.shape) (x y) :
    ∑ i, (q ≫ Q.row (b.dualBasis.coord i)).matrix s y *
      (r ≫ P.row (b.coord i)).matrix s x =
    ∑ j, (Q'.row (c.dualBasis.coord j)).matrix s y * (P'.row (c.coord j)).matrix s x := by
  have eq v : q ≫ Q.row (Dual.eval K _ v) = Q'.row (Dual.eval K _ (f v)) := by
    apply Q'.col_ext
    intro l
    rw [← Category.assoc, h, Q.col_row, Q'.col_row]
    rfl
  have er l : p ≫ P'.row l = P.row (f.dualMap l) := by
    apply P.col_ext
    intro v
    rw [← Category.assoc, a, P'.col_row, P.col_row]
    rfl
  have er' l : r ≫ P.row (f.dualMap l) = P'.row l := by
    rw [← er, ← Category.assoc,hr,Category.id_comp]
  simp_rw [coordDual, eq, ← er']
  exact coend b c f ((peek s y) ∘ₗ Q'.rowLinear ∘ₗ Dual.eval K D₁)
    ((peek s x) ∘ₗ Linear.leftComp K _ r ∘ₗ P.rowLinear)

lemma cupDown (r : Y₀ ⟶ Y₁) (hr : q ≫ r = 𝟙 _) (s : S.shape) (x y) :
    ∑ i, (P.col (b i) ≫ p).matrix x s * (Q.col (b.dualBasis i) ≫ r).matrix y s =
    ∑ j, (P'.col (c j)).matrix x s * (Q'.col (c.dualBasis j)).matrix y s := by
  have er l : Q.col (f.dualMap l) ≫ r = Q'.col l := by rw [← h,Category.assoc,hr,Category.comp_id]
  simp_rw [a,Module.Basis.coe_dualBasis, ← er]
  exact coend b c f ((peek x s) ∘ₗ P'.colLinear)
    ((peek y s) ∘ₗ Linear.rightComp K _ r ∘ₗ Q.colLinear)

end

section
variable {K R D : Type*} [Field K] [Ring R] [Algebra K R]
  [AddCommGroup D] [Module K D]
  {S X Y : Raw R} {n : Type*} [Fintype n] [DecidableEq n]

lemma cap_eval (h : Knot.Simple S) (s : S.shape)
    (P : Columns K D S X) (Q : Columns K (Dual K D) S Y)
    (b : Module.Basis n K D) (l : Dual K D) :
    (Matrix.of fun x y => ∑ i, (P.row (b.coord i)).matrix s x *
      (Q.row (b.dualBasis.coord i)).matrix s y) * (Q.col l).matrix =
    (P.row l).matrix.transpose := by
  ext x t
  rw [Matrix.mul_apply]
  simp_rw [Matrix.of_apply,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  have e (r) :
      (Q.col l ≫ Q.row r).matrix s t = r l • (1 : R) := by
    rw [Q.col_row, ← h.one s t]
    rfl
  simp_rw [← Finset.mul_sum]
  change ∑ i, _ * (Q.col l ≫ Q.row (b.dualBasis.coord i)).matrix s t =
      (P.row l).matrix t x
  simp_rw [e,mul_smul_comm,mul_one]
  let := h.unique.some
  rw [Subsingleton.elim t s]
  let F := (peek s x) ∘ₗ P.rowLinear
  change ∑ i, _ • F (b.coord i) = F l
  simp_rw [← map_smul, ← map_sum]
  exact congrArg F (by simpa only [Module.Basis.coord_apply, Module.Basis.coe_dualBasis] using b.dualBasis.sum_repr l)

end


abbrev Covecs (U : Nat.Primes → Type)
    [∀ p, AddCommGroup (U p)] [∀ p : Nat.Primes, Module ℚ_[p] (U p)]
    (p : Nat.Primes) := Dual ℚ_[p] (U p)

abbrev Knotted (b : Budget I) (P : Tuned C U s X) (Q : Tuned C (Covecs U) t Y) : Prop :=
  Laced b (Q.low (fun p => (e p).dualBasis)) (P.low e) ∧
  Laced b (P.high e) (Q.high (fun p => (e p).dualBasis))

variable {U' : Nat.Primes → Type}
  [∀ p, AddCommGroup (U' p)] [∀ p : Nat.Primes, Module ℚ_[p] (U' p)]
variable {d' : Nat.Primes → Log.Shape} (g : ∀ p, Module.Basis (d' p) ℚ_[p] (U' p))
variable {X' Y' : I → Raw C.R.W.AQ}

lemma descend
    {P : Tuned C U s X} {Q : Tuned C (Covecs U) t Y}
    {P' : Tuned C U' s X'} {Q' : Tuned C (Covecs U') t Y'}
    (h : Knotted e b P Q) (hd : ∀ i, Disjoint (s i) (t i))
    (f : ∀ p : Nat.Primes, U p →ₗ[ℚ_[p]] U' p)
    {p : ∀ i, X i ⟶ X' i} {q : ∀ i, Y' i ⟶ Y i}
    {r : ∀ i, X' i ⟶ X i} {u : ∀ i, Y i ⟶ Y' i}
    (hp : Sight C b s p) (hq : Sight C b t q)
    (hr : Sight C b s r) (hu : Sight C b t u)
    (col : ∀ i k v, (P.cols i k).col v ≫ (p i).toFinite k =
      (P'.cols i k).col (f k v))
    (co : ∀ i k l, (Q'.cols i k).col l ≫ (q i).toFinite k =
      (Q.cols i k).col ((f k).dualMap l))
    (split : ∀ i k, (r i).toFinite k ≫ (p i).toFinite k = 𝟙 _)
    (spl' : ∀ i k, (q i).toFinite k ≫ (u i).toFinite k = 𝟙 _) :
    Knotted g b P' Q' := by
  have hd' i := (hd i).symm
  constructor
  · intro _ z y x
    have a : Laced b _ _ := Laced.below_right _ _ h.1 hr
    have c : Laced b _ _ := Laced.below_right _ _ (Laced.symm a hd') hq
    refine ((Laced.symm c hd) z (fun j => (y j).2) (fun j => (x j).2)).congr fun j k => ?_
    exact capDown (e k) (g k) _ _ _ _ _ _ _ (col (z j) k) (co (z j) k) _
      (split (z j) k) () (x j).2 (y j).2
  · intro _ z x y
    have a : Laced b _ _ := Laced.above_left _ _ h.2 hp
    have c : Laced b _ _ := Laced.above_left _ _ (Laced.symm a hd) hu
    refine ((Laced.symm c hd') z (fun j => (x j).1) (fun j => (y j).1)).congr fun j k => ?_
    exact cupDown (e k) (g k) _ _ _ _ _ _ _ (col (z j) k) (co (z j) k) _
      (spl' (z j) k) () (x j).1 (y j).1


lemma capStone
    {P : Tuned C U s X} {Q : Tuned C (Covecs U) t Y}
    (h : Knotted e b P Q) (hd : ∀ i, Disjoint (s i) (t i))
    (fx : b.Fits fun i => (X i).shape) (fy : b.Fits fun i => (Y i).shape) :
    ∃ E : ∀ i, Matrix (X i).shape (Y i).shape C.R.W.AQ,
      C.R.W.plotAQ.Good b E ∧
      (∀ i x y, E i x y ∈ C.R.paletteAQ.live (s i ∪ t i)) ∧
      ∀ i p l, (E i).map (C.R.af p) * ((Q.cols i p).col l).matrix =
        ((P.cols i p).row l).matrix.transpose := by
  let A i p := Matrix.of fun x y =>
    ∑ k, ((P.cols i p).row ((e p).coord k)).matrix () x *
      ((Q.cols i p).row ((e p).dualBasis.coord k)).matrix () y
  obtain ⟨E,u,v,w⟩ := matrix_drops (s := fun i => s i ∪ t i) fx fy A fun z x y =>
    Laced.symm h.1 (fun i => (hd i).symm) z (fun j => ((),x j)) (fun j => ((),y j))
  exact ⟨E,u,v,fun i p l => by
    rw [w]; exact cap_eval (Pool.simple_unit_finite C p) () _ _ (e p) l⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft
