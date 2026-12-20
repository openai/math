module

import Mathlib.Data.Int.Interval
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.DaggerBox
public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Scaling.Operators

/-!
# Extending monomial operators on the projective ambient space

Adapted from OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Scaling.Operators. To get *absolute*
growth we control not just monomial size but also the degree in a finite
set of coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.ChartGAGA

open Scaling

variable {p : ℕ} {k : Kit} {s t u v : Face k.ι}

open Kit DaggerRing

inductive LowAbs (c : Set k.O) (n : ℕ) : k.R s → Prop
  | mono {x : k.M s} {a : k.O} :
    k.size x ≤ n → Deg ⊥ c n a → LowAbs c n (a • k.mono x)
  | add {x y} : LowAbs c n x → LowAbs c n y → LowAbs c n (x+y)

namespace LowAbs

variable {c c' : Set k.O} {m n : ℕ} {x y : k.R s}

lemma enlarge (h : LowAbs c m x) (e : c ⊆ c') (d : m ≤ n) : LowAbs c' n x := by
  induction h with
  | mono a b => exact .mono (a.trans d) ((b.subset e).mono d)
  | add => exact .add ‹_› ‹_›

lemma const {a : k.O} (h : Deg ⊥ c n a) : LowAbs c n (k.τ s a) := by
  simpa only [mono_zero,Algebra.smul_def,mul_one] using
    mono (s := s) (x := 0) (by change k.size 0 ≤ _; rw [k.size_zero]; omega) h

lemma zero : LowAbs c n (0 : k.R s) := (map_zero (k.τ s)) ▸ const .zero

lemma mul (a : LowAbs c m x) (b : LowAbs c n y) : LowAbs c (m+n) (x*y) := by
  induction a with
  | add => rw [add_mul]; exact .add ‹_› ‹_›
  | mono h d =>
    induction b with
    | add => rw [mul_add]; exact .add ‹_› ‹_›
    | mono g e =>
      rw [smul_mul_smul_comm, ← mono_add]
      exact .mono ((k.size_add ..).trans (Nat.add_le_add h g)) (d.mul e)

lemma of_deg {w : Set (k.R s)} (l : ∀ x ∈ w, LowAbs c m x)
    (h : Deg ⊥ w n x) : LowAbs c (m*n) x := by
  induction h with
  | const a =>
    obtain ⟨_,hr,rfl⟩ := (show (⊥ : Subring (k.R s)) ≤ (⊥ : Subring k.O).map (k.τ s)
      from bot_le) a
    exact const (.const hr)
  | add => exact .add ‹_› ‹_›
  | step a _ b => rw [Nat.mul_succ,add_comm]; exact (l _ a).mul b

lemma all (x : k.R s) : ∃ (c : Set k.O), c.Finite ∧ ∃ n, LowAbs c n x := by
  induction x using AddMonoidAlgebra.induction_on with
  | of x =>
    refine ⟨_,Set.finite_empty,k.size x,?_⟩
    change LowAbs _ _ (k.mono x)
    simpa only [one_smul] using mono (x := x) (c := ∅) le_rfl .one
  | smul r _ h =>
    obtain ⟨c,f,n,l⟩ := h
    rw [Algebra.smul_def]
    exact ⟨_,f.insert r,1+n,(const (.var (by simp))).mul (l.enlarge (by simp) le_rfl)⟩
  | add _ _ a b =>
    obtain ⟨c,f,m,l⟩ := a
    obtain ⟨d,g,n,r⟩ := b
    exact ⟨_,f.union g,max m n,.add (l.enlarge (by simp) (le_max_left ..))
      (r.enlarge (by simp) (le_max_right ..))⟩

lemma of_growth {x : ℕ → k.R s} (g : Growth ⊥ x) :
    ∃ c : Set k.O, c.Finite ∧ ∃ m, ∀ i, LowAbs c (m*(i+1)) (x i) := by
  obtain ⟨w,fin,h⟩ := g
  choose c f n l using (all (s := s))
  obtain ⟨m,a⟩ := (fin.image n).exists_le
  exact ⟨_,fin.biUnion (fun _ _ => f _), m, fun i =>
    of_deg (fun y hy => (l y).enlarge (Set.subset_biUnion_of_mem hy) (a _ ⟨y,hy,rfl⟩)) (h i)⟩

lemma mono_deg (x : k.M s) :
    Deg ⊥ (k.mono '' {x : k.M s | k.Atom x}) (k.size x) (k.mono x) := by
  -- absolute variant of Kit.mono_deg
  induction x using k.atom_induction with
  | zero => rw [mono_zero]; exact .one
  | atom x a => exact Deg.mono (Deg.var ⟨x,a,rfl⟩) (k.size_pos x a.1)
  | add x y e p q =>
    rw [mono_add,show k.size (x+y).val = _ from e]
    exact p.mul q

lemma deg (l : LowAbs c n x) :
    Deg ⊥ (k.τ s '' c ∪ k.mono '' {x : k.M s | k.Atom x}) (n+n) x := by
  induction l with
  | add => exact .add ‹_› ‹_›
  | mono h d =>
    rw [Algebra.smul_def]
    apply Deg.mul
    · exact d.map _ bot_le fun _ ha => Or.inl ⟨_,ha,rfl⟩
    · exact ((mono_deg _).mono h).subset Set.subset_union_right

lemma growth {x : ℕ → k.R s} (fin : c.Finite)
    (m : ℕ) (h : ∀ i, LowAbs c (m*(i+1)) (x i)) : Growth ⊥ x :=
  Growth.of_deg ((fin.image _).union (k.finite_atom.image _)) (m+m)
    (fun i => by rw [add_mul]; exact (h i).deg)

lemma cut {o} (l : LowAbs c m x) (d : k.Path n o s t) : LowAbs c (m+n) (d.cut 1 x) := by
  induction l with
  | add => rw [map_add]; exact .add ‹_› ‹_›
  | @mono x a h g =>
    rw [map_smul]
    by_cases e : k.part (k.label n x) = o
    · obtain ⟨y,z⟩ := d.finds x e
      rw [d.yes 1 e z, one_pow, one_smul]
      refine .mono ((k.size_label n y).2.trans ?_) (g.mono (by omega))
      rw [z]; exact Nat.add_le_add_right ((k.size_label n x).1.trans h) n
    · rw [d.no 1 e, smul_zero]
      exact .zero

end LowAbs

lemma extendCut (p : ℕ) {n o} (d : k.Path n o s t) :
    ∃ g : W p s →+ W p t, ∀ x, g (DaggerRing.unit p _ x) = DaggerRing.unit p _ (d.cut 1 x) := by
  refine Weak.exists_mapAdd p (d.cut 1).toAddMonoidHom (fun x h => ?_)
  obtain ⟨c,f,m,l⟩ := LowAbs.of_growth h
  exact LowAbs.growth f (m+n) (fun i =>
    ((l i).cut d).enlarge le_rfl (by rw [add_mul,Nat.mul_succ n]; omega))

/-! Coefficient extraction. -/

def coeff (x : k.M s) : k.R s →ₗ[k.O] k.O :=
  (Finsupp.lapply x).comp (AddMonoidAlgebra.coeffLinearEquiv k.O).toLinearMap

lemma coeff_mono (x y : k.M s) : coeff x (k.mono y) = if y = x then 1 else 0 :=
  Finsupp.single_apply

lemma LowAbs.coeff_deg {c : Set k.O} {n : ℕ} {x : k.R s} (l : LowAbs c n x)
    (y : k.M s) : Deg ⊥ c n (coeff y x) := by
  induction l with
  | add => rw [map_add]; exact .add ‹_› ‹_›
  | mono _ d =>
    rw [map_smul,coeff_mono]
    split
    · rw [smul_eq_mul,mul_one]; exact d
    · rw [smul_zero]; exact .zero

lemma extendCoeff (h : WC p k.O) (y : k.M s) :
    ∃ g : W p s →+ k.O, ∀ x, g (DaggerRing.unit p _ x) = coeff y x := by
  have := h.hausdorff
  refine Weak.exists_add_extension (coeff y).toAddMonoidHom (fun x f => h.exists_sum ?_)
  obtain ⟨c,fin,m,l⟩ := LowAbs.of_growth f
  exact Growth.of_deg fin m (fun i => (l i).coeff_deg y)

lemma unit_inj (h : WC p k.O) (s : Face k.ι) :
    Function.Injective (DaggerRing.unit p (k.R s)) := by
  intro a b e
  apply AddMonoidAlgebra.ext
  ext y
  obtain ⟨g,r⟩ := extendCoeff h y
  exact ((r a).symm.trans (congrArg g e)).trans (r b)

/-! Reversing an operator of finite rank. -/

lemma finite_none [IsEmpty k.ν] (n : ℕ) :
    Set.Finite {x : k.M s | k.part (k.label n x) = none} := by
  refine ((Set.Finite.pi' (fun _ : k.Var => Set.finite_Icc (-(n:ℤ)) 0)).preimage
    (k.label_inj n).injOn).subset ?_
  intro x (h : k.part (k.label n x) = none)
  have z : ∀ i, k.label n x (.inl i) < 0 := by simpa [part] using h
  rintro (i|j)
  · refine ⟨?_, (z i).le⟩
    have e := k.label_degree n x
    simp [deg,w] at e
    conv_lhs => rw [← e]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact add_le_of_nonpos_right (Finset.sum_nonpos fun _ _ => (z _).le)
  · exact isEmptyElim j

lemma reverseCut [IsEmpty k.ν] (h : WC p k.O) (n : ℕ) (s : Face k.ι) :
    ∃ g : W p s →+ k.R s, ∀ x, g (DaggerRing.unit p _ x) =
      (Path.stay n none s).cut 1 x := by
  choose f hf using extendCoeff (s := s) h
  let a := (finite_none (s := s) n).toFinset
  refine ⟨∑ y ∈ a, (LinearMap.toSpanSingleton _ _ (k.mono y)).toAddMonoidHom.comp (f y),
    fun x => ?_⟩
  rw [AddMonoidHom.finsetSum_apply]
  change ∑ y ∈ a, f y _ • k.mono y = _
  simp_rw [hf]
  induction x using AddMonoidAlgebra.induction_on with
  | add _ _ l r => simp only [map_add,add_smul,Finset.sum_add_distrib,l,r]
  | smul _ _ ih =>
    simp only [map_smul,smul_eq_mul,mul_smul,← Finset.smul_sum,ih]
  | of x =>
    change ∑ y ∈ a, coeff y (k.mono x) • k.mono y =
      (Path.stay n none s).cut 1 (k.mono x)
    simp only [coeff_mono,ite_smul,zero_smul,one_smul,Finset.sum_ite_eq,
      a,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
    split
    · next e => rw [(Path.stay ..).yes 1 e rfl,one_pow,one_smul]
    · next e => rw [(Path.stay ..).no 1 e]

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.ChartGAGA
