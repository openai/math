module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Mono
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Blades in finite dimension

For a real basis, real-dual complexified covectors and associated
monomial basis (coordinates given by evaluation).
Dimensional bounds and top degree.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Blade

open Module

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

section RealDual

variable {ι : Type*} [Finite ι] (b : Basis ι ℝ E)

/-- Real-dual complexified covector basis. -/
def realDual : Basis ι ℂ (Cov E) := Basis.ofEquivFun (b.constr ℂ).symm

@[simp] lemma realDual_repr (l : Cov E) (i) : (realDual b).repr l i = l (b i) := by rfl

@[simp] lemma realDual_basis [DecidableEq ι] (i j) :
    realDual b i (b j) = if i = j then 1 else 0 := by
  rw [← realDual_repr,Basis.repr_self,Finsupp.single_apply]

lemma realDual_apply (i) (x : E) : realDual b i x = (b.repr x i : ℝ) := by
  classical
  suffices realDual b i = Complex.ofRealAm.toLinearMap.comp (b.coord i) from
    DFunLike.congr_fun this x
  apply b.ext
  simp [Finsupp.single_apply,eq_comm,apply_ite Complex.ofReal]

@[simp] lemma barCov_realDual (i) : barCov (realDual b i) = realDual b i := by
  ext
  simp [realDual_apply]

variable [LinearOrder ι]

/-- Canonical coordinate blades for a real basis. -/
def realBasis : Basis (Finset ι) ℂ (Blade E) := basis (realDual b)

lemma realBasis_eq : realBasis b = basis (realDual b) := by rfl

lemma realBasis_apply (s) : realBasis b s = mono (realDual b) s := basis_apply _ _

/-- Components are evaluations on the ordered subframe. -/
lemma realBasis_coord (s) : (realBasis b).coord s = eval ((s.sort (· ≤ ·)).map b) := by
  rw [eval_eq,List.map_map,realBasis_eq,basis_coord _ (vec ∘ b)]
  simp [eq_comm]

lemma realBasis_repr (a) (s) : (realBasis b).repr a s = eval ((s.sort (· ≤ ·)).map b) a :=
  DFunLike.congr_fun (realBasis_coord b s) a

lemma deg_realBasis (s : Finset ι) : Deg s.card (realBasis b s) := by
  rw [realBasis_apply]
  exact deg_mono _ _

@[simp] lemma bar_realBasis (s) : bar (realBasis b s) = realBasis b s := by
  simp [realBasis_apply,bar_mono]

end RealDual

variable [FiniteDimensional ℝ E]

lemma finrank_cov : finrank ℂ (Cov E) = finrank ℝ E := by
  rw [finrank_eq_card_basis (realDual (finBasis ℝ E)), Fintype.card_fin]

lemma finrank_blade : finrank ℂ (Blade E) = 2 ^ finrank ℝ E := by
  rw [finrank_eq_card_basis (realBasis (finBasis ℝ E)), Fintype.card_finset, Fintype.card_fin]

instance : FiniteDimensional ℂ (Blade E) := .of_basis (realBasis (finBasis ℝ E))

instance : FiniteDimensional ℝ (Blade E) := .trans ℝ ℂ _

/-- Evaluations determine the blade. -/
lemma eval_ext {a b : Blade E} (h : ∀ vs, eval vs a = eval vs b) : a = b := by
  apply (realBasis (finBasis ℝ E)).repr.injective
  ext s : 1
  rw [realBasis_repr,realBasis_repr,h]

lemma alt_ext {a b : Blade E} (h : ∀ n v, alt n a v = alt n b v) : a = b := by
  apply eval_ext
  intro vs
  simpa [alt_apply] using h _ vs.get

instance (priority := 80) : FiniteDimensional ℂ (Cov E) :=
  .of_basis (realDual (finBasis ℝ E))

variable {n : ℕ} {i : ℤ} {a b : Blade E}

omit [FiniteDimensional ℝ E] in
lemma alt_part (i : ℤ) (a : Blade E) (v : Fin n → E) :
    alt n (part i a) v = if i = n then alt n a v else 0 := by
  rw [alt_apply,eval_part,alt_apply,List.length_ofFn]

lemma part_eq_iff :
    part n a = part n b ↔ ∀ v, alt n a v = alt n b v := by
  constructor
  · intro h v
    simpa only [alt_part, _root_.ite_eq_left] using congrArg (fun w => alt n w v) h
  · intro h
    apply alt_ext
    intro k v
    rw [alt_part,alt_part]
    split
    · obtain rfl : n = k := by omega
      exact h v
    · rfl

lemma part_eq_zero_iff :
    part n a = 0 ↔ ∀ v, alt n a v = 0 := by
  rw [← map_zero (part n),part_eq_iff]
  simp [alt_apply]

lemma part_eq_zero_of_lt (h : finrank ℝ E < i) (a : Blade E) : part i a = 0 := by
  lift i to ℕ using by omega
  rw [part_eq_zero_iff]
  intro v
  apply AlternatingMap.map_linearDependent
  intro g
  have := g.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

lemma total_bound {N : ℤ} (h : finrank ℝ E ≤ N) :
    (total (E := E)).Bound (Finset.Icc 0 N) := by
  intro i hi a
  rcases lt_or_ge i 0 with g|g
  · exact total.nonneg g a
  · rw [Finset.mem_Icc] at hi
    exact part_eq_zero_of_lt (by omega) _

lemma sum_part (a : Blade E) :
    ∑ i ∈ Finset.Icc 0 (finrank ℝ E : ℤ), part i a = a :=
  total.sum_part fun i hi => total_bound le_rfl i hi a

lemma pull_eq_zero_of_rank (f : E →ₗ[ℝ] F) (x : Blade F) (hx : Deg i x)
    (h : finrank ℝ (LinearMap.range f) < i) :
    pull f x = 0 := by
  let g := (LinearMap.range f).subtype
  have hg := deg_pull g hx
  rw [show f = g.comp f.rangeRestrict from rfl, ← pull_pull, ← hg.eq,
    part_eq_zero_of_lt h, map_zero]

lemma cut_ext (h : scalar a = scalar b) (hc : ∀ v, cut v a = cut v b) : a = b := by
  apply eval_ext
  rintro (_|⟨v,vs⟩)
  · simpa
  · simp [hc]

omit [FiniteDimensional ℝ E]

/-- Scalar expansion in real-dual coordinates. -/
lemma realDual_sum {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (l : Cov E) :
    ∑ i, l (b i) • realDual b i = l :=
  (realDual b).sum_repr l

/-- Euler degree-counting formula. -/
lemma sum_of_cut {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (ha : Deg i a) :
    ∑ j, of (realDual b j) * cut (b j) a = (i:ℂ) • a := by
  let e : Blade E →ₗ[ℂ] Blade E :=
    ∑ j, (LinearMap.mulLeft ℂ (of (realDual b j))).comp (cut (b j))
  have app (x) : e x = ∑ j, of (realDual b j) * cut (b j) x := by simp [e]
  rw [← app]
  refine deg_induction (fun i x => e x = (i:ℂ) • x) (by simp) (by simp [app])
    (fun _ _ _ _ _ p q => by rw [map_add,p,q,smul_add]) ?_ ha
  intro k l x _ p
  have aux (j) :
      of (realDual b j) * cut (b j) (of l * x) =
        of (l (b j) • realDual b j) * x + of l * (of (realDual b j) * cut (b j) x) := by
    rw [cut_of_mul,mul_sub,map_smul,mul_smul_comm,smul_mul_assoc,← mul_assoc _ (of l),
      of_swap _ l, neg_mul, mul_assoc, sub_neg_eq_add]
  rw [app]
  simp_rw [aux]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← map_sum,realDual_sum,
    ← Finset.mul_sum, ← app, p,mul_smul_comm]
  simp [add_smul]

section Top

variable (e : Basis (Fin n) ℝ E)

/-- Top-degree evaluation transforms by determinant. -/
lemma alt_basis_det (a : Blade E) (v : Fin n → E) :
    alt n a v = e.det v • alt n a e := by
  have h (f : ℂ →ₗ[ℝ] ℝ) : f (alt n a v) = f (e.det v • alt n a e) := by
    let g := f.compAlternatingMap (alt n a)
    have : g v = g e * e.det v :=
      DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det e g) v
    rw [map_smul,smul_eq_mul,mul_comm]
    exact this
  exact Complex.ext (h Complex.reLm) (h Complex.imLm)

lemma part_eq_iff_basis :
    part n a = part n b ↔ alt n a e = alt n b e := by
  let : FiniteDimensional ℝ E := .of_basis e
  rw [part_eq_iff]
  exact ⟨fun h => h _, fun h v => by rw [alt_basis_det e a v,alt_basis_det e b v,h]⟩

lemma alt_realDual : alt n (wedge n (realDual e)) e = 1 := by
  have h : (Matrix.of fun i j => realDual e i (e j)) = 1 := by
    ext i j; simp [Matrix.one_apply]
  rw [alt_wedge,h,Matrix.det_one]

lemma part_top (a : Blade E) :
    part n a = alt n a e • wedge n (realDual e) := by
  rw [← ((deg_wedge (realDual e)).smul (alt n a e)).eq,part_eq_iff_basis e]
  rw [alt_apply _ e,alt_apply (_ • _) e,map_smul,← alt_apply,← alt_apply,
      alt_realDual,smul_eq_mul,mul_one]

lemma alt_cut_top (v : E) (a : Blade E) :
    alt n (cut v a) e = 0 := by
  let : FiniteDimensional ℝ E := .of_basis e
  have h : part n (cut v a) = 0 := by
    have hb : finrank ℝ E < (n:ℤ)+1 := by simp [finrank_eq_card_basis e]
    simpa using (cut_part v ((n:ℤ)+1) a).symm.trans (by rw [part_eq_zero_of_lt hb,map_zero])
  exact part_eq_zero_iff.mp h _

/-- Wedge paired at top degree is nondegenerate. -/
lemma eq_zero_of_alt_mul (h : ∀ x, alt n (x * a) e = 0) : a = 0 := by
  let : FiniteDimensional ℝ E := .of_basis e
  apply eval_ext
  intro vs
  rw [map_zero]
  induction vs generalizing a with
  | nil =>
    rw [eval_nil]
    let u := wedge n (realDual e)
    have h0 : alt n (part n (u*a)) e = 0 := by rw [alt_part,_root_.ite_eq_left rfl,h]
    rw [(deg_wedge _).part_mul,sub_self,part_zero,mul_smul_comm,mul_one] at h0
    rwa [alt_apply,map_smul,← alt_apply,alt_realDual,smul_eq_mul,mul_one] at h0
  | cons v vs p =>
    rw [eval_cons]
    apply p
    intro x
    have ht := alt_cut_top e v (odd x * a)
    rw [cut_mul,odd_odd,alt_apply,map_add,← alt_apply,h,zero_add] at ht
    rwa [alt_apply]

end Top

section Product

variable {G : Type} [AddCommGroup G] [Module ℝ G]

/-- Pull two forms to a common space, evaluate their product on
vectors which fall into two blocks. -/
lemma eval_pull_mul (f : G →ₗ[ℝ] E) (g : G →ₗ[ℝ] F) (a b) {xs ys : List G}
    (hx : ∀ x ∈ xs, g x = 0) (hy : ∀ y ∈ ys, f y = 0) :
    eval (xs ++ ys) (pull f a * pull g b) = eval (xs.map f) a * eval (ys.map g) b := by
  induction xs generalizing a with
  | cons x xs p =>
    simp only [List.forall_mem_cons] at hx
    rw [List.cons_append,eval_cons,cut_mul,cut_pull,cut_pull,hx.1,map_zero,
      LinearMap.zero_apply,map_zero,mul_zero,add_zero,p _ hx.2,List.map_cons,eval_cons]
  | nil =>
    rw [List.nil_append,List.map_nil,eval_nil]
    clear hx
    induction ys generalizing a b with
    | nil => simp
    | cons y ys p =>
      simp only [List.forall_mem_cons] at hy
      rw [eval_cons,cut_mul,cut_pull,hy.1,map_zero,LinearMap.zero_apply,map_zero,
        zero_mul,zero_add,cut_pull,← pull_odd,p _ hy.2 _,scalar_odd,List.map_cons,eval_cons]

lemma eval_prod (xs : List E) (ys : List F) (a b) :
    eval (xs.map (·,0) ++ ys.map (0,·)) (pull (LinearMap.fst ℝ E F) a *
      pull (LinearMap.snd ℝ E F) b) = eval xs a * eval ys b := by
  rw [eval_pull_mul]
  · simp [Function.comp_def]
  · simp
  · simp

/-- Pull products span. -/
@[elab_as_elim]
lemma prod_induction {P : Blade (E × F) → Prop}
    (term : ∀ a b, P (pull (LinearMap.fst ℝ E F) a * pull (LinearMap.snd ℝ E F) b))
    (add : ∀ x y, P x → P y → P (x+y)) (x) : P x := by
  induction x using Blade.induction generalizing P with
  | scalar z => simpa using term (z • 1) 1
  | add _ _ p q => exact add _ _ (p term add) (q term add)
  | mul l x p =>
    refine p (P := fun y => P (of l * y)) ?_ ?_
    · intro a b
      let f := LinearMap.fst ℝ E F
      let g := LinearMap.snd ℝ E F
      let k := l.comp (LinearMap.inl ℝ E F)
      let m := l.comp (LinearMap.inr ℝ E F)
      have h : l = k.comp f + m.comp g := LinearMap.ext fun ⟨x,y⟩ => by
        change l (x,y) = l (x,0) + l (0,y)
        rw [← map_add]
        simp
      rw [h,map_add,add_mul]
      apply add
      · rw [← pull_of,← mul_assoc,← map_mul]; exact term _ _
      · rw [← mul_assoc,of_mul,← pull_of,← pull_odd,mul_assoc,← map_mul]
        exact term _ _
    · intro y z hy hz
      rw [mul_add]; exact add _ _ hy hz

end Product

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Blade
