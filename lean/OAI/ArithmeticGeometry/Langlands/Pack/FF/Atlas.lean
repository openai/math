module

public import OAI.ArithmeticGeometry.Langlands.Pack.FF.Pole
public import OAI.ArithmeticGeometry.Langlands.Pack.Sim.Device

/-!
# Coordinates in a finite extension

Control pole growth and the price (rank) of a configuration by
degree and common denominator cost.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack.FF
open Polynomial Finset Sim

/-- Basis including 1. -/
structure Atlas (k E : Type) [Field k] [Field E] [Algebra (RatFunc k) E] where
  ι : Type
  [ft : Fintype ι]
  e : Module.Basis ι (RatFunc k) E
  base : ι
  one : e base = 1

attribute [instance] Atlas.ft

namespace Atlas

variable {k E : Type} [Field k] [Field E] [Algebra (RatFunc k) E]
    (a : Atlas k E)

instance : Nonempty a.ι := ⟨a.base⟩

theorem exists_atlas [FiniteDimensional (RatFunc k) E] : Nonempty (Atlas k E) := by
  let b := Module.finBasis (RatFunc k) E
  obtain ⟨i⟩ := b.index_nonempty
  let f : E ≃ₗ[RatFunc k] E :=
    { toFun := fun x ↦ x * (b i)⁻¹
      map_add' := fun _ _ ↦ add_mul ..
      map_smul' := fun _ _ ↦ smul_mul_assoc ..
      invFun := fun x ↦ x * b i
      left_inv := fun _ ↦ by dsimp only; rw [mul_assoc,inv_mul_cancel₀ (b.ne_zero i),mul_one]
      right_inv := fun _ ↦ by dsimp only; rw [mul_assoc,mul_inv_cancel₀ (b.ne_zero i),mul_one] }
  exact ⟨⟨_,b.map f,i,by rw [Module.Basis.map_apply]; exact mul_inv_cancel₀ (b.ne_zero i)⟩⟩

def dim : ℝ := Fintype.card a.ι

theorem dim_lower : 1 ≤ a.dim := by
  unfold dim
  exact_mod_cast (Fintype.card_pos (α := a.ι))

theorem dim_pos : 0 < a.dim := lt_of_lt_of_le one_pos a.dim_lower

def coord (i : a.ι) : E →ₗ[RatFunc k] RatFunc k := a.e.coord i

theorem repr (x : E) : ∑ i, a.coord i x • a.e i = x := a.e.sum_repr _

theorem coord_basis [DecidableEq a.ι] (i j : a.ι) :
    a.coord i (a.e j) = if i = j then 1 else 0 := by
  simp [coord,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]

theorem coord_axis (y : RatFunc k) :
    a.coord a.base (algebraMap (RatFunc k) E y) = y := by
  classical
  rw [Algebra.algebraMap_eq_smul_one,← a.one,map_smul,coord_basis,ite_eq_left rfl,smul_eq_mul,mul_one]

theorem coord_mul (x y : E) (i : a.ι) :
    a.coord i (x*y) = ∑ j, ∑ l, a.coord j x * a.coord l y * a.coord i (a.e j * a.e l) := by
  conv => lhs; rw [← a.repr x,← a.repr y]
  simp_rw [sum_mul,mul_sum,map_sum,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul,← mul_assoc]

/-- Height. -/
def H (x : E) := univ.sup (fun i ↦ ht (a.coord i x))

theorem ht_le (x : E) (i : a.ι) : ht (a.coord i x) ≤ a.H x := le_sup (f := fun i ↦ ht (a.coord i x)) (mem_univ i)

/-- Finite-pole record at a coordinate. -/
def tag (x : E) (i : a.ι) := den (a.coord i x)

theorem tag_cost (x : E) (i : a.ι) : (tariff k).cost (a.tag x i) ≤ a.H x := by
  rw [tag,cost_den]
  exact Nat.cast_le.mpr ((le_max_left ..).trans (a.ht_le x i))

/-- A common denominator. -/
def tally (x : E) := ∑ i, a.tag x i

theorem tag_tally (x : E) (i : a.ι) : a.tag x i ≤ a.tally x :=
  single_le_sum (f := a.tag x) (fun _ _ ↦ bot_le) (mem_univ i)

theorem tally_cost (x : E) : (tariff k).cost (a.tally x) ≤ a.dim * a.H x := by
  have h := sum_le_sum (s := univ) (fun i _ ↦ a.tag_cost x i)
  rw [tally,map_sum]
  simpa [dim] using h

def tableDepth := univ.sup (fun ij : a.ι × a.ι ↦ a.H (a.e ij.1 * a.e ij.2))

def tableDen := univ.sup (fun ij : a.ι × a.ι ↦ a.tally (a.e ij.1 * a.e ij.2))

/-- Infinity bound. -/
def Light (x : E) (n : ℕ) : Prop := ∀ i, pole (a.coord i x) ≤ n

theorem light {x : E} {n : ℕ} (h : a.H x ≤ n) : a.Light x n :=
  fun i ↦ (le_max_right ..).trans ((a.ht_le x i).trans h)

private theorem pair_bound {I V : Type} [Fintype I] [SemilatticeSup V] [OrderBot V]
    (f : I → I → V) (i j : I) :
    f i j ≤ univ.sup (fun ij : I × I ↦ f ij.1 ij.2) :=
  le_sup (f := fun ij : I × I ↦ f ij.1 ij.2) (mem_univ (i,j))

theorem mul_light {x y : E} {n m : ℕ} (hx : a.Light x n) (hy : a.Light y m) :
    a.Light (x*y) (n+m+a.tableDepth) := by
  intro i
  rw [coord_mul]
  refine pole_sum (fun j _ ↦ pole_sum (fun l _ ↦ ?_))
  have h : a.H (a.e j * a.e l) ≤ a.tableDepth :=
    pair_bound (fun p q ↦ a.H (a.e p * a.e q)) j l
  exact (pole_mul ..).trans
    (Nat.add_le_add ((pole_mul ..).trans (Nat.add_le_add (hx j) (hy l))) (a.light h i))

/-- Region with pole bounds. -/
def Zone (x : E) (n : ℕ) (d : Tokens (Letter k)) : Prop :=
  a.Light x n ∧ ∀ i, Clears (form d) (a.coord i x)

theorem zone {x : E} {n : ℕ} {d : Tokens (Letter k)} (h : a.H x ≤ n)
    (hd : ∀ i, a.tag x i ≤ d) : a.Zone x n d :=
  ⟨a.light h,fun i ↦ Clears.of_tokens (hd i)⟩

theorem mul_zone {x y : E} {n m : ℕ} {d : Tokens (Letter k)}
    (hx : a.Zone x n d) (hy : a.Zone y m 0) :
    a.Zone (x*y) (n+m+a.tableDepth) (d+a.tableDen) := by
  refine ⟨a.mul_light hx.1 hy.1,fun i ↦ ?_⟩
  rw [coord_mul,form,coin_add,← add_zero d,coin_add]
  refine Clears.sum (fun j _ ↦ Clears.sum (fun l _ ↦ ?_))
  refine ((hx.2 j).mul (hy.2 l)).mul ?_
  exact Clears.of_tokens ((a.tag_tally _ _).trans
    (pair_bound (fun p q ↦ a.tally (a.e p * a.e q)) j l))

/-- Polynomial slot. -/
def slot (P : k[X]) (i : a.ι) : E := poly P • a.e i

theorem slot_zone {P : k[X]} {n : ℕ} (hp : P.natDegree ≤ n) (j : a.ι)
    (d : Tokens (Letter k)) : a.Zone (a.slot P j) n d := by
  classical
  constructor
  · intro i
    rw [slot,map_smul,coord_basis,smul_eq_mul]
    split <;> simp [hp]
  · intro i
    rw [slot,map_smul,coord_basis,smul_eq_mul]
    split
    · rw [mul_one]
      exact Clears.polynomial ..
    · rw [mul_zero,Clears.iff]
      simp

theorem one_light : a.Light 1 0 := by
  simpa [slot,a.one] using
    (a.slot_zone (P := 1) (n := 0) (by simp) a.base 0).1

variable [Algebra k E] [IsScalarTower k (RatFunc k) E]

/-- Infinity filtration. -/
def filtration (n : ℕ) : Submodule k E :=
  ⨅ i, (flats k n).comap ((a.coord i).restrictScalars k)

theorem mem_filtration {x : E} {n : ℕ} : x ∈ a.filtration n ↔ a.Light x n := Submodule.mem_iInf _

theorem price_zone {I : Type} (w : I → E) {n : ℕ} {d : Tokens (Letter k)}
    (h : ∀ i, a.Zone (w i) n d) :
    price k w ≤ a.dim * (n + (tariff k).cost d + 1) := by
  let Q := form d
  let N := n + Q.natDegree + 1
  let v : a.ι × Fin N → E :=
    fun (j,l) ↦ (poly (X ^ l.val) / poly Q) • a.e j
  rw [cost_eq]
  apply le_trans _ (show price k v ≤ _ by simpa [dim,N,Q] using price_card k v)
  apply price_le
  intro i
  rw [← a.repr (w i)]
  apply Submodule.sum_mem
  intro j _
  obtain ⟨P,eq⟩ := (h i).2 j
  have lt : P.natDegree < N := by
    apply Nat.lt_succ_of_le
    rw [← pole_poly,eq]
    exact (pole_mul ..).trans (Nat.add_le_add ((h i).1 j) (pole_poly _).le)
  have e : a.coord j (w i) = poly P / poly Q :=
    (eq_div_iff (poly_ne (form_ne d))).mpr eq.symm
  rw [e,P.as_sum_range_C_mul_X_pow' lt,map_sum,div_eq_mul_inv,sum_mul,sum_smul]
  apply Submodule.sum_mem
  intro l hl
  rw [map_mul,mul_assoc,← div_eq_mul_inv,RatFunc.algebraMap_C]
  change ((algebraMap k _ _) * _) • _ ∈ _
  rw [← Algebra.smul_def,smul_assoc]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j,⟨l,mem_range.mp hl⟩),rfl⟩)

def overhead : ℝ := a.tableDepth + (tariff k).cost a.tableDen + 1

omit [Algebra k E] [IsScalarTower k (RatFunc k) E] in
theorem overhead_lower : 1 ≤ a.overhead :=
  le_add_of_nonneg_left (add_nonneg (by positivity) ((tariff _).nonneg _))

/-- Cost for watching effects in degree-n slots. -/
theorem price_effects {I Y : Type} (w : I → E) (y : Y → E) {n m : ℕ}
    {d : Tokens (Letter k)}
    (hw : ∀ i, a.Zone (w i) n 0) (ht : ∀ j, a.H (y j) ≤ m)
    (hd : ∀ j i, a.tag (y j) i ≤ d) :
    price k (effects w y) ≤ a.dim * (n + m + (tariff k).cost d + a.overhead) := by
  apply (a.price_zone (effects w y)
    (fun i ↦ a.mul_zone (a.zone (ht i.1) (hd i.1)) (hw i.2))).trans
  apply le_of_eq
  rw [map_add,overhead]
  push_cast
  ring

/-- Rank expansion for a low-height scalar. -/
theorem price_plus {I : Type} (w : I → E) (y : E) {n : ℕ}
    (hw : ∀ i d, a.Zone (w i) n d) :
    price k (plus w id y) ≤ a.dim * (n + (1+a.dim)*a.H y + a.overhead) := by
  have hy := a.zone (x := y) le_rfl (a.tag_tally y)
  have hall : ∀ i, a.Zone (plus w id y i) (a.H y+n+a.tableDepth) (a.tally y+a.tableDen) := by
    rintro (i|i)
    · obtain ⟨h1,h2⟩ := hw i (a.tally y+a.tableDen)
      exact ⟨fun j ↦ (h1 j).trans (by omega),h2⟩
    · exact a.mul_zone hy (hw i 0)
  apply (a.price_zone _ hall).trans
  apply mul_le_mul_of_nonneg_left _ a.dim_pos.le
  rw [map_add,overhead]
  push_cast
  linarith [a.tally_cost y]

end Atlas

variable {k E I : Type} [Field k] [Fintype I]

theorem independent_distinct_degrees {P : I → k[X]} (ne : ∀ i, P i ≠ 0)
    (inj : Function.Injective (fun i ↦ (P i).natDegree)) :
    LinearIndependent k P := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c eq i
  by_contra ni
  obtain ⟨j,hj,mx⟩ := exists_max_image ({i | c i ≠ 0}) (fun i ↦ (P i).natDegree) ⟨i,by simpa⟩
  have h := congrArg (fun p : k[X] ↦ p.coeff (P j).natDegree) eq
  rw [finsetSum_coeff,sum_eq_single j,coeff_zero] at h
  · rw [coeff_smul,smul_eq_mul] at h
    exact mul_ne_zero (mem_filter.mp hj).2 (leadingCoeff_ne_zero.mpr (ne j)) h
  · intro l _ diff
    rcases eq_or_ne (c l) 0 with z|nz
    · simp [z]
    rw [coeff_smul,coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_ne (mx l (by simpa)) (fun e ↦ diff (inj e))),smul_zero]
  · simp

def monomials (k : Type) [Field k] (n : ℕ) (i : Fin n) : k[X] := X ^ i.val

theorem monomials_ind (n : ℕ) : LinearIndependent k (monomials k n) := by
  apply independent_distinct_degrees
  · intro i; exact pow_ne_zero _ X_ne_zero
  · intro i j
    simpa only [monomials,natDegree_X_pow] using (Fin.ext (a := i) (b := j))

theorem monomials_deg {n : ℕ} (i : Fin n) : (monomials k n i).natDegree < n := by
  rw [monomials,natDegree_X_pow]; exact i.isLt

def blend (P : I → k[X]) (c : I → k) := ∑ i, c i • P i

theorem blend_deg {P : I → k[X]} {n : ℕ} (hn : 0 < n) (hd : ∀ i, (P i).natDegree < n)
    (c : I → k) : (blend P c).natDegree < n := by
  apply lt_of_le_of_lt _ (show n - 1 < n from by omega)
  exact natDegree_sum_le_of_forall_le _ _
    (fun i _ ↦ (natDegree_smul_le ..).trans (by have := hd i; omega))

theorem blend_mul (Q : k[X]) (P : I → k[X]) (c : I → k) :
    blend (fun i ↦ Q * P i) c = Q * blend P c := by
  simp only [blend,mul_sum,mul_smul_comm]

theorem blend_faithful {P : I → k[X]} (hp : LinearIndependent k P) {c : I → k}
    (eq : blend P c = 0) : ∀ i, c i = 0 :=
  Fintype.linearIndependent_iff.mp hp c eq

namespace Atlas

variable [Field E] [Algebra (RatFunc k) E] [Algebra k E] [IsScalarTower k (RatFunc k) E]
    (a : Atlas k E)

theorem sum_slot (P : I → k[X]) (j : a.ι) (c : I → k) :
    ∑ i, c i • a.slot (P i) j = a.slot (blend P c) j := by
  rw [slot,blend,map_sum,sum_smul]
  refine sum_congr rfl (fun i _ ↦ ?_)
  rw [slot,← smul_assoc,smul_eq_C_mul,map_mul,RatFunc.algebraMap_C,Algebra.smul_def (c i)]
  rfl

def first (i : I) : a.ι × I := (a.base,i)

def slots (P : I → k[X]) (ji : a.ι × I) := a.slot (P ji.2) ji.1

omit [Algebra k E] [IsScalarTower k (RatFunc k) E] in
theorem coord_effect (P : k[X]) (j : a.ι) (y : E) :
    a.coord j (y * a.slot P a.base) = a.coord j y * poly P := by
  rw [slot,a.one,mul_smul_comm,mul_one,map_smul,smul_eq_mul,mul_comm]

theorem coord_effects (P : I → k[X]) (j : a.ι) (c : I → k) (y : E) :
    a.coord j (∑ i, c i • (y * a.slot (P i) a.base)) = a.coord j y * poly (blend P c) := by
  simp_rw [← mul_smul_comm,← mul_sum]
  rw [sum_slot,coord_effect]

theorem coord_slots (P : I → k[X]) (c : a.ι × I → k) (j : a.ι) :
    a.coord j (∑ i, c i • a.slots P i) = poly (blend P (fun i ↦ c (j,i))) := by
  classical
  rw [Fintype.sum_prod_type]
  unfold slots
  simp_rw [sum_slot]
  rw [map_sum]
  simp [slot,coord_basis]

theorem slots_ind {P : I → k[X]} (hp : LinearIndependent k P) :
    LinearIndependent k (a.slots P) := by
  rw [Fintype.linearIndependent_iff]
  rintro c eq ⟨j,i⟩
  have z : blend P (fun i ↦ c (j,i)) = 0 := by
    apply RatFunc.algebraMap_injective k
    rw [map_zero,← a.coord_slots,eq,map_zero]
  exact blend_faithful hp z i

/-- High height gives definite relative expansion. -/
theorem plus_ind {P : I → k[X]} (hp : LinearIndependent k P)
    {n : ℕ} (hn : 0 < n) (hd : ∀ i, (P i).natDegree < n)
    (y : E) (high : n ≤ a.H y) :
    LinearIndependent k (plus (a.slots P) a.first y) := by
  rw [Fintype.linearIndependent_iff]
  intro c eq
  rw [Fintype.sum_sum_type] at eq
  let f := c ∘ Sum.inl
  let g := c ∘ Sum.inr
  change (∑ i, f i • a.slots P i) + ∑ i, g i • (y * a.slot (P i) a.base) = 0 at eq
  have z : blend P g = 0 := by
    by_contra nz
    refine high.not_gt ((Finset.sup_lt_iff (show (⊥ : ℕ) < n from hn)).mpr (fun j _ ↦ ?_))
    have e := congrArg (a.coord j) eq
    rw [map_add,map_zero,coord_slots,coord_effects] at e
    exact ht_gap (blend_deg hn hd g)
      (Q := -(blend P (fun i ↦ f (j,i)))) (by rw [natDegree_neg]; exact blend_deg hn hd (fun i ↦ f (j,i)))
      (by rw [map_neg]; exact eq_neg_of_add_eq_zero_right e) nz
  have zg := blend_faithful hp z
  simp_rw [zg,zero_smul,sum_const_zero,add_zero] at eq
  rintro (i|i)
  · exact Fintype.linearIndependent_iff.mp (a.slots_ind hp) f eq i
  · exact zg i

end Atlas
end OAI.ArithmeticGeometry.Langlands.Pack.FF
