module

public import OAI.NumberTheory.BSD.C02.Mat

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02.Landing
open Filter HeckeWeil.T
open scoped Topology Classical Kronecker

universe u

variable {I : Type u} {K : Type} [Field K]
variable {A B : Row I}

/-- A uniformly bounded array of scores. -/
structure Pitch (A : Row I) where
  val (i : I) : A i → ℝ
  bdd : ∃ C, ∀ i j, |val i j| ≤ C

namespace Pitch

instance : CoeFun (Pitch A) (fun _ => (i : I) → A i → ℝ) := ⟨val⟩

@[ext] theorem ext {p q : Pitch A} (h : ∀ i j, p i j = q i j) : p = q := by
  cases p; cases q
  congr; exact funext fun i => funext (h i)

def pull (p : Pitch A) (e : (i : I) → B i → A i) : Pitch B where
  val i j := p i (e i j)
  bdd := p.bdd.imp fun _ h i _ => h i _

def const (A : Row I) (s : ℝ) : Pitch A := ⟨fun _ _ => s, |s|, fun _ _ => le_rfl⟩

instance : Zero (Pitch A) := ⟨const A 0⟩

instance : Neg (Pitch A) where
  neg p := ⟨fun i j => -p i j, by simpa only [abs_neg] using p.bdd⟩

instance : Add (Pitch A) where
  add p q := ⟨fun i j => p i j + q i j, by
    obtain ⟨C,h⟩ := p.bdd
    obtain ⟨D,h'⟩ := q.bdd
    exact ⟨C+D, fun i j => (abs_add_le ..).trans (add_le_add (h i j) (h' i j))⟩⟩

instance : Sub (Pitch A) := ⟨fun p q => p + -q⟩

instance : SMul ℝ (Pitch A) where
  smul t p := ⟨fun i j => t * p i j, by
    obtain ⟨C,h⟩ := p.bdd
    exact ⟨|t| * C, fun i j => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h i j) (abs_nonneg _)⟩⟩

instance : Max (Pitch A) where
  max p q := ⟨fun i j => max (p i j) (q i j), by
    obtain ⟨C,h⟩ := p.bdd
    obtain ⟨D,h'⟩ := q.bdd
    refine ⟨max C D, fun i j => ?_⟩
    rcases le_total (p i j) (q i j) with e|e
    · rw [max_eq_right e]; exact le_max_of_le_right (h' i j)
    · rw [max_eq_left e]; exact le_max_of_le_left (h i j)⟩

def prod (p : Pitch A) (q : Pitch B) : Pitch (A * B) :=
  p.pull (fun _ => Prod.fst) + q.pull (fun _ => Prod.snd)

def sum (p : Pitch A) (q : Pitch B) : Pitch (A + B) where
  val i := Sum.elim (p i) (q i)
  bdd := by
    obtain ⟨C,h⟩ := p.bdd
    obtain ⟨D,h'⟩ := q.bdd
    refine ⟨max C D, fun i j => ?_⟩
    cases j
    · exact le_max_of_le_left (h i _)
    · exact le_max_of_le_right (h' i _)

section
variable (p q : Pitch A) (s : ℝ) (i : I) (j : A i)

@[simp] theorem const_apply : const A s i j = s := rfl
@[simp] theorem zero_apply : (0 : Pitch A) i j = 0 := rfl
@[simp] theorem neg_apply : (-p) i j = -p i j := rfl
@[simp] theorem add_apply : (p + q) i j = p i j + q i j := rfl
@[simp] theorem sub_apply : (p - q) i j = p i j - q i j := rfl
@[simp] theorem smul_apply : (s • p) i j = s * p i j := rfl
@[simp] theorem max_apply : (max p q) i j = max (p i j) (q i j) := rfl

end
end Pitch

/-- Real value of the scalar charge of a unit. -/
def uc (T : Tariff K) (x : Kˣ) : ℝ := T.lam * Real.log (T.abv x)

theorem coe_uc (T : Tariff K) (x : Kˣ) : (uc T x : WithBot ℝ) = T.scalar x :=
  (T.scalar_of_ne x.ne_zero).symm

@[simp] theorem uc_one (T : Tariff K) : uc T 1 = 0 := by simp [uc]

@[simp] theorem uc_mul (T : Tariff K) (x y : Kˣ) : uc T (x * y) = uc T x + uc T y := by
  apply WithBot.coe_injective
  simp [coe_uc, T.scalar_mul]

@[simp] theorem uc_inv (T : Tariff K) (x : Kˣ) : uc T x⁻¹ = -uc T x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← uc_mul, inv_mul_cancel, uc_one]

private theorem exists_worst {X J : Type} [Fintype J] [Nonempty J] (f : J → X → ℝ) :
    ∃ i, ∀ j x, ∃ y, f j y ≤ f i x := by
  let E (i : J) : Set ℝ := {r | ∃ x, f i x ≤ r}
  obtain ⟨i, -, h⟩ := (Finset.univ : Finset J).exists_minimalFor E Finset.univ_nonempty
  refine ⟨i, fun j x => ?_⟩
  by_contra! h'
  have e : E j ⊆ E i := by
    rintro r ⟨y, hy⟩
    exact ⟨x, (h' y).le.trans hy⟩
  have e' : E i ⊆ E j := h (Finset.mem_univ j) e
  obtain ⟨y, hy⟩ := e' (show f i x ∈ E i from ⟨x, le_rfl⟩)
  exact not_lt_of_ge hy (h' y)

variable {a : Atmos I K}

theorem tendsto_uc {z : I → Kˣ} {r : ℝ} (hz : a.Rate z r) :
    Tendsto (fun i => uc (a.tariff i) (z i)) a.U (𝓝 r) := by
  refine tendsto_order.2 ⟨fun s hs => ?_, fun t ht => ?_⟩
  · obtain ⟨b,hb,hb'⟩ := exists_between hs
    filter_upwards [hz.2 (-b) (neg_lt_neg hb')] with i hi
    rw [← coe_uc, uc_inv, WithBot.coe_le_coe, neg_le_neg_iff] at hi
    exact hb.trans_le hi
  · obtain ⟨b,hb,hb'⟩ := exists_between ht
    filter_upwards [hz.1 b hb] with i hi
    rw [← coe_uc, WithBot.coe_le_coe] at hi
    exact hi.trans_lt hb'

/-- A realization to uniformly small errors. -/
structure Spin (a : Atmos I K) (p : Pitch A) where
  val (i : I) : A i → Kˣ
  err : ∀ ε > 0, ∀ᶠ i in a.U, ∀ j, dist (uc (a.tariff i) (val i j)) (p i j) ≤ ε

instance (a : Atmos I K) [CharZero K] [a.Air] (p : Pitch A) : Nonempty (Spin a p) := by
  choose w hw using fun i =>
    exists_worst (fun j z => dist (uc (a.tariff i) z) (p i j))
  let f (i : I) := p i (w i)
  obtain ⟨r,hr⟩ : ∃ r, Tendsto f a.U (𝓝 r) := by
    obtain ⟨C,hC⟩ := p.bdd
    have h : Set.Icc (-C) C ∈ a.U.map f :=
      show ∀ᶠ i in a.U, f i ∈ Set.Icc (-C) C from
        Eventually.of_forall fun i => abs_le.mp (hC i _)
    obtain ⟨r,-,hr⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h
    exact ⟨r,hr⟩
  obtain ⟨z,hz⟩ := Atmos.Air.rich (a := a) r
  choose v hv using fun i j => hw i j (z i)
  refine ⟨⟨v, fun ε hε => ?_⟩⟩
  filter_upwards [((tendsto_uc hz).dist hr).eventually
    (ge_mem_nhds (show dist r r < ε by simpa using hε))] with i hi j
  exact (hv i j).trans hi

def Pitch.spin (a : Atmos I K) [CharZero K] [a.Air] (p : Pitch A) : Spin a p :=
  Classical.choice inferInstance

namespace Spin

variable {p p' : Pitch A} {q : Pitch B}

instance : CoeFun (Spin a p) (fun _ => (i : I) → A i → Kˣ) := ⟨val⟩

def inv (z : Spin a p) : Spin a (-p) where
  val i j := (z i j)⁻¹
  err := by simpa using z.err

def mul (z : Spin a p) (w : Spin a p') : Spin a (p + p') where
  val i j := z i j * w i j
  err ε hε := by
    filter_upwards [z.err _ (half_pos hε), w.err _ (half_pos hε)] with i hi hi' j
    rw [uc_mul, Pitch.add_apply]
    exact (dist_add_add_le ..).trans ((add_le_add (hi j) (hi' j)).trans (add_halves ε).le)

def pull (z : Spin a p) (e : (i : I) → B i → A i) : Spin a (p.pull e) where
  val i j := z i (e i j)
  err ε hε := by
    filter_upwards [z.err ε hε] with i hi j
    exact hi _

def prod (z : Spin a p) (w : Spin a q) : Spin a (p.prod q) :=
  (z.pull _).mul (w.pull _)

def sum (z : Spin a p) (w : Spin a q) : Spin a (p.sum q) where
  val i := Sum.elim (z i) (w i)
  err ε hε := by
    filter_upwards [z.err ε hε, w.err ε hε] with i hi hi' j
    cases j
    · exact hi _
    · exact hi' _

def const (A : Row I) {r} {z} (hz : a.Rate z r) : Spin a (.const A r) where
  val i _ := z i
  err ε hε := (Metric.tendsto_nhds.mp (tendsto_uc hz) ε hε).mono fun _ hi _ => hi.le

theorem upper (z : Spin a p) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in a.U, ∀ j, (a.tariff i).scalar (z i j) ≤ ↑(p i j + ε) := by
  filter_upwards [z.err ε hε] with i hi j
  rw [← coe_uc, WithBot.coe_le_coe]
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (hi j))

private theorem weigh_aux (z : Spin a p) {c : ℝ} (h : ∀ i j, p i j ≤ c) :
    a.WeighM (fun i => Matrix.diagonal (fun j => (z i j : K))) c := by
  intro d hd
  filter_upwards [z.upper (d-c) (sub_pos.mpr hd)] with i hi j k
  rw [Matrix.diagonal_apply]
  split
  · refine (hi j).trans (WithBot.coe_le_coe.mpr ?_)
    simpa using add_le_add_left (h i j) (d-c)
  · simp

def mat (z : Spin a p) : Mat a A A where
  val i := Matrix.diagonal (fun j => (z i j : K))
  bound := by
    obtain ⟨C,h⟩ := p.bdd
    exact ⟨C, z.weigh_aux fun i j => (le_abs_self _).trans (h i j)⟩

def change (z : Spin a p) : Change a A A where
  hom := z.mat
  inv := z.inv.mat
  hom_inv := by apply Mat.ext; intro i; simp [mat, inv]
  inv_hom := by apply Mat.ext; intro i; simp [mat, inv]

theorem weigh (z : Spin a p) {c : ℝ} (h : ∀ i j, p i j ≤ c) : z.mat.Weigh c :=
  z.weigh_aux h

theorem change_mul (z : Spin a p) (w : Spin a p') :
    (z.mul w).change = z.change.trans w.change := by
  apply Change.ext; apply Mat.ext; intro i
  simp [change, mat, mul, Change.trans, mul_comm]

theorem change_sum (z : Spin a p) (w : Spin a q) :
    (z.sum w).change = z.change.sum w.change := by
  ext i (j|j) (k|k)
  all_goals simp [Change.sum, change, mat, sum, Mat.block, Mat.pair_apply, Mat.copair_apply,
    Matrix.diagonal_apply]
  · exact if_congr (Sum.inl.injEq ..).to_iff rfl rfl
  · exact if_congr (Sum.inr.injEq ..).to_iff rfl rfl

theorem change_prod (z : Spin a p) (w : Spin a q) :
    (z.prod w).change = z.change.prod w.change := by
  ext i ⟨j,k⟩ ⟨j',k'⟩
  simp [Change.prod, change, mat, prod, pull, mul, Mat.kron_apply, Matrix.diagonal_apply]
  rw [← ite_and]
  exact if_congr ((Prod.mk.injEq ..).to_iff.trans and_comm) rfl rfl

theorem change_const (A : Row I) {r} {z} (hz : a.Rate z r) :
    (const A hz).change = Change.scalar A hz := by
  ext i j k
  simp [Change.scalar, change, Mat.scalar, mat, const, Matrix.diagonal_apply,
    Matrix.one_apply]

theorem mul_apply (z : Spin a q) (M : Mat a B A) (i : I) (k : B i) (j : A i) :
    (z.mat * M) i k j = z i k * M i k j := Matrix.diagonal_mul ..

theorem mul_apply' (z : Spin a p) (M : Mat a B A) (i : I) (k : B i) (j : A i) :
    (M * z.mat) i k j = M i k j * z i j := Matrix.mul_diagonal ..

end Spin

variable {p p' : Pitch A} {q : Pitch B}

/-- Weighted integrality: the components lost on going from column `j` to row `k`
are paid for by low scalar cost of the entry. -/
def Respects (M : Mat a B A) (p : Pitch A) (q : Pitch B) : Prop :=
  ∀ ε > 0, ∀ᶠ i in a.U, ∀ k j, (a.tariff i).scalar (M i k j) ≤ ↑(q i k - p i j + ε)

theorem Respects.integral {M : Mat a B A} (h : Respects M p q)
    (z : Spin a p) (w : Spin a q) :
    (w.change.inv * M * z.change.hom).Integral := by
  intro d hd
  have hd' : 0 < d/3 := by positivity
  filter_upwards [h _ hd', z.upper _ hd', w.inv.upper _ hd'] with i hi hiz hiw k j
  change (a.tariff i).scalar ((w.inv.mat * M * z.mat) i k j) ≤ _
  rw [Spin.mul_apply', Spin.mul_apply, Tariff.scalar_mul, Tariff.scalar_mul]
  refine (add_le_add (add_le_add (hiw k) (hi k j)) (hiz j)).trans ?_
  rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe, Pitch.neg_apply]
  exact le_of_eq (by ring)

theorem respects_of_high {M : Mat a B A} (hM : M.Integral)
    (h : ∀ᶠ i in a.U, ∀ k j, M i k j ≠ 0 → p i j ≤ q i k) :
    Respects M p q := by
  intro ε hε
  filter_upwards [h, hM ε hε] with i hi hm k j
  by_cases e : M i k j = 0
  · simp [e]
  · exact (hm k j).trans (WithBot.coe_le_coe.mpr
      (le_add_of_nonneg_left (sub_nonneg.mpr (hi _ _ e))))

theorem respects_one (h : ∀ i j, p i j ≤ p' i j) :
    Respects (1 : Mat a A A) p p' := by
  apply respects_of_high Mat.integral_one
  refine Eventually.of_forall fun i k j e => ?_
  simp [Matrix.one_apply] at e
  exact e ▸ h i j

private theorem mask_integral (P : (i : I) → A i → Prop) :
    a.WeighM (fun i => Matrix.diagonal (fun j => if P i j then (1 : K) else 0)) 0 := by
  intro d hd
  filter_upwards with i k j
  rw [Matrix.diagonal_apply]
  split_ifs <;> simp [hd.le]

private def mask (P : (i : I) → A i → Prop) : Mat a A A :=
  ⟨_, 0, mask_integral P⟩

private theorem respects_mask {P : (i : I) → A i → Prop}
    (h : ∀ i j, P i j → p i j ≤ p' i j) : Respects (mask (a := a) P) p p' := by
  apply respects_of_high (mask_integral P)
  filter_upwards with i k j e
  simp [mask, Matrix.diagonal_apply] at e
  rcases e with ⟨rfl,e⟩
  exact h _ _ e

theorem split_max_pitch (a : Atmos I K) (p q : Pitch A) :
    ∃ M N : Mat a A A, Respects M (max p q) p ∧ Respects N (max p q) q ∧ M + N = 1 := by
  let P i j := q i j ≤ p i j
  refine ⟨mask P, mask (fun i j => ¬ P i j), respects_mask ?_, respects_mask ?_, ?_⟩
  · exact fun i j h => max_le le_rfl h
  · exact fun i j h => max_le (le_of_not_ge h) le_rfl
  · ext i k j
    simp [mask, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp

end OAI.NumberTheory.BSD.C02.Landing
