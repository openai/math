module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.PolyHam.Split
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords.Powers

@[expose] public section

noncomputable section

/-! ## Setup -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords.Clearing

open PolyHam MvPolynomial

variable {d : ℕ} {R L : Type*}
  [CommRing R] [Poisson R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra ℚ L] [LieRing.IsNilpotent L]

def high (n : ℕ) : Submodule ℚ (PolyHam d R) :=
  zone (fun m => m.degree = 0 ∨ n < m.degree)

variable (S : Submodule ℚ (PolyHam d R)) (q : PolyHam d R →ₗ[ℚ] L)

def cell (m : Index d) : Submodule ℚ L :=
  (S ⊓ zone (· = m)).map q

/-- Hamiltonian normalizes the representative space; its bracket action
induces `A` on `L`. -/
structure Acts (H : PolyHam d R) (A : Module.End ℚ L) : Prop where
  normal : ∀ p ∈ S, pb H p ∈ S
  eqn : ∀ p ∈ S, q (pb H p) = A (q p)

def Available (P : Submonoid (BCH.G L)) (g : Sp d ℚ) : Prop :=
  ∃ f : L ≃ₗ⁅ℚ⁆ L, (∀ p ∈ S, q (push g p) = f (q p)) ∧ Padded P f ∧ Padded P f.symm

/-- At some nonzero time, the exponential and its inverse preserve
positive loops up to padding. -/
def PaddedFlow (P : Submonoid (BCH.G L)) (A : Module.End ℚ L) :=
  ∃ t : ℚ, t ≠ 0 ∧ ∃ f : L ≃ₗ⁅ℚ⁆ L,
    Padded P f ∧ Padded P f.symm ∧ BCH.FinExp (t • A) f ∧ BCH.FinExp (-t • A) f.symm

variable [NeZero d]

/-- Distinguished monomial shape `p₀ⁿ`. -/
def axis (n : ℕ) : Index d :=
  Finsupp.single (.inr 0) n

variable (d R L)

/-- Input data/hypotheses for positive-word flexibility. The translation
has coefficient `b`, the cubic `c`, in raw canonical coordinates. -/
structure Setup where
  S : Submodule ℚ (PolyHam d R)
  q : PolyHam d R →ₗ[ℚ] L
  P : Submonoid (BCH.G L)
  b : R
  c : R
  onto : ∀ x, ∃ p ∈ S, q p = x
  bracket : ∀ {p r}, p ∈ S → r ∈ S → pb p r ∈ S
  lie : ∀ {p r}, p ∈ S → r ∈ S → q (pb p r) = ⁅q p, q r⁆
  split : Split S
  full : Full (signed P)
  finite : ∀ m, Module.Finite ℚ (cell S q m)
  root : ∀ r : Root d, ∃ t : ℚ, t ≠ 0 ∧ Available S q P (r.sp t)
  squeeze : ∃ u : ℚˣ, 1 < (u : ℚ) ∧ Available S q P (Sp.squeeze 0 u)
  translation : ∃ A, Acts S q (monomial (axis 1) b) A
  cubic : ∃ A, Acts S q (monomial (axis 3) c) A ∧ PaddedFlow P A
  nil : ∀ (m : Index d), m ≠ 0 → ∀ y, monomial m y ∈ S →
    ∃ k : ℕ, q (monomial m ((b * c - 1) ^ k * y)) = 0

variable {d R L}

/-- Subspace with representatives free of offset degrees `1, ..., n`. -/
def Setup.tail (D : Setup d R L) (n : ℕ) : Submodule ℚ L :=
  (D.S ⊓ high n).map D.q

end OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords.Clearing

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords.Clearing

open MvPolynomial PolyHam Poisson

variable {R : Type*} [CommRing R] {d : ℕ} {m : Index d}

/-! ## Degree bounds for brackets -/

/-- Degree-support condition. -/
def block [Algebra ℚ R] (P : ℕ → Prop) : Submodule ℚ (PolyHam d R) :=
  zone (fun m => P m.degree)

section

variable [Algebra ℚ R] {P Q F : ℕ → Prop} {x y : PolyHam d R}

theorem split_block : Split (block P : Submodule ℚ (PolyHam d R)) := by
  intro p hp m n e
  by_cases h : p.coeff m = 0
  · rw [h, map_zero]
    exact Submodule.zero_mem _
  · exact z_monomial (e ▸ mem_zone.mp hp m h) _

theorem block_mono (h : ∀ n, P n → Q n) :
    block P ≤ (block Q : Submodule ℚ (PolyHam d R)) :=
  zone_mono fun _ => h _

theorem block_monomial (h : P m.degree) (a : R) : monomial m a ∈ block P :=
  z_monomial h _

variable [Poisson R]

theorem pb_block
    (join : ∀ m n, P m → Q n → F (m + n))
    (cross' : ∀ m n k, P m → Q n → 0 < m → 0 < n → k + 2 = m + n → F k)
    (hx : x ∈ block P) (hy : y ∈ block Q) :
    pb x y ∈ block F := by
  rw [as_sum x, as_sum y, sum_pb]
  refine Submodule.sum_mem _ fun m hm => ?_
  have pm := mem_zone.mp hx m (mem_support_iff.mp hm)
  rw [pb_sum]
  refine Submodule.sum_mem _ fun n hn => ?_
  have qn := mem_zone.mp hy n (mem_support_iff.mp hn)
  have off (i j : Axis d) (a b : R) :
      pderiv i (monomial m a) * pderiv j (monomial n b) ∈ block F := by
    rw [pderiv_monomial, pderiv_monomial]
    by_cases h : m i = 0
    · rw [h, Nat.cast_zero, mul_zero, map_zero, zero_mul]; exact Submodule.zero_mem _
    by_cases k : n j = 0
    · rw [k, Nat.cast_zero, mul_zero, map_zero, mul_zero]; exact Submodule.zero_mem _
    rw [monomial_mul_monomial]
    refine block_monomial (cross' _ _ _ pm qn ?_ ?_ (degree_cross h k)) _
    · rw [← degree_sub h]; exact Nat.succ_pos _
    · rw [← degree_sub k]; exact Nat.succ_pos _
  rw [pb_def, pbBase_mono]
  refine Submodule.add_mem _ (block_monomial ?_ _)
    (Submodule.sum_mem _ fun _ _ => Submodule.sub_mem _ (off _ _ _ _) (off _ _ _ _))
  rw [map_add]
  exact join _ _ pm qn

end

/-! ## Axis calculations -/

variable [NeZero d]

def dual (n : ℕ) : Index d :=
  Finsupp.single (.inl 0) n

theorem axis_add (u v : ℕ) : axis (u + v) = (axis u + axis v : Index d) :=
  Finsupp.single_add ..

theorem axis_zero : (axis 0 : Index d) = 0 := Finsupp.single_zero _

theorem axis_degree (u : ℕ) : (axis u : Index d).degree = u :=
  Finsupp.degree_single ..

theorem dual_degree (u : ℕ) : (dual u : Index d).degree = u :=
  Finsupp.degree_single ..

private theorem pair_axis (u : ℕ) (x : R) (y : PolyHam d R) (i : Fin d) :
    pbPair (monomial (axis u) x) y i =
      -(pderiv (.inr i) (monomial (axis u) x) * pderiv (.inl i) y) := by
  rw [pbPair, pderiv_monomial, axis, Finsupp.single_eq_of_ne (by simp), Nat.cast_zero,
    mul_zero, map_zero, zero_mul, zero_sub]

variable [Algebra ℚ R] [Poisson R]

theorem pb_axis (u : ℕ) (s : Index d) (x y : R) :
    pb (monomial (axis (u + 1)) x) (monomial (s + dual 1) y) =
      monomial (axis (u + 1) + (s + dual 1)) (pb x y) -
        (((u + 1) * (s (.inl 0) + 1) : ℕ) : ℚ) • monomial (axis u + s) (x * y) := by
  rw [pb_def, pbBase_mono, Finset.sum_eq_single 0]
  · rw [pair_axis, pderiv_monomial, pderiv_monomial, monomial_mul_monomial]
    have ha : (axis (u + 1) : Index d) (.inr 0) = u + 1 := Finsupp.single_eq_same
    have hb : (dual 1 : Index d) (.inl 0) = 1 := Finsupp.single_eq_same
    rw [ha, Finsupp.add_apply, hb,
      show Finsupp.single (.inr 0) 1 = (axis 1 : Index d) from rfl,
      show Finsupp.single (.inl 0) 1 = (dual 1 : Index d) from rfl,
      axis_add, add_tsub_cancel_right, add_tsub_cancel_right,
      Nat.cast_smul_eq_nsmul, ← map_nsmul, nsmul_eq_mul, Nat.cast_mul,
      mul_mul_mul_comm x, mul_comm (x * y), sub_eq_add_neg]
  · intro i _ h
    rw [pair_axis, pderiv_monomial, axis, Finsupp.single_eq_of_ne (by simpa using h),
      Nat.cast_zero, mul_zero, map_zero, zero_mul, neg_zero]
  · exact fun h => False.elim (h (Finset.mem_univ _))

theorem pb_corner (u v : ℕ) (x y : R) :
    pb (monomial (axis (u + 1) : Index d) x) (monomial (axis v + dual 1) y) =
      monomial (axis (u + 1) + (axis v + dual 1)) (pb x y) -
        ((u : ℚ) + 1) • monomial (axis (u + v)) (x * y) := by
  have h : (axis v : Index d) (.inl 0) = 0 := Finsupp.single_eq_of_ne (by simp)
  rw [pb_axis, h, zero_add, mul_one, Nat.cast_add, Nat.cast_one, ← axis_add]

variable {M : Submodule ℚ (PolyHam d R)}

/-- Axis action moves between degree slots. -/
theorem move (s : Split M) {u v : ℕ} {x y : R}
    (norm : ∀ p ∈ M, pb (monomial (axis (u + 1)) x) p ∈ M)
    (h : monomial (axis (v + 1)) y ∈ M) :
    monomial (axis (u + v)) (x * y) ∈ M := by
  have h' : monomial (axis v + dual 1) y ∈ M :=
    s.move h (by rw [axis_degree, map_add, axis_degree, dual_degree])
  have e := s.part (norm _ h') (axis (u + v))
  have ne : (axis (u + 1) + (axis v + dual 1) : Index d) ≠ axis (u + v) := by
    refine ne_of_apply_ne Finsupp.degree ?_
    rw [map_add, map_add, axis_degree, axis_degree, dual_degree, axis_degree]; omega
  rw [pb_corner, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_monomial, ite_eq_right ne,
    AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_monomial,
    ite_eq_left rfl, zero_sub, map_neg, map_rat_smul, M.neg_mem_iff] at e
  exact (M.smul_mem_iff (plus_one_ne u)).mp e

theorem up (s : Split M) {v : ℕ} {c y : R}
    (norm : ∀ p ∈ M, pb (monomial (axis 3) c) p ∈ M)
    (h : monomial (axis (v + 1)) y ∈ M) :
    monomial (axis (v + 2)) (c * y) ∈ M :=
  Nat.add_comm 2 v ▸ move s (u := 2) norm h

theorem down (s : Split M) {v : ℕ} {b y : R}
    (norm : ∀ p ∈ M, pb (monomial (axis 1) b) p ∈ M)
    (h : monomial (axis (v + 1)) y ∈ M) :
    monomial (axis v) (b * y) ∈ M := by
  simpa only [Nat.zero_add] using move s (u := 0) norm h

/-! ## Weight: lower central series -/

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

variable (L) in
def weight (j : ℕ) : Submodule ℚ L :=
  (LieModule.lowerCentralSeries ℚ L L j).toSubmodule

theorem weight_zero : weight L 0 = ⊤ := rfl

theorem lie_weight (j : ℕ) (x : L) {y : L} (hy : y ∈ weight L j) : ⁅x, y⁆ ∈ weight L (j + 1) := by
  rw [weight, LieModule.lowerCentralSeries_succ]
  exact LieSubmodule.lie_mem_lie trivial hy

theorem weight_anti : Antitone (weight L) :=
  fun _ _ h => LieModule.antitone_lowerCentralSeries ℚ L L h

theorem weight_end [LieRing.IsNilpotent L] : weight L (BCH.bound L) = ⊥ :=
  congrArg LieSubmodule.toSubmodule (BCH.classLE_bound L)

theorem weight_map (f : L ≃ₗ⁅ℚ⁆ L) {x : L} {j : ℕ} (hx : x ∈ weight L j) :
    f x ∈ weight L j :=
  LieIdeal.map_le_iff_le_comap.mp (LieIdeal.map_lowerCentralSeries_le (f := f.toLieHom) j) hx

private theorem weight_derivation (f : Module.End ℚ L)
    (der : ∀ x y, f ⁅x, y⁆ = ⁅f x, y⁆ + ⁅x, f y⁆)
    (j : ℕ) : weight L j ≤ (weight L j).comap f := by
  induction j with
  | zero => exact fun _ _ => trivial
  | succ j ih =>
    conv_lhs =>
      rw [weight, LieModule.lowerCentralSeries_succ,
        LieSubmodule.lieIdeal_oper_eq_linear_span']
    apply Submodule.span_le.mpr
    rintro _ ⟨x, _, y, hy, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, der]
    exact Submodule.add_mem _ (lie_weight _ _ hy) (lie_weight _ _ (ih hy))

variable [LieRing.IsNilpotent L]

namespace Setup
variable (D : Setup d R L)

/-- A linear symplectic action upstairs induces this automorphism. -/
def Over (f : L ≃ₗ⁅ℚ⁆ L) (g : Sp d ℚ) : Prop :=
  ∀ p ∈ D.S, D.q (push g p) = f (D.q p)

def reps (U : Submodule ℚ L) : Submodule ℚ (PolyHam d R) :=
  D.S ⊓ U.comap D.q

variable {D} {f : L ≃ₗ⁅ℚ⁆ L} {g : Sp d ℚ}

theorem Over.symm (h : D.Over f g) : D.Over f.symm g⁻¹ := by
  intro p hp
  apply (show Function.Injective f from f.injective)
  rw [← h _ (D.split.push_mem g⁻¹ hp), push_push_inv, LieEquiv.apply_symm_apply]

variable (D)

theorem split_reps (U : Submodule ℚ L)
    (inv : ∀ g f, D.Over f g → Padded D.P f → ∀ x ∈ U, f x ∈ U) : Split (D.reps U) := by
  apply RootStable.split
  intro r
  obtain ⟨t, ht, f, hf, pf, _⟩ := D.root r
  refine ⟨t, ht, fun p hp => ⟨D.split.push_mem _ hp.1, ?_⟩⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, hf p hp.1]
  exact inv _ f hf pf _ hp.2

theorem split_weight (j : ℕ) : Split (D.reps (weight L j)) :=
  D.split_reps _ fun _ f _ _ _ => weight_map f

theorem mem_reps {p} {U} : p ∈ D.reps U ↔ p ∈ D.S ∧ D.q p ∈ U :=
  Iff.rfl

theorem normal {H} {A} (a : Acts D.S D.q H A) (j : ℕ) :
    ∀ p ∈ D.reps (weight L j), pb H p ∈ D.reps (weight L j) := by
  intro p hp
  rw [mem_reps] at hp ⊢
  rw [a.eqn _ hp.1]
  refine ⟨a.normal _ hp.1, weight_derivation A ?_ j hp.2⟩
  intro x y
  obtain ⟨q, hq, rfl⟩ := D.onto x
  obtain ⟨r, hr, rfl⟩ := D.onto y
  rw [← D.lie hq hr, ← a.eqn _ (D.bracket hq hr), jacobi, map_add,
    D.lie (a.normal _ hq) hr, D.lie hq (a.normal _ hr), a.eqn _ hq, a.eqn _ hr]

theorem up_weight {j v : ℕ} {x}
    (h : monomial (axis (v + 1)) x ∈ D.reps (weight L j)) :
    monomial (axis (v + 2)) (D.c * x) ∈ D.reps (weight L j) :=
  let ⟨_, a, _⟩ := D.cubic
  up (D.split_weight j) (D.normal a j) h

theorem down_weight {j v : ℕ} {x}
    (h : monomial (axis (v + 1)) x ∈ D.reps (weight L j)) :
    monomial (axis v) (D.b * x) ∈ D.reps (weight L j) :=
  let ⟨_, a⟩ := D.translation
  down (D.split_weight j) (D.normal a j) h

private theorem up_bot {v : ℕ} {x}
    (h : monomial (axis (v + 1)) x ∈ D.reps ⊥) :
    monomial (axis (v + 2)) (D.c * x) ∈ D.reps ⊥ := by
  rw [← weight_end] at h ⊢
  exact D.up_weight h

private theorem lift_step {j v : ℕ} {x}
    (h : monomial (axis (v + 2)) x ∈ D.reps (weight L j)) :
    ∃ y, monomial (axis (v + 1)) y ∈ D.reps (weight L j) ∧
      monomial (axis (v + 2)) (x - D.c * y) ∈ D.reps ⊥ := by
  have hx : (axis (v + 2) : Index d) ≠ 0 :=
    ne_of_apply_ne Finsupp.degree (by rw [axis_degree, map_zero]; exact Nat.succ_ne_zero _)
  obtain ⟨k, hk⟩ := D.nil _ hx x h.1
  induction k generalizing x with
  | zero =>
    rw [pow_zero, one_mul] at hk
    exact ⟨0, by rw [map_zero]; exact Submodule.zero_mem _,
      by rw [mul_zero, sub_zero]; exact ⟨h.1, hk⟩⟩
  | succ k ih =>
    rw [pow_succ, mul_assoc, sub_mul, one_mul, mul_assoc D.b, mul_left_comm D.b] at hk
    have lo := D.down_weight h
    obtain ⟨y, hy, e⟩ := ih (by
      rw [map_sub]; exact Submodule.sub_mem _ (D.up_weight lo) h) hk
    refine ⟨D.b * x - y, by rw [map_sub]; exact Submodule.sub_mem _ lo hy, ?_⟩
    rw [mul_sub, sub_sub_eq_add_sub]
    have hm := Submodule.neg_mem _ e
    rwa [← map_neg, neg_sub, sub_sub_eq_add_sub, add_comm _ x] at hm

private theorem lift_aux {j v : ℕ} {x}
    (h : monomial (axis (v + 1)) x ∈ D.reps (weight L j)) :
    ∃ y, monomial (axis 1) y ∈ D.reps (weight L j) ∧
      monomial (axis (v + 1)) (x - D.c ^ v * y) ∈ D.reps ⊥ := by
  induction v generalizing x with
  | zero =>
    refine ⟨x, h, ?_⟩
    rw [pow_zero, one_mul, sub_self, map_zero]
    exact Submodule.zero_mem _
  | succ v ih =>
    obtain ⟨z, hz, e⟩ := D.lift_step h
    obtain ⟨y, hy, k⟩ := ih hz
    refine ⟨y, hy, ?_⟩
    have m := Submodule.add_mem _ e (D.up_bot k)
    rwa [← map_add, mul_sub, sub_add_sub_cancel, ← mul_assoc, ← pow_succ'] at m

theorem lift {j v : ℕ} {x}
    (h : monomial (axis (v + 1)) x ∈ D.reps (weight L j)) :
    ∃ y, monomial (dual 1) y ∈ D.reps (weight L j) ∧
      monomial (axis (v + 1)) (D.c ^ v * y) ∈ D.S ∧
      D.q (monomial (axis (v + 1)) (D.c ^ v * y)) =
        D.q (monomial (axis (v + 1)) x) := by
  obtain ⟨y, hy, k⟩ := D.lift_aux h
  rw [map_sub, mem_reps, Submodule.sub_mem_iff_right _ h.1, map_sub, Submodule.mem_bot,
    sub_eq_zero] at k
  exact ⟨y, (D.split_weight j).move hy (by rw [axis_degree, dual_degree]), k.1, k.2.symm⟩

/-! ## Tail spaces -/

theorem tail_zero : D.tail 0 = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨p, hp, rfl⟩ := D.onto x
  exact ⟨_, ⟨hp, mem_zone.mpr fun m _ => Nat.eq_zero_or_pos m.degree⟩, rfl⟩

theorem tail_anti : Antitone D.tail :=
  fun _ _ h => Submodule.map_mono (inf_le_inf_left _ (zone_mono fun _ =>
    Or.imp_right (fun k => Nat.lt_of_le_of_lt h k)))

theorem monomial_tail {z : R} {n : ℕ} (h : monomial m z ∈ D.S)
    (k : m.degree = 0 ∨ n < m.degree) : D.q (monomial m z) ∈ D.tail n :=
  ⟨_, ⟨h, z_monomial k _⟩, rfl⟩

theorem tail_lie {n : ℕ} {x y} (hx : x ∈ D.tail n) (hy : y ∈ D.tail n) :
    ⁅x, y⁆ ∈ D.tail n := by
  obtain ⟨p, ⟨hp, kp⟩, rfl⟩ := hx
  obtain ⟨q, ⟨hq, kq⟩, rfl⟩ := hy
  rw [← D.lie hp hq]
  let P (k : ℕ) := k = 0 ∨ n < k
  refine ⟨_, ⟨D.bracket hp hq, pb_block (P := P) (Q := P) (F := P) ?_ ?_ kp kq⟩, rfl⟩ <;>
    unfold P <;> omega

variable {D}

theorem Over.block_mem (h : D.Over f g) (P : ℕ → Prop)
    {x} (hx : x ∈ (D.S ⊓ block P).map D.q) :
    f x ∈ (D.S ⊓ block P).map D.q := by
  obtain ⟨p, hp, rfl⟩ := hx
  exact ⟨_, (D.split.inf split_block).push_mem g hp, h _ hp.1⟩

theorem Over.tail (h : D.Over f g) {x} {n} (hx : x ∈ D.tail n) : f x ∈ D.tail n :=
  h.block_mem (fun k => k = 0 ∨ n < k) hx

variable (D)

theorem cofinite {n : ℕ} {U} (h : D.tail n ≤ U) : Module.Finite ℚ (L ⧸ U) := by
  let s : Finset (Index d) := (Finsupp.finite_of_degree_le n).toFinset
  let M := ⨆ m ∈ s, (cell D.S D.q m).map U.mkQ
  have fg : M.FG := Submodule.fg_biSup _ _ fun m _ =>
    (Module.Finite.iff_fg.mp (D.finite m)).map _
  refine ⟨?_⟩
  suffices M = ⊤ from this ▸ fg
  apply top_unique
  intro x _
  obtain ⟨x, rfl⟩ := U.mkQ_surjective x
  obtain ⟨p, hp, rfl⟩ := D.onto x
  rw [as_sum p, map_sum, map_sum]
  refine M.sum_mem fun m _ => ?_
  rcases le_or_gt m.degree n with k | k
  · have sub := le_iSup₂_of_le (f := fun m (_ : m ∈ s) => (cell D.S D.q m).map U.mkQ)
      m ((Set.Finite.mem_toFinset _).mpr k) le_rfl
    exact sub ⟨_, ⟨_, ⟨D.split.part hp _, z_monomial (P := (· = m)) rfl _⟩, rfl⟩, rfl⟩
  · have e := h (D.monomial_tail (D.split.part hp m) (.inr k))
    rw [← U.ker_mkQ, LinearMap.mem_ker] at e
    exact e ▸ M.zero_mem

/-! ## Monomial projections -/

private def component (m : Index d) (x : L) :=
  D.q (monomial m ((D.onto x).choose.coeff m))

private theorem component_eq (m : Index d) {p} (hp : p ∈ D.S) :
    D.component m (D.q p) = D.q (monomial m (p.coeff m)) := by
  have s : Split (D.reps ⊥) := (weight_end (L := L)) ▸ D.split_weight (BCH.bound L)
  let y := (D.onto (D.q p)).choose
  obtain ⟨hy, e⟩ := (D.onto (D.q p)).choose_spec
  have h : y - p ∈ D.reps ⊥ := by
    rw [mem_reps, Submodule.mem_bot, map_sub]
    exact ⟨D.S.sub_mem hy hp, sub_eq_zero.mpr e⟩
  have k := s.part h m
  rw [mem_reps, Submodule.mem_bot, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, map_sub, map_sub,
    sub_eq_zero] at k
  exact k.2

@[no_expose] def proj (m : Index d) : Module.End ℚ L where
  toFun := D.component m
  map_add' x y := by
    obtain ⟨p, hp, rfl⟩ := D.onto x
    obtain ⟨q, hq, rfl⟩ := D.onto y
    rw [component_eq _ _ hp, component_eq _ _ hq, ← map_add,
      component_eq _ _ (D.S.add_mem hp hq), AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add,
        map_add]
  map_smul' t x := by
    obtain ⟨p, hp, rfl⟩ := D.onto x
    rw [component_eq _ _ hp, ← map_smul, component_eq _ _ (D.S.smul_mem t hp),
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, map_rat_smul, map_smul, RingHom.id_apply]

theorem proj_eq (m : Index d) {p} (hp : p ∈ D.S) :
    D.proj m (D.q p) = D.q (monomial m (p.coeff m)) :=
  D.component_eq m hp

theorem proj_self {z : R} (h : monomial m z ∈ D.S) :
    D.proj m (D.q (monomial m z)) = D.q (monomial m z) := by
  rw [D.proj_eq m h, coeff_monomial, ite_eq_left rfl]

/-- Weight constraint on low monomial slots. -/
theorem proj_mem {n j} {x} (hx : x ∈ D.tail n ⊔ weight L j)
    (pos : 0 < m.degree) (le : m.degree ≤ n) :
    D.proj m x ∈ weight L j := by
  obtain ⟨_, ⟨p, ⟨hp, kp⟩, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨q, hq, rfl⟩ := D.onto y
  have e : p.coeff m = 0 := kp m (fun h => h.elim pos.ne' (Nat.not_lt.mpr le))
  rw [map_add, D.proj_eq _ hp, D.proj_eq _ hq, e, map_zero, map_zero, zero_add]
  exact ((D.split_weight j).part (p := q) ⟨hq, hy⟩ m).2

theorem proj_tail {n} (lt : n < m.degree) (x) : D.proj m x ∈ D.tail n := by
  obtain ⟨p, hp, rfl⟩ := D.onto x
  rw [D.proj_eq _ hp]
  exact D.monomial_tail (D.split.part hp m) (.inr lt)

end Setup
end OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords.Clearing
