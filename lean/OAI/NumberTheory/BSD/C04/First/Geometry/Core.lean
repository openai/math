module
public import OAI.NumberTheory.BSD.C04.First.Geometry.Chart
public import OAI.NumberTheory.BSD.C04.First.Geometry.Kernel
public import OAI.NumberTheory.BSD.C04.First.Geometry.Expansion
public import OAI.NumberTheory.ShaFiniteness.Green.Number
import OAI.NumberTheory.ShaFiniteness.Green.Clear
import OAI.NumberTheory.RankCircuits.Place.Basic
import OAI.NumberTheory.RankCircuits.EC.Extend

@[expose] public section
noncomputable section
set_option autoImplicit false

/-!
## Injection formula in finite degrees

A `Recipe` gives a frame change plus arbitrary wall factors. It determines
a family of balanced words indexed by deck characters and coordinate
basis indices in the residual chart.

We expand in the original coordinates. `represents` gives the exact
formula for the resulting matrix. We allow rescaling by a common
factor (to clear denominators).
-/

namespace OAI.NumberTheory.BSD.C04.First.GeoInj

open RankCircuits RankCircuits.EC
open scoped Matrix
open Function Finset ShaFiniteness BSD.AG

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (c : Chart ι)

/-! ### Deck indices -/

def deck : Fin c.b ≃ {x : ι → Pt // move c.Mᵀ x = 0} := by
  have hd : c.Mᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact c.det_M_ne
  letI := (move_finite c.Mᵀ hd 0).fintype
  change Fin c.b ≃ {x : ι → Pt | move c.Mᵀ x = 0}
  apply Fintype.equivOfCardEq
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, move_card _ hd,
    Matrix.det_transpose]
  rfl

def aux (t : Fin c.b) (i : ι) : Z := ((deck c t).1 i).up

lemma aux_pr (t : Fin c.b) (i : ι) : pr (aux c t i) = (deck c t).1 i :=
  pr_up _

lemma aux_tors (t : Fin c.b) (i : ι) : IsOfFinAddOrder (pr (aux c t i)) := by
  rw [aux_pr, isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨_, Int.natAbs_pos.mpr c.det_M_ne, ?_⟩
  have e := congrFun (move_adjugate_left c.Mᵀ (deck c t).1).symm i
  rw [(deck c t).2, Matrix.det_transpose, Pi.smul_apply] at e
  rcases Int.natAbs_eq c.M.det with h | h <;>
    rw [h] at e <;> simpa [move_apply] using e

def chi (t : Fin c.b) (l : ι → pr.ker) : ℂ :=
  ∏ i, phase (l i) (aux c t i)^2

lemma chi_zero (t : Fin c.b) : chi c t 0 = 1 := by simp [chi]

lemma chi_add (t : Fin c.b) (l m : ι → pr.ker) :
    chi c t (l+m) = chi c t l * chi c t m := by
  simp [chi, phase.add_left, mul_pow, prod_mul_distrib]

lemma chi_single (t : Fin c.b) (i : ι) (p : pr.ker) :
    chi c t (Pi.single i p) = phase p (aux c t i)^2 := by
  rw [chi, prod_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj; simp [hj]
  · simp

lemma chi_injective : Injective (chi c) := by
  intro t t' h
  apply (deck c).injective
  apply Subtype.ext
  funext i
  have hb (t) : bar (aux c t i) = aux c t i := by
    obtain ⟨n, hn, he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (aux_tors c t i)
    exact bar_grid hn.ne' he
  suffices h : pr (bar (aux c t i - aux c t' i)) = 0 by
    rwa [map_sub, hb, hb, map_sub, aux_pr, aux_pr, sub_eq_zero] at h
  refine bar_period_of_phase _ fun y hy => ?_
  have e := congrFun h (Pi.single i (⟨y,hy⟩ : pr.ker))
  rw [chi_single, chi_single] at e
  change phase y _ ^ 2 = phase y _ ^ 2 at e
  rw [phase_swap, phase.sub_right, inv_pow, div_pow, e,
    div_self (pow_ne_zero _ (phase.ne_zero _ _)), inv_one]

/-! ### Recipe -/

def square (v : ι → ℤ) (i j : ι) := v i * v j

structure Recipe (d D : ι → ℕ) (W : Type) [Fintype W] where
  row : W → ι → ℤ
  z : W → Z
  k : W → ℕ
  nonzero (w) : ∃ i, row w i ≠ 0
  tors (w) : IsOfFinAddOrder (pr (z w))
  balanced (w i) : row w i • pr (z w) = 0
  identity (i j : ι) :
    (∑ w, (k w : ℤ) * square (row w) i j) +
    (∑ r, ((d r : ℤ)+2) * square (c.v r) i j) =
    if i = j then D i else 0

def Stable (E : Geo) (g : AutC) (z : Z) : Prop :=
  E.auto g (pr z) = pr z ∧ g (E.T.lead z) = E.T.lead z

lemma stable_zero (E : Geo) (g : AutC) : Stable E g 0 := by simp [Stable]

namespace Recipe

variable {c} {d D : ι → ℕ} {W : Type} [Fintype W]
  (r : Recipe c d D W)

/-- Word assembly. -/
def four {Y : Type} (a : W → Y) (b c d : ι → Y) :=
  Sum.elim a (Sum.elim b (Sum.elim c d))

def deg := four (fun w => (r.k w : ℤ)) (fun _ => 1) (fun _ => 1) (fun i => d i)
def axis := four r.row (fun i => c.v i) (fun i => c.v i) (fun i => c.v i)
def offset (t : Fin c.b) := four r.z (fun _ => 0) (aux c t) (fun _ => 0)

lemma balance : Balance r.deg r.axis (fun i => D i) := by
  have h (i j) : (∑ a, r.deg a * (r.axis a i * r.axis a j)) =
      if i = j then D i else 0 := by
    rw [← r.identity i j]
    simp only [Fintype.sum_sum_type, deg, axis, four, Sum.elim_inl, Sum.elim_inr, square,
      ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  constructor
  · intro i; simpa [pow_two] using h i i
  · intro i j hij; simpa [hij, mul_assoc] using h i j

lemma nodrift (t : Fin c.b) (i : ι) :
    pr (drift r.deg r.axis (r.offset t) i) = 0 := by
  simp [drift, Fintype.sum_sum_type, deg, axis, offset, four, mul_smul, r.balanced, aux_pr]
  exact congrFun (deck c t).2 i

lemma tors_offset (t : Fin c.b) (a) : IsOfFinAddOrder (pr (r.offset t a)) := by
  rcases a with _|(_|(_|_))
  · exact r.tors _
  · simp [offset,four]
  · exact aux_tors ..
  · simp [offset,four]

variable (E : Geo)

section Leaf

variable [∀ i, NeZero (d i)]

def fn (j : MI d) :=
  four (fun w x => E.T.sigma x ^ r.k w) (fun _ => E.T.sigma)
    (fun _ => E.T.sigma) (fun i => leaf E (d i) (j i))

lemma sec_fn (j : MI d) (a) : E.T.Sec (r.deg a) 0 (r.fn E j a) := by
  rcases a with w|(_|(_|_))
  · exact (E.T.sec_sigma.pow (r.k w)).adjust (mul_one _) (smul_zero _)
  · exact E.T.sec_sigma
  · exact E.T.sec_sigma
  · exact leaf_sec ..

lemma respects_fn [UnaryBasisAPI] (j : MI d) (g : AutC) (a) :
    Respects E.toModel g (r.deg a) (r.fn E j a) := by
  rcases a with w|(_|(_|_))
  · intro x
    simp [deg, fn, four, E.sigma_ratio, mul_pow]
  · intro x; simp [deg, fn, four, E.sigma_ratio]
  · intro x; simp [deg, fn, four, E.sigma_ratio]
  · exact leaf_respects E _ g _

def col (j : Fin c.b × MI d) : Raw ι :=
  word r.deg r.axis (r.offset j.1) (r.fn E j.2)

lemma separate_col (j : Fin c.b × MI d) :
    Separate E.T (fun i => D i) (r.col E j) :=
  r.balance.separate _ (r.nodrift _) (r.sec_fn E _)

lemma respects_col [UnaryBasisAPI] (j : Fin c.b × MI d) (g : AutC)
    (hw : ∀ w, Stable E g (r.z w)) (ha : ∀ t i, Stable E g (aux c t i)) :
    RespectsM E.toModel g (fun i => D i) (r.col E j) := by
  have hz (a) : Stable E g (r.offset j.1 a) := by
    rcases a with _|(_|(_|_))
    · exact hw _
    · exact stable_zero E g
    · exact ha ..
    · exact stable_zero E g
  exact r.balance.respects E.toModel (r.nodrift _) (r.respects_fn E _ g)
    (fun _ => (hz _).1) (fun _ => (hz _).2)

end Leaf

def bill : ℝ :=
  ((∑ w, (r.k w : ℝ)) + 2 * Fintype.card ι) * sigmaCost E +
    ∑ i, unaryErr E (d i)

def cost : ℝ := (∑ i, unaryErr E (D i)) + r.bill E

variable [∀ i, NeZero (d i)]

lemma col_bound [UnaryBasisAPI] (j : Fin c.b × MI d) (v : World) (x : ι → Z) :
    feeM E v (fun i => D i) (r.col E j) x ≤ cap E v (r.bill E) := by
  let b := four (fun w => r.k w * sigmaCost E) (fun _ => sigmaCost E)
    (fun _ => sigmaCost E) (fun i => unaryErr E (d i))
  have eq : r.bill E = ∑ a, b a := by
    simp [bill, b, four, Fintype.sum_sum_type, ← sum_mul]
    ring
  rw [eq, cap_sum, col, r.balance.fee_word E v (r.tors_offset _)]
  refine prod_le_prod₀ (fun _ _ => fee_nonneg ..) (fun a _ => ?_)
  rcases a with w|(_|(_|_))
  · simp only [deg, fn, b, four, Sum.elim_inl]
    rw [fee_pow, cap_mul]
    exact pow_le_pow_left₀ (fee_nonneg ..) (fee_sigma ..) _
  · exact fee_sigma ..
  · exact fee_sigma ..
  · exact leaf_fee ..

/-- The matrix is the expansion of the balanced columns up to a
common nonzero factor. -/
def Represents [∀ i, NeZero (D i)]
    (A : Matrix (Fin 1 × MI D) (Fin c.b × MI d) ℂ) (s : ℂ) : Prop :=
  ∀ j, expand E D (fun i => A (0,i) j) = s • r.col E j

lemma matrix_exists [∀ i, NeZero (D i)] [UnaryBasisAPI] :
    ∃ A, r.Represents E A 1 ∧
      (∀ (g : AutC), (∀ w, Stable E g (r.z w)) → (∀ t i, Stable E g (aux c t i)) →
        ∀ i j, g (A i j) = A i j) ∧
      (∀ (v : World) i j, v.v (A i j) ≤ cap E v (r.cost E)) := by
  choose a ha using fun j => expand_surj E D _ (r.separate_col E j)
  refine ⟨Matrix.of (fun i j => a j i.2), fun j => ?_, ?_, ?_⟩
  · rw [one_smul]; exact ha j
  · intro g hw hz i j
    exact expand_fix E D g (a j) (by rw [ha]; exact r.respects_col E j g hw hz) i.2
  · intro v i j
    rw [cost, cap_add]
    exact expand_coord E v D (a j) _ (cap_pos ..).le
      (by rw [ha]; exact r.col_bound E j v) i.2

variable {r E}

lemma Represents.smul [∀ i, NeZero (D i)]
    {A : Matrix (Fin 1 × MI D) (Fin c.b × MI d) ℂ}
    (h : r.Represents E A 1) (s : ℂ) : r.Represents E (s • A) s := by
  intro j
  change expand E D (s • fun i => A (0,i) j) = _
  rw [map_smul, h j, one_smul]

lemma Represents.eval [∀ i, NeZero (D i)]
    {A : Matrix (Fin 1 × MI D) (Fin c.b × MI d) ℂ} {s : ℂ}
    (h : r.Represents E A s) (f : Fin c.b × MI d → ℂ) :
    expand E D (fun i => A.mulVec f (0,i)) =
      s • ∑ j, f j • r.col E j := by
  have eq : (fun i => A.mulVec f (0,i)) =
      ∑ j, f j • (fun i => A (0,i) j) := by
    ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [eq, map_sum, smul_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul, h j, smul_comm]

end Recipe

end OAI.NumberTheory.BSD.C04.First.GeoInj

/-!
## Fields and denominators

Torsion shifts *including lead values* are definable over a number field.
Keep a common field even when powers grow. Clear denominators using
one fixed integer repeated a controlled number of times.
-/

namespace OAI.NumberTheory.BSD.C04.First.GeoInj

open RankCircuits RankCircuits.EC
open ShaFiniteness BSD.AG

variable (E : Geo)

lemma lead_algebraic (z : Z) (hz : IsOfFinAddOrder (pr z)) :
    E.T.lead z ∈ alg := by
  classical
  obtain ⟨n,hn,hz'⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hz
  let m := n^2*2
  have hm : 0 < m := by unfold m; positivity
  let roots := Polynomial.nthRoots m (E.T.lead z ^ m)
  refine mem_alg_of_finite_orbit roots.toFinset.finite_toSet (fun g hg => ?_)
  have hp := ShaFiniteness.algebraic_of_tors E hz g hg
  let y : E.Match g := ⟨(z,z), hp⟩
  have e : E.ratio y ^ m = 1 := by
    have h0 : E.point (n • y) = 0 := by rw [map_nsmul]; exact hz'
    unfold m
    rw [pow_mul, ← E.ratio_nsmul]
    exact E.ratio_sq h0
  have e' : g (E.T.lead z) = E.ratio y * E.T.lead z := E.lead_ratio y
  simp [roots, Polynomial.mem_nthRoots hm, e', mul_pow, e]

lemma common_field {I : Type} [Finite I] (z : I → Z) (hz : ∀ i, IsOfFinAddOrder (pr (z i))) :
    ∃ F : Amb, NumberField F ∧ ∀ g : AutC, Fixes g F → ∀ i, Stable E g (z i) := by
  classical
  let := Fintype.ofFinite I
  suffices ∀ S : Finset I, ∃ F : Amb, NumberField F ∧
      ∀ g : AutC, Fixes g F → ∀ i ∈ S, Stable E g (z i) by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨⊥, inferInstance, by simp⟩
  | insert i S _ ih =>
    obtain ⟨F,hF,h⟩ := ih
    obtain ⟨K,hK,hk⟩ := exists_defined (algebraic_of_tors E (hz i))
    obtain ⟨L,hL,hl⟩ := exists_numberField (lead_algebraic E _ (hz i))
    refine ⟨F ⊔ (K ⊔ L), inferInstance, fun g hg j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨hk g (hg.mono (le_sup_of_le_right le_sup_left)),
        hg.mono (le_sup_of_le_right le_sup_right) _ hl⟩
    · exact h g (hg.mono le_sup_left) j hj

private lemma integral_of_finWorld (F : Amb) [NumberField F] (x : ℂ) (hx : x ∈ F)
    (h : ∀ p : Nat.Primes, ∀ e : ℂ ≃+* Cp p, (World.fin e).v x ≤ 1) :
    IsIntegral ℤ x := by
  have : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  let y : F := ⟨x,hx⟩
  have hi : IsIntegral ℤ y := by
    refine integral_of_fin (fun p v => ?_)
    obtain ⟨e,he⟩ := extend_pair_Cp F.val.toRingHom v
    rw [← he]
    exact h p e
  exact hi.map (F.val.restrictScalars ℤ)

private lemma clear_one :
    ∃ a : ℕ, 0 < a ∧ ∀ p : Nat.Primes, ∀ e : ℂ ≃+* Cp p,
      (World.fin e).v a * cap E (.fin e) 1 ≤ 1 := by
  obtain ⟨a,ha,h⟩ := clear_slack E
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (Real.exp 1) (by norm_num : (1:ℝ)<2)
  refine ⟨a^m, pow_pos ha _, fun p e => ?_⟩
  rw [Nat.cast_pow, map_pow]
  have hcap : cap E (.fin e) 1 ≤ E.slack (.fin e)^m := by
    unfold cap Geo.slack
    split
    · simp
    · exact hm.le.trans (pow_le_pow_left₀ (by norm_num) (le_max_left ..) _)
  have hv := (World.fin e).v.nonneg (a : ℂ)
  refine (mul_le_mul_of_nonneg_left hcap (pow_nonneg hv m)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg hv (zero_le_one.trans (E.one_le_slack _))) (h p e)

def ClearCost (C : ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → ∃ a : ℕ, 0 < a ∧
    ∀ (F : Amb) [NumberField F] (x : ℂ), x ∈ F →
      (∀ v : World, v.v x ≤ cap E v r) →
      IsIntegral ℤ ((a : ℂ) * x) ∧
      (∀ g : AutC, ‖g ((a : ℂ) * x)‖ ≤ Real.exp (C * (r + 1)))

lemma clearCost_exists : ∃ C : ℝ, 0 < C ∧ ClearCost E C := by
  obtain ⟨a,ha,h⟩ := clear_one E
  refine ⟨a+1, by positivity, fun r hr => ?_⟩
  let m := ⌈r⌉₊
  refine ⟨a^m, pow_pos ha _, fun F _ x hx hv => ⟨?_, ?_⟩⟩
  · refine integral_of_finWorld F _ (F.mul_mem (F.natCast_mem _) hx) (fun p e => ?_)
    rw [map_mul, Nat.cast_pow, map_pow]
    have hx' : (World.fin e).v x ≤ cap E (.fin e) 1 ^ m := by
      rw [← cap_mul, mul_one]
      refine (hv _).trans ?_
      unfold cap
      split
      · exact le_rfl
      · exact Real.exp_le_exp.mpr (Nat.le_ceil r)
    have hv' := (World.fin e).v.nonneg (a : ℂ)
    refine (mul_le_mul_of_nonneg_left hx' (pow_nonneg hv' m)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg hv' (cap_pos ..).le) (h p e)
  · intro g
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, Nat.cast_pow]
    have hb : ‖g x‖ ≤ Real.exp r := by
      change (World.inf g).v x ≤ _
      simpa [cap, Geo.StandardAt] using hv (.inf g)
    have ha' : (a : ℝ) ≤ Real.exp a :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) ha' m) hb
      (norm_nonneg _) (by positivity)).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have hm : (m : ℝ) ≤ r+1 := (Nat.ceil_lt_add_one hr).le
    linarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) a)]

namespace Recipe

variable [UnaryBasisAPI] {ι : Type} [Fintype ι] [DecidableEq ι]
  {c : Chart ι} {d D : ι → ℕ} {W : Type} [Fintype W]
  (r : Recipe c d D W)

lemma cost_nonneg : 0 ≤ r.cost E := by
  have h : ∀ i, 0 ≤ unaryErr E i := UnaryBasisAPI.err_nonneg E
  have hσ := sigmaCost_pos E
  exact add_nonneg (Finset.sum_nonneg (fun _ _ => h _))
    (add_nonneg (mul_nonneg (by positivity) hσ.le) (Finset.sum_nonneg (fun _ _ => h _)))

lemma cleared_exists [∀ i, NeZero (d i)] [∀ i, NeZero (D i)]
    (C : ℝ) (hC : ClearCost E C) (F : Amb) [NumberField F]
    (hw : ∀ g, Fixes g F → ∀ w, Stable E g (r.z w))
    (ha : ∀ g, Fixes g F → ∀ t i, Stable E g (aux c t i)) :
    ∃ A, (∃ s : ℂ, s ≠ 0 ∧ r.Represents E A s) ∧
      (∀ i j, A i j ∈ F) ∧
      (∀ i j, IsIntegral ℤ (A i j)) ∧
      (∀ i j (g : AutC), ‖g (A i j)‖ ≤ Real.exp (C * (r.cost E + 1))) := by
  obtain ⟨B,hB,hg,hv⟩ := r.matrix_exists E
  obtain ⟨n,hn,h⟩ := hC (r.cost E) (r.cost_nonneg E)
  have mem (i j) : B i j ∈ F :=
    mem_iff_fixed.mpr (fun g e => hg g (hw g e) (ha g e) i j)
  have bound (i j) := h F (B i j) (mem i j) (fun v => hv v i j)
  refine ⟨(n : ℂ) • B, ⟨_, Nat.cast_ne_zero.mpr hn.ne', hB.smul _⟩,
    fun i j => F.mul_mem (F.natCast_mem _) (mem i j),
    fun i j => (bound i j).1, fun i j => (bound i j).2⟩

end Recipe

end OAI.NumberTheory.BSD.C04.First.GeoInj

/-!
## Trace identity and two-way comparison

First change basis on directions; this respects weights in our
applications (identity or a uniform weight). Wall factors have
explicit order on generic rays. After cancellation, distinct
characters separate all summands.
-/

namespace OAI.NumberTheory.BSD.C04.First.GeoInj

open RankCircuits RankCircuits.EC
open Function Finset ShaFiniteness BSD.AG

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (c : Chart ι)

omit [Fintype ι] [DecidableEq ι] in
lemma Van.const_iff (β : ι → ℝ) (f : (ι → ℂ) → ℂ) (s : ℝ) (z : ℂ) (hz : z ≠ 0) :
    Van β (fun t => z * f t) s ↔ Van β f s :=
  ⟨fun h => by simpa [hz] using h.cmul z⁻¹, fun h => h.cmul z⟩

lemma Van.act_iff (β : ι → ℝ) (f : (ι → ℂ) → ℂ) (s : ℝ)
    (hβ : c.M = 1 ∨ ∀ i j, β i = β j) :
    Van β (fun t => f (c.act t)) s ↔ Van β f s := by
  rcases hβ with h|h
  · simp only [c.act_self h]
  let m : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := c.act
      map_add' := by intros; ext; simp [Chart.act_apply, sum_add_distrib]
      map_smul' := by
        intro z x; ext i
        change c.act (z • x) i = z • c.act x i
        simp [Chart.act_apply, mul_sum, mul_left_comm] }
  let e := (LinearEquiv.ofBijective m (move_bijective c.M c.det_M_ne)).toContinuousLinearEquiv
  refine Van.homeo e.toHomeomorph ?_
  intro d r
  change c.act (ray β d r) = ray β (c.act d) r
  ext i
  simp only [Chart.act_apply, ray, zsmul_eq_mul, sum_mul]
  exact sum_congr rfl fun j _ => by rw [h j i, mul_assoc]

variable (E : Geo)

/-- Unary trace of a sigma factor. -/
def hit (x z : Z) : ℂ → ℂ :=
  twistTr E.T 1 z E.T.sigma x

open Classical in
def wt (P : Pt) : ℕ := if P = 0 then 1 else 0

omit [Fintype ι] [DecidableEq ι] in
lemma hit_band (x z : Z) (β : ι → ℝ) (f : (ι → ℂ) → ℂ)
    (a b : ℝ) (ha : 0 < a) (h : Band β f a b) :
    Band β (fun t => hit E x z (f t))
      (a * wt (pr (x+z))) (b * wt (pr (x+z))) := by
  have hne : E.T.sigma ≠ 0 := by
    intro hs
    obtain ⟨P,hP⟩ := exists_ne (0 : Pt)
    exact hP (by rw [← pr_up P, ← E.T.sigma_eq_zero, hs]; rfl)
  have sec : E.T.Sec (1 : ℕ) 0 E.T.sigma := E.T.sec_sigma
  obtain ⟨k,hk,ho⟩ := sec_order E 1 E.T.sigma sec hne (pr (x+z))
  specialize ho (x+z) rfl
  have han := (sec.hol (x+z)).ana
  have ehk : k = 0 ↔ pr (x+z) ≠ 0 := by
    rw [← Nat.cast_eq_zero (R := ℕ∞), ← ho, han.analyticOrderAt_eq_zero]
    simp
  have ew : wt (pr (x+z)) = k := by
    unfold wt
    split
    next hz => have : k ≠ 0 := fun he => ehk.mp he hz; omega
    next hz => exact (ehk.mpr hz).symm
  rw [ew, mul_comm a, mul_comm b]
  simpa [hit, twistTr, div_eq_mul_inv] using
    (h.analytic_comp ha han ho).mul
      (Band.const _ (inv_ne_zero (phase.ne_zero z x)))

def guardVal (t : Fin c.b) (y : ι → Z) (u : ι → ℂ) : ℂ :=
  (∏ i, hit E (y i) 0 (u i)) * (∏ i, hit E (y i) (aux c t i) (u i))

lemma guard_band (t : Fin c.b) (y : ι → Z) (β : ι → ℝ) (hb : ∀ i, 0 < β i) :
    Band β (guardVal c E t y) 0 (2 * ∑ i, β i) := by
  have part (z : ι → Z) :
      Band β (fun u => ∏ i, hit E (y i) (z i) (u i)) (∑ _ : ι, 0) (∑ i, β i) := by
    refine Band.prod fun i _ => (hit_band E _ _ _ _ _ _ (hb i) (Band.coord i)).mono ?_ ?_
    · exact mul_nonneg (hb i).le (Nat.cast_nonneg _)
    · unfold wt
      split
      · simp
      · simpa using (hb i).le
  unfold guardVal
  simpa [ two_mul] using (part (fun _ => 0)).mul (part (aux c t))

lemma guard_period (l : ι → pr.ker) (t : Fin c.b) (y : ι → Z) (u : ι → ℂ) :
    guardVal c E t ((fun i => (l i).val) + y) u =
      (∏ i, mult (l i) (y i))^2 * chi c t l * guardVal c E t y u := by
  have hl (i) : pr (l i) = 0 := (l i).property
  simp only [guardVal, Pi.add_apply, hit,
    twistTr_period _ E.T.sec_sigma.per (hl _), zpow_one, Bichar.zero_right,
    one_pow, mul_one, prod_mul_distrib, chi]
  ring

namespace Recipe

variable {c} {d D : ι → ℕ} {W : Type} [Fintype W]
  (r : Recipe c d D W)

/-- Unscaled wall charge at a point. -/
def mass (P : ι → Pt) : ℝ :=
  ∑ w, (r.k w : ℝ) * wt (run (r.row w) P + pr (r.z w))

/-- Wall factors of the trace. -/
def walls (x : ι → Z) (u : ι → ℂ) : ℂ :=
  ∏ w, hit E (run (r.row w) x) (r.z w) (run (r.row w) u) ^ r.k w

lemma walls_band (x : ι → Z) (β : ι → ℝ) (lo hi : ℝ)
    (hlo : 0 < lo) (hmin : ∀ i, lo ≤ β i) (hmax : ∀ i, β i ≤ hi) :
    Band β (r.walls E x)
      (lo * r.mass (pr ∘ x)) (hi * r.mass (pr ∘ x)) := by
  rw [mass, mul_sum, mul_sum]
  unfold walls
  refine Band.prod fun w _ => ?_
  have row : Band β (run (r.row w)) lo hi := by
    obtain ⟨i,hi'⟩ := r.nonzero w
    unfold run
    simp only [zsmul_eq_mul]
    exact Band.linear hmin hmax _ ⟨i, Int.cast_ne_zero.mpr hi'⟩
  rw [mul_left_comm lo, mul_left_comm hi]
  rw [show run (r.row w) (pr ∘ x) = _ from run_map _ x pr, ← map_add]
  exact (hit_band E _ _ _ _ _ _ hlo row).pow _

variable [∀ i, NeZero (d i)]

lemma col_trace (j : Fin c.b × MI d) (x : ι → Z) (u : ι → ℂ) :
    tr E.T (fun i => D i) (r.col E j) x u =
      r.walls E x u * (guardVal c E j.1 (c.act x) (c.act u) *
        ∏ i, E.T.trace (d i) 0 (leaf E (d i) (j.2 i)) (c.act x i) (c.act u i)) := by
  rw [col, r.balance.trace _ (r.nodrift _)]
  simp only [Fintype.prod_sum_type, deg, offset, fn, axis, four, Sum.elim_inl, Sum.elim_inr,
    walls, guardVal, hit, twistTr_pow, twistTr_zero]
  rw [mul_assoc (∏ i, E.T.trace 1 _ _ (c.act x i) (c.act u i))]
  rfl

def summand (f : Fin c.b × MI d → ℂ) (t : Fin c.b) (y : ι → Z) (u : ι → ℂ) : ℂ :=
  guardVal c E t y u * germ E d (fun j => f (t,j)) y u

lemma summand_period (l : ι → pr.ker) (y : ι → Z) :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ (f : Fin c.b × MI d → ℂ) t u,
      summand E f t ((fun i => (l i).val) + y) u =
        z * (chi c t l * summand E f t y u) := by
  have hl (i) : pr (l i) = 0 := (l i).property
  refine ⟨(∏ i, mult (l i) (y i))^2 * (∏ i, mult (l i) (y i) ^ d i), ?_, ?_⟩
  · simp [prod_ne_zero_iff]
  · intro f t u
    rw [summand, guard_period, germ_period _ _ _ hl, summand]
    ring

namespace Represents

variable [∀ i, NeZero (D i)] {r E}
  {A : Matrix (Fin 1 × MI D) (Fin c.b × MI d) ℂ} {s : ℂ}

lemma trace (h : r.Represents E A s) (f : Fin c.b × MI d → ℂ) (x : ι → Z) (u : ι → ℂ) :
    germ E D (fun j => A.mulVec f (0,j)) x u =
      s * (r.walls E x u * ∑ t, summand E f t (c.act x) (c.act u)) := by
  rw [germ, h.eval]
  have e : s • ∑ j, f j • r.col E j =
      fun y => s * ∑ j, f j * r.col E j y := by
    ext; simp
  rw [e, tr_const_mul, tr_sum]
  simp_rw [tr_const_mul, r.col_trace]
  rw [Fintype.sum_prod_type]
  simp_rw [summand, germ_formula, mul_sum]
  exact sum_congr rfl fun t _ => sum_congr rfl fun j _ => by ring

lemma push (h : r.Represents E A s) (f : Fin c.b × MI d → ℂ)
    (β : ι → ℝ) (hβ : c.M = 1 ∨ ∀ i j, β i = β j)
    (lo hi : ℝ) (hlo : 0 < lo) (hmin : ∀ i, lo ≤ β i) (hmax : ∀ i, β i ≤ hi)
    (x : ι → Z) (p : ℝ)
    (hin : ∀ t, Van β (germ E d (fun j => f (t,j)) (c.act x)) p) :
    Van β (germ E D (fun j => A.mulVec f (0,j)) x) (p + lo * r.mass (pr ∘ x)) := by
  rw [funext (h.trace f x), add_comm]
  refine ((r.walls_band E x β lo hi hlo hmin hmax).van.mul ?_).cmul s
  refine Van.sum fun t _ => (Van.act_iff c _ _ _ hβ).mpr ?_
  have hg := guard_band c E t (c.act x) β (fun i => hlo.trans_le (hmin i))
  exact zero_add p ▸ (hg.van.mul (hin t))

lemma pull (h : r.Represents E A s) (hs : s ≠ 0) (f : Fin c.b × MI d → ℂ)
    (β : ι → ℝ) (hβ : c.M = 1 ∨ ∀ i j, β i = β j)
    (lo hi : ℝ) (hlo : 0 < lo) (hmin : ∀ i, lo ≤ β i) (hmax : ∀ i, β i ≤ hi)
    (y : ι → Z) (p : ℝ)
    (hout : ∀ x : ι → Z, c.act (pr ∘ x) = pr ∘ y →
      Van β (germ E D (fun j => A.mulVec f (0,j)) x)
        (p + 2 * ∑ i, β i + hi * r.mass (pr ∘ x)))
    (t : Fin c.b) :
    Van β (germ E d (fun j => f (t,j)) y) p := by
  have iso (l : ι → pr.ker) :
      Van β (fun u => ∑ j, chi c j l * summand E f j y u) (p + 2 * ∑ i, β i) := by
    obtain ⟨x,hx⟩ := (move_bijective (G := Z) c.M c.det_M_ne).2 ((fun i => (l i).val) + y)
    change c.act x = _ at hx
    have hpx : c.act (pr ∘ x) = pr ∘ y := by
      ext i
      have he : c.act (pr ∘ x) i = pr (c.act x i) := run_map _ x pr
      rw [he, hx, Pi.add_apply, map_add, show pr (l i) = 0 from (l i).property, zero_add]
      rfl
    specialize hout x hpx
    rw [funext (h.trace f x), Van.const_iff _ _ _ _ hs] at hout
    have hy : Van β (fun u => ∑ j, summand E f j (c.act x) u) (p + 2 * ∑ i, β i) := by
      rw [← Van.act_iff c _ _ _ hβ]
      exact (r.walls_band E x β lo hi hlo hmin hmax).cancel hout (by linarith)
    obtain ⟨z,hz,he⟩ := summand_period (c := c) (d := d) E l y
    rw [hx] at hy
    simp_rw [he, ← mul_sum] at hy
    exact (Van.const_iff _ _ _ _ hz).mp hy
  have ht := isolate (chi c) (chi_zero c) (chi_add c) (chi_injective c)
    (fun j => summand E f j y) iso t
  exact (guard_band c E t y β (fun i => hlo.trans_le (hmin i))).cancel ht (by linarith)

lemma injective [UnaryBasisAPI] [JetMatAPI] (h : r.Represents E A s) (hs : s ≠ 0)
    (F : Amb) [NumberField F] (p : Nat.Primes) : Injective A.mulVec := by
  suffices ker : ∀ f, A.mulVec f = 0 → f = 0 from
    fun _ _ e => sub_eq_zero.mp (ker _ (by rw [Matrix.mulVec_sub, e, sub_self]))
  intro f hf
  have hz : ∀ x u, germ E D (fun j => A.mulVec f (0,j)) x u = 0 := by
    intros
    rw [germ_formula, hf]; simp
  ext ⟨t,j⟩
  suffices e : (fun k => f (t,k)) = 0 from congrFun e j
  apply expand_injective E d
  rw [map_zero]
  refine (exact_test E d F p 0 (by simp) _ (fun _ => 1) (fun _ => zero_lt_one)).2 (fun q => ?_)
  refine h.pull hs f _ (.inr fun _ _ => rfl) 1 1 zero_lt_one
    (fun _ => le_rfl) (fun _ => le_rfl) 0 q (fun x _ => ?_) t
  rw [funext (hz x)]
  exact Van.zero

end Represents
end Recipe
end OAI.NumberTheory.BSD.C04.First.GeoInj
