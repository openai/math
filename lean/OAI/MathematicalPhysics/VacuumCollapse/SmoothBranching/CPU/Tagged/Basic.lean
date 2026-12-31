module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Tagged.Defs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.DualRat

/-! # Tagged polynomial calculus

For the quartet (logic or replay) WKB, Part V; e.g., the quartet row
and Writer source of Cr-s. See `Tagged.Defs` for the predicates.

* Algebra on `Shape`.
* Expansion and chain rule on ordinary and tag variables.
* The shared calculus: propagation of the graded tests (`Test.ok`, `Good`)
  through algebra and differentiation. `GoodReal` for ordinary real polynomials.
* Cost test, relating the shared calculus to our estimates (`Quality`).
  For instance, if `p` depends multilinearly on a slot with modulation
  `t`, evaluation can account separately for the cost of `p` and the cost
  (even growth) of the modulating factor; see `Quality.eval`.

Convention: "unit" as a grade means cost exponent zero. All TV and Hy
operations (like sums) are pointwise, e.g. we sum evaluated polynomials
at fixed inputs. Use `Good.cong` etc. to identify other expressions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Tagged

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Ultra.LocalTactic

open scoped ComplexConjugate

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {α : Type*}

section

variable {s s' : Finset (Fin 4)} {d e : ℕ} {p q : P ι} {i : Fin 4}

/-! ## Shape -/

namespace Shape

theorem mono (hp : Shape d s p) (h : d ≤ e) : Shape e s p where
  poly t := (hp.poly t).mono h
  low x _ _ h' := hp.low x fun j hj n hn => h' j hj n (hn.trans_le h)
  map_add := hp.map_add
  map_smul := hp.map_smul

theorem vanish (hp : Shape d s p) (hi : i ∈ s) (x) {t : Tags}
    (h : ∀ n < d, t i n = 0) : p x t = 0 := by
  have et : p x t = p x (Function.update t i ((0 : ℂ) • t i)) := by
    refine hp.low x fun j _ n hn => ?_
    rcases eq_or_ne j i with rfl | hne
    · simp [h n hn]
    · rw [Function.update_of_ne hne]
  rw [et, hp.map_smul _ _ hi, zero_mul]

theorem update_out (hp : Shape d s p) (hi : i ∉ s) (x t u) :
    p x (Function.update t i u) = p x t :=
  hp.low x fun _ hj _ _ => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]

theorem zero : Shape d s (fun _ _ => 0 : P ι) where
  poly _ := .zero
  low _ _ _ _ := rfl
  map_add _ _ _ _ _ _ := (zero_add _).symm
  map_smul _ _ _ _ _ _ := (mul_zero _).symm

theorem of_poly {f : (ι → ℝ) → ℂ} (h : Taylor.IsPoly d f) :
    Shape d ∅ (fun x _ => f x) where
  poly _ := h
  low _ _ _ _ := rfl
  map_add _ _ _ hi := (Finset.notMem_empty _ hi).elim
  map_smul _ _ _ hi := (Finset.notMem_empty _ hi).elim

theorem const (z : ℂ) : Shape d ∅ (fun _ _ => z : P ι) :=
  of_poly (.const _)

theorem proj (a : ι) : Shape 1 ∅ (fun x _ => x a) :=
  of_poly ((Taylor.IsPoly.proj a).clm Complex.ofRealCLM)

theorem tag (i : Fin 4) (n : ℕ) : Shape (n + 1) {i} (fun _ t => t i n : P ι) where
  poly _ := .const _
  low _ _ _ h := h i (Finset.mem_singleton_self i) n (Nat.lt_succ_self n)
  map_add _ _ j hj _ _ := by
    obtain rfl := Finset.mem_singleton.mp hj
    simp
  map_smul _ _ j hj _ _ := by
    obtain rfl := Finset.mem_singleton.mp hj
    simp

theorem add (hp : Shape d s p) (hq : Shape d s q) :
    Shape d s (fun x t => p x t + q x t) where
  poly t := (hp.poly t).add (hq.poly t)
  low x _ _ h := by rw [hp.low x h, hq.low x h]
  map_add _ _ _ hi _ _ := by rw [hp.map_add _ _ hi, hq.map_add _ _ hi, add_add_add_comm]
  map_smul _ _ _ hi _ _ := by rw [hp.map_smul _ _ hi, hq.map_smul _ _ hi, mul_add]

theorem neg (hp : Shape d s p) : Shape d s (fun x t => -p x t) where
  poly t := (hp.poly t).neg
  low x _ _ h := by rw [hp.low x h]
  map_add _ _ _ hi _ _ := by rw [hp.map_add _ _ hi, neg_add]
  map_smul _ _ _ hi _ _ := by rw [hp.map_smul _ _ hi, mul_neg]

theorem sub (hp : Shape d s p) (hq : Shape d s q) :
    Shape d s (fun x t => p x t - q x t) := by
  simp_rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem sum {u : Finset α} {f : α → P ι} (h : ∀ a ∈ u, Shape d s (f a)) :
    Shape d s (fun x t => ∑ a ∈ u, f a x t) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert a u ha ih =>
    rw [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert ha]
    exact h.1.add (ih h.2)

theorem mul (hp : Shape d s p) (hq : Shape e s' q) (h : Disjoint s s') :
    Shape (d + e) (s ∪ s') (fun x t => p x t * q x t) where
  poly t := (hp.poly t).bilinear (ContinuousLinearMap.mul ℝ ℂ) (hq.poly t)
  low x _ _ h' := by
    congr 1
    · exact hp.low x fun _ hi n hn => h' _ (Finset.mem_union_left _ hi) n
        (Nat.lt_add_right _ hn)
    · exact hq.low x fun _ hi n hn => h' _ (Finset.mem_union_right _ hi) n
        (Nat.lt_add_left _ hn)
  map_add _ _ _ hi _ _ := by
    rcases Finset.mem_union.mp hi with hi | hi
    · simp only [hp.map_add _ _ hi, hq.update_out (Finset.disjoint_left.mp h hi), add_mul]
    · simp only [hq.map_add _ _ hi, hp.update_out (Finset.disjoint_right.mp h hi), mul_add]
  map_smul _ _ _ hi _ _ := by
    rcases Finset.mem_union.mp hi with hi | hi
    · simp only [hp.map_smul _ _ hi, hq.update_out (Finset.disjoint_left.mp h hi), mul_assoc]
    · simp only [hq.map_smul _ _ hi, hp.update_out (Finset.disjoint_right.mp h hi)]
      exact mul_left_comm ..

theorem comp {f : (κ → ℝ) → ι → ℝ} (hp : Shape d s p) (hf : Taylor.IsPoly e f) :
    Shape (max d (d * e)) s (fun x t => p (f x) t) where
  poly t := ((hp.poly t).comp hf).mono (le_max_right ..)
  low _ _ _ h := hp.low _ fun j hj n hn => h j hj n (hn.trans_le (le_max_left ..))
  map_add _ := hp.map_add _
  map_smul _ := hp.map_smul _

protected theorem diff (hp : Shape d s p) (a : ι) : Shape d s (diff a p) where
  poly t := ((hp.poly t).mono (Nat.le_succ d)).pd a
  low _ _ _ h := by
    unfold Tagged.diff
    rw [funext (fun x => hp.low x h)]
  map_add x t _ hi u v := by
    unfold Tagged.diff
    rw [funext (fun y => hp.map_add y t hi u v)]
    exact pd_fun_add ((hp.poly _).differentiable x) ((hp.poly _).differentiable x)
  map_smul x t _ hi c u := by
    unfold Tagged.diff
    rw [funext (fun y => hp.map_smul y t hi c u)]
    exact pd_clm_comp (ContinuousLinearMap.mul ℝ ℂ c) ((hp.poly _).differentiable x)

theorem retag (hp : Shape d s p) (f : Fin 4 → ℕ → ℕ) (hde : d ≤ e)
    (hf : ∀ i ∈ s, ∀ n < d, f i n < e) :
    Shape e s (fun x t => p x (fun i n => t i (f i n))) := by
  have he (t : Tags) (j u) :
      (fun i n => Function.update t j u i (f i n)) =
        Function.update (fun i n => t i (f i n)) j (fun n => u (f j n)) :=
    funext (Function.apply_update (fun i v n => v (f i n)) t j u)
  refine ⟨fun t => (hp.poly _).mono hde, ?_, ?_, ?_⟩
  · exact fun x _ _ h => hp.low x fun _ hi _ hn => h _ hi _ (hf _ hi _ hn)
  · intro x t i hi u v
    simp only [he]
    exact hp.map_add x _ hi (fun n => u (f i n)) (fun n => v (f i n))
  · intro x t i hi c u
    simp only [he]
    exact hp.map_smul x _ hi c (fun n => u (f i n))

protected theorem shift (hp : Shape d s p) (i : Fin 4) : Shape (d + 1) s (shift i p) := by
  let f (j : Fin 4) (n : ℕ) := if j = i then n + 1 else n
  have e : Tagged.shift i p = fun x t => p x (fun j n => t j (f j n)) := by
    funext x t
    unfold Tagged.shift
    apply congrArg
    funext j n
    rw [Function.update_apply]
    rcases eq_or_ne j i with rfl | h
    · simp [f]
    · simp [f, h]
  rw [e]
  refine hp.retag f (Nat.le_succ d) fun _ _ _ hn => ?_
  dsimp [f]
  split <;> omega

protected theorem «conj» (hp : Shape d s p) :
    Shape d s (fun x t => conj (p x (fun i n => conj (t i n)))) := by
  let bar (t : ℕ → ℂ) (n) := conj (t n)
  have he (t : Tags) (j u) :
      (fun i n => conj (Function.update t j u i n)) =
        Function.update (fun i => bar (t i)) j (bar u) :=
    funext (Function.apply_update (fun _ => bar) t j u)
  refine ⟨fun _ => (hp.poly _).clm Complex.conjCLE.toContinuousLinearMap, ?_, ?_, ?_⟩
  · intro x t t' h
    exact congrArg _ (hp.low x fun _ hi _ hn => congrArg _ (h _ hi _ hn))
  · intro x t i hi u v
    simp only [he]
    have e : bar (u + v) = bar u + bar v := funext fun n => _root_.map_add conj (u n) (v n)
    rw [e, hp.map_add _ _ hi, _root_.map_add]
  · intro x t i hi c u
    simp only [he]
    have e : bar (c • u) = conj c • bar u := funext fun n => map_mul conj c (u n)
    rw [e, hp.map_smul _ _ hi, map_mul, starRingEnd_self_apply]

end Shape

/-! ## Expansion -/

def basis (n : Fin 4 → ℕ) : Tags :=
  fun i k => if k = n i then 1 else 0

def box (s : Finset (Fin 4)) (d : ℕ) : Finset (Fin 4 → ℕ) :=
  Fintype.piFinset (fun i => if i ∈ s then Finset.range d else {0})

/-- Coefficient of a tag monomial times an (unnormalized) monomial. -/
def coeff (p : P ι) (j : Multiset ι) (n : Fin 4 → ℕ) : ℂ :=
  Taylor.coeff (p · (basis n)) j * (Taylor.fact j : ℂ)⁻¹

theorem mem_box {n : Fin 4 → ℕ} :
    n ∈ box s d ↔ (∀ i ∈ s, n i < d) ∧ (∀ i ∉ s, n i = 0) := by
  rw [box, Fintype.mem_piFinset]
  constructor
  · exact fun h => ⟨fun i hi => by simpa [hi] using h i, fun i hi => by simpa [hi] using h i⟩
  · rintro ⟨h, h'⟩ i
    split
    · exact Finset.mem_range.mpr (h _ ‹_›)
    · exact Finset.mem_singleton.mpr (h' _ ‹_›)

theorem prod_tag_update (n : Fin 4 → ℕ) (t : Tags) (hi : i ∈ s) (u) :
    (∏ j ∈ s, Function.update t i u j (n j)) = u (n i) * ∏ j ∈ s.erase i, t j (n j) := by
  rw [← s.mul_prod_erase _ hi, Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun _ hj =>
    congrFun (Function.update_of_ne (Finset.mem_erase.mp hj).1 u t) _

namespace Shape

theorem prod_tag {n : Fin 4 → ℕ} (h : ∀ i ∈ s, n i < d) :
    Shape d s (fun _ t => ∏ i ∈ s, t i (n i) : P ι) where
  poly _ := .const _
  low _ _ _ e := Finset.prod_congr rfl fun _ hi => e _ hi _ (h _ hi)
  map_add _ _ _ hi _ _ := by simp only [prod_tag_update _ _ hi, Pi.add_apply, add_mul]
  map_smul _ _ _ hi _ _ := by
    simp only [prod_tag_update _ _ hi, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem expand_tags (hp : Shape d s p) (x t) :
    p x t = ∑ n ∈ box s d, p x (basis n) * ∏ i ∈ s, t i (n i) := by
  -- Extend multilinearly in the dummy slots.
  let q : P ι := fun x t => p x t * ∏ i ∈ sᶜ, t i 0
  have hq : Shape (d + 1) Finset.univ q := by
    rw [← s.union_compl]
    exact hp.mul (prod_tag (n := fun _ => 0) (fun _ _ => Nat.zero_lt_one)) disjoint_compl_right
  let f : MultilinearMap ℂ (fun _ : Fin 4 => ℕ → ℂ) ℂ :=
    .mk' (q x) (fun _ _ => hq.map_add x _ (Finset.mem_univ _))
      (fun _ _ => hq.map_smul x _ (Finset.mem_univ _))
  have hf (u : Tags) (h : ∀ i ∉ s, u i 0 = 1) : f u = p x u := by
    change p x u * ∏ i ∈ sᶜ, u i 0 = p x u
    rw [Finset.prod_eq_one (fun _ hi => h _ (Finset.mem_compl.mp hi)), mul_one]
  -- Expand each slot, truncating at d.
  let A (i : Fin 4) := if i ∈ s then Finset.range d else {0}
  let c (i : Fin 4) (j : ℕ) := if i ∈ s then t i j else 1
  let g (i : Fin 4) (j : ℕ) := c i j • (fun k => if k = j then (1 : ℂ) else 0)
  have e : p x t = f (fun i => ∑ j ∈ A i, g i j) := by
    rw [hf]
    · refine hp.low x fun i hi n hn => ?_
      simp [A, g, c, hi, mul_ite, hn]
    · intro i hi
      simp [A, g, c, hi]
  rw [e, f.map_sum_finset g A]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [show (fun i => g i (n i)) = (fun i => c i (n i) • basis n i) from rfl,
      f.map_smul_univ (fun i => c i (n i)) (basis n), hf, smul_eq_mul, mul_comm]
  · simp only [c, Finset.prod_ite_mem, Finset.univ_inter]
  · intro i hi
    simp [basis, (mem_box.mp hn).2 i hi]

theorem expand (hp : Shape d s p) (x t) :
    p x t = ∑ j ∈ Taylor.through ι d, ∑ n ∈ box s d,
      coeff p j n * Taylor.powMon j x * ∏ i ∈ s, t i (n i) := by
  rw [hp.expand_tags, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [(hp.poly (basis n)).eq_sum x, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.real_smul, Taylor.mon, coeff]
  push_cast
  ac_rfl

/-! ## Chain rule -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped ContDiff in
theorem contDiffAt (hp : Shape d s p) {m : ℕ∞ω} {x : E → ι → ℝ} {t : E → Tags} {z : E}
    (hx : ContDiffAt ℝ m x z)
    (ht : ∀ i ∈ s, ∀ n < d, ContDiffAt ℝ m (fun y => t y i n) z) :
    ContDiffAt ℝ m (fun y => p (x y) (t y)) z := by
  rw [funext fun y => hp.expand_tags (x y) (t y)]
  refine ContDiffAt.sum fun n hn => ((hp.poly _).contDiffAt.fun_comp z hx).mul ?_
  exact contDiffAt_prod fun i hi => ht i hi _ ((mem_box.mp hn).1 i hi)

private theorem diff_prod {f : α → E → ℂ} {u : Finset α} {z : E}
    (hf : ∀ i ∈ u, DifferentiableAt ℝ (f i) z) :
    DifferentiableAt ℝ (fun y => ∏ i ∈ u, f i y) z := by
  classical
  exact (HasFDerivAt.finsetProd (fun i hi => (hf i hi).hasFDerivAt)).differentiableAt

theorem differentiableAt (hp : Shape d s p) {x : E → ι → ℝ} {t : E → Tags} {z : E}
    (hx : DifferentiableAt ℝ x z)
    (ht : ∀ i ∈ s, ∀ n < d, DifferentiableAt ℝ (fun y => t y i n) z) :
    DifferentiableAt ℝ (fun y => p (x y) (t y)) z := by
  rw [funext fun y => hp.expand_tags (x y) (t y)]
  refine DifferentiableAt.fun_sum fun n hn =>
    (((hp.poly _).differentiable _).comp z hx).fun_mul ?_
  exact diff_prod fun i hi => ht i hi _ ((mem_box.mp hn).1 i hi)

variable {x : (κ → ℝ) → ι → ℝ} {t : (κ → ℝ) → Tags} {z : κ → ℝ} {k : κ}

theorem pd_eval (hp : Shape d s p)
    (hx : DifferentiableAt ℝ x z)
    (ht : ∀ i ∈ s, ∀ n < d, DifferentiableAt ℝ (fun y => t y i n) z) (k : κ) :
    pd k (fun y => p (x y) (t y)) z =
      (∑ a, (pd k x z a : ℂ) * diff a p (x z) (t z)) +
      ∑ i ∈ s, p (x z) (Function.update (t z) i (fun n => pd k (fun y => t y i n) z)) := by
  have hpx n : DifferentiableAt ℝ (fun y => p (x y) (basis n)) z :=
    ((hp.poly _).differentiable _).comp z hx
  have ht' n (hn : n ∈ box s d) i (hi : i ∈ s) :=
    ht i hi _ ((mem_box.mp hn).1 i hi)
  -- Expand both sides.
  rw [funext (fun y => hp.expand_tags (x y) (t y)), pd_fun_sum
    (fun n hn => (hpx n).fun_mul (diff_prod (ht' n hn)))]
  conv_rhs =>
    lhs
    arg 2
    ext a
    rw [(hp.diff a).expand_tags, Finset.mul_sum]
  conv_rhs =>
    rhs
    arg 2
    ext i
    rw [hp.expand_tags]
  rw [Finset.sum_comm, Finset.sum_comm (s := s), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  -- Ordinary product and chain rules.
  rw [pd_fun_mul (hpx n) (diff_prod (ht' n hn))]
  congr 1
  · rw [pd_fun_comp ((hp.poly _).differentiable _) hx, fderiv_apply_eq_sum_pd, Finset.sum_mul]
    simp only [Complex.real_smul, mul_assoc, Tagged.diff]
  · unfold pd
    rw [fderiv_finsetProd (ht' n hn), sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [prod_tag_update _ _ hi, smul_apply, smul_eq_mul]
    exact congrArg _ (mul_comm _ _)

theorem pd_shift_add (hp : Shape d s p)
    (hx : DifferentiableAt ℝ x z)
    (ht : ∀ i ∈ s, ∀ n < d, DifferentiableAt ℝ (fun y => t y i n) z)
    {a b : Fin 4 → ℂ}
    (h : ∀ i ∈ s, ∀ n < d, pd k (fun y => t y i n) z =
      a i * t z i n + b i * t z i (n + 1)) :
    pd k (fun y => p (x y) (t y)) z =
      (∑ c, (pd k x z c : ℂ) * diff c p (x z) (t z)) +
      ∑ i ∈ s, (a i * p (x z) (t z) + b i * shift i p (x z) (t z)) := by
  rw [hp.pd_eval hx ht]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  let u (n : ℕ) := t z i (n + 1)
  calc
    _ = p (x z) (Function.update (t z) i (a i • t z i + b i • u)) := by
      refine hp.low _ fun j _ n hn => ?_
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self, Function.update_self]
        exact h _ hi _ hn
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    _ = _ := by
      rw [hp.map_add _ _ hi, hp.map_smul _ _ hi, hp.map_smul _ _ hi, Function.update_eq_self]
      rfl

theorem pd_shift (hp : Shape d s p)
    (hx : DifferentiableAt ℝ x z)
    (ht : ∀ i ∈ s, ∀ n < d, DifferentiableAt ℝ (fun y => t y i n) z)
    {b : Fin 4 → ℂ}
    (h : ∀ i ∈ s, ∀ n < d, pd k (fun y => t y i n) z = b i * t z i (n + 1)) :
    pd k (fun y => p (x y) (t y)) z =
      (∑ c, (pd k x z c : ℂ) * diff c p (x z) (t z)) +
      ∑ i ∈ s, b i * shift i p (x z) (t z) := by
  rw [hp.pd_shift_add (a := fun _ => 0) (b := b) hx ht]
  · simp only [zero_mul, zero_add]
  · intro i hi n hn
    rw [h i hi n hn, zero_mul, zero_add]

end Shape

end

/-! ## Scalar tests -/

open Ultra

variable {l : ℕ} {T : Test l}

/-! `On` means truth on all active rows. -/

namespace Test.On

variable {p q : TV Prop}

theorem of_forall (h : ∀ [i : UIdx] [Row i], p) : T.On p :=
  Ev.of_forall (fun _ => h)

theorem of_ev {p : Hy Prop} (h : Ev p) : T.On p :=
  h.mono fun hi => fun _ => hi

theorem active : T.On T.active :=
  Ev.of_forall (fun h => h)

theorem mono (hp : T.On p) (h : ∀ [i : UIdx] [Row i], p → q) : T.On q :=
  Ev.mono hp fun hi => fun ha => h (hi ha)

theorem and (hp : T.On p) (hq : T.On q) : T.On (p ∧ q) :=
  Ev.mono (Ev.and hp hq) fun hi => fun ha => ⟨hi.1 ha, hi.2 ha⟩

theorem mp (hp : T.On p) (h : T.On (p → q)) : T.On q :=
  (hp.and h).mono fun h => h.2 h.1

theorem all {p : TV (α → Prop)} (h : T.On (∀ a, p a)) (a : TV α) : T.On (p a) :=
  h.mono fun h => h a

theorem of_all {p : TV (α → Prop)} (h : ∀ a : Hy α, T.On (p a)) : T.On (∀ a, p a) := by
  have : Ev (∀ a, ∀ [Row inferInstance], T.active → p a) := ev_forall.mpr h
  exact this.mono fun h => fun ha a => h a ha

end Test.On

/-- Hyperfinite induction with a local predicate, inside a fixed set
of standard cardinality. -/
theorem induction_subset [DecidableEq α] {s : Hy (Finset α)}
    (hcard : Std l s.card)
    (P : Hy (Finset α) → Prop)
    (hloc : Local l P)
    (h0 : P ∅)
    (hi : ∀ (i : Hy α) (u : Hy (Finset α)), Ev (i ∈ s) → Ev (u ⊆ s) →
      Ev (i ∉ u) → P u → P (insert i u)) : P s := by
  have loc : Local l (fun n : Hy ℕ => ∀ u : Hy (Finset α), Ev (u ⊆ s) → Ev (u.card = n) → P u) := by
    show_local [hloc]
  refine loc.induction ?_ ?_ _ hcard s (.of_forall (fun h => h)) (.of_forall rfl)
  · intro u _ hu
    exact (hloc.congr (hu.mono (fun h => Finset.card_eq_zero.mp h))).mpr h0
  · intro n _ ih u hus hu
    obtain ⟨i, hm⟩ := ev_exists.mp
      (hu.mono fun h => Finset.card_pos.mp (lt_of_lt_of_eq (Nat.succ_pos _) h.symm))
    have his : Ev (i ∈ s) := (hm.and hus).mono fun h => h.2 h.1
    have hsub : Ev (u.erase i ⊆ s) := hus.mono fun h => (Finset.erase_subset ..).trans h
    have hc : Ev ((u.erase i).card = n) := by
      filter_upwards [hm, hu] with k hm hu
      rw [Finset.card_erase_of_mem hm, hu]
      exact Nat.add_sub_cancel _ _
    refine (hloc.congr (hm.mono fun h => Finset.insert_erase h)).mp ?_
    exact hi i _ his hsub (.of_forall (Finset.notMem_erase _ _)) (ih _ hsub hc)

namespace Test.ok

variable {r r' : Hy ℝ} {x y : TV ℂ}

theorem cong (h : T.ok r x) (e : T.On (x = y)) : T.ok r y :=
  T.change' h e

theorem lower (h : T.ok r x) (e : Ev (r' ≤ r)) : T.ok r' x :=
  T.lower' h e

theorem cast (h : T.ok r x) (e : Ev (r = r')) : T.ok r' x :=
  h.lower (e.mono fun e => le_of_eq e.symm)

theorem zero : T.ok r 0 := T.zero'

theorem I : T.ok 0 Complex.I := T.I'

theorem ratCast {q : Hy ℚ} (hq : Std l q) : T.ok 0 q := T.rat' hq

theorem one : T.ok 0 1 :=
  (ratCast (.const 1)).cong (.of_forall (by simp))

theorem natCast {n : Hy ℕ} (hn : Std l n) : T.ok 0 n :=
  (ratCast (hn.map Nat.cast)).cong (.of_forall (by simp))

theorem intCast {n : Hy ℤ} (hn : Std l n) : T.ok 0 n :=
  (ratCast (hn.map Int.cast)).cong (.of_forall (by simp))

theorem «conj» (h : T.ok r x) : T.ok r (conj x) :=
  T.conj' h

theorem add (hx : T.ok r x) (hy : T.ok r y) : T.ok r (x + y) :=
  T.add' hx hy

theorem mul (hx : T.ok r x) (hy : T.ok r' y) : T.ok (r + r') (x * y) :=
  T.mul' hx hy

theorem unit_mul (hx : T.ok 0 x) (hy : T.ok r y) : T.ok r (x * y) :=
  (hx.mul hy).cast (.of_forall (zero_add _))

theorem mul_unit (hx : T.ok r x) (hy : T.ok 0 y) : T.ok r (x * y) :=
  (hx.mul hy).cast (.of_forall (add_zero _))

theorem neg (h : T.ok r x) : T.ok r (-x) :=
  ((ratCast (.const (-1))).unit_mul h).cong (.of_forall (by simp))

theorem sub (hx : T.ok r x) (hy : T.ok r y) : T.ok r (x - y) :=
  (hx.add hy.neg).cong (.of_forall (sub_eq_add_neg ..).symm)

theorem div_rat {q : Hy ℚ} (hx : T.ok r x) (hq : Std l q) : T.ok r (x / q) :=
  (hx.mul_unit (ratCast (hq.map (·⁻¹)))).cong (.of_forall (by simp [div_eq_mul_inv]))

theorem ite {p : Hy Prop} [∀ [UIdx], Decidable p]
    (hx : Ev p → T.ok r x) (hy : Ev (¬p) → T.ok r y) :
    T.ok r (if p then x else y) := by
  by_cases h : Ev p
  · exact (hx h).cong ((On.of_ev h).mono fun h => (ite_eq_left h).symm)
  · exact (hy (ev_not.mpr h)).cong ((On.of_ev (ev_not.mpr h)).mono fun h => (ite_eq_right h).symm)

theorem sum {s : Hy (Finset α)} {f : TV (α → ℂ)}
    (hs : Std l s.card) (hf : ∀ i : Hy α, Ev (i ∈ s) → T.ok r (f i)) :
    T.ok r (∑ i ∈ s, f i) := by
  classical
  refine induction_subset hs (fun s => T.ok r (∑ i ∈ s, f i)) (by show_local [T.loc]) ?_ ?_
  · exact zero.cong (.of_forall Finset.sum_empty.symm)
  · intro i u hi _ hn h
    exact ((hf i hi).add h).cong ((On.of_ev hn).mono fun hn => (Finset.sum_insert hn).symm)

theorem prod {s : Hy (Finset α)} {f : TV (α → ℂ)} {b : Hy (α → ℝ)}
    (hs : Std l s.card) (hf : ∀ i : Hy α, Ev (i ∈ s) → T.ok (b i) (f i)) :
    T.ok (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  refine induction_subset hs (fun s => T.ok (∑ i ∈ s, b i) (∏ i ∈ s, f i))
    (by show_local [T.loc]) ?_ ?_
  · simp only [Finset.sum_empty, Finset.prod_empty]; exact one
  · intro i u hi _ hn h
    refine (((hf i hi).mul h).cast (hn.mono fun hn => (Finset.sum_insert hn).symm)).cong ?_
    exact (On.of_ev hn).mono fun hn => (Finset.prod_insert hn).symm

theorem prod_unit {s : Hy (Finset α)} {f : TV (α → ℂ)}
    (hs : Std l s.card) (hf : ∀ i : Hy α, Ev (i ∈ s) → T.ok 0 (f i)) :
    T.ok 0 (∏ i ∈ s, f i) :=
  (prod (b := fun _ => 0) hs hf).cast (.of_forall (by simp))

theorem pow {n : Hy ℕ} (hx : T.ok r x) (hn : Std l n) :
    T.ok (n * r) (x ^ n) := by
  have h : Std l (Finset.range n).card := by ustd [hn]
  simpa using prod (b := fun _ => r) (f := fun _ => x) h (fun _ _ => hx)

theorem pow_unit {n : Hy ℕ} (hx : T.ok 0 x) (hn : Std l n) : T.ok 0 (x ^ n) :=
  (hx.pow hn).cast (.of_forall (mul_zero _))

theorem re (h : T.ok r x) : T.ok r x.re := by
  refine ((h.add h.conj).div_rat (.const 2)).cong (.of_forall ?_)
  intro i row
  rw [Complex.add_conj]
  push_cast
  ring

theorem im (h : T.ok r x) : T.ok r x.im :=
  (I.neg.unit_mul h).re.cong (.of_forall (by simp))

/-! Real arithmetic (with explicit coercion for the complex test). -/

variable {u v : TV ℝ}

theorem cong_real (h : T.ok r u) (e : T.On (u = v)) : T.ok r v :=
  h.cong (e.mono fun h => congrArg _ h)

theorem zero_real : T.ok r (Complex.ofReal 0) :=
  zero.cong (.of_forall Complex.ofReal_zero.symm)

theorem one_real : T.ok 0 (Complex.ofReal 1) :=
  one.cong (.of_forall (by simp))

theorem ratCast_real {q : Hy ℚ} (h : Std l q) : T.ok 0 (Complex.ofReal q) :=
  (ratCast h).cong (.of_forall (by simp))

theorem natCast_real {q : Hy ℕ} (h : Std l q) : T.ok 0 (Complex.ofReal q) :=
  (natCast h).cong (.of_forall (by simp))

theorem intCast_real {q : Hy ℤ} (h : Std l q) : T.ok 0 (Complex.ofReal q) :=
  (intCast h).cong (.of_forall (by simp))

theorem neg_real (h : T.ok r u) : T.ok r (Complex.ofReal (-u)) :=
  h.neg.cong (.of_forall (by simp))

theorem add_real (h : T.ok r u) (h' : T.ok r v) : T.ok r (Complex.ofReal (u + v)) :=
  (h.add h').cong (.of_forall (by simp))

theorem sub_real (h : T.ok r u) (h' : T.ok r v) : T.ok r (Complex.ofReal (u - v)) :=
  (h.sub h').cong (.of_forall (by simp))

theorem mul_real (h : T.ok r u) (h' : T.ok r' v) : T.ok (r + r') (Complex.ofReal (u * v)) :=
  (h.mul h').cong (.of_forall (by simp))

theorem mul_unit_real (h : T.ok r u) (h' : T.ok 0 v) : T.ok r (Complex.ofReal (u * v)) :=
  (h.mul_unit h').cong (.of_forall (by simp))

theorem unit_mul_real (h : T.ok 0 u) (h' : T.ok r v) : T.ok r (Complex.ofReal (u * v)) :=
  (h.unit_mul h').cong (.of_forall (by simp))

theorem pow_real {n : Hy ℕ} (h : T.ok r u) (hn : Std l n) : T.ok (n * r) (Complex.ofReal (u ^ n)) :=
  (h.pow hn).cong (.of_forall (by simp))

theorem pow_unit_real {n : Hy ℕ} (h : T.ok 0 u) (hn : Std l n) : T.ok 0 (Complex.ofReal (u ^ n)) :=
  (h.pow_unit hn).cong (.of_forall (by simp))

theorem sum_real {s : Hy (Finset α)} {f : TV (α → ℝ)}
    (hs : Std l s.card) (hf : ∀ i : Hy α, Ev (i ∈ s) → T.ok r (f i)) :
    T.ok r (Complex.ofReal (∑ i ∈ s, f i)) :=
  (sum (f := fun i => f i) hs hf).cong (.of_forall (by simp))

theorem prod_real {s : Hy (Finset α)} {f : TV (α → ℝ)} {b : Hy (α → ℝ)}
    (hs : Std l s.card) (hf : ∀ i : Hy α, Ev (i ∈ s) → T.ok (b i) (f i)) :
    T.ok (∑ i ∈ s, b i) (Complex.ofReal (∏ i ∈ s, f i)) :=
  (prod (f := fun i => f i) hs hf).cong (.of_forall (by simp))

theorem prod_unit_real {s : Hy (Finset α)} {f : TV (α → ℝ)}
    (hs : Std l s.card) (hf : ∀ i : Hy α, Ev (i ∈ s) → T.ok 0 (f i)) :
    T.ok 0 (Complex.ofReal (∏ i ∈ s, f i)) :=
  (prod_unit (f := fun i => f i) hs hf).cong (.of_forall (by simp))

end Test.ok

/-! ## The shared calculus -/

section

variable {s s' : Finset (Fin 4)} {r r' : Hy ℝ} {p q : TV (P ι)} {z : TV ℂ}

namespace Good

theorem cong (h : Good T s r p) (e : T.On (p = q)) : Good T s r q := by
  obtain ⟨d, hd, hs⟩ := h.1
  refine ⟨⟨d, hd, (hs.and e).mono fun h => (congrArg _ h.2).mp h.1⟩, ?_⟩
  intro x t hx ht
  exact (h.2 (x := x) (t := t) hx ht).cong (e.mono fun h => congrFun (congrFun h x) t)

theorem lower (h : Good T s r p) (e : Ev (r' ≤ r)) : Good T s r' p :=
  ⟨h.1, fun hx ht => (h.2 hx ht).lower e⟩

theorem cast (h : Good T s r p) (e : Ev (r = r')) : Good T s r' p :=
  h.lower (e.mono fun e => le_of_eq e.symm)

theorem zero : Good (ι := ι) T s r (fun _ _ => 0) :=
  ⟨⟨0, .const _, .of_forall Shape.zero⟩, fun _ _ => .zero⟩

theorem const (h : T.ok r z) : Good (ι := ι) T ∅ r (fun _ _ => z) :=
  ⟨⟨0, .const _, .of_forall (Shape.const _)⟩, fun _ _ => h⟩

theorem one : Good (ι := ι) T ∅ 0 (fun _ _ => 1) :=
  const .one

theorem proj (a : Hy ι) : Good T ∅ 0 (fun x _ => x a) :=
  ⟨⟨1, .const _, .of_forall (Shape.proj _)⟩, fun hx _ => hx a⟩

theorem tag (i : Fin 4) {n : Hy ℕ} (hn : Std l n) :
    Good (ι := ι) T {i} 0 (fun _ t => t i n) :=
  ⟨⟨n + 1, hn.map Nat.succ, .of_forall (Shape.tag _ _)⟩, fun _ ht => ht i n hn⟩

theorem add (hp : Good T s r p) (hq : Good T s r q) :
    Good T s r (fun x t => p x t + q x t) := by
  obtain ⟨d, hd, h⟩ := hp.1
  obtain ⟨e, he, k⟩ := hq.1
  refine ⟨⟨max d e, hd.map₂ he max, (h.and k).mono ?_⟩, ?_⟩
  · exact fun h => (h.1.mono (le_max_left ..)).add (h.2.mono (le_max_right ..))
  · exact fun hx ht => (hp.2 hx ht).add (hq.2 hx ht)

theorem neg (hp : Good T s r p) : Good T s r (fun x t => -p x t) := by
  obtain ⟨d, hd, h⟩ := hp.1
  exact ⟨⟨d, hd, h.mono Shape.neg⟩, fun hx ht => (hp.2 hx ht).neg⟩

theorem sub (hp : Good T s r p) (hq : Good T s r q) :
    Good T s r (fun x t => p x t - q x t) := by
  simp only [sub_eq_add_neg]
  exact hp.add hq.neg

theorem mul (hp : Good T s r p) (hq : Good T s' r' q) (hs : Disjoint s s') :
    Good T (s ∪ s') (r + r') (fun x t => p x t * q x t) := by
  obtain ⟨d, hd, h⟩ := hp.1
  obtain ⟨e, he, k⟩ := hq.1
  exact ⟨⟨d + e, hd.map₂ he Nat.add, (h.and k).mono fun h => h.1.mul h.2 hs⟩,
    fun hx ht => (hp.2 hx ht).mul (hq.2 hx ht)⟩

theorem empty_mul (hp : Good T ∅ r p) (hq : Good T s r' q) :
    Good T s (r + r') (fun x t => p x t * q x t) := by
  simpa only [Finset.empty_union] using hp.mul hq (by simp)

theorem mul_empty (hp : Good T s r p) (hq : Good T ∅ r' q) :
    Good T s (r + r') (fun x t => p x t * q x t) := by
  simpa only [Finset.union_empty] using hp.mul hq (by simp)

/-- Multiply by a good polynomial in no tags at unit cost (i.e. exponent zero). -/
theorem mul_unit (hp : Good T s r p) (hq : Good T ∅ 0 q) :
    Good T s r (fun x t => p x t * q x t) :=
  (hp.mul_empty hq).cast (.of_forall (add_zero _))

theorem unit_mul (hp : Good T ∅ 0 p) (hq : Good T s r q) :
    Good T s r (fun x t => p x t * q x t) :=
  (hp.empty_mul hq).cast (.of_forall (zero_add _))

theorem sum {u : Hy (Finset α)} {f : TV (α → P ι)}
    (hu : Std l u.card) (hf : ∀ i : Hy α, Ev (i ∈ u) → Good T s r (f i)) :
    Good T s r (fun x t => ∑ i ∈ u, f i x t) := by
  classical
  refine induction_subset hu (fun u => Good T s r (fun x t => ∑ i ∈ u, f i x t))
    (by show_local [good_local (ι := ι) T s]) ?_ ?_
  · simp only [Finset.sum_empty]
    exact zero
  · intro i v hi _ hn hv
    exact ((hf i hi).add hv).cong ((Test.On.of_ev hn).mono fun hn =>
      funext fun _ => funext fun _ => by dsimp; rw [Finset.sum_insert hn])

theorem prod {u : Hy (Finset α)} {f : TV (α → P ι)} {b : Hy (α → ℝ)}
    (hu : Std l u.card) (hf : ∀ i : Hy α, Ev (i ∈ u) → Good T ∅ (b i) (f i)) :
    Good T ∅ (∑ i ∈ u, b i) (fun x t => ∏ i ∈ u, f i x t) := by
  classical
  refine induction_subset hu (fun u => Good T ∅ (∑ i ∈ u, b i) (fun x t => ∏ i ∈ u, f i x t))
    (by show_local [good_local (ι := ι) T ∅]) ?_ ?_
  · simp only [Finset.sum_empty, Finset.prod_empty]
    exact one
  · intro i v hi _ hn hv
    refine (((hf i hi).mul_empty hv).cast (hn.mono fun hn => (Finset.sum_insert hn).symm)).cong ?_
    exact (Test.On.of_ev hn).mono fun hn => funext fun _ => funext fun _ =>
      by dsimp; rw [Finset.prod_insert hn]

theorem prod_unit {u : Hy (Finset α)} {f : TV (α → P ι)}
    (hu : Std l u.card) (hf : ∀ i : Hy α, Ev (i ∈ u) → Good T ∅ 0 (f i)) :
    Good T ∅ 0 (fun x t => ∏ i ∈ u, f i x t) :=
  (prod (b := fun _ => 0) hu hf).cast (.of_forall (by simp))

theorem pow {n : Hy ℕ} (hp : Good T ∅ r p) (hn : Std l n) :
    Good T ∅ (n * r) (fun x t => p x t ^ n) := by
  have h : Std l (Finset.range n).card := by ustd [hn]
  simpa using prod (b := fun _ => r) (f := fun _ => p) h (fun _ _ => hp)

theorem pow_unit {n : Hy ℕ} (hp : Good T ∅ 0 p) (hn : Std l n) :
    Good T ∅ 0 (fun x t => p x t ^ n) :=
  (hp.pow hn).cast (.of_forall (mul_zero _))

/-- Product over an ordinary finite set, with disjoint slots. -/
theorem prod_slots {u : Finset α} {f : TV (α → P ι)} {b : Hy (α → ℝ)}
    {σ : α → Finset (Fin 4)}
    (hu : (u : Set α).PairwiseDisjoint σ)
    (hf : ∀ i ∈ u, Good T (σ i) (b i) (f i)) :
    Good T (u.biUnion σ) (∑ i ∈ u, b i) (fun x t => ∏ i ∈ u, f i x t) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.biUnion_empty, Finset.sum_empty, Finset.prod_empty]
    exact one
  | @insert i u hi ih =>
    rw [Finset.forall_mem_insert] at hf
    have hu' : (u : Set α).PairwiseDisjoint σ :=
      hu.subset (Finset.coe_subset.mpr (Finset.subset_insert _ _))
    simp only [Finset.biUnion_insert, Finset.sum_insert hi, Finset.prod_insert hi]
    refine hf.1.mul (ih hu' hf.2) ?_
    refine (Finset.disjoint_biUnion_right _ _ _).mpr fun j hj => ?_
    exact hu (Finset.mem_insert_self i u) (Finset.mem_insert_of_mem hj)
      (Ne.symm (ne_of_mem_of_not_mem hj hi))

/-! ### Transforming the slots -/

protected theorem «conj» (hp : Good T s r p) :
    Good T s r (fun x t => conj (p x (fun i n => conj (t i n)))) := by
  obtain ⟨d, hd, h⟩ := hp.1
  refine ⟨⟨d, hd, h.mono Shape.conj⟩, ?_⟩
  intro x t hx ht
  exact (hp.2 (t := fun i n => conj (t i n)) hx (fun i n hn => (ht i n hn).conj)).conj

protected theorem shift (hp : Good T s r p) (i : Hy (Fin 4)) :
    Good T s r (shift i p) := by
  obtain ⟨d, hd, h⟩ := hp.1
  refine ⟨⟨d + 1, hd.map Nat.succ, h.mono (fun h => h.shift _)⟩, ?_⟩
  intro x t hx ht
  refine hp.2 (t := Function.update t i (fun n => t i (n + 1))) hx ?_
  intro j n hn
  by_cases he : Ev (j = i)
  · exact (ht i _ (hn.map Nat.succ)).cong ((Test.On.of_ev he).mono
      (fun he => by dsimp; rw [he, Function.update_self]))
  · exact (ht j n hn).cong ((Test.On.of_ev (ev_not.mpr he)).mono
      (fun he => by rw [Function.update_of_ne he]))

end Good

/-! ### Coefficients, differentiation and grading

Use simplex interpolation with rational weights to isolate coefficients
at no cost in the generic calculus. -/

theorem std_mem {s : Hy (Finset α)} {a : Hy α} (hs : Std l s) (ha : Ev (a ∈ s)) :
    Std l a :=
  (hs.map (fun s => (s : Set α))).of_mem_finite (.of_forall s.finite_toSet) ha

theorem finite_eq [Finite α] (a : Hy α) : ∃ b : α, Ev (a = b) := by
  let := Fintype.ofFinite α
  exact std_zero_iff.mp (std_mem (.const Finset.univ) (.of_forall (Finset.mem_univ _)))

theorem std_fin [Finite α] (a : Hy α) : Std l a :=
  (std_zero_iff.mpr (finite_eq a)).mono (Nat.zero_le l)

variable {x : TV (ι → ℝ)}

namespace Test.ok

theorem rational {x : Hy ℝ} (hx : Std l x)
    (hq : Ev (∃ q : ℚ, (q : ℝ) = x)) : T.ok 0 x := by
  obtain ⟨q, hs, he⟩ := (hx.map (fun x (q : ℚ) => (q : ℝ) = x)).ev_exists.mp hq
  exact (ratCast_real hs).cong_real (.of_ev he)

theorem powMon {j : Hy (Multiset ι)}
    (hj : Std l j) (hx : ∀ i : Hy ι, T.ok 0 (x i)) :
    T.ok 0 (Taylor.powMon j x) := by
  simp only [Taylor.powMon_eq_prod]
  refine prod_unit_real (Std.const _) ?_
  exact fun i _ => (hx i).pow_unit_real (by ustd [hj, std_fin (l := l) i])

theorem taylor_coeff_nodes {f : TV ((ι → ℝ) → ℂ)} {j : Hy (Multiset ι)} {d : Hy ℕ}
    (hd : Std l d) (hf : T.On (Taylor.IsPoly d f))
    (h : ∀ a : Hy (Multiset ι), Std l a → T.ok r (f (Taylor.node a)))
    (hj : Std l j) :
    T.ok r (Taylor.coeff f j) := by
  suffices hs : T.ok r (∑ a ∈ Taylor.through ι d, Taylor.dual d j a • f (Taylor.node a)) from
    hs.cong (hf.mono fun hf => (hf.coeff_eq_sum j).symm)
  refine sum (by ustd [hd]) ?_
  intro a ha
  have has : Std l a := std_mem (hd.map (Taylor.through ι)) ha
  have hdual : T.ok 0 (Taylor.dual d j a) :=
    rational (by ustd [hd, hj, has])
      (ha.mono fun ha => Taylor.dual_rat (Taylor.mem_through.mp ha) j)
  simp only [Complex.real_smul]
  exact hdual.unit_mul (h a has)

theorem node {a : Hy (Multiset ι)} (ha : Std l a) (i : Hy ι) :
    T.ok 0 (Taylor.node a i) :=
  natCast_real (by ustd [ha, std_fin (l := l) i])

theorem taylor_coeff {f : TV ((ι → ℝ) → ℂ)} {j : Hy (Multiset ι)} {d : Hy ℕ}
    (hd : Std l d) (hf : T.On (Taylor.IsPoly d f))
    (h : ∀ x : TV (ι → ℝ), (∀ i : Hy ι, T.ok 0 (x i)) → T.ok r (f x))
    (hj : Std l j) :
    T.ok r (Taylor.coeff f j) := by
  exact taylor_coeff_nodes hd hf (fun _ ha => h _ (node ha)) hj

theorem coeff_nodes {d : Hy ℕ} (hd : Std l d) (hp : T.On (Shape d s p))
    (n : Hy (Fin 4 → ℕ))
    (h : ∀ a : Hy (Multiset ι), Std l a → T.ok r (p (Taylor.node a) (basis n)))
    (j : Hy (Multiset ι)) :
    T.ok r (coeff p j n) := by
  by_cases hj : Ev (j ∈ Taylor.through ι d)
  · have hs := std_mem (hd.map (Taylor.through ι)) hj
    have hc : T.ok r (Taylor.coeff (fun x => p x (basis n)) j) :=
      taylor_coeff_nodes hd (hp.mono fun hp => hp.poly _) h hs
    exact (hc.div_rat (hs.map (fun j => (Taylor.fact j : ℚ)))).cong
      (.of_forall (by simp [div_eq_mul_inv, coeff]))
  · refine zero.cong ((hp.and (.of_ev (ev_not.mpr hj))).mono ?_)
    intro i row hp
    rw [coeff, Taylor.IsPolyOn.coeff_zero (hp.1.poly _) hp.2, zero_mul]

protected theorem pd {f : TV ((ι → ℝ) → ℂ)} {d : Hy ℕ}
    (hd : Std l d) (hf : T.On (Taylor.IsPoly d f))
    (h : ∀ x : TV (ι → ℝ), (∀ i : Hy ι, T.ok 0 (x i)) → T.ok r (f x))
    (hx : ∀ i : Hy ι, T.ok 0 (x i)) (a : Hy ι) :
    T.ok r (pd a f x) := by
  have hc : T.ok r (Taylor.coeff (fun y => f (x + y)) {a}) :=
    taylor_coeff hd (hf.mono fun hf => hf.translate x)
      (fun y hy => h (x + y) (fun i => (hx i).add_real (hy i)))
      ((std_fin a).map (fun a => ({a} : Multiset ι)))
  simpa [Taylor.coeff_translate, pds_cons, pds_nil] using hc

end Test.ok

namespace Good

protected theorem diff (hp : Good T s r p) (a : Hy ι) : Good T s r (diff a p) := by
  obtain ⟨d, hd, h⟩ := hp.1
  refine ⟨⟨d, hd, h.mono (fun h => h.diff _)⟩, ?_⟩
  intro x t hx ht
  exact Test.ok.pd (f := fun y => p y t) hd (h.mono fun h => h.poly t)
    (fun _ hy => hp.2 hy ht) hx a

protected theorem coeff (hp : Good T s r p)
    (j : Hy (Multiset ι)) (n : Hy (Fin 4 → ℕ)) : T.ok r (coeff p j n) := by
  obtain ⟨d, hd, h⟩ := hp.1
  refine Test.ok.coeff_nodes hd h n (fun a ha => hp.2 (Test.ok.node ha) ?_) j
  intro i k _
  exact Test.ok.ite (p := k = n i) (fun _ => .one) (fun _ => .zero)

variable {t : TV Tags} {d : Hy ℕ}

theorem eval_of_coeff
    (hd : Std l d) (hs : T.On (Shape d s p))
    (hc : ∀ j : Hy (Multiset ι), Ev (j ∈ Taylor.through ι d) →
      ∀ n : Hy (Fin 4 → ℕ), Ev (n ∈ box s d) → T.ok r (coeff p j n))
    (hx : ∀ i : Hy ι, T.ok 0 (x i)) (b : Hy (Fin 4 → ℝ))
    (ht : ∀ i : Hy (Fin 4), Ev (i ∈ s) → ∀ n : Hy ℕ, Ev (n < d) → T.ok (b i) (t i n)) :
    T.ok (r + ∑ i ∈ s, b i) (p x t) := by
  refine Test.ok.cong ?_ (hs.mono fun h => (h.expand x t).symm)
  refine Test.ok.sum (by ustd [hd]) ?_
  intro j hj
  have hj' := std_mem (hd.map (Taylor.through ι)) hj
  refine Test.ok.sum (by ustd [hd]) ?_
  intro n hn
  refine ((hc j hj n hn).mul_unit (.powMon hj' hx)).mul ?_
  refine Test.ok.prod (.const _) ?_
  intro i hi
  exact ht i hi (n i) ((hn.and hi).mono fun h => (mem_box.mp h.1).1 i h.2)

theorem of_coeff (hd : Std l d) (hs : T.On (Shape d s p))
    (hc : ∀ j : Hy (Multiset ι), Ev (j ∈ Taylor.through ι d) →
      ∀ n : Hy (Fin 4 → ℕ), Ev (n ∈ box s d) → T.ok r (coeff p j n)) :
    Good T s r p := by
  refine ⟨⟨d, hd, hs⟩, ?_⟩
  intro x t hx ht
  refine (eval_of_coeff hd hs hc hx (fun _ => 0) ?_).cast (.of_forall (by simp))
  exact fun i _ n hn => ht i n (hd.of_le (hn.mono fun h => h.le))

theorem of_nodes (hd : Std l d) (hs : T.On (Shape d s p))
    (h : ∀ a : Hy (Multiset ι), Std l a → ∀ n : Hy (Fin 4 → ℕ), Std l n →
      T.ok r (p (Taylor.node a) (basis n))) :
    Good T s r p := by
  refine of_coeff hd hs (fun j _ n hn => Test.ok.coeff_nodes hd hs n ?_ j)
  exact fun a ha => h a ha n (std_mem (hd.map (box s)) hn)

theorem eval (hp : Good T s r p)
    (hx : ∀ i : Hy ι, T.ok 0 (x i)) (b : Hy (Fin 4 → ℝ))
    (ht : ∀ i : Hy (Fin 4), Ev (i ∈ s) → ∀ n : Hy ℕ, Std l n → T.ok (b i) (t i n)) :
    T.ok (r + ∑ i ∈ s, b i) (p x t) := by
  obtain ⟨d, hd, h⟩ := hp.1
  exact eval_of_coeff hd h (fun j _ n _ => hp.coeff j n) hx b
    (fun i hi n hn => ht i hi n (hd.of_le (hn.mono fun h => h.le)))

/-! ### Ordinary polynomials (no tags) -/

theorem of_poly {f : TV ((ι → ℝ) → ℂ)}
    (hd : Std l d) (hs : T.On (Taylor.IsPoly d f))
    (h : ∀ x : TV (ι → ℝ), (∀ i : Hy ι, T.ok 0 (x i)) → T.ok r (f x)) :
    Good T ∅ r (fun x _ => f x) :=
  ⟨⟨d, hd, hs.mono Shape.of_poly⟩, fun hx _ => h _ hx⟩

theorem eval_empty {f : TV ((ι → ℝ) → ℂ)} (hf : Good T ∅ r (fun x _ => f x))
    (hx : ∀ i : Hy ι, T.ok 0 (x i)) : T.ok r (f x) :=
  hf.2 (t := fun _ _ => 0) hx fun _ _ _ => .zero

theorem freeze_tags (hp : Good T s r p)
    (ht : ∀ i : Hy (Fin 4), ∀ n : Hy ℕ, Std l n → T.ok 0 (t i n)) :
    Good T ∅ r (fun x _ => p x t) := by
  obtain ⟨d, hd, h⟩ := hp.1
  exact of_poly hd (h.mono fun h => h.poly t) (fun _ hx => hp.2 hx ht)

end Good

/-- Specialization of `Good` to ordinary real polynomials. -/
def GoodReal (T : Test l) (r : Hy ℝ) (f : TV ((ι → ℝ) → ℝ)) : Prop :=
  Good T ∅ r (fun x _ => f x)

variable {f g : TV ((ι → ℝ) → ℝ)}

namespace GoodReal

theorem good (hf : GoodReal T r f) : Good T ∅ r (fun x _ => f x) := hf

theorem poly (hf : GoodReal T r f) : ∃ d : Hy ℕ, Std l d ∧ T.On (Taylor.IsPoly d f) := by
  obtain ⟨d, hd, h⟩ := hf.good.1
  exact ⟨d, hd, h.mono fun h => (h.poly 0).clm Complex.reCLM⟩

theorem eval (hf : GoodReal T r f) (hx : ∀ i : Hy ι, T.ok 0 (x i)) :
    T.ok r (f x) :=
  Good.eval_empty hf hx

theorem of_poly {d : Hy ℕ} (hd : Std l d) (hs : T.On (Taylor.IsPoly d f))
    (h : ∀ x : TV (ι → ℝ), (∀ i : Hy ι, T.ok 0 (x i)) → T.ok r (f x)) :
    GoodReal T r f :=
  Good.of_poly hd (hs.mono fun h => h.clm Complex.ofRealCLM) h

theorem of_nodes {d : Hy ℕ} (hd : Std l d) (hs : T.On (Taylor.IsPoly d f))
    (h : ∀ a : Hy (Multiset ι), Std l a → T.ok r (f (Taylor.node a))) :
    GoodReal T r f :=
  Good.of_nodes hd (hs.mono fun h => Shape.of_poly (h.clm Complex.ofRealCLM))
    (fun a ha _ _ => h a ha)

theorem of_good {f : TV ((ι → ℝ) → ℝ)} {p : TV (P ι)}
    (h : Good T ∅ r p) (e : T.On (∀ x t, p x t = f x)) : GoodReal T r f :=
  h.cong (e.mono fun e => funext fun x => funext (e x))

theorem cong (h : GoodReal T r f) (e : T.On (f = g)) : GoodReal T r g :=
  of_good h.good (e.mono fun e x _ => congrArg _ (congrFun e x))

theorem lower (h : GoodReal T r f) (e : Ev (r' ≤ r)) : GoodReal T r' f := h.good.lower e

theorem cast (h : GoodReal T r f) (e : Ev (r = r')) : GoodReal T r' f := h.good.cast e

theorem const {z : TV ℝ} (h : T.ok r z) : GoodReal (ι := ι) T r (fun _ => z) :=
  Good.const h

theorem proj (a : Hy ι) : GoodReal T 0 (fun x => x a) := Good.proj a

theorem zero : GoodReal (ι := ι) T r (fun _ => 0) := const .zero_real

theorem one : GoodReal (ι := ι) T 0 (fun _ => 1) := const .one_real

theorem add (hf : GoodReal T r f) (hg : GoodReal T r g) :
    GoodReal T r (fun x => f x + g x) :=
  of_good (hf.good.add hg.good) (.of_forall (by simp))

theorem sub (hf : GoodReal T r f) (hg : GoodReal T r g) :
    GoodReal T r (fun x => f x - g x) :=
  of_good (hf.good.sub hg.good) (.of_forall (by simp))

theorem mul (hf : GoodReal T r f) (hg : GoodReal T r' g) :
    GoodReal T (r + r') (fun x => f x * g x) :=
  of_good (hf.good.mul_empty hg.good) (.of_forall (by simp))

theorem unit_mul (hf : GoodReal T 0 f) (hg : GoodReal T r g) :
    GoodReal T r (fun x => f x * g x) :=
  of_good (hf.good.unit_mul hg.good) (.of_forall (by simp))

theorem mul_unit (hf : GoodReal T r f) (hg : GoodReal T 0 g) :
    GoodReal T r (fun x => f x * g x) :=
  of_good (hf.good.mul_unit hg.good) (.of_forall (by simp))

theorem neg (hf : GoodReal T r f) : GoodReal T r (fun x => -f x) :=
  of_good hf.good.neg (.of_forall (by simp))

theorem pow {n : Hy ℕ} (hf : GoodReal T r f) (hn : Std l n) :
    GoodReal T (n * r) (fun x => f x ^ n) :=
  of_good (hf.good.pow hn) (.of_forall (by simp))

theorem pow_unit {n : Hy ℕ} (hf : GoodReal T 0 f) (hn : Std l n) :
    GoodReal T 0 (fun x => f x ^ n) :=
  of_good (hf.good.pow_unit hn) (.of_forall (by simp))

theorem sum {u : Hy (Finset α)} {f : TV (α → (ι → ℝ) → ℝ)}
    (hu : Std l u.card) (hf : ∀ i : Hy α, Ev (i ∈ u) → GoodReal T r (f i)) :
    GoodReal T r (fun x => ∑ i ∈ u, f i x) :=
  of_good (Good.sum (f := fun i x _ => f i x) hu hf) (.of_forall (by simp))

theorem prod {u : Hy (Finset α)} {f : TV (α → (ι → ℝ) → ℝ)} {b : Hy (α → ℝ)}
    (hu : Std l u.card) (hf : ∀ i : Hy α, Ev (i ∈ u) → GoodReal T (b i) (f i)) :
    GoodReal T (∑ i ∈ u, b i) (fun x => ∏ i ∈ u, f i x) :=
  of_good (Good.prod (f := fun i x _ => f i x) hu hf) (.of_forall (by simp))

theorem prod_unit {u : Hy (Finset α)} {f : TV (α → (ι → ℝ) → ℝ)}
    (hu : Std l u.card) (hf : ∀ i : Hy α, Ev (i ∈ u) → GoodReal T 0 (f i)) :
    GoodReal T 0 (fun x => ∏ i ∈ u, f i x) :=
  of_good (Good.prod_unit (f := fun i x _ => f i x) hu hf) (.of_forall (by simp))

protected theorem pd (hf : GoodReal T r f) (a : Hy ι) : GoodReal T r (pd a f) := by
  obtain ⟨_, _, h⟩ := hf.poly
  exact of_good (hf.good.diff a) (h.mono fun h x _ =>
    pd_clm_comp Complex.ofRealCLM (h.differentiable x))

theorem powMon {j : Hy (Multiset ι)} (hj : Std l j) :
    GoodReal T 0 (Taylor.powMon j) :=
  of_poly (hj.map Multiset.card) (.of_forall (Taylor.IsPoly.powMon _))
    (fun _ hx => .powMon hj hx)

end GoodReal

theorem Good.re {f : TV ((ι → ℝ) → ℂ)} (hf : Good T ∅ r (fun x _ => f x)) :
    GoodReal T r (fun x => (f x).re) := by
  obtain ⟨_, hd, h⟩ := hf.1
  exact .of_poly hd (h.mono fun h => (h.poly 0).clm Complex.reCLM)
    (fun _ hx => (hf.eval_empty hx).re)

theorem Good.im {f : TV ((ι → ℝ) → ℂ)} (hf : Good T ∅ r (fun x _ => f x)) :
    GoodReal T r (fun x => (f x).im) := by
  obtain ⟨_, hd, h⟩ := hf.1
  exact .of_poly hd (h.mono fun h => (h.poly 0).clm Complex.imCLM)
    (fun _ hx => (hf.eval_empty hx).im)

/-! ### Substitution -/

variable {u : TV ((κ → ℝ) → ι → ℝ)}

omit [DecidableEq ι] in
theorem GoodReal.poly_pi (h : ∀ i : Hy ι, GoodReal T r (fun x => u x i)) :
    ∃ d : Hy ℕ, Std l d ∧ T.On (Taylor.IsPoly d u) := by
  obtain ⟨d, hd, h⟩ := std_uniformize (k := l)
    (fun d i => ∀ [Row inferInstance], T.active → Taylor.IsPoly d (fun x => u x i))
    (.of_forall (fun _ _ _ hle hm => fun ha => (hm ha).mono hle))
    (fun i => (h i).poly)
  exact ⟨d, hd, h.mono fun h => fun ha => .pi fun i => h i ha⟩

theorem Good.comp (hp : Good T s r p) (hu : ∀ i : Hy ι, GoodReal T 0 (fun x => u x i)) :
    Good T s r (fun x t => p (u x) t) := by
  obtain ⟨d, hd, h⟩ := hp.1
  obtain ⟨e, he, k⟩ := GoodReal.poly_pi hu
  refine ⟨⟨max d (d * e), by ustd [hd, he], (h.and k).mono (fun h => h.1.comp h.2)⟩, ?_⟩
  intro x t hx ht
  exact hp.2 (x := u x) (fun i => (hu i).eval hx) ht

theorem GoodReal.comp (hf : GoodReal T r f) (hu : ∀ i : Hy ι, GoodReal T 0 (fun x => u x i)) :
    GoodReal T r (fun x => f (u x)) :=
  hf.good.comp hu

end

/-! ## Quality: specializing to costs -/

open Param

variable {p q : Hy (P ι)} {s s' : Finset (Fin 4)} {m : ℕ} {r r' : Hy ℝ}

theorem Fits.cong (hp : Fits l s p) (e : Ev (p = q)) : Fits l s q := by
  obtain ⟨d, hd, hs⟩ := hp
  exact ⟨d, hd, (hs.and e).mono fun h => (congrArg _ h.2).mp h.1⟩

theorem Fits.mono (hp : Fits l s p) (h : l ≤ m) : Fits m s p := by
  obtain ⟨d, hd, hs⟩ := hp
  exact ⟨d, hd.mono h, hs⟩

variable [Scale]

theorem Quality.cong (hp : Quality l s r p) (e : Ev (p = q)) :
    Quality l s r q := by
  refine ⟨hp.1.cong e, ?_⟩
  intro x t hx ht
  exact (sub.of_bound (.of_ev_eq (e.mono fun e => by dsimp; rw [e]))).trans (hp.2 hx ht)

theorem Quality.mono (hp : Quality l s r p) (h : l ≤ m) :
    Quality m s r p :=
  ⟨hp.1.mono h, fun hx ht => hp.2 hx (fun i n hn => ht i n (hn.mono h))⟩

theorem Quality.lower (hp : Quality l s r p) (h : Scale.Ok) (e : Ev (r' ≤ r)) :
    Quality l s r' p :=
  ⟨hp.1, fun hx ht => (hp.2 hx ht).trans (h.rpow_le e)⟩

theorem sub_cost_add {x y z : Hy ℝ} (hx : x ≲[sub] z) (hy : y ≲[sub] z) :
    x + y ≲[sub] z := by
  rcases bound_total x y with h | h
  · exact (sub.of_bound (h.add .rfl)).trans hy
  · exact (sub.of_bound (Bound.rfl.add h)).trans hx

/-- Cost test. Use with expressions ignoring `Row`. -/
def costTest (h : Scale.Ok) (hl : l ≤ YY) : Test l where
  active := True
  ok r z := (fun [i : UIdx] => ‖@z i ⟨0, 0⟩‖) ≲[sub] hh ^ r
  loc := by show_local <;> exact hl
  change' hx e := by
    refine (sub.of_bound (.of_ev_eq ?_)).trans hx
    exact Ev.mono e fun e => congrArg _ (@e ⟨0, 0⟩ trivial).symm
  lower' hx e := hx.trans (h.rpow_le e)
  zero' := by simp only [norm_zero]; exact sub.of_bound .zero
  rat' hq := by
    simp only [Real.rpow_zero]
    exact ((hq.mono hl).map (fun q => ‖(q : ℂ)‖)).level_bound.mono level_le_sub
  I' := by simp only [Complex.norm_I, Real.rpow_zero]; exact .refl _
  conj' hx := by simpa only [Complex.norm_conj]
  add' hx hy := (sub.of_bound (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_add_le _ _)))).trans (sub_cost_add hx hy)
  mul' hx hy := by
    simp only [norm_mul]
    exact (hx.mul hy).trans (sub.of_bound (.of_ev_eq
      (h.pos.mono fun h => (Real.rpow_add h _ _).symm)))

variable {h : Scale.Ok} {hl : l ≤ YY}

theorem cost_ok {z : Hy ℂ} :
    (costTest h hl).ok r z ↔ ‖z‖ ≲[sub] hh ^ r := Iff.rfl

theorem cost_unit {z : Hy ℂ} :
    (costTest h hl).ok 0 z ↔ ‖z‖ ≲[sub] 1 := by
  rw [cost_ok]
  simp only [Real.rpow_zero]

omit [DecidableEq ι] in
theorem cost_vars {x : Hy (ι → ℝ)} :
    (∀ i : Hy ι, (costTest h hl).ok 0 (x i)) ↔ ‖x‖ ≲[sub] 1 := by
  have e (i : Hy ι) : (costTest h hl).ok 0 (x i) ↔ ‖x i‖ ≲[sub] 1 := by
    rw [cost_unit (z := x i)]
    simp only [Complex.norm_real]
  simp only [e]
  constructor
  · intro hx
    cases isEmpty_or_nonempty ι
    · refine sub.of_bound (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_))
      intro i
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr isEmptyElim
    · obtain ⟨i, hi⟩ : ∃ i : Hy ι, Ev (‖x‖ ≤ ‖x i‖) := by
        refine (ev_exists (P := fun i => ‖x‖ ≤ ‖x i‖)).mp (.of_forall ?_)
        intro j
        obtain ⟨i, _, hi⟩ := Finset.exists_max_image _ (fun i => ‖x i‖) Finset.univ_nonempty
        exact ⟨i, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
          (fun i => hi i (Finset.mem_univ i))⟩
      exact (sub.of_bound (.of_le (.of_forall (norm_nonneg _)) hi)).trans (hx i)
  · exact fun hx _ =>
      (sub.of_bound (.of_le (.of_forall (norm_nonneg _))
        (.of_forall (norm_le_pi_norm _ _)))).trans hx

theorem Quality.good (hp : Quality l s r p) (h : Scale.Ok) (hl : l ≤ YY) :
    Good (costTest h hl) s r p := by
  obtain ⟨d, hd, hs⟩ := hp.1
  refine ⟨⟨d, hd, .of_ev hs⟩, ?_⟩
  intro x t hx ht
  exact hp.2 (x := fun [i : UIdx] => @x i ⟨0, 0⟩) (t := fun [i : UIdx] => @t i ⟨0, 0⟩)
    ((cost_vars (h := h) (hl := hl)).mp hx)
    (fun i n hn => (cost_unit (h := h) (hl := hl)).mp (ht i n hn))

theorem Good.quality (hp : Good (costTest h hl) s r p) : Quality l s r p := by
  obtain ⟨d, hd, hs⟩ := hp.1
  refine ⟨⟨d, hd, Ev.mono hs (fun hs => @hs ⟨0, 0⟩ trivial)⟩, ?_⟩
  intro x t hx ht
  exact hp.2 (x := x) (t := t) (cost_vars.mpr hx) (fun i n hn => cost_unit.mpr (ht i n hn))

theorem Quality.coeff (hp : Quality l s r p) (h : Scale.Ok) (hl : l ≤ YY)
    (j : Hy (Multiset ι)) (n : Hy (Fin 4 → ℕ)) :
    ‖Tagged.coeff p j n‖ ≲[sub] hh ^ r :=
  (hp.good h hl).coeff j n

theorem Quality.eval (hp : Quality l s r p) (h : Scale.Ok) (hl : l ≤ YY)
    {x : Hy (ι → ℝ)} {t : Hy Tags}
    (hx : ‖x‖ ≲[sub] 1) (b : Hy (Fin 4 → ℝ))
    (ht : ∀ i : Hy (Fin 4), Ev (i ∈ s) → ∀ n : Hy ℕ, Std l n → ‖t i n‖ ≲[sub] hh ^ b i) :
    ‖p x t‖ ≲[sub] hh ^ (r + ∑ i ∈ s, b i) :=
  (hp.good h hl).eval (t := t) (x := x) (cost_vars.mpr hx) b ht

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Tagged
