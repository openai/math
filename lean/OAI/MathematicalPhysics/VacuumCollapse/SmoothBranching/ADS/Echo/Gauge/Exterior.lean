module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBasePrice

/-!
# Alternating tensors for the Gauge primitive

We use a small array formalism in the cylinder primitive. This file handles
exterior algebra. `T n` is an n-array in disk coordinates (a covariant
tensor). `Alt` is alternation — we use an operation `cut i` inserting a
coordinate vector in the head slot, and write the skew law for two such
slots. This makes induction on form degree convenient, also for computing
pullbacks.

The main uses are for homotopy of maps. For a family f(x) of maps, a form
pulls back `pull J` by the Jacobian. For the derivative of pullback wrt
any parameter, let δJ denote the matrix derivative; variation in the
pullback due to J alone is then `shear J δJ`. Mixed-partial cancellation
yields d-commutation. `tip J v` is the corresponding homotopy integrand,
with v the velocity.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Gauge

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom]

abbrev Ix := Fin 4
abbrev Rid (n : ℕ) := Fin n → Ix
abbrev T (n : ℕ) := Rid n → K
abbrev W := Ix → K
abbrev J := Ix → Ix → K

variable {n : ℕ}

/-- Insert a basis vector as the first argument. -/
def cut (i : Ix) : T (n+1) →ₗ[K] T n where
  toFun a t := a (Fin.cons i t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cut_apply (i : Ix) (a : T (n+1)) (t : Rid n) :
    cut i a t = a (Fin.cons i t) := rfl

theorem cut_ext {a b : T (n+1)} (h : ∀ i, cut i a = cut i b) : a = b := by
  funext t
  rw [← Fin.cons_self_tail t, ← cut_apply _ a, ← cut_apply _ b, h]

/-- Alternating: peel off one index and test adjacent transposition. -/
def Alt : {n : ℕ} → T n → Prop
  | 0, _ => True
  | 1, _ => True
  | _+2, a =>
    (∀ i, Alt (cut i a)) ∧ ∀ i j, cut i (cut j a) = - cut j (cut i a)

theorem Alt.cutrow {a : T (n+1)} (h : Alt a) (i : Ix) : Alt (cut i a) := by
  cases n with
  | zero => trivial
  | succ n => rw [Alt] at h; exact h.1 i

theorem Alt.swap {a : T (n+2)} (h : Alt a) (i j : Ix) :
    cut i (cut j a) = - cut j (cut i a) := by
  rw [Alt] at h; exact h.2 i j

theorem alt_zero : Alt (0 : T n) := by
  induction n using Nat.twoStepInduction with
  | zero | one => trivial
  | more n _ ih =>
    rw [Alt]
    simp only [map_zero, neg_zero]
    exact ⟨fun _ => ih, fun _ _ => trivial⟩

theorem Alt.add {a b : T n} (ha : Alt a) (hb : Alt b) : Alt (a+b) := by
  induction n using Nat.twoStepInduction with
  | zero | one => trivial
  | more n _ ih =>
    rw [Alt]
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · rw [map_add]; exact ih (ha.cutrow i) (hb.cutrow i)
    · simp only [map_add]
      rw [ha.swap, hb.swap, neg_add]

theorem Alt.smul {a : T n} (h : Alt a) (b : K) : Alt (b • a) := by
  induction n using Nat.twoStepInduction with
  | zero | one => trivial
  | more n _ ih =>
    rw [Alt]
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · rw [map_smul]; exact ih (h.cutrow i)
    · simp only [map_smul]
      rw [h.swap, smul_neg]

theorem Alt.neg {a : T n} (h : Alt a) : Alt (-a) :=
  neg_one_smul K a ▸ h.smul _

theorem Alt.sub {a b : T n} (ha : Alt a) (hb : Alt b) : Alt (a-b) :=
  (sub_eq_add_neg a b).symm ▸ ha.add hb.neg

theorem alt_sum {α : Type} [Fintype α] {a : α → T n}
    (h : ∀ i, Alt (a i)) : Alt (∑ i, a i) :=
  Finset.sum_induction _ Alt (fun _ _ => Alt.add) alt_zero (fun i _ => h i)

/-- Wedge on the left by a row. -/
def wed (b : W) : T n →ₗ[K] T (n+1) where
  toFun a t := ∑ k, ((-1 : K)^k.val * b (t k)) * a (t ∘ k.succAbove)
  map_add' _ _ := by
    funext t
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r a := by
    funext t
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem wed_apply (b : W) (a : T n) (t : Rid (n+1)) :
    wed b a t = ∑ k, ((-1 : K)^k.val * b (t k)) * a (t ∘ k.succAbove) := rfl

theorem cut_wed₀ (i : Ix) (b : W) (a : T 0) :
    cut i (wed b a) = b i • a := by
  funext t
  rw [cut_apply, wed_apply, Fin.sum_univ_one, Fin.cons_zero, Fin.val_zero, pow_zero, one_mul,
    Pi.smul_apply, smul_eq_mul]
  exact congrArg _ (congrArg a (Subsingleton.elim _ _))

omit [Zoom] in
theorem cons_zero_succAbove (i : Ix) (t : Rid n) :
    (Fin.cons i t : Rid _) ∘ (0 : Fin (n+1)).succAbove = t := by
  funext k
  rw [Function.comp_apply, Fin.succAbove_zero, Fin.cons_succ]

omit [Zoom] in
theorem cons_succ_succAbove (i : Ix) (t : Rid (n+1)) (k : Fin (n+1)) :
    (Fin.cons i t : Rid _) ∘ k.succ.succAbove = Fin.cons i (t ∘ k.succAbove) := by
  funext j
  cases j using Fin.cases with
  | zero =>
    rw [Function.comp_apply, Fin.succ_succAbove_zero, Fin.cons_zero, Fin.cons_zero]
  | succ j =>
    rw [Function.comp_apply, Fin.succ_succAbove_succ, Fin.cons_succ, Fin.cons_succ]
    rfl

theorem cut_wed (i : Ix) (b : W) (a : T (n+1)) :
    cut i (wed b a) = b i • a - wed b (cut i a) := by
  funext t
  rw [cut_apply, wed_apply, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.val_zero, pow_zero, one_mul, cons_zero_succAbove,
    Fin.cons_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_mul, cons_succ_succAbove,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, wed_apply, cut_apply, Finset.sum_neg_distrib,
    sub_eq_add_neg]

theorem Alt.wedge {a : T n} (h : Alt a) (b : W) : Alt (wed b a) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Alt]
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · rw [cut_wed]
      exact (h.smul _).sub (ih (h.cutrow i))
    · simp only [cut_wed, map_sub, map_smul]
      cases n with
      | zero => rw [cut_wed₀, cut_wed₀, neg_sub]
      | succ n =>
        rw [cut_wed, cut_wed, h.swap, map_neg]
        abel

theorem wed_wed (b c : W) (a : T n) :
    wed b (wed c a) = -wed c (wed b a) := by
  induction n with
  | zero =>
    apply cut_ext
    intro i
    simp only [map_neg, cut_wed, cut_wed₀, map_smul]
    rw [neg_sub]
  | succ n ih =>
    apply cut_ext
    intro i
    simp only [map_neg, cut_wed, map_sub, map_smul]
    rw [ih]
    abel

theorem wed_row_sum {α : Type} [Fintype α] (b : α → W) (a : T n) :
    wed (∑ i, b i) a = ∑ i, wed (b i) a := by
  funext t
  simp only [wed_apply, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem wed_row_smul (r : K) (b : W) (a : T n) :
    wed (r • b) a = r • wed b a := by
  funext t
  simp only [wed_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_left_comm, mul_assoc]

def unit (i : Ix) : W := Pi.single i 1

theorem unit_eval (i j : Ix) : unit i j = if i = j then 1 else 0 := by
  simp only [unit, Pi.single_apply, eq_comm]

theorem resolve (b : W) : ∑ i, b i • unit i = b := by
  funext j
  simp [Finset.sum_apply, unit_eval]

theorem wed_sum_smul {α : Type} [Fintype α] (r : α → K) (b : α → W) (a : T n) :
    wed (∑ i, r i • b i) a = ∑ i, wed (b i) (r i • a) := by
  simp only [wed_row_sum, wed_row_smul, map_smul]

/-- Exterior derivative in terms of partial derivatives. -/
def curl : (Ix → T n) →ₗ[K] T (n+1) where
  toFun f := ∑ i, wed (unit i) (f i)
  map_add' _ _ := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]

theorem curl_def (f : Ix → T n) : curl f = ∑ i, wed (unit i) (f i) := rfl

theorem alt_curl {f : Ix → T n} (h : ∀ i, Alt (f i)) : Alt (curl f) :=
  alt_sum fun i => (h i).wedge _

theorem cut_curl₀ (i : Ix) (f : Ix → T 0) : cut i (curl f) = f i := by
  simp [curl_def, cut_wed₀, unit_eval, ite_smul]

theorem cut_curl (i : Ix) (f : Ix → T (n+1)) :
    cut i (curl f) = f i - curl (fun j => cut i (f j)) := by
  simp [curl_def, cut_wed, unit_eval, ite_smul, Finset.sum_sub_distrib]

theorem curl_apply (f : Ix → T n) (t : Rid (n+1)) :
    curl f t = ∑ k, (-1 : K)^k.val * f (t k) (t ∘ k.succAbove) := by
  simp only [curl_def, wed_apply, Finset.sum_apply]
  rw [Finset.sum_comm]
  simp [unit_eval]

theorem curl_row (b : W) (a : T n) :
    curl (fun i => b i • a) = wed b a := by
  rw [curl_def, ← wed_sum_smul, resolve]

/-- Exterior square-zero cancellation, also used for Hessian terms of a pullback. -/
theorem curl_curl {g : Ix → Ix → T n} (h : ∀ i j, g i j = g j i) :
    curl (fun i => curl (g i)) = 0 := by
  suffices ∀ a : T (n+2), a = -a → a = 0 by
    apply this
    simp only [curl_def, map_sum]
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [wed_wed, h]
  intro a ha
  funext t
  have : a t = - a t := congrFun ha t
  exact eq_zero_of_neg_eq this.symm

/-- Tensor pullback by a matrix. -/
def pull (m : J) : T n →ₗ[K] T n where
  toFun a s := ∑ t, (∏ k, m (t k) (s k)) * a t
  map_add' _ _ := by
    funext t
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    funext t
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem pull_apply (m : J) (a : T n) (s : Rid n) :
    pull m a s = ∑ t, (∏ k, m (t k) (s k)) * a t := rfl

theorem pull₀ (m : J) (a : T 0) : pull m a = a := by
  funext t
  rw [pull_apply, Fintype.sum_unique, Fin.prod_univ_zero, one_mul]
  exact congrArg a (Subsingleton.elim _ _)

theorem cut_pull (i : Ix) (m : J) (a : T (n+1)) :
    cut i (pull m a) = ∑ j, m j i • pull m (cut j a) := by
  funext t
  rw [cut_apply, pull_apply, ← (Fin.consEquiv (fun _ : Fin (n+1) => Ix)).sum_comp,
    Fintype.sum_prod_type]
  simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pull_apply, cut_apply, Finset.mul_sum,
    mul_assoc]
  rfl

theorem Alt.pulled {a : T n} (h : Alt a) (m : J) : Alt (pull m a) := by
  induction n using Nat.twoStepInduction with
  | zero | one => trivial
  | more n _ ih =>
    rw [Alt]
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · rw [cut_pull]
      exact alt_sum fun _ => (ih (h.cutrow _)).smul _
    · simp only [cut_pull, map_sum, map_smul, Finset.smul_sum]
      conv_rhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [smul_comm, h.swap, map_neg, smul_neg, smul_neg]

theorem pull_unit (a : T n) : pull unit a = a := by
  induction n with
  | zero => rw [pull₀]
  | succ n ih => exact cut_ext fun i => by simp [cut_pull, ih, unit_eval, ite_smul]

theorem pull_comp {m p q : J} (h : ∀ i j, q i j = ∑ k, p i k * m k j) (a : T n) :
    pull m (pull p a) = pull q a := by
  induction n with
  | zero => rw [pull₀, pull₀, pull₀]
  | succ n ih =>
    apply cut_ext
    intro i
    simp only [cut_pull, map_sum, map_smul, Finset.smul_sum, ih, h, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [smul_smul, mul_comm]

theorem pull_wed_unit (m : J) (i : Ix) (a : T n) :
    pull m (wed (unit i) a) = wed (m i) (pull m a) := by
  induction n with
  | zero =>
    apply cut_ext
    intro j
    simp [cut_pull, cut_wed₀, unit_eval, ite_smul, apply_ite (pull m)]
  | succ n ih =>
    apply cut_ext
    intro j
    simp only [cut_pull, cut_wed, map_sub, map_smul, ih, map_sum, unit_eval, ite_smul]
    simp [apply_ite (pull m), smul_sub, Finset.sum_sub_distrib]

/-- Pullback of an exterior derivative via chain differentiation (shape part). -/
theorem pull_curl (m : J) (f : Ix → T n) :
    pull m (curl f) = curl (fun i => pull m (∑ j, m j i • f j)) := by
  have h : (fun i => pull m (∑ j, m j i • f j)) =
      ∑ j, fun i => m j i • pull m (f j) := by
    funext i
    simp only [map_sum, map_smul, Finset.sum_apply]
  rw [h, map_sum, curl_def, map_sum]
  simp only [curl_row, pull_wed_unit]

/--
Variation of the pullback due to the matrix changing, for alternating inputs.
Wedge one row of the variation with the pullback of the corresponding contraction.
-/
def shear (m b : J) : {n : ℕ} → T n → T n
  | 0, _ => 0
  | _+1, a => ∑ j, wed (b j) (pull m (cut j a))

theorem cut_shear {a : T (n+1)} (h : Alt a) (i : Ix) (m b : J) :
    cut i (shear m b a) =
      (∑ j, b j i • pull m (cut j a)) + ∑ j, m j i • shear m b (cut j a) := by
  cases n with
  | zero =>
    simp only [shear, map_sum, cut_wed₀, smul_zero, Finset.sum_const_zero, add_zero]
  | succ n =>
    simp only [shear, map_sum, cut_wed, cut_pull, map_smul, Finset.sum_add_distrib,
      Finset.smul_sum, sub_eq_add_neg]
    rw [add_right_inj]
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
      rw [h.swap, map_neg, map_neg, smul_neg, neg_neg]

theorem curl_shear (a : T n) (m : J) {b : Ix → J}
    (h : ∀ i j k, b i j k = b k j i) :
    curl (fun i => shear m (b i) a) = 0 := by
  cases n with
  | zero => exact map_zero curl
  | succ n =>
    have e : (fun i => shear m (b i) a) =
        (fun i => curl (fun k => ∑ j, b i j k • pull m (cut j a))) := by
      funext i
      rw [shear]
      simp only [← curl_row, ← map_sum]
      exact congrArg curl (by funext k; rw [Finset.sum_apply])
    rw [e]
    exact curl_curl fun i k => Finset.sum_congr rfl fun j _ => by rw [h]

def tip (m : J) (v : W) (a : T (n+1)) : T n :=
  ∑ i, v i • pull m (cut i a)

theorem Alt.tipped {a : T (n+1)} (h : Alt a) (m : J) (v : W) :
    Alt (tip m v a) := alt_sum fun i => ((h.cutrow i).pulled m).smul _

theorem tip_unit (i : Ix) (a : T (n+1)) :
    tip unit (unit i) a = cut i a := by
  simp [tip, pull_unit, unit_eval, ite_smul]

/-! Volume form and low-degree manipulations -/

def vol : T 4 :=
  wed (unit 0) (wed (unit 1) (wed (unit 2) (wed (unit 3) (fun _ => 1))))

theorem alt_vol : Alt vol :=
  ((((show Alt (fun _ : Rid 0 => (1 : K)) from trivial).wedge _).wedge _).wedge _).wedge _

theorem wed_same (b : W) (a : T n) : wed b (wed b a) = 0 := by
  funext t
  exact eq_zero_of_neg_eq (congrFun (wed_wed b b a) t).symm

theorem wed_vol (b : W) : wed b vol = 0 := by
  have h (i : Ix) : wed (unit i) vol = 0 := by
    unfold vol
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> decide)
      with rfl | rfl | rfl | rfl
    · rw [wed_same]
    · rw [wed_wed, wed_same, map_zero, neg_zero]
    · rw [wed_wed, wed_wed _ (unit 1), wed_same]
      simp
    · rw [wed_wed, wed_wed _ (unit 1), wed_wed _ (unit 2), wed_same]
      simp
  rw [← resolve b, wed_row_sum]
  simp only [wed_row_smul, h, smul_zero, Finset.sum_const_zero]

theorem vol_id : vol id = 1 := by
  let t : Rid 4 := Fin.cons 0 (Fin.cons 1 (Fin.cons 2 (Fin.cons 3 Fin.elim0)))
  rw [show id = t by funext i; fin_cases i <;> rfl]
  change (cut 3 (cut 2 (cut 1 (cut 0 vol)))) _ = _
  simp [vol, cut_wed, cut_wed₀, unit_eval]

theorem wed_zero (a : T n) : wed 0 a = 0 := by
  funext t
  simp [wed_apply]

theorem Alt.cut_same {a : T (n+2)} (h : Alt a) (i : Ix) :
    cut i (cut i a) = 0 := by
  funext t
  exact eq_zero_of_neg_eq (congrFun (h.swap i i) t).symm

/-- Rank-at-most-one endpoint. -/
theorem Alt.pull_single_row {a : T (n+2)} (h : Alt a) {m : J} {i : Ix}
    (hi : ∀ j, j ≠ i → m j = 0) :
    pull m a = 0 := by
  apply cut_ext
  intro k
  apply cut_ext
  intro l
  simp only [cut_pull, map_sum, map_smul, map_zero, Finset.smul_sum]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_
  by_cases hj : j = i
  · by_cases hj' : j' = i
    · rw [hj, hj', h.cut_same, map_zero, smul_zero, smul_zero]
    · rw [hi _ hj', Pi.zero_apply, zero_smul, smul_zero]
  · rw [hi _ hj, Pi.zero_apply, zero_smul]

/-- All nonzero entries contain index i. -/
def Uses (i : Ix) (a : T n) : Prop := ∀ t, (∀ k, t k ≠ i) → a t = 0

theorem Uses.cutrow {i : Ix} {a : T (n+1)} (h : Uses i a) {j : Ix} (hj : j ≠ i) :
    Uses i (cut j a) := by
  intro t ht
  apply h
  intro k
  cases k using Fin.cases with
  | zero => rwa [Fin.cons_zero]
  | succ k => rw [Fin.cons_succ]; exact ht k

theorem Uses.smul {i : Ix} {a : T n} (h : Uses i a) (r : K) : Uses i (r • a) :=
  fun t ht => show r * a t = _ by rw [h _ ht, mul_zero]

theorem Uses.sub {i : Ix} {a b : T n} (h : Uses i a) (g : Uses i b) : Uses i (a-b) :=
  fun t ht => show a t - b t = _ by rw [h _ ht, g _ ht, sub_zero]

theorem Uses.wedge {i : Ix} {a : T n} (h : Uses i a) (b : W) :
    Uses i (wed b a) := by
  intro t ht
  rw [wed_apply]
  exact Finset.sum_eq_zero fun k _ => by rw [h (t ∘ k.succAbove) (fun _ => ht _), mul_zero]

theorem uses_wed {i : Ix} {b : W} (h : ∀ j, j ≠ i → b j = 0) (a : T n) :
    Uses i (wed b a) := by
  intro t ht
  rw [wed_apply]
  exact Finset.sum_eq_zero fun k _ => by rw [h _ (ht k), mul_zero, zero_mul]

theorem uses123 {a : T n} (hn : n < 3) (h₁ : Uses 1 a) (h₂ : Uses 2 a) (h₃ : Uses 3 a) :
    a = 0 := by
  funext t
  change a t = 0
  by_contra h
  let s := Finset.univ.image t
  have pick {i : Ix} (g : Uses i a) : i ∈ s := by
    by_contra hni
    exact h (g t fun k e => hni (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, e⟩))
  have sub : ({1,2,3} : Finset Ix) ⊆ s :=
    Finset.insert_subset (pick h₁) (Finset.insert_subset (pick h₂)
      (Finset.singleton_subset_iff.mpr (pick h₃)))
  have lo : 3 ≤ s.card := by
    calc
      _ = ({1,2,3} : Finset Ix).card := by decide
      _ ≤ _ := Finset.card_le_card sub
  have hi : s.card ≤ n := Finset.card_image_le.trans (by simp)
  exact hn.not_ge (lo.trans hi)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Gauge
