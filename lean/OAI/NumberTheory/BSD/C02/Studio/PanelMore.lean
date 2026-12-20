module

public import OAI.NumberTheory.BSD.C02.Studio.Panel
public import OAI.NumberTheory.BSD.C02.MatMore

/-!
# Row tensor algebra

Consequences of the Panel axioms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02

universe u
variable {I : Type u} {K : Type} [Field K] {a : Atmos I K}
variable {Z : Type} {cat : Catalog Z}
variable {R S : Rack cat} {A B C D : Row I}

namespace Panel

variable (P : Panel a cat)

/-! ## Row operations -/

theorem post_mono (m : Mat a B A) : Monotone (P.post m : P.T R A → _) := by
  intro x y h
  rw [← sup_eq_right, ← post_sup, sup_eq_right.mpr h]

@[simp] theorem post_bot (m : Mat a B A) : P.post m (⊥ : P.T R A) = ⊥ := by
  conv => lhs; rw [← P.post_zero (P.o R A), ← post_mul, Mat.mul_zero, post_zero]

theorem post_neg_le (m : Mat a B A) (x : P.T R A) :
    P.post (-m) x ≤ P.post m x := by
  have := P.post_scalar a.weigh_one.neg (P.post m x)
  rwa [Mat.scalar_neg _ a.weigh_one, Mat.scalar_one, ← post_mul, Mat.neg_mul, Mat.one_mul] at this

@[simp] theorem post_neg (m : Mat a B A) (x : P.T R A) :
    P.post (-m) x = P.post m x :=
  (P.post_neg_le m x).antisymm (by simpa using P.post_neg_le (-m) x)

theorem post_sub (m n : Mat a B A) (x : P.T R A) :
    P.post (m-n) x ≤ P.post m x ⊔ P.post n x := by
  simpa [sub_eq_add_neg] using P.post_add m (-n) x

/-- Adding a post already absorbed does not change the join.
Useful to model triangular operations on placed legs. -/
theorem sup_post_add (m n : Mat a B A) (x : P.T R A) (y : P.T R B)
    (h : P.post n x ≤ y) :
    y ⊔ P.post (m+n) x = y ⊔ P.post m x := by
  apply le_antisymm
  · exact sup_le le_sup_left <| (P.post_add m n x).trans <|
      sup_le le_sup_right (h.trans le_sup_left)
  · apply sup_le le_sup_left
    have := P.post_sub (m+n) n x
    rw [add_sub_cancel_right] at this
    exact this.trans <| sup_le le_sup_right (h.trans le_sup_left)

theorem post_smul [CharZero K] [a.Air] (q : ℚ) (m : Mat a B A) (x : P.T R A) :
    P.post (q • m) x ≤ P.post m x := by
  have := P.post_scalar (Atmos.Air.rat (a:=a) q) (P.post m x)
  rwa [Mat.scalar_rat, ← post_mul, Mat.smul_mul, Mat.one_mul] at this

theorem post_o_eq_of_split {m : Mat a B A} {n : Mat a A B}
    (hm : m.Integral) (hn : n.Integral) (h : m*n = 1) :
    P.post m (P.o R A) = P.o R B := by
  apply (P.post_o R hm).antisymm
  have := P.post_mono m (P.post_o R hn)
  rwa [← post_mul, h, post_one] at this

/-! ## Changes and rack relabeling -/

theorem act_mono (g : Change a A B) : Monotone (P.act g : P.T R A → _) := P.post_mono _

@[simp] theorem act_refl (x : P.T R A) :
    P.act (.refl a A) x = x := P.post_one _

theorem act_trans (g : Change a A B) (h : Change a B C) (x : P.T R A) :
    P.act (g.trans h) x = P.act h (P.act g x) := P.post_mul _ _ _

theorem via_act (r : Rack.Iso R S) (g : Change a A B) (x : P.T R A) :
    P.via r (P.act g x) = P.act g (P.via r x) := P.via_post ..

theorem act_o (R) {g : Change a A B} (hg : g.Integral) :
    P.act g (P.o R A) = P.o R B := P.post_o_eq_of_split hg.1 hg.2 g.hom_inv

@[simp] theorem act_perm_o (e : Row.Iso A B) :
    P.act (.perm a e) (P.o R A) = P.o R B := P.act_o R (Change.integral_perm e)

@[simp] theorem post_perm_o (e : Row.Iso A B) :
    P.post (.perm a e) (P.o R A) = P.o R B := P.act_perm_o e

@[simp] theorem act_symm_act (g : Change a A B) (x : P.T R A) :
    P.act g.symm (P.act g x) = x := by
  rw [← act_trans, Change.trans_symm, act_refl]

@[simp] theorem act_act_symm (g : Change a A B) (x : P.T R B) :
    P.act g (P.act g.symm x) = x := P.act_symm_act g.symm x

def actIso (g : Change a A B) : P.T R A ≃o P.T R B :=
  OrderIso.ofHomInv
    ⟨P.act g, P.act_mono g⟩
    ⟨P.act g.symm, P.act_mono g.symm⟩
    (by ext x; exact P.act_act_symm _ _)
    (by ext x; exact P.act_symm_act _ _)

theorem act_injective (g : Change a A B) :
    Function.Injective (P.act g : P.T R A → _) := (P.actIso g).injective

@[simp] theorem act_le_act (g : Change a A B) {x y : P.T R A} :
    P.act g x ≤ P.act g y ↔ x ≤ y := (P.actIso g).le_iff_le

theorem act_le (g : Change a A B) {x : P.T R A} {y : P.T R B} :
    P.act g x ≤ y ↔ x ≤ P.act g.symm y := by
  rw [← P.act_le_act g.symm, act_symm_act]

theorem le_act (g : Change a A B) {x : P.T R A} {y : P.T R B} :
    y ≤ P.act g x ↔ P.act g.symm y ≤ x := by
  rw [← P.act_le_act g.symm, act_symm_act]

@[simp] theorem act_bot (g : Change a A B) : P.act g (⊥ : P.T R A) = ⊥ :=
  (P.actIso g).map_bot

theorem act_sup (g : Change a A B) (x y : P.T R A) :
    P.act g (x ⊔ y) = P.act g x ⊔ P.act g y :=
  (P.actIso g).map_sup _ _

@[simp] theorem via_symm_via (g : Rack.Iso R S) (x : P.T R A) :
    P.via g.symm (P.via g x) = x := by
  rw [← via_trans, Rack.Iso.trans_symm, via_refl]

@[simp] theorem via_via_symm (g : Rack.Iso R S) (x : P.T S A) :
    P.via g (P.via g.symm x) = x := P.via_symm_via g.symm x

def viaIso (g : Rack.Iso R S) : P.T R A ≃o P.T S A :=
  OrderIso.ofHomInv
    ⟨P.via g, P.via_mono g⟩
    ⟨P.via g.symm, P.via_mono g.symm⟩
    (by ext x; exact P.via_via_symm _ _)
    (by ext x; exact P.via_symm_via _ _)

theorem via_injective (g : Rack.Iso R S) :
    Function.Injective (P.via g : P.T R A → _) := (P.viaIso g).injective

@[simp] theorem via_le_via (g : Rack.Iso R S) {x y : P.T R A} :
    P.via g x ≤ P.via g y ↔ x ≤ y := (P.viaIso g).le_iff_le

theorem via_le (g : Rack.Iso R S) {x : P.T R A} {y : P.T S A} :
    P.via g x ≤ y ↔ x ≤ P.via g.symm y := by
  rw [← P.via_le_via g.symm, via_symm_via]

theorem le_via (g : Rack.Iso R S) {x : P.T R A} {y : P.T S A} :
    y ≤ P.via g x ↔ P.via g.symm y ≤ x := by
  rw [← P.via_le_via g.symm, via_symm_via]

@[simp] theorem via_bot (g : Rack.Iso R S) : P.via g (⊥ : P.T R A) = ⊥ :=
  (P.viaIso g).map_bot

theorem via_sup (g : Rack.Iso R S) (x y : P.T R A) :
    P.via g (x ⊔ y) = P.via g x ⊔ P.via g y :=
  (P.viaIso g).map_sup _ _

/-! ## Direct sums -/

theorem sum_mono {x x' : P.T R A} {y y' : P.T R B} (hx : x ≤ x') (hy : y ≤ y') :
    P.sum x y ≤ P.sum x' y' :=
  sup_le_sup (P.post_mono _ hx) (P.post_mono _ hy)

theorem sum_sup (x x' : P.T R A) (y y' : P.T R B) :
    P.sum (x ⊔ x') (y ⊔ y') = P.sum x y ⊔ P.sum x' y' := by
  simp only [sum, post_sup]
  exact sup_sup_sup_comm ..

theorem sum_bot (x : P.T R A) : P.sum x (⊥ : P.T R B) = P.post (Mat.inl a A B) x := by
  simp [sum]
theorem bot_sum (y : P.T R B) : P.sum (⊥ : P.T R A) y = P.post (Mat.inr a A B) y := by
  simp [sum]

theorem post_sum (m : Mat a C (A+B)) (x : P.T R A) (y : P.T R B) :
    P.post m (P.sum x y) =
      P.post (m * Mat.inl a A B) x ⊔ P.post (m * Mat.inr a A B) y := by
  rw [sum, post_sup, post_mul, post_mul]

theorem post_copair_sum (m : Mat a C A) (n : Mat a C B)
    (x : P.T R A) (y : P.T R B) :
    P.post (m.copair n) (P.sum x y) = P.post m x ⊔ P.post n y := by
  rw [post_sum, Mat.copair_mul_inl, Mat.copair_mul_inr]

@[simp] theorem post_fst_sum (x : P.T R A) (y : P.T R B) :
    P.post (Mat.fst a A B) (P.sum x y) = x := by
  rw [Mat.fst, post_copair_sum, post_one, post_zero, sup_bot_eq]
@[simp] theorem post_snd_sum (x : P.T R A) (y : P.T R B) :
    P.post (Mat.snd a A B) (P.sum x y) = y := by
  rw [Mat.snd, post_copair_sum, post_one, post_zero, bot_sup_eq]

theorem le_sum_post (z : P.T R (A+B)) :
    z ≤ P.sum (P.post (Mat.fst a A B) z) (P.post (Mat.snd a A B) z) := by
  rw [sum, ← post_mul, ← post_mul]
  refine le_trans ?_ (P.post_add ..)
  rw [Mat.inl_fst_add_inr_snd, post_one]

theorem le_sum {x : P.T R A} {y : P.T R B} {z : P.T R (A+B)} :
    z ≤ P.sum x y ↔ P.post (Mat.fst a A B) z ≤ x ∧ P.post (Mat.snd a A B) z ≤ y := by
  constructor
  · intro h
    constructor
    · exact (P.post_mono _ h).trans_eq (P.post_fst_sum x y)
    · exact (P.post_mono _ h).trans_eq (P.post_snd_sum x y)
  · rintro ⟨h,k⟩
    exact (P.le_sum_post z).trans (P.sum_mono h k)

@[simp] theorem sum_le_sum {x x' : P.T R A} {y y' : P.T R B} :
    P.sum x y ≤ P.sum x' y' ↔ x ≤ x' ∧ y ≤ y' := by
  rw [le_sum, post_fst_sum, post_snd_sum]

@[simp] theorem sum_o (R) (A B) : P.sum (P.o R A) (P.o R B) = P.o R (A+B) :=
  le_antisymm
    (sup_le (P.post_o R Mat.integral_inl) (P.post_o R Mat.integral_inr))
    (P.le_sum.mpr ⟨P.post_o R Mat.integral_fst, P.post_o R Mat.integral_snd⟩)

@[simp] theorem post_fst_o :
    P.post (Mat.fst a A B) (P.o R (A+B)) = P.o R A := by rw [← sum_o, post_fst_sum]
@[simp] theorem post_snd_o :
    P.post (Mat.snd a A B) (P.o R (A+B)) = P.o R B := by rw [← sum_o, post_snd_sum]

theorem post_block_sum (m : Mat a C A) (n : Mat a D B) (x : P.T R A) (y : P.T R B) :
    P.post (m.block n) (P.sum x y) = P.sum (P.post m x) (P.post n y) := by
  rw [post_sum, Mat.block_mul_inl, Mat.block_mul_inr, post_mul, post_mul, sum]

theorem act_sum (g : Change a A C) (h : Change a B D) (x : P.T R A) (y : P.T R B) :
    P.act (g.sum h) (P.sum x y) = P.sum (P.act g x) (P.act h y) :=
  P.post_block_sum ..

theorem via_sum (r : Rack.Iso R S) (x : P.T R A) (y : P.T R B) :
    P.via r (P.sum x y) = P.sum (P.via r x) (P.via r y) := by
  simp [sum, via_sup, via_post]

/-! ## Product -/

theorem ten_sup_right (x : P.T R A) (y y' : P.T S B) :
    P.ten x (y ⊔ y') = P.ten x y ⊔ P.ten x y' := by
  rw [← ten_comm, ten_sup_left, via_sup, post_sup, ten_comm, ten_comm]

theorem ten_mono {x x' : P.T R A} {y y' : P.T S B} (hx : x ≤ x') (hy : y ≤ y') :
    P.ten x y ≤ P.ten x' y' := by
  apply le_trans (b := P.ten x' y)
  · rw [← sup_eq_right, ← ten_sup_left, sup_eq_right.mpr hx]
  · rw [← sup_eq_right, ← ten_sup_right, sup_eq_right.mpr hy]

theorem act_prod_ten (g : Change a A C) (h : Change a B D) (x : P.T R A) (y : P.T S B) :
    P.act (g.prod h) (P.ten x y) = P.ten (P.act g x) (P.act h y) := P.post_kron_ten ..

theorem ten_post_left (m : Mat a C A) (x : P.T R A) (y : P.T S B) :
    P.ten (P.post m x) y = P.post (m.kron (1 : Mat a B B)) (P.ten x y) := by
  rw [post_kron_ten, post_one]

theorem ten_post_right (m : Mat a D B) (x : P.T R A) (y : P.T S B) :
    P.ten x (P.post m y) = P.post (Mat.kron (1 : Mat a A A) m) (P.ten x y) := by
  rw [post_kron_ten, post_one]

@[simp] theorem bot_ten (y : P.T S B) :
    P.ten (⊥ : P.T R A) y = ⊥ := by
  rw [← P.post_zero (P.o R A), ten_post_left, Mat.zero_kron, post_zero]

@[simp] theorem ten_bot (x : P.T R A) :
    P.ten x (⊥ : P.T S B) = ⊥ := by
  rw [← P.post_zero (P.o S B), ten_post_right, Mat.kron_zero, post_zero]

/-! ## Coherence for sums -/

section
open Mat
open scoped Classical

omit [Field K] in
private theorem if_eq {p q : Prop} {dp : Decidable p} [dq : Decidable q]
    {x y x' y' : K} (h : p ↔ q) (hx : x=x') (hy : y=y') :
    @ite K p dp x y = if q then x' else y' :=
  @if_congr _ _ _ _ _ _ _ _ _ h hx hy

private def Routes (m : Mat a B A) (f : ∀ i, A i → B i) : Prop :=
  ∀ i j k, m i j k = if j = f i k then 1 else 0

private theorem routes_inl : Routes (inl a A B) (fun _ => Sum.inl) := by
  rintro i (j|j) k
  · change (1 : Matrix _ _ K) j k = _
    rw [Matrix.one_apply]
    exact (if_eq (Sum.inl.injEq .. |>.to_iff) rfl rfl).symm
  · exact (ite_eq_right (fun h => by cases h)).symm

private theorem routes_inr : Routes (inr a A B) (fun _ => Sum.inr) := by
  rintro i (j|j) k
  · exact (ite_eq_right (fun h => by cases h)).symm
  · change (1 : Matrix _ _ K) j k = _
    rw [Matrix.one_apply]
    exact (if_eq (Sum.inr.injEq .. |>.to_iff) rfl rfl).symm

private theorem routes_one : Routes (1 : Mat a A A) (fun _ k => k) :=
  fun _ _ _ => Matrix.one_apply ..

private theorem routes_perm (e : Row.Iso A B) : Routes (perm a e) (fun i => e i) :=
  perm_apply e

private theorem routes_mul {x : Mat a C B} {y : Mat a B A} {f g}
    (hx : Routes x f) (hy : Routes y g) :
    Routes (x*y) (fun i k => f i (g i k)) := by
  intro i j k
  simp [Matrix.mul_apply, hy i]; exact hx ..

private theorem routes_kron {x : Mat a B A} {y : Mat a D C} {f g}
    (hx : Routes x f) (hy : Routes y g) :
    Routes (x.kron y) (fun i k => (f i k.1, g i k.2)) := by
  rintro i ⟨j,l⟩ ⟨k,h⟩
  change x i j k * y i l h = _
  rw [hx i j k, hy i l h]
  refine Eq.trans ?_ (if_eq (Prod.mk.injEq .. |>.to_iff) rfl rfl).symm
  simp [ite_and]
  split_ifs <;> rfl

private theorem routes_eq {x y : Mat a B A} {f g}
    (hx : Routes x f) (hy : Routes y g) (h : f=g) : x=y := by
  ext i j k
  rw [hx i j k, hy i j k, h]

theorem sum_comm (x : P.T R A) (y : P.T R B) :
    P.post (perm a (Row.sumComm A B)) (P.sum x y) = P.sum y x := by
  rw [post_sum, sum, sup_comm]
  apply congrArg₂ (· ⊔ ·)
  · exact congrArg (fun m => P.post m y)
      (routes_eq (routes_mul (routes_perm _) routes_inr) routes_inl rfl)
  · exact congrArg (fun m => P.post m x)
      (routes_eq (routes_mul (routes_perm _) routes_inl) routes_inr rfl)

theorem sum_assoc (x : P.T R A) (y : P.T R B) (z : P.T R C) :
    P.post (perm a (Row.sumAssoc A B C)) (P.sum (P.sum x y) z) =
      P.sum x (P.sum y z) := by
  rw [post_sum, post_sum, sup_assoc, sum, post_sum]
  refine congrArg₂ (· ⊔ ·) ?_ (congrArg₂ (· ⊔ ·) ?_ ?_)
  · exact congrArg (fun m => P.post m x) (routes_eq
      (routes_mul (routes_mul (routes_perm _) routes_inl) routes_inl) routes_inl rfl)
  · exact congrArg (fun m => P.post m y) (routes_eq
      (routes_mul (routes_mul (routes_perm _) routes_inl) routes_inr)
      (routes_mul routes_inr routes_inl) rfl)
  · exact congrArg (fun m => P.post m z) (routes_eq
      (routes_mul (routes_perm _) routes_inr) (routes_mul routes_inr routes_inr) rfl)

theorem sum_ten (x : P.T R A) (y : P.T R B) (z : P.T S C) :
    P.post (perm a (Row.sumProd A B C)) (P.ten (P.sum x y) z) =
      P.sum (P.ten x z) (P.ten y z) := by
  simp only [sum, ten_sup_left, post_sup, ten_post_left, ← post_mul]
  refine congrArg₂ (· ⊔ ·) ?_ ?_
  · exact congrArg (fun m => P.post m (P.ten x z)) (routes_eq
      (routes_mul (routes_perm _) (routes_kron routes_inl routes_one)) routes_inl rfl)
  · exact congrArg (fun m => P.post m (P.ten y z)) (routes_eq
      (routes_mul (routes_perm _) (routes_kron routes_inr routes_one)) routes_inr rfl)

theorem ten_sum (x : P.T R A) (y : P.T S B) (z : P.T S C) :
    P.post (perm a (Row.prodSum A B C)) (P.ten x (P.sum y z)) =
      P.sum (P.ten x y) (P.ten x z) := by
  simp only [sum, ten_sup_right, post_sup, ten_post_right, ← post_mul]
  refine congrArg₂ (· ⊔ ·) ?_ ?_
  · exact congrArg (fun m => P.post m (P.ten x y)) (routes_eq
      (routes_mul (routes_perm _) (routes_kron routes_one routes_inl)) routes_inl rfl)
  · exact congrArg (fun m => P.post m (P.ten x z)) (routes_eq
      (routes_mul (routes_perm _) (routes_kron routes_one routes_inr)) routes_inr rfl)

end

/-! ## Shifts -/

variable [CharZero K] [a.Air]

theorem post_scalar_le_shift {z : I → K} {s : ℝ} (hz : a.Weigh z s) (x : P.T R A) :
    P.post (Mat.scalar A hz) x ≤ P.shift x s := by
  rw [shift, le_act, act, Change.symm_hom, ← post_mul,
    Change.token, Change.scalar_inv, Mat.scalar_mul_scalar]
  exact P.post_scalar (((a.rate_token s).2.mul hz).mono (neg_add_cancel _).le) x

theorem shift_mono (s : ℝ) : Monotone (fun x : P.T R A => P.shift x s) :=
  P.act_mono _

theorem shift_mono_right (x : P.T R A) : Monotone (P.shift x) := by
  intro s t h
  exact P.post_scalar_le_shift ((a.rate_token s).1.mono h) x

theorem act_scalar {z : I → Kˣ} {s : ℝ} (hz : a.Rate z s) (x : P.T R A) :
    P.act (Change.scalar A hz) x = P.shift x s := by
  apply le_antisymm
  · exact P.post_scalar_le_shift hz.1 x
  · rw [le_act, act, Change.symm_hom, Change.scalar_inv,
      shift, act, Change.token, Change.scalar_hom, ← post_mul, Mat.scalar_mul_scalar]
    exact P.post_scalar ((hz.2.mul (a.rate_token s).1).mono (neg_add_cancel _).le) x

@[simp] theorem shift_zero (x : P.T R A) : P.shift x 0 = x := by
  rw [← P.act_scalar a.rate_one, act, Change.scalar_hom]
  change P.post (Mat.scalar A a.weigh_one) x = x
  rw [Mat.scalar_one, post_one]

theorem shift_shift (x : P.T R A) (s t : ℝ) :
    P.shift (P.shift x s) t = P.shift x (s+t) := by
  conv => lhs; rw [shift, shift, ← act_trans, Change.token, Change.token, Change.trans_scalar]
  rw [act_scalar, add_comm]

theorem act_token (x : P.T R A) (s : ℝ) :
    P.act (Change.token a A s) x = P.shift x s := rfl

theorem act_token_symm (x : P.T R A) (s : ℝ) :
    P.act (Change.token a A s).symm x = P.shift x (-s) := by
  rw [Change.token, Change.scalar_symm, act_scalar]

@[simp] theorem shift_le_shift (s : ℝ) {x y : P.T R A} :
    P.shift x s ≤ P.shift y s ↔ x ≤ y := P.act_le_act _

theorem shift_le (s : ℝ) {x y : P.T R A} :
    P.shift x s ≤ y ↔ x ≤ P.shift y (-s) := by rw [shift, act_le, act_token_symm]

theorem le_shift (s : ℝ) {x y : P.T R A} :
    x ≤ P.shift y s ↔ P.shift x (-s) ≤ y := by rw [shift, le_act, act_token_symm]

theorem shift_sup (x y : P.T R A) (s : ℝ) :
    P.shift (x ⊔ y) s = P.shift x s ⊔ P.shift y s := P.act_sup ..

@[simp] theorem shift_bot (s : ℝ) : P.shift (⊥ : P.T R A) s = ⊥ := P.act_bot _

theorem shift_sum (x : P.T R A) (y : P.T R B) (s : ℝ) :
    P.shift (P.sum x y) s = P.sum (P.shift x s) (P.shift y s) := by
  rw [shift, ← Change.sum_token, act_sum, act_token, act_token]

theorem via_shift (r : Rack.Iso R S) (x : P.T R A) (s : ℝ) :
    P.via r (P.shift x s) = P.shift (P.via r x) s := P.via_act ..

theorem post_shift (m : Mat a B A) (x : P.T R A) (s : ℝ) :
    P.post m (P.shift x s) = P.shift (P.post m x) s := by
  rw [shift, shift, act, act, ← post_mul, ← post_mul, Change.token, Change.token,
    Change.scalar_hom, Change.scalar_hom, Mat.scalar_mul_comm]

theorem act_shift (g : Change a A B) (x : P.T R A) (s : ℝ) :
    P.act g (P.shift x s) = P.shift (P.act g x) s := P.post_shift ..

theorem ten_shift_left (x : P.T R A) (y : P.T S B) (s : ℝ) :
    P.ten (P.shift x s) y = P.shift (P.ten x y) s := by
  conv => rhs; rw [shift, ← Change.token_prod_refl, act_prod_ten, act_refl, act_token]

theorem ten_shift_right (x : P.T R A) (y : P.T S B) (s : ℝ) :
    P.ten x (P.shift y s) = P.shift (P.ten x y) s := by
  conv => rhs; rw [shift, ← Change.refl_prod_token, act_prod_ten, act_refl, act_token]

theorem post_o_le_shift (R) {m : Mat a B A} {s : ℝ} (hm : m.Weigh s) :
    P.post m (P.o R A) ≤ P.shift (P.o R B) s := by
  rw [shift, le_act, act, ← post_mul, Change.symm_hom]
  exact P.post_o R (((Change.weigh_token_inv s).mul hm).mono (neg_add_cancel _).le)

theorem exists_shift_bounds_act_o (R) (g : Change a A B) :
    ∃ s : ℝ, 0 ≤ s ∧
      P.shift (P.o R B) (-s) ≤ P.act g (P.o R A) ∧
      P.act g (P.o R A) ≤ P.shift (P.o R B) s := by
  obtain ⟨s,h⟩ := g.hom.bound
  obtain ⟨t,k⟩ := g.inv.bound
  refine ⟨max (max s t) 0, le_max_right .., ?_, P.post_o_le_shift R (h.mono (by simp))⟩
  rw [le_act, act_shift, shift_le, neg_neg]
  exact P.post_o_le_shift R (k.mono (by simp))

end Panel
end OAI.NumberTheory.BSD.C02
