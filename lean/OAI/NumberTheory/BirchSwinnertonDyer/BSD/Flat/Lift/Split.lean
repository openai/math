module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Boxed

/-!
# Keeping local decompositions short

For one place and a whole family of price tests, have
decompositions at simultaneous bounds on

  cost + slope ⋅ local log norm.

When there are just two summands, we can group the decomposition
of powers into linearly many pieces (charging a binary width loss).
Thus for a fixed interior made of many tiles we can test affordability
without paying the place-independent width on all the parties as we
pass across *each* tile.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift

open _root_.Filter Filter

open NumberField H

variable {P Q I K : Type} [Field K] [NumberField K] [Places K]
variable {S : Type*}

def VBound (v : Place K) (x : I → K) (r : ℝ) :=
  match v with
  | .finite v => ∀ i, v.abs (x i) ≤ Real.exp r
  | .infinite v => archNorm v x ≤ Real.exp r

variable {v : Place K} {x y : I → K} {r q : ℝ}

lemma VBound.mono (h : VBound v x r) (e : r ≤ q) : VBound v x q := by
  cases v with
  | finite => exact fun i ↦ (h i).trans (Real.exp_le_exp.mpr e)
  | infinite v => exact le_trans h (Real.exp_le_exp.mpr e)

lemma vb_zero : VBound v (0 : I → K) r := by
  cases v <;> simp [VBound,arch_zero,(Real.exp_pos r).le]

lemma VBound.sub [Finite I] (h : VBound v x r) (g : VBound v y r) :
    VBound v (x-y) (r+1) := by
  have b : Real.exp r + Real.exp r ≤ Real.exp (r+1) := by
    rw [Real.exp_add, ← mul_two]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
  cases v with
  | finite v =>
    exact fun i ↦ (map_sub_le_add v.abs _ _).trans ((add_le_add (h i) (g i)).trans b)
  | infinite v => exact (arch_sub ..).trans ((add_le_add h g).trans b)

lemma vb_sum [Finite I] {s : Finset P} {x : P → I → K}
    (e : s.card ≤ Real.exp q) (h : ∀ j ∈ s, VBound v (x j) r) :
    VBound v (∑ j ∈ s, x j) (q+r) := by
  have b : ∑ _ ∈ s, Real.exp r ≤ Real.exp (q+r) := by
    rw [Finset.sum_const,nsmul_eq_mul,Real.exp_add]
    gcongr
  cases v with
  | finite v =>
    intro i
    rw [Finset.sum_apply]
    exact (v.abs.sum_le _ _).trans ((Finset.sum_le_sum (fun j hj ↦ h j hj i)).trans b)
  | infinite v => exact (arch_sum ..).trans ((Finset.sum_le_sum (fun j hj ↦ h j hj)).trans b)

lemma VBound.smul [Finite I] (h : VBound v x r) {c : K} (g : v.abs c ≤ Real.exp q) :
    VBound v (c • x) (q+r) := by
  cases v with
  | finite v =>
    intro i
    rw [Pi.smul_apply, smul_eq_mul, map_mul, Real.exp_add]
    exact mul_le_mul g (h i) (v.abs.nonneg _) (Real.exp_pos _).le
  | infinite v =>
    rw [VBound,arch_scale,Real.exp_add]
    exact mul_le_mul g h (archNorm_nonneg ..) (Real.exp_pos _).le

lemma VBound.outer [Finite I] [Finite Q] (h : VBound v x r) {y : Q → K} (g : VBound v y q) :
    VBound v (Lift.outer x y) (r+q) := by
  cases v with
  | finite v =>
    intro i
    rw [Lift.outer, map_mul, Real.exp_add]
    exact mul_le_mul (h _) (g _) (v.abs.nonneg _) (Real.exp_pos _).le
  | infinite v =>
    unfold Lift.outer
    rw [VBound,archNorm_prod,Real.exp_add]
    exact mul_le_mul h g (archNorm_nonneg ..) (Real.exp_pos _).le

lemma vb_basic {v : FPlace K} : VBound (.finite v) x 0 ↔ BasicAt v x := by simp [VBound,BasicAt]

lemma basic_int {t : Ten Q K} : (∀ v, t.BasicAt v) ↔ t.Integral :=
  forall_comm.trans (forall_congr' fun _ ↦ (integral_finite _).symm)

structure Bound (v : Place K) (G : S → TF Q K) (d : S → ℝ)
    (t : Ten Q K) (r : ℝ) (f : S → ℝ) : Prop where
  loc : VBound v t.val r
  price : ∀ j, (G j) t ≤ ↑(f j - d j * r)

variable {G : S → TF Q K} {d f g : S → ℝ} {t u : Ten Q K}

lemma Bound.mono (h : Bound v G d t r f) (e : f ≤ g) :
    Bound v G d t r g :=
  ⟨h.loc, fun j ↦ (h.price j).trans (WithBot.coe_le_coe.mpr (sub_le_sub (e j) le_rfl))⟩

lemma Bound.mul (h : Bound v G d t r f) (k : Bound v G d u q g) :
    Bound v G d (t*u) (r+q) (f+g) := by
  refine ⟨h.loc.outer k.loc, fun j ↦ ?_⟩
  rw [TF.mul, Pi.add_apply, mul_add, add_sub_add_comm, WithBot.coe_add]
  exact add_le_add (h.price j) (k.price j)

lemma Bound.iso (h : Bound v G d u r f) (e : t.Iso u) :
    Bound v G d t r f := by
  refine ⟨?_, fun j ↦ by rw [TF.iso _ e]; exact h.price j⟩
  cases v with
  | finite => exact fun i ↦ by rw [← e.val_eq]; exact h.loc _
  | infinite v =>
    rw [VBound, archNorm_equiv e.toEquiv t.val u.val (fun i ↦ (e.val_eq i).symm)]
    exact h.loc

lemma VBound.pi [Fintype I] {t : I → Ten Q K} {r : I → ℝ}
    (h : ∀ i, VBound v (t i).val (r i)) :
    VBound v (Ten.pi t).val (∑ i, r i) := by
  cases v with
  | finite v =>
    intro j
    rw [Ten.pi_val, finprod_eq_prod_of_fintype, map_prod, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ v.abs.nonneg _) (fun i _ ↦ h i _)
  | infinite v =>
    change archNorm v (fun j : ∀ i, (t i).I ↦ ∏ᶠ i, (t i).val (j i)) ≤ _
    simp only [finprod_eq_prod_of_fintype]
    rw [archNorm_pi,Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ archNorm_nonneg ..) (fun i _ ↦ h i)

lemma VBound.pow (h : VBound v t.val r) (n : ℕ) :
    VBound v (t^n).val (n*r) := by
  simpa using! VBound.pi (t := fun _ : Fin n ↦ t) (fun _ ↦ h)

lemma Bound.pi [Fintype I] {t : I → Ten Q K} {r : I → ℝ} {f : I → S → ℝ}
    (h : ∀ i, Bound v G d (t i) (r i) (f i)) :
    Bound v G d (Ten.pi t) (∑ i, r i) (∑ i, f i) := by
  constructor
  · exact VBound.pi (fun i ↦ (h i).loc)
  · intro j
    rw [TF.pi, finsum_eq_sum_of_fintype, Finset.sum_apply, Finset.mul_sum,
      ← Finset.sum_sub_distrib, WithBot.coe_sum]
    exact Finset.sum_le_sum (fun i _ ↦ (h i).price j)

def Parts (v : Place K) (G : S → TF Q K) (d : S → ℝ)
    (t : Ten Q K) (f : S → ℝ) (C D : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (x : I → t.I → K) (r : I → ℝ),
    Fintype.card I ≤ C ∧ t.val = ∑ i, x i ∧
    (∀ i, Boxed D (x i)) ∧
    ∀ i, Bound v G d (t.tensor (x i)) (r i) f

def Split (v : Place K) (G : S → TF Q K) (d : S → ℝ)
    (t : Ten Q K) (f : S → ℝ) : Prop :=
  ∃ c D : ℕ, 0 < D ∧ ∀ n : ℕ, Parts v G d (t^n) (n • f) ((n+1)^c) (D^n)

lemma Split.mono (h : Split v G d t f) (e : f ≤ g) : Split v G d t g := by
  obtain ⟨c,D,p,h⟩ := h
  refine ⟨c,D,p,fun n ↦ ?_⟩
  obtain ⟨_,_,_,_,card,E,bx,b⟩ := h n
  exact ⟨_,_,_,_,card,E,bx,fun i ↦ (b i).mono (by gcongr)⟩

lemma Bound.split (h : Bound v G d t r f) : Split v G d t f := by
  obtain ⟨D,p,bx⟩ := boxed_exists t.val
  refine ⟨0,D,p,fun n ↦ ⟨Unit,inferInstance,fun _ ↦ (t^n).val, fun _ ↦ n*r,
    by simp, by simp, fun i ↦ ?_,fun i ↦ ?_⟩⟩
  · simpa using! Boxed.words (fun _ : Fin n ↦ bx)
  · simpa using! Bound.pi (fun _ : Fin n ↦ h)

omit [NumberField K] [Places K] in
lemma price_le (F : TF Q K) (t : Ten Q K) :
    F t ≤ ↑(F.real t) := by
  by_cases h : t.NZ
  · rw [F.coe_real h]
  rw [(F.eq_bot_iff _).mpr h]
  exact bot_le

lemma split_bound (h : VBound v t.val r) :
    Split v G d t (fun j ↦ (G j).real t + d j * r) :=
  Bound.split ⟨h, fun j ↦ by rw [add_sub_cancel_right]; exact price_le _ _⟩

lemma Boxed.equiv {D} (h : Boxed D x) (e : Q ≃ I) : Boxed D (x ∘ e) :=
  ⟨fun i ↦ h.clear (e i), fun v ↦ (archNorm_equiv e (x ∘ e) x (fun _ ↦ rfl) v).le.trans (h.size v)⟩

lemma Parts.iso {C D} (h : Parts v G d u f C D) (e : t.Iso u) : Parts v G d t f C D := by
  obtain ⟨_,_,x,_,card,E,bx,b⟩ := h
  refine ⟨_,_,fun i ↦ x i ∘ e,_,card,funext fun j ↦ ?_,
    fun i ↦ (bx i).equiv e.toEquiv,
    fun i ↦ (b i).iso ⟨e.toIso,fun _ ↦ rfl⟩⟩
  rw [← e.val_eq,E]; simp [Finset.sum_apply]

lemma Parts.mul {A B D L} (h : Parts v G d t f A D) (k : Parts v G d u g B L) :
    Parts v G d (t*u) (f+g) (A*B) (D*L) := by
  obtain ⟨I,_,x,r,c,E,bx,b⟩ := h
  obtain ⟨J,_,y,q,C,e,by',Bu⟩ := k
  refine ⟨I × J,inferInstance,fun i ↦ outer (x i.1) (y i.2),fun i ↦ r i.1 + q i.2,
    by simpa using Nat.mul_le_mul c C,funext fun j ↦ ?_,fun i ↦ (bx _).outer (by' _),fun i ↦ (b i.1).mul (Bu i.2)⟩
  simp [E,e,Finset.sum_apply,outer,Fintype.sum_prod_type_right,Finset.sum_mul,Finset.mul_sum]

lemma Split.iso (h : Split v G d u f) (e : t.Iso u) : Split v G d t f :=
  let ⟨_,_,p,h⟩ := h; ⟨_,_,p,fun n ↦ (h n).iso (e.pow n)⟩

lemma Split.mul (h : Split v G d t f) (k : Split v G d u g) :
    Split v G d (t*u) (f+g) := by
  obtain ⟨a,D,p,h⟩ := h
  obtain ⟨b,L,q,k⟩ := k
  refine ⟨a+b,D*L,mul_pos p q,fun n ↦ ?_⟩
  rw [pow_add,smul_add,mul_pow]
  exact ((h n).mul (k n)).iso (.mulPow ..)

lemma Split.pi [Fintype I] {t : I → Ten Q K} {f : I → S → ℝ}
    (h : ∀ i, Split v G d (t i) (f i)) :
    Split v G d (Ten.pi t) (∑ i, f i) := by
  revert I
  refine @Fintype.induction_empty_option _ ?_ ?_ ?_
  · intro A B _ e ih t f h
    let := Fintype.ofEquiv _ e.symm
    rw [← Equiv.sum_comp e]
    exact (ih (fun i ↦ h (e i))).iso (.piReindex _ e)
  · intro t f h; exact (Bound.pi (r := fun _ ↦ 0) (fun i ↦ i.elim)).split
  · intro A _ ih t f h
    rw [Fintype.sum_option]
    exact ((h none).mul (ih (fun i ↦ h i))).iso (.piOption _)

lemma Split.pow (h : Split v G d t f) (n : ℕ) :
    Split v G d (t^n) (n • f) := by
  simpa using! Split.pi (fun _ : Fin n ↦ h)

lemma split_push {i : P → Q} {x : Ten P K}
    (h : Split v (fun j ↦ (G j).pull i) d x f) :
    Split v G d (x.push i) f := by
  obtain ⟨c,_,p,h⟩ := h
  refine ⟨c,_,p,fun n ↦ ?_⟩
  rw [← Ten.push_pow]
  obtain ⟨_,_,_,_,k,E,bx,b⟩ := h n
  exact ⟨_,_,_,_,k,E,bx,fun i ↦ ⟨(b i).loc,(b i).price⟩⟩

lemma parts_fiber [Fintype I] [Fintype P] {s : Finset Q}
    (on : t.On s) {x : I → t.I → K} (E : t.val = ∑ i, x i)
    {p : P → ℝ} {k : I → P} [Nonempty I]
    (h : ∀ i, Bound v G d (t.tensor (x i)) (p (k i)) f)
    {D} (bx : ∀ i, Boxed D (x i))
    (e : ∀ j, f j + ((G j).width s + d j) * Real.log (Fintype.card I) ≤ g j) :
    Parts v G d t g (Fintype.card P) (Fintype.card I * D) := by
  classical
  have ic : (0:ℝ) < Fintype.card I := by positivity
  refine ⟨P,‹_›,fun a ↦ ∑ i with k i = a, x i,
    fun a ↦ Real.log (Fintype.card I) + p a,le_rfl,E.trans (Finset.sum_fiberwise ..).symm,
    fun _ ↦ boxed_sum (fun i _ ↦ bx i) (Finset.card_le_univ _), fun a ↦ ?_⟩
  let u := Finset.univ.filter (fun i ↦ k i = a)
  have H (i) (hi : i ∈ u) : Bound v G d (t.tensor (x i)) (p a) f :=
    (Finset.mem_filter.mp hi).2 ▸ h i
  refine ⟨vb_sum (by rw [Real.exp_log ic]; exact_mod_cast u.card_le_univ)
    (fun i hi ↦ (H i hi).loc), fun j ↦ ?_⟩
  refine ((G j).sum_le on u x (fun i hi ↦ (H i hi).price j)).trans ?_
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  have lc : Real.log u.card ≤ Real.log (Fintype.card I) := by
    rcases Nat.eq_zero_or_pos u.card with h|h
    · rw [h,Nat.cast_zero,Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast (Fintype.card_pos (α := I)))
    exact Real.log_le_log (by positivity) (by exact_mod_cast u.card_le_univ)
  linarith only [mul_le_mul_of_nonneg_left lc ((G j).width_nonneg s), e j]

lemma split_two {s : Finset Q} (on : t.On s) {x y}
    (E : t.val = x + y)
    (h : Bound v G d (t.tensor x) q f)
    (l : Bound v G d (t.tensor y) r f)
    (e : ∀ j, f j + ((G j).width s + d j) * Real.log 2 ≤ g j) :
    Split v G d t g := by
  let z (b : Bool) := if b then y else x
  obtain ⟨a,ap,ax⟩ := boxed_exists x
  obtain ⟨b,bp,by'⟩ := boxed_exists y
  have p : 0 < a*b := by positivity
  have bx i : Boxed (a*b) (z i) := by
    cases i
    · exact ax.mono p (dvd_mul_right ..)
    · exact by'.mono p (dvd_mul_left ..)
  refine ⟨1,2*(a*b),by positivity,fun n ↦ ?_⟩
  let k (w : Fin n → Bool) : Fin (n+1) :=
    ⟨(Finset.univ.filter fun i ↦ w i).card,Nat.lt_succ_of_le (by
      simpa using (Finset.univ.filter fun i ↦ w i).card_le_univ)⟩
  let t' (w : Fin n → Bool) := Ten.pi fun i ↦ t.tensor (z (w i))
  rw [pow_one,mul_pow,show 2^n = Fintype.card (Fin n → Bool) by simp,
    ← Fintype.card_fin (n+1)]
  refine parts_fiber (f := n • f) (x := fun w ↦ (t' w).val)
    (p := fun i ↦ n*q+i.val*(r-q))
    (k := k) (Box.On.pow on n) (funext fun i ↦ ?_) (fun w ↦ ?_) (fun w ↦ ?_) (fun j ↦ ?_)
  · refine Eq.trans ?_ (Finset.sum_apply (M := fun _ ↦ K) i _ (fun w ↦ (t' w).val)).symm
    simpa [E,t',z,finprod_eq_prod_of_fintype, add_comm] using!
      Fintype.prod_sum (fun j b ↦ z b (i j))
  · have H (b : Bool) : Bound v G d (t.tensor (z b)) (q + if b then r-q else 0) f := by
      cases b
      · simpa [z] using h
      · simpa [z] using l
    simpa [mul_sub,k,Finset.sum_add_distrib,← Finset.sum_filter] using! Bound.pi (fun i ↦ H (w i))
  · simpa using! Boxed.words (fun i ↦ bx (w i))
  · simp [Real.log_pow]
    linarith only [mul_le_mul_of_nonneg_left (e j) (Nat.cast_nonneg (α := ℝ) n)]

lemma Split.localize [Finite P] {i : P → Q} {w : ℝ} (hw : 0 < w)
    {E : TestPoint P K w → TF Q K}
    (ext : ∀ j, (E j).Triv ∧ (E j).pull i = j.F)
    {d f g : TestPoint P K w → ℝ} (h : Split v E d t f)
    (hd : ∀ j, 0 ≤ d j)
    {z : K} (hz : v.abs z ≤ Real.exp (r+q-1))
    (e : ∀ j, f j + d j * r + 1 ≤ g j) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∃ x,
      Boxed (D^n) x ∧ VBound v (((z • t)^n).val - x) (n*q) ∧
        ∀ j, Safe i j.F (((z • t)^n).tensor x) (n * g j) := by
  obtain ⟨c,D,Dp,h⟩ := h
  obtain ⟨L,Lp,zl⟩ := mini_exists z
  refine ⟨2*(L*D), by positivity,?_⟩
  have a : 1 < Real.exp (1/w) := Real.one_lt_exp_iff.mpr (by positivity)
  have slow := cheap_succ.pow c
  filter_upwards [slow.bound a, slow.bound (by norm_num : (1:ℝ) < 2)] with n hn en
  obtain ⟨I,_,x,p,card,X,bx,b⟩ := h n
  have cnt : Fintype.card I ≤ 2^n := card.trans (by exact_mod_cast en)
  let y (k : I) := if -(n*r) ≤ p k then (z^n) • x k else 0
  have sz : v.abs (z^n) ≤ Real.exp (n*(r+q-1)) := by
    rw [map_pow, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (v.abs.nonneg _) hz n
  refine ⟨∑ k, y k, ?_, ?_, fun j ↦ ?_⟩
  · rw [mul_pow,mul_pow]
    refine boxed_sum (fun k _ ↦ ?_) cnt
    unfold y
    split
    · exact (bx k).smul (zl.pow n)
    · exact boxed_zero
  · have le : (Fintype.card I : ℝ) ≤ Real.exp n :=
      (show (Fintype.card I : ℝ) ≤ 2^n by exact_mod_cast cnt).trans
        (by rw [← mul_one (n:ℝ), Real.exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _)
    rw [val_pow_smul, X, Finset.smul_sum, ← Finset.sum_sub_distrib,
      show (n:ℝ)*q = n+(n*q-n) by ring]
    refine vb_sum le (fun k _ ↦ ?_)
    unfold y
    split
    · rw [sub_self]; exact vb_zero
    rw [sub_zero]
    exact ((b k).loc.smul sz).mono (by linarith)
  · have B (k : I) : Safe i j.F ((t^n).tensor (y k)) (n*(f j+d j*r)) := by
      refine .of_extension _ (ext j).1 (ext j).2 ?_
      unfold y
      split
      · rename_i hp
        refine (price_smul (x := (t^n).tensor (x k)) (ext j).1 _).trans
          (((b k).price j).trans (WithBot.coe_le_coe.mpr ?_))
        simp only [Pi.smul_apply, nsmul_eq_mul]
        linarith only [mul_le_mul_of_nonneg_left hp (hd j)]
      rw [((E j).eq_bot_iff _).mpr (not_not.mpr rfl)]
      exact bot_le
    refine (safe_sum _ B (one_le_pow₀ a.le)
      ((show (Fintype.card I : ℝ) ≤ (n+1:ℝ)^c by exact_mod_cast card).trans hn)).mono ?_
    rw [j.width, Real.log_pow, Real.log_exp, mul_left_comm w, mul_one_div_cancel hw.ne']
    exact (mul_add ..).symm.le.trans (mul_le_mul_of_nonneg_left (e j) (by positivity))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift
