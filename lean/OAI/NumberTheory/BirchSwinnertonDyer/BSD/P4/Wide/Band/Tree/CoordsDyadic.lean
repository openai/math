module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.CoordsTame


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Tree
open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
open Category Limits Preadditive

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]


/-- Left edge of the level-`n` block containing `i`. -/
def L (i : ℤ) : ℕ → ℤ
  | 0 => i
  | n+1 => if (2:ℤ)^(n+1) ∣ 3 * L i n + 1 then L i n else L i n - 2^n

/-- Right edge. -/
def R (i : ℤ) (n : ℕ) : ℤ := L i n + 2^n

lemma L_zero (i : ℤ) : L i 0 = i := by simp [L]
lemma R_zero (i : ℤ) : R i 0 = i+1 := by simp [R, L]

lemma LR (i : ℤ) (n : ℕ) : L i n < R i n := by
  unfold R
  exact lt_add_of_pos_right _ (by positivity)

lemma L_cases (i : ℤ) (n : ℕ) :
    L i n = L i (n+1) ∨ L i n = L i (n+1) + 2^n := by
  rw [L]; split <;> omega

lemma anti_L (i : ℤ) : Antitone (L i) := by
  apply antitone_nat_of_succ_le
  intro n
  have := L_cases i n
  have : 0 < (2:ℤ)^n := by positivity
  omega

lemma mono_R (i : ℤ) : Monotone (R i) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [R, pow_succ]
  have := L_cases i n
  have : 0 < (2:ℤ)^n := by positivity
  omega

lemma L_le (i : ℤ) (n : ℕ) : L i n ≤ i := (anti_L i (Nat.zero_le n)).trans_eq (L_zero _)
lemma le_R (i : ℤ) (n : ℕ) : i+1 ≤ R i n := (R_zero i).symm.trans_le (mono_R i (Nat.zero_le n))

lemma dvd_L (i : ℤ) (n : ℕ) : (2:ℤ)^n ∣ 3 * L i n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [L]
    split
    · assumption
    rename_i hn
    obtain ⟨k, hk⟩ := ih
    have hk' : ¬ 2 ∣ k := by
      rintro ⟨m,rfl⟩
      exact hn ⟨m, by rw [hk, pow_succ, mul_assoc]⟩
    obtain ⟨m, hm⟩ : 2 ∣ k - 3 := by omega
    refine ⟨m, ?_⟩
    rw [pow_succ, mul_assoc, ← hm, mul_sub _ k, ← hk]
    ring

lemma dvd_R (i : ℤ) (n : ℕ) : (2:ℤ)^n ∣ 3 * R i n + 1 := by
  rw [show 3 * R i n + 1 = (3 * L i n + 1) + 3 * 2^n by unfold R; ring]
  exact dvd_add (dvd_L ..) (dvd_mul_left ..)

lemma wide {x : ℤ} {n : ℕ} (h : (2:ℤ)^n ∣ 3 * x + 1) :
    2^n ≤ 3 * x + 1 ∨ 2^n ≤ -(3 * x + 1) := by
  rcases lt_or_ge 0 (3*x+1) with e|e
  · exact Or.inl (Int.le_of_dvd e h)
  · exact Or.inr (Int.le_of_dvd (by omega) (dvd_neg.mpr h))

/-- Depth of a common ancestor of `i` and `j`. -/
def height (i j : ℤ) : ℕ :=
  ⌈ell (3 * (|(i:ℝ)| + |(j:ℝ)|) + 1) * (Real.log 2)⁻¹⌉₊ + 1

lemma height_pos (i j : ℤ) : 0 < height i j := Nat.succ_pos _

lemma height_large (i j : ℤ) : 3 * (|i| + |j|) + 1 < 2 ^ height i j := by
  let t := 3 * (|(i:ℝ)| + |(j:ℝ)|) + 1
  suffices t < 2 ^ height i j by dsimp [t] at this; exact_mod_cast this
  calc
    _ < (1 + |t|) := by linarith [le_abs_self t]
    _ ≤ _ := ?_
  have e : (2:ℝ) ^ height i j = Real.exp (↑(height i j) * Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log]; positivity
  rw [e, ←Real.log_le_iff_le_exp (by positivity), ← div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), div_eq_mul_inv]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))

lemma height_mem (i j : ℤ) : L i (height i j) ≤ j ∧ j < R i (height i j) := by
  have := wide (dvd_L i (height i j))
  have := wide (dvd_R i (height i j))
  have := L_le i (height i j)
  have := le_R i (height i j)
  have := height_large i j
  rw [abs_eq_max_neg, abs_eq_max_neg] at this
  omega

lemma ancestor (i j : ℤ) : L i (height i j) = L j (height i j) := by
  obtain ⟨a,b⟩ := height_mem i j
  have c := L_le j (height i j)
  have d := le_R j (height i j)
  have hp : IsCoprime (2:ℤ) 3 := ⟨-1,1,rfl⟩
  have dvd : (2:ℤ)^height i j ∣ L i (height i j) - L j (height i j) := by
    apply hp.pow_left.dvd_of_dvd_mul_left
    simpa [mul_sub] using dvd_sub (dvd_L i (height i j)) (dvd_L j (height i j))
  dsimp only [R] at b d
  by_contra h
  rcases lt_or_gt_of_ne h with h|h
  · have := Int.le_of_dvd (by omega) (dvd_neg.mpr dvd)
    omega
  · have := Int.le_of_dvd (by omega) dvd
    omega

/-- Two distinct units occupy adjacent children at their merge. -/
lemma merge {i j : ℤ} (hij : i < j) :
    ∃ n, L i (n+1) = L j (n+1) ∧ R i (n+1) = R j (n+1) ∧ R i n = L j n := by
  generalize hm : height i j = m
  have h := hm ▸ ancestor i j
  clear hm
  induction m with
  | zero =>
    rw [L_zero,L_zero] at h
    omega
  | succ m ih =>
    by_cases k : L i m = L j m
    · exact ih k
    refine ⟨m,h,by simp [R,h],?_⟩
    have := L_cases i m
    have := L_cases j m
    have := L_le i m
    have b := le_R j m
    unfold R at *
    omega

variable {I : Type} {u : I → ℝ} {k l : I → ℤ} {n : I → ℕ}

lemma height_poly (mk : Moderate u fun i => k i) (ml : Moderate u fun i => l i) :
    Poly u (fun i => height (k i) (l i)) := by
  let q i := ell (3 * (|(k i : ℝ)| + |(l i : ℝ)|) + 1) * (Real.log 2)⁻¹
  have mq : Poly u q :=
    (((Moderate.const u 3).mul (mk.abs.add ml.abs)).add (.const ..)).ell.mul (.const ..)
  apply ((mq.add (.const u 1)).add (.const u 1)).of_le'
  intro i
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  change (↑(⌈q i⌉₊+1) : ℝ) ≤ _
  push_cast
  gcongr
  exact (Nat.ceil_lt_add_one (mul_nonneg (ell_nonneg _) (inv_nonneg.mpr (Real.log_nonneg (by norm_num))))).le

lemma mod_pow (pn : Poly u fun i => n i) :
    Moderate u (fun i => ((2:ℤ)^(n i) : ℤ)) := by
  apply ((pn.mul (.const _ (Real.log 2))).exp).congr
  intro i
  push_cast
  rw [Real.exp_nat_mul,Real.exp_log]
  positivity

lemma mod_L (mk : Moderate u fun i => k i) (pn : Poly u fun i => n i) :
    Moderate u (fun i => L (k i) (n i)) := by
  apply (mk.abs.add (mod_pow pn)).of_le'
  intro i
  have h : |L (k i) (n i)| ≤ |k i| + 2 ^ n i := by
    rw [abs_eq_max_neg,abs_eq_max_neg]
    have := L_le (k i) (n i)
    have := le_R (k i) (n i)
    unfold R at *
    omega
  exact_mod_cast h

lemma mod_R (mk : Moderate u fun i => k i) (pn : Poly u fun i => n i) :
    Moderate u (fun i => R (k i) (n i)) :=
  (mod_L mk pn).int_add (mod_pow pn)

/-! ## The splitting step

Along a branch we need to extend the child prefix via a splitting,
but starting at a possibly later lower bound. This is obtained by restricting
the splitting section (it preserves the suffix filtration). Dually we
restrict the retraction onto the child suffix. At a fork the two restricted
maps remain orthogonal.
-/

variable {X : Band C} (F : X.Frame) {a b m x y : ℝ}

/-- Section extending a suffix of the child prefix. -/
def extend (h : a ≤ x) (hx : x ≤ m) (g : m ≤ b) : X.B x m ⟶ X.B x b :=
  X.tr h le_rfl ≫ (F.split (h.trans hx) g).s ≫ (F.split h (hx.trans g)).r

/-- Retraction onto a prefix of the child suffix. -/
def reclaim (h : a ≤ m) (hy : m ≤ y) (g : y ≤ b) : X.B a y ⟶ X.B m y :=
  (F.split (h.trans hy) g).s ≫ (F.split h (hy.trans g)).r ≫ X.tr le_rfl g

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
@[reassoc] lemma extend_suffix [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {X : Band C} (F : X.Frame) {a b m x : ℝ} (h : a ≤ x) (hx : x ≤ m) (g : m ≤ b) :
    extend F h hx g ≫ X.tr h le_rfl =
      X.tr h le_rfl ≫ (F.split (h.trans hx) g).s := by
  unfold extend
  rw [← assoc, assoc (_ ≫ _)]
  apply Splitting.factor_i
  rw [assoc,← X.tr_tr le_rfl g le_rfl hx, Splitting.s_p_assoc]
  exact (F.split h hx).zero

@[reassoc] lemma extend_tr (h : a ≤ x) (hx : x ≤ m) (g : m ≤ b) :
    extend F h hx g ≫ X.tr le_rfl g = 𝟙 _ := by
  have := X.mono_tr h m
  rw [← cancel_mono (X.tr h le_rfl),assoc,X.tr_tr,
      ←X.tr_tr h le_rfl le_rfl g,extend_suffix_assoc,Splitting.s_p,comp_id,id_comp]

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
@[reassoc] lemma prefix_reclaim [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {X : Band C} (F : X.Frame) {a b m y : ℝ} (h : a ≤ m) (hy : m ≤ y) (g : y ≤ b) :
    X.tr le_rfl g ≫ reclaim F h hy g =
      (F.split h (hy.trans g)).r ≫ X.tr le_rfl g := by
  apply Splitting.factor_p
  rw [← X.tr_tr hy le_rfl h le_rfl,assoc,Splitting.i_r_assoc]
  exact (F.split hy g).zero

@[reassoc] lemma tr_reclaim (h : a ≤ m) (hy : m ≤ y) (g : y ≤ b) :
    X.tr h le_rfl ≫ reclaim F h hy g = 𝟙 _ := by
  have := X.epi_tr m g
  rw [← cancel_epi (X.tr le_rfl g),←assoc,X.tr_tr,
      ←X.tr_tr h le_rfl le_rfl g,assoc,prefix_reclaim,Splitting.i_r_assoc,comp_id]

@[reassoc] lemma fork (h : a ≤ x) (hx : x ≤ m) (hy : m ≤ y) (g : y ≤ b) :
    extend F h hx (hy.trans g) ≫ X.tr h g ≫ reclaim F (h.trans hx) hy g = 0 := by
  rw [←X.tr_tr h le_rfl le_rfl g,assoc,prefix_reclaim,
      extend_suffix_assoc,Splitting.s_r_assoc,zero_comp,comp_zero]

lemma fork_of_eq {a' b' m' : ℝ} (h : a ≤ x) (hx : x ≤ m) (hb : m ≤ b)
    (h' : a' ≤ m') (hy : m' ≤ y) (g : y ≤ b') (hx' : a' ≤ x) (hy' : y ≤ b)
    (ea : a = a') (eb : b = b') (em : m = m') :
    extend F h hx hb ≫ X.tr hx' hy' ≫ reclaim F h' hy g = 0 := by
  subst_vars
  exact fork F h hx hy g

/-! ## Unit vectors and unit covectors

We form coherent extensions of each unit vector, using the branch of
the dyadic tree containing its index. Dually we form coherent extensions
of the unit covector along that same branch. To compare a vector with a
covector one only needs finite stages whose block(s) contain both indices.
In the nontrivial case (the vector's index strictly smaller), at the first
common block orthogonality is precisely the fork lemma above.
-/

variable (i : ℤ)

local notation "unitObj" => X.LA.obj i

lemma i_le_R (i : ℤ) (n : ℕ) : i ≤ R i n := by have := le_R i n; omega
lemma L_lt (i : ℤ) (n : ℕ) : L i n ≤ i + 1 := by have := L_le i n; omega

def forward (n : ℕ) : X.B i (R i n) ⟶ X.B i (R i (n+1)) :=
  extend F (Int.cast_le.mpr (L_le i (n+1))) (Int.cast_le.mpr (i_le_R i n))
    (Int.cast_le.mpr (mono_R i (Nat.le_succ n)))

def backward (n : ℕ) : X.B (L i (n+1)) (↑(i+1 : ℤ)) ⟶ X.B (L i n) (↑(i+1 : ℤ)) :=
  reclaim F (Int.cast_le.mpr (anti_L i (Nat.le_succ n))) (Int.cast_le.mpr (L_lt i n))
    (Int.cast_le.mpr (le_R i (n+1)))

def liftUp : ∀ n, unitObj ⟶ X.B i (R i n)
  | 0 => 𝟙 unitObj
  | n+1 => liftUp n ≫ forward F i n

def projectDown : ∀ n, X.B (L i n) (↑(i+1 : ℤ)) ⟶ unitObj
  | 0 => 𝟙 unitObj
  | n+1 => backward F i n ≫ projectDown n

@[reassoc] lemma liftUp_tr {m n : ℕ} (h : m ≤ n) :
    liftUp F i n ≫ X.tr le_rfl (Int.cast_le.mpr (mono_R i h)) = liftUp F i m := by
  induction h with
  | refl => rw [X.tr_refl,comp_id]
  | @step n h ih =>
    rw [liftUp,assoc,←X.tr_tr le_rfl (Int.cast_le.mpr (mono_R i (Nat.le_succ n)))
      le_rfl (Int.cast_le.mpr (mono_R i h))]
    unfold forward
    rw [extend_tr_assoc, ih]

@[reassoc] lemma tr_projectDown {m n : ℕ} (h : m ≤ n) :
    X.tr (Int.cast_le.mpr (anti_L i h)) le_rfl ≫ projectDown F i n =
      projectDown F i m := by
  induction h with
  | refl => rw [X.tr_refl,id_comp]
  | @step n h ih =>
    rw [projectDown, ←X.tr_tr (Int.cast_le.mpr (anti_L i h)) le_rfl
      (Int.cast_le.mpr (anti_L i (Nat.le_succ n))) le_rfl, assoc]
    unfold backward
    rw [tr_reclaim_assoc, ih]

/-- Vector with increasing upper endpoint. -/
def vector (l : ℤ) : unitObj ⟶ X.B i l :=
  liftUp F i (height i l) ≫ X.tr le_rfl (Int.cast_le.mpr (height_mem i l).2.le)

/-- Covector with decreasing lower endpoint. -/
def covector (k : ℤ) : X.B k (↑(i+1 : ℤ)) ⟶ unitObj :=
  X.tr (Int.cast_le.mpr (height_mem i k).1) le_rfl ≫ projectDown F i (height i k)

lemma vector_eq {l : ℤ} {n : ℕ} (h : l ≤ R i n) :
    vector F i l = liftUp F i n ≫ X.tr le_rfl (Int.cast_le.mpr h) := by
  unfold vector
  rw [←liftUp_tr F i (le_max_left _ n), ←liftUp_tr F i (le_max_right (height i l) n)]
  simp only [assoc, X.tr_tr]

lemma covector_eq {k : ℤ} {n : ℕ} (h : L i n ≤ k) :
    covector F i k = X.tr (Int.cast_le.mpr h) le_rfl ≫ projectDown F i n := by
  unfold covector
  rw [←tr_projectDown F i (le_max_left _ n), ←tr_projectDown F i (le_max_right (height i k) n)]
  simp only [X.tr_tr_assoc]

@[reassoc] lemma vector_tr {k l : ℤ} (h : (k:ℝ) ≤ l) :
    vector F i l ≫ X.tr le_rfl h = vector F i k := by
  rw [vector_eq F i ((Int.cast_le.mp h).trans (height_mem i l).2.le)]
  unfold vector
  rw [assoc,X.tr_tr]

@[reassoc] lemma tr_covector {k l : ℤ} (h : (k:ℝ) ≤ l) :
    X.tr h le_rfl ≫ covector F i k = covector F i l := by
  rw [covector_eq F i ((height_mem i k).1.trans (Int.cast_le.mp h))]
  unfold covector
  rw [X.tr_tr_assoc]

@[reassoc] lemma vector_unit : vector F i (i+1) = 𝟙 _ := by
  erw [vector_eq F i (le_R i 0),liftUp,id_comp]
  exact X.tr_refl ..

@[reassoc] lemma covector_unit : covector F i i = 𝟙 _ := by
  erw [covector_eq F i (L_le i 0),projectDown,comp_id]
  exact X.tr_refl ..

lemma orthogonal (j : ℤ) (h : i ≠ j) : vector F i (j+1) ≫ covector F j i = 0 := by
  rcases lt_or_gt_of_ne h with h|h
  · obtain ⟨n, eL, eR, em⟩ := merge h
    rw [vector_eq F i ((le_R j (n+1)).trans_eq eR.symm),
        covector_eq F j (eL.symm.trans_le (L_le i (n+1))),
        assoc,X.tr_tr_assoc,liftUp,projectDown,assoc]
    unfold forward backward
    rw [←assoc _ _ (projectDown ..), ←assoc _ _ (projectDown ..)]
    rw [fork_of_eq F _ _ _ _ _ _ _ _ (congrArg _ eL) (congrArg _ eR) (congrArg _ em),
        zero_comp,comp_zero]
  · have e : ((j+1 : ℤ) : ℝ) ≤ i := Int.cast_le.mpr (by omega)
    rw [(X.empty e).eq_of_src (covector ..) 0, comp_zero]

/-! ## Tameness

A unit vector/covector travels through a chain of length polynomial
in the (logarithmic) index bounds. Each edge uses moderate endpoints
of the splitting data, so these chain products are jointly tame.
-/

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
lemma chain_forward [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] {X : Band C} (F : X.Frame)
    (i : ℤ) (n : ℕ) :
    chain (X:=fun r : Fin (n+1) => X.B i (R i r.val)) (fun r => forward F i r.val) =
      liftUp F i n := by
  induction n with
  | zero =>
    erw [chain_nil,liftUp]
    rfl
  | succ n ih =>
    rw [chain_snoc,liftUp]
    exact ih =≫ forward F i n

omit [Preadditive C] [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
private lemma chain_right [Preadditive C] [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {n : ℕ} {Y : Fin (n+1) → C} {Z : C}
    (g : ∀ r : Fin n, Y (src r) ⟶ Y (tgt r)) (f : ∀ r, Y r ⟶ Z)
    (h : ∀ r, g r ≫ f (tgt r) = f (src r)) :
    chain g ≫ f lastV = f fstV := by
  induction n with
  | zero => rw [chain_nil,id_comp]
  | succ n ih =>
    rw [chain_cons,assoc, ih _ (fun r => f (tgt r)) (fun r => h (tgt r))]
    exact h fstV

private def back {n m : ℕ} (h : n = m + 1) :
    X.B (L i n) (↑(i+1 : ℤ)) ⟶ X.B (L i m) (↑(i+1 : ℤ)) :=
  reclaim F (Int.cast_le.mpr (anti_L i (show m ≤ n by omega))) (Int.cast_le.mpr (L_lt i m))
    (Int.cast_le.mpr (le_R i n))

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
private lemma back_project [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {X : Band C} (F : X.Frame) (i : ℤ) {n m : ℕ} (h : n = m + 1) :
    back F i h ≫ projectDown F i m = projectDown F i n := by
  subst n; symm; rw [projectDown]; rfl

private lemma dec {n : ℕ} (r : Fin n) :
    n - (src r).val = n - (tgt r).val + 1 := by simp only; omega

private lemma chain_back (n : ℕ) :
    chain (X:=fun r : Fin (n+1) => X.B (L i (n - r.val)) (↑(i+1 : ℤ)))
      (fun r => back F i (dec r)) ≫ projectDown F i (n-n) =
      projectDown F i n :=
  chain_right (Y:=fun r : Fin (n+1) => X.B (L i (n - r.val)) (↑(i+1 : ℤ)))
    _ (fun r => projectDown F i (n - r.val)) (fun r => back_project F i (dec r))

variable {T : TameSys C} [T.Law] {W : I → Band C} {G : ∀ i, (W i).Frame}

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
lemma good_extend [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] {I : Type} {u : I → ℝ}
    {T : TameSys C} [T.Law] {W : I → Band C} {G : ∀ i, (W i).Frame}
    (hG : Frame.Tame T u G) {a x m b : I → ℝ}
    (ma : Moderate u a) (mx : Moderate u x) (mm : Moderate u m) (mb : Moderate u b)
    (h : ∀ i, a i ≤ x i) (g : ∀ i, x i ≤ m i) (e : ∀ i, m i ≤ b i) :
    T.GoodMap u (fun i => extend (G i) (h i) (g i) (e i)) :=
  (hG.here.obj.tr mx mm ma mm h (fun _ => le_rfl)).comp
    ((hG.here.split ma mm mb (fun i => (h i).trans (g i)) e).s.comp
      (hG.here.split ma mx mb h (fun i => (g i).trans (e i))).r)

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
lemma good_reclaim [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] {I : Type} {u : I → ℝ}
    {T : TameSys C} [T.Law] {W : I → Band C} {G : ∀ i, (W i).Frame}
    (hG : Frame.Tame T u G) {a m y b : I → ℝ}
    (ma : Moderate u a) (mm : Moderate u m) (my : Moderate u y) (mb : Moderate u b)
    (h : ∀ i, a i ≤ m i) (g : ∀ i, m i ≤ y i) (e : ∀ i, y i ≤ b i) :
    T.GoodMap u (fun i => reclaim (G i) (h i) (g i) (e i)) :=
  (hG.here.split ma my mb (fun i => (h i).trans (g i)) e).s.comp
    ((hG.here.split ma mm mb h (fun i => (g i).trans (e i))).r.comp
      (hG.here.obj.tr mm mb mm my (fun _ => le_rfl) e))

lemma good_forward (hG : Frame.Tame T u G)
    (mk : Moderate u fun i => k i) (pn : Poly u fun i => n i) :
    T.GoodMap u (fun i => forward (G i) (k i) (n i)) := by
  have ps : Poly u fun i => (↑(n i+1) : ℝ) := by
    push_cast
    exact pn.add (.const ..)
  exact good_extend hG (mod_L mk ps) mk (mod_R mk pn) (mod_R mk ps)
    (fun i => Int.cast_le.mpr (L_le ..)) (fun i => Int.cast_le.mpr (i_le_R ..))
    (fun i => Int.cast_le.mpr (mono_R _ (Nat.le_succ _)))

private lemma good_back (hG : Frame.Tame T u G) {m : I → ℕ}
    (mk : Moderate u fun i => k i) (pn : Poly u fun i => n i) (pm : Poly u fun i => m i)
    (h : ∀ i, n i = m i + 1) :
    T.GoodMap u (fun i => back (G i) (k i) (h i)) := by
  unfold back
  have le (i) : m i ≤ n i := by rw [h]; omega
  exact good_reclaim hG (mod_L mk pn) (mod_L mk pm) (mk.int_add (.const ..)) (mod_R mk pn)
    (fun i => Int.cast_le.mpr (anti_L _ (le i))) (fun _ => Int.cast_le.mpr (L_lt ..))
    (fun _ => Int.cast_le.mpr (le_R ..))

private lemma poly_subindex (pn : Poly u fun i => n i) {r : (Σ i, Fin (n i)) → ℕ}
    (h : ∀ p, r p ≤ n p.1) :
    Poly (fun p => u p.1) (fun p => r p) :=
  (pn.comp Sigma.fst).of_le' fun p => by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast h p

lemma good_lift (hG : Frame.Tame T u G)
    (mk : Moderate u fun i => k i) (pn : Poly u fun i => n i) (pos : ∀ i, 0 < n i) :
    T.GoodMap u (fun i => liftUp (G i) (k i) (n i)) :=
  (TameSys.GoodMap.chain_pos
    (X:=fun i r => (W i).B (k i) (R (k i) r.val))
    (f:=fun i r => forward (G i) (k i) r.val) pn pos
    (good_forward (hG.reindex Sigma.fst) (mk.comp Sigma.fst)
      (poly_subindex pn (r:=fun p => p.2.val) (fun p => p.2.isLt.le)))).congr
      (fun _ => chain_forward ..)

lemma good_project (hG : Frame.Tame T u G)
    (mk : Moderate u fun i => k i) (pn : Poly u fun i => n i) (pos : ∀ i, 0 < n i) :
    T.GoodMap u (fun i => projectDown (G i) (k i) (n i)) := by
  have hend : T.GoodMap u (fun i => projectDown (G i) (k i) (n i - n i)) := by
    suffices ∀ m : I → ℕ, m = (fun _ => 0) → T.GoodMap u (fun i => projectDown (G i) (k i) (m i)) from
      this _ (funext (fun i => Nat.sub_self (n i)))
    rintro _ rfl
    refine ((hG.here.obj.B mk (mk.int_add (.const _ (1:ℤ)))).id).congr (fun _ => ?_)
    erw [projectDown]
  exact ((TameSys.GoodMap.chain_pos
    (X:=fun i r => (W i).B (L (k i) (n i - r.val)) (↑(k i + 1 : ℤ)))
    (f:=fun i r => back (G i) (k i) (dec r)) pn pos
    (good_back (hG.reindex Sigma.fst) (mk.comp Sigma.fst)
      (poly_subindex pn (r:=fun p => n p.1 - (src p.2).val) (fun _ => Nat.sub_le ..))
      (poly_subindex pn (r:=fun p => n p.1 - (tgt p.2).val) (fun _ => Nat.sub_le ..))
      (fun _ => dec _))).comp hend).congr (fun _ => chain_back ..)

lemma good_vector (hG : Frame.Tame T u G)
    (mk : Moderate u fun i => k i) (ml : Moderate u fun i => l i) :
    T.GoodMap u (fun i => vector (G i) (k i) (l i)) :=
  (good_lift hG mk (height_poly mk ml) (fun _ => height_pos ..)).comp
    (hG.here.obj.tr mk (mod_R mk (height_poly mk ml)) mk ml (fun _ => le_rfl)
      (fun _ => Int.cast_le.mpr (height_mem ..).2.le))

lemma good_covector (hG : Frame.Tame T u G)
    (mk : Moderate u fun i => k i) (ml : Moderate u fun i => l i) :
    T.GoodMap u (fun i => covector (G i) (k i) (l i)) :=
  (hG.here.obj.tr ml (mk.int_add (.const ..)) (mod_L mk (height_poly mk ml))
    (mk.int_add (.const ..)) (fun _ => Int.cast_le.mpr (height_mem ..).1) (fun _ => le_rfl)).comp
      (good_project hG mk (height_poly mk ml) (fun _ => height_pos ..))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Tree
