import OAI.Geometry.ExoticSphere.Annulus.ColoringMatrices

/-!
Correct the coloring matrices by powers of the frame matrix determined by the signs of the preceding
strands.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.ParallelCores.WebMatrices
open scoped Matrix Classical
open AnnularWords Skein.EnhancedSewing Skein.SignedDisk.WebSector
open OAI.RepresentationTheory.Algebraic
open OAI.RepresentationTheory.Algebraic.GL2

section Spool

variable {n : ℕ}

def prefixWeight (w : Fin n → Bool) (i : Fin n) : ℤ :=
  ∑ j, if j < i then chargeSign (w j) else 0

def frameExponent (w : Fin n → Bool) (i : Fin n) : ℤ :=
  prefixWeight w i - (if w i then 0 else 1)

lemma frameExponent_left (x y : Word .bare) (i : Fin x.n) :
    frameExponent (x.append y).sign (i.castAdd y.n) = frameExponent x.sign i := by
  change frameExponent (Fin.append x.sign y.sign) _ = _
  have h (j : Fin y.n) : ¬ Fin.natAdd x.n j < i.castAdd y.n := by
    change ¬ x.n + j.val < i.val
    omega
  simp [frameExponent, prefixWeight, Fin.sum_univ_add, h]
  rfl

lemma frameExponent_right (x y : Word .bare) (i : Fin y.n) :
    frameExponent (x.append y).sign (Fin.natAdd x.n i) = x.weight + frameExponent y.sign i := by
  change frameExponent (Fin.append x.sign y.sign) _ = _
  have h (j : Fin x.n) : j.castAdd y.n < Fin.natAdd x.n i := by
    change j.val < x.n + i.val
    omega
  simp [frameExponent, prefixWeight, Fin.sum_univ_add, h, Signs.weight, add_sub_assoc]

lemma prefixWeight_parity (w : Fin n → Bool) (i : Fin n) :
    prefixWeight w i % 2 = (i.val : ℤ) % 2 := by
  have s : Finset.univ.filter (· < i) = Finset.Iio i := by ext; simp
  rw [prefixWeight, ← Finset.sum_filter, s]
  have h (j) : chargeSign (w j) = 1 - 2*(if w j then 0 else 1) := by cases w j <;> rfl
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Fin.card_Iio,
    nsmul_eq_mul, mul_one]
  omega

lemma frameExponent_parity (w : Fin n → Bool) (i : Fin n) :
    frameExponent w i % 2 = 0 ↔ w i = (alternatingWord n).sign i := by
  have := prefixWeight_parity w i
  rw [frameExponent]
  change _ ↔ w i = decide (i.val%2 = 0)
  cases w i <;> simp <;> omega

open Skein.EnhancedSewing.BinaryOp

def J : GL₂ where
  val := !![0, 1; -1, 0]
  inv := !![0, -1; 1, 0]
  val_inv := by rw [Matrix.mul_fin_two,Matrix.one_fin_two]; simp
  inv_val := by rw [Matrix.mul_fin_two,Matrix.one_fin_two]; simp

lemma J_mul_self : J * J = center (-1) := by
  apply Units.ext
  rw [Units.val_mul, center_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fin.sum_univ_two]

lemma J_letter (b : Bool) (g : GL₂) (hg : det g = 1) :
    J.val * letter b g = letter (!b) g * J.val := by
  cases b <;>
    simp only [Bool.not_false, Bool.not_true, letter, Bool.false_eq_true, ↓reduceIte,
      GL2.inv_eq, hg, inv_one, one_smul, Matrix.adjugate_fin_two]
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, Matrix.mul_apply, Fin.sum_univ_two]

def jPower (v : ℤ) : Mat2 := (J ^ v).val

lemma jPower_zero : jPower 0 = 1 := by rw [jPower, zpow_zero]; rfl

lemma jPower_add (v w : ℤ) : jPower (v+w) = jPower v * jPower w := by
  simp only [jPower, zpow_add, Units.val_mul]

lemma jPower_presence (v : ℤ) (b : Bool) : letter b (J ^ v) = jPower v := by
  have h : letter b J = J.val := by
    cases b
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rfl
  have h' : letter b (J⁻¹) = J⁻¹.val := by
    cases b
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rfl
  unfold jPower
  induction v using Int.induction_on with
  | zero => rw [zpow_zero, letter_one]; rfl
  | succ i ih => rw [zpow_add, zpow_one, letter_mul, ih, h]; rfl
  | pred i ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg J 1, zpow_one, letter_mul, ih, h']
    rfl

lemma jPower_even (v : ℤ) (h : v%2 = 0) : ∃ c : ℂ, jPower v = c • 1 := by
  obtain ⟨q, rfl⟩ : ∃ q, v = 2*q := ⟨v/2, by omega⟩
  rw [jPower, zpow_mul, show J ^ (2:ℤ) = center (-1) by change J^(2:ℕ) = _; rw [sq,J_mul_self],
    ← map_zpow, center_val]
  exact ⟨_, rfl⟩

lemma jPower_pres (v : ℤ) (b c : Bool) (p : v%2 = 0 ↔ c = b)
    (g : GL₂) (hg : det g = 1) :
    jPower v * letter b g = letter c g * jPower v := by
  by_cases h : v%2 = 0
  · obtain ⟨z, e⟩ := jPower_even v h
    simp [p.mp h, e]
  have hc : c = !b := by
    have := mt p.mpr h
    cases b <;> cases c <;> simp_all
  obtain ⟨z, e⟩ := jPower_even (v-1) (by omega)
  have r : jPower v = z • J.val := by
    simpa [e, show jPower 1 = J.val by rw [jPower, zpow_one]] using jPower_add (v-1) 1
  rw [hc, r, Matrix.smul_mul, Matrix.mul_smul, J_letter _ _ hg]

def frameMatrix (w : Fin n → Bool) : Matrix (Colors n) (Colors n) ℂ :=
  kron fun i => jPower (frameExponent w i)

def inverseFrameMatrix (w : Fin n → Bool) : Matrix (Colors n) (Colors n) ℂ :=
  kron fun i => jPower (-frameExponent w i)

lemma frameMatrix_inverseFrameMatrix (w : Fin n → Bool) :
    frameMatrix w * inverseFrameMatrix w = 1 := by
  rw [frameMatrix, inverseFrameMatrix, ← kron_mul]
  simp only [← jPower_add, add_neg_cancel, jPower_zero]
  exact kron_one

lemma inverseFrameMatrix_frameMatrix (w : Fin n → Bool) :
    inverseFrameMatrix w * frameMatrix w = 1 := by
  rw [frameMatrix, inverseFrameMatrix, ← kron_mul]
  simp only [← jPower_add, neg_add_cancel, jPower_zero]
  exact kron_one

lemma frameMatrix_alternatingRepresentation (x : Word .bare) (g : GL₂) (hg : det g = 1) :
    frameMatrix x.sign * alternatingRepresentation x.n g = act x g * frameMatrix x.sign := by
  rw [alternatingRepresentation, act_eq_kron, act_eq_kron, frameMatrix, ← kron_mul, ← kron_mul]
  exact congrArg kron (funext (fun i => jPower_pres _ _ _ (frameExponent_parity _ i) g hg))

lemma alternatingRepresentation_jPower (m : ℕ) (v : ℤ) :
    alternatingRepresentation m (J ^ v) = kron (fun _ => jPower v) := by
  rw [alternatingRepresentation, act_eq_kron]
  simp only [jPower_presence]
  rfl

lemma frameMatrix_const (x : Word .bare) (v : ℤ) (h : ∀ i, frameExponent x.sign i = v) :
    frameMatrix x.sign = alternatingRepresentation x.n (J^v) := by rw [frameMatrix, alternatingRepresentation_jPower]; simp only [h]

lemma frameExponent_duo (s : Bool) :
    ∃ v, ∀ i, frameExponent (Word.twoLetters s (!s)).sign i = v := by
  refine ⟨if s then 0 else -1, ?_⟩
  change ∀ i : Fin 2, @frameExponent 2 (Word.twoLetters s (!s)).sign i = _
  intro i
  cases s <;> fin_cases i <;> rw [frameExponent, prefixWeight, Fin.sum_univ_two] <;> decide

lemma frameMatrix_cat (x y : Word .bare) :
    frameMatrix (x.append y).sign =
      reindexedKron (appendEquiv x y) (appendEquiv x y) (frameMatrix x.sign) (frameMatrix y.sign *
          alternatingRepresentation y.n (J ^ x.weight)) := by
  ext i j
  obtain ⟨⟨i, k⟩, rfl⟩ := (appendEquiv x y).surjective i
  obtain ⟨⟨j, l⟩, rfl⟩ := (appendEquiv x y).surjective j
  rw [frameMatrix, frameMatrix, frameMatrix, alternatingRepresentation_jPower, ← kron_mul,
      reindexedKron_apply, appendEquiv_apply, appendEquiv_apply, kron_apply]
  change (∏ a : Fin (x.n + y.n),
    jPower (frameExponent (x.append y).sign a) (Fin.append i k a) (Fin.append j l a)) = _
  rw [Fin.prod_univ_add]
  simp only [frameExponent_left, frameExponent_right, Fin.append_left, Fin.append_right,
    kron_apply, ← jPower_add, add_comm x.weight]

end Spool

section Twill

variable {x y z : Word .bare}

lemma weight_web (r : Webs x y) : x.weight = y.weight :=
  (signedBoundary_height x).symm.trans (r.balanced.trans (signedBoundary_height y))

def normalizedMatrix (r : Webs x y) : RepHom x y :=
  frameMatrix y.sign * coloringMatrix x.n y.n r * inverseFrameMatrix x.sign

lemma cancel_frameMatrix (M N : RepHom x y) (h : M * frameMatrix x.sign = N * frameMatrix x.sign) :
    M = N := by
  simpa only [Matrix.mul_assoc, frameMatrix_inverseFrameMatrix, Matrix.mul_one]
    using congrArg (· * inverseFrameMatrix x.sign) h

lemma normalizedMatrix_frameMatrix (r : Webs x y) :
    normalizedMatrix r * frameMatrix x.sign = frameMatrix y.sign * coloringMatrix x.n y.n r := by
  rw [normalizedMatrix, Matrix.mul_assoc, inverseFrameMatrix_frameMatrix, Matrix.mul_one]

lemma normalizedMatrix_stack (r : Webs x y) (s : Webs y z) :
    normalizedMatrix (r.stack s) = normalizedMatrix s * normalizedMatrix r := by
  apply cancel_frameMatrix
  rw [normalizedMatrix_frameMatrix, coloringMatrix_stack _ y.n _ _ _ (signedBoundary_n y),
      Matrix.mul_assoc (normalizedMatrix s),
    normalizedMatrix_frameMatrix, ← Matrix.mul_assoc (normalizedMatrix s), normalizedMatrix_frameMatrix, Matrix.mul_assoc]

lemma normalizedMatrix_empty : normalizedMatrix (through (signedBoundary x)) = 1 := by
  have h : WebCalculus.Through (through (signedBoundary x)) :=
    ⟨through_circleFree _, fun s => (through_RightBoundary s).symm⟩
  rw [normalizedMatrix, coloringMatrix_through h (signedBoundary_n x) (signedBoundary_n x),
      Matrix.mul_one, frameMatrix_inverseFrameMatrix]

lemma normalizedMatrix_through (r : Webs x y) (h : WebCalculus.Through r) (e : x = y)
    (i j : x.cols) :
    normalizedMatrix r (Word.castCol e j) i = if j = i then 1 else 0 := by
  cases e
  rw [normalizedMatrix, coloringMatrix_through h (signedBoundary_n x) (signedBoundary_n x),
      Matrix.mul_one,
    frameMatrix_inverseFrameMatrix, Matrix.one_apply]
  rfl

lemma normalizedMatrix_split (r : Webs x y) {V : Type} [Finite V]
    (p : Skein.Lee.Complexes.Matching.Components r.diagram r.underlyingMatching.arc V) :
    normalizedMatrix r = (2 ^ Nat.card V : ℂ) • normalizedMatrix r.underlyingMatching.web := by
  rw [normalizedMatrix, coloringMatrix_split _ _ r p, Matrix.mul_smul, Matrix.smul_mul,
      normalizedMatrix]

lemma normalizedMatrix_independent (x y : Word .bare) :
    LinearIndependent ℂ (fun r : PlanarLines x y => normalizedMatrix r.web) := by
  have li := coloringMatrix_independent (signedBoundary_n x) (signedBoundary_n y)
  rw [Fintype.linearIndependent_iff] at li ⊢
  intro t h
  apply li
  have f (r : PlanarLines x y) :
      inverseFrameMatrix y.sign * (normalizedMatrix r.web * frameMatrix x.sign) =
      coloringMatrix x.n y.n r.web := by
    rw [normalizedMatrix_frameMatrix, ← Matrix.mul_assoc, inverseFrameMatrix_frameMatrix,
        Matrix.one_mul]
  simpa only [Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_sum, Matrix.mul_smul,
    Matrix.zero_mul, Matrix.mul_zero, f]
    using congrArg (fun M => inverseFrameMatrix y.sign * (M * frameMatrix x.sign)) h

lemma coloringMatrix_cat {w : Word .bare} (r : Webs x y) (s : Webs z w) :
    coloringMatrix (x.append z).n (y.append w).n (r.side s (signedBoundary_cat x z)
        (signedBoundary_cat y w)) =
      reindexedKron (appendEquiv y w) (appendEquiv x z) (coloringMatrix x.n y.n r)
        (coloringMatrix z.n w.n s) := by
  ext j i
  obtain ⟨⟨i, k⟩, rfl⟩ := (appendEquiv x z).surjective i
  obtain ⟨⟨j, l⟩, rfl⟩ := (appendEquiv y w).surjective j
  rw [reindexedKron_apply, coloringMatrix_apply]
  change count _ (List.ofFn (Word.appendCol i k)) (List.ofFn (Word.appendCol j l)) = _
  rw [Word.list_appendCol, Word.list_appendCol, count_side]
  · rfl
  · simp [signedBoundary_n]
  · simp [signedBoundary_n]

lemma normalizedMatrix_cat {w : Word .bare} (r : Webs x y) (s : Webs z w) :
    normalizedMatrix (r.side s (signedBoundary_cat x z) (signedBoundary_cat y w)) =
      wordReindexedKron (normalizedMatrix r) (normalizedMatrix s) := by
  apply cancel_frameMatrix
  rw [normalizedMatrix_frameMatrix, frameMatrix_cat, frameMatrix_cat, coloringMatrix_cat,
      wordReindexedKron, reindexedKron_mul, reindexedKron_mul,
    normalizedMatrix_frameMatrix, ← Matrix.mul_assoc (normalizedMatrix s), normalizedMatrix_frameMatrix, weight_web r,
    Matrix.mul_assoc (frameMatrix w.sign), Matrix.mul_assoc (frameMatrix w.sign),
    coloringMatrix_alternatingRepresentation _ _ (signedBoundary_n z) (signedBoundary_n w)]

lemma normalizedMatrix_side {w u v : Word .bare} (r : Webs x y) (s : Webs z w)
    (e : x.append z = u) (f : y.append w = v) (i j k l) :
    normalizedMatrix (r.side s (signedBoundary_of_cat e) (signedBoundary_of_cat f))
      (Word.castCol f (Word.appendCol j l)) (Word.castCol e (Word.appendCol i k)) =
      normalizedMatrix r j i * normalizedMatrix s l k := by
  cases e; cases f
  rw [normalizedMatrix_cat]
  exact wordReindexedKron_apply ..

lemma normalizedMatrix_uniform (r : Webs x y) (v : ℤ)
    (a : ∀ i, frameExponent x.sign i = v) (b : ∀ i, frameExponent y.sign i = v) :
    normalizedMatrix r = coloringMatrix x.n y.n r := by
  apply cancel_frameMatrix
  rw [normalizedMatrix_frameMatrix, frameMatrix_const x v a, frameMatrix_const y v b,
    coloringMatrix_alternatingRepresentation _ _ (signedBoundary_n x) (signedBoundary_n y)]

lemma normalizedMatrix_cup (s : Bool) (r : Webs x y) (h : CircleFree r)
    (e : Word.nil = x) (f : Word.twoLetters s (!s) = y)
    (i : x.cols) (j : Colors 2) :
    normalizedMatrix r (Word.castCol f j) i = if j 0 = j 1 then 1 else 0 := by
  subst x y
  obtain ⟨v, p⟩ := frameExponent_duo s
  rw [normalizedMatrix_uniform r v (fun i => Fin.elim0 i) p]
  exact coloringMatrix_cup h (signedBoundary_n _) (signedBoundary_n _) i j

lemma normalizedMatrix_cap (s : Bool) (r : Webs x y) (h : CircleFree r)
    (e : Word.twoLetters s (!s) = x) (f : Word.nil = y)
    (i : Colors 2) (j : y.cols) :
    normalizedMatrix r j (Word.castCol e i) = if i 0 = i 1 then 1 else 0 := by
  subst x y
  obtain ⟨v, p⟩ := frameExponent_duo s
  rw [normalizedMatrix_uniform r v p (fun i => Fin.elim0 i)]
  exact coloringMatrix_cap h (signedBoundary_n _) (signedBoundary_n _) i j

open Skein.EnhancedSewing.BinaryOp

lemma normalizedMatrix_SL (r : Webs x y) (g : GL₂) (hg : det g = 1) :
    normalizedMatrix r * act x g = act y g * normalizedMatrix r := by
  apply cancel_frameMatrix
  rw [Matrix.mul_assoc, ← frameMatrix_alternatingRepresentation x g hg, ← Matrix.mul_assoc,
    normalizedMatrix_frameMatrix, Matrix.mul_assoc, coloringMatrix_alternatingRepresentation _ _ (signedBoundary_n x) (signedBoundary_n y),
    ← Matrix.mul_assoc, frameMatrix_alternatingRepresentation y g hg, Matrix.mul_assoc,
    ← normalizedMatrix_frameMatrix, ← Matrix.mul_assoc]

lemma scalar_SL (g : GL₂) :
    ∃ c h, det h = 1 ∧ g = center c * h := by
  let r := det g ^ (1/2 : ℂ)
  have p : r ^ 2 = det g := by
    dsimp [r]; rw [← Complex.cpow_ofNat_mul]
    norm_num
  have n : r ≠ 0 := fun e => det_ne g <| by rw [← p,e]; simp
  let c := Units.mk0 r n
  exact ⟨c, (center c)⁻¹ * g, by rw [map_mul, map_inv, det_center,
    show (c : ℂ) = r from rfl, p, inv_mul_cancel₀ (det_ne g)],
    (mul_inv_cancel_left _ _).symm⟩

lemma normalizedMatrix_GL (r : Webs x y) : Intertwines x y (normalizedMatrix r) := by
  intro g
  obtain ⟨c, h, hh, rfl⟩ := scalar_SL g
  simp only [act_mul, act_center, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, weight_web r, normalizedMatrix_SL r h hh]

end Twill

variable {n : ℕ} {k l : Fin n}

lemma crosses (adj : k.val + 1 = l.val) (j i : Fin n)
    (h : j < i) (h' : ¬ Equiv.swap k l j < Equiv.swap k l i) :
    j = k ∧ i = l := by
  simp only [Equiv.swap_apply_def] at h'
  split_ifs at h' <;> omega

lemma crossed (adj : k.val + 1 = l.val) (j i : Fin n)
    (h : ¬ j < i) (h' : Equiv.swap k l j < Equiv.swap k l i) :
    i = k ∧ j = l := by
  exact crosses adj i j
    (lt_of_le_of_ne (not_lt.mp h) (fun e => (ne_of_lt h') (congrArg _ e.symm)))
    (not_lt.mpr h'.le)

lemma frameExponent_swap (adj : k.val + 1 = l.val)
    (x y : Fin n → Bool) (h : ∀ i, y (Equiv.swap k l i) = x i) (i : Fin n) :
    -frameExponent y (Equiv.swap k l i) + frameExponent x i =
      (if i = l then chargeSign (x k) else 0) - (if i = k then chargeSign (x l) else 0) := by
  have kl : k < l := by omega
  rw [frameExponent, frameExponent, h, show ∀ a b t : ℤ, -(a-t) + (b-t) = b-a by intros; omega,
    prefixWeight, prefixWeight]
  conv_lhs => rhs; rw [← Equiv.sum_comp (Equiv.swap k l)]
  simp only [h]
  have step (j : Fin n) :
      (if j < i then chargeSign (x j) else 0) -
       (if Equiv.swap k l j < Equiv.swap k l i then chargeSign (x j) else 0) =
       (if j = k then (if i = l then chargeSign (x k) else 0) else 0) -
       (if j = l then (if i = k then chargeSign (x l) else 0) else 0) := by
    by_cases p : j = k ∧ i = l
    · rcases p with ⟨rfl, rfl⟩; simp [kl, kl.not_gt, kl.ne]
    by_cases q : i = k ∧ j = l
    · rcases q with ⟨rfl, rfl⟩; simp [kl, kl.not_gt, kl.ne']
    have e : j < i ↔ Equiv.swap k l j < Equiv.swap k l i :=
      ⟨fun t => of_not_not fun u => p (crosses adj _ _ t u),
        fun u => of_not_not fun t => q (crossed adj _ _ t u)⟩

    simp only [e, sub_self]
    split_ifs <;> omega
  rw [← Finset.sum_sub_distrib]
  simp only [step]
  rw [Finset.sum_sub_distrib]
  simp

def flipMat (r : Fin n ≃ Fin n) : Matrix (Colors n) (Colors n) ℂ :=
  Matrix.of fun b a => if b ∘ r = a then 1 else 0

lemma flipMat_mul (r : Fin n ≃ Fin n) (M : Matrix (Colors n) (Colors n) ℂ)
    (b a) :
    (flipMat r * M) b a = M (b ∘ r) a := by
  simp [Matrix.mul_apply, flipMat]

lemma flip_frameMatrix (x y : Fin n → Bool) (r : Fin n ≃ Fin n) (b a) :
    (inverseFrameMatrix y * (flipMat r * frameMatrix x)) b a =
      ∏ i, jPower (-frameExponent y (r i) + frameExponent x i) (b (r i)) (a i) := by
  rw [Matrix.mul_apply]
  simp only [flipMat_mul]
  simp only [frameMatrix, inverseFrameMatrix, kron_apply, jPower_add, Matrix.mul_apply,
      Fintype.prod_sum,
    Function.comp_apply]
  refine Fintype.sum_equiv (Equiv.arrowCongr r.symm (.refl _)) _ _ ?_
  intro c
  rw [← Equiv.prod_comp r, ← Finset.prod_mul_distrib]
  rfl

lemma J_pair (a b c d : BasisIndex) :
    J.val d a * J.val c b =
      (if a = b ∧ c = d then 1 else 0) - (if c = a ∧ d = b then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [J]

lemma jPower_fwd : jPower 1 = J.val := by rw [jPower, zpow_one]

lemma jPower_back : jPower (-1) = -J.val := by
  rw [jPower, zpow_neg, zpow_one]
  change J.inv = _
  ext i j; fin_cases i <;> fin_cases j <;> simp [J]

/-- Signed difference. -/
def snip {A : Type} [Sub A] (s t : Bool) (a b : A) : A :=
  if s = t then a - b else b - a

lemma jPower_pair (s t : Bool) (a b c d : BasisIndex) :
    jPower (-chargeSign t) d a * jPower (chargeSign s) c b =
      snip s t (if c = a ∧ d = b then 1 else 0) (if a = b ∧ c = d then 1 else 0) := by
  cases s <;> cases t <;> simp [chargeSign, jPower_fwd, jPower_back, snip, J_pair]

lemma short_prod (kl : k ≠ l) (F : Fin n → ℂ)
    (a b : Colors n) (f : ∀ i, i ≠ k → i ≠ l → F i = if a i = b i then 1 else 0) :
    ∏ i, F i = if Away k l a b then F k * F l else 0 := by
  split
  next h =>
    rw [← Finset.prod_pair kl]
    exact (Finset.prod_subset (Finset.subset_univ _) (by
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [f i hi.1 hi.2, ite_eq_left (h i hi.1 hi.2)])).symm
  next h =>
    unfold Away at h
    push Not at h
    obtain ⟨i, k', l', e⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [f i k' l', ite_eq_right e]

lemma normalizedFlip_apply (adj : k.val + 1 = l.val) (x y : Fin n → Bool)
    (h : ∀ i, y (Equiv.swap k l i) = x i) (b a) :
    (inverseFrameMatrix y * (flipMat (Equiv.swap k l) * frameMatrix x)) b a =
      snip (x k) (x l) (if b = a then 1 else 0)
        (if a k = a l ∧ b k = b l ∧ Away k l a b then 1 else 0) := by
  have kl : k ≠ l := by omega
  rw [flip_frameMatrix]
  simp only [frameExponent_swap adj x y h]
  rw [short_prod kl _ a b]
  swap
  · intro i ik il
    rw [Equiv.swap_apply_of_ne_of_ne ik il, ite_eq_right il, ite_eq_right ik, sub_self,
      jPower_zero, Matrix.one_apply]
    simp only [eq_comm]

  have e : b = a ↔ b k = a k ∧ b l = a l ∧ Away k l a b := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl, fun _ _ _ => rfl⟩
    · rintro ⟨u, v, t⟩
      funext i
      obtain rfl|ik := eq_or_ne i k
      · exact u
      obtain rfl|il := eq_or_ne i l
      · exact v
      exact (t _ ik il).symm
  simp only [e]
  split
  next p => simp [kl.symm, jPower_pair, p]
  next p => simp [snip, p]

lemma snip_apply (s t : Bool) {A B : Type} (M N : Matrix B A ℂ) (b a) :
    snip s t M N b a = snip s t (M b a) (N b a) := by
  unfold snip
  split <;> rfl

lemma coloringMatrix_swap {m : ℕ} {c d : BoundaryDegree} (hc : c.size = n) (hd : d.size = m)
    (adj : k.val + 1 = l.val) (x : Fin n → Bool) (y : Fin m → Bool)
    (r : Fin n ≃ Fin m) (step : ∀ i, (r i).val = (Equiv.swap k l i).val)
    (h : ∀ i, y (r i) = x i)
    (u v : Web c d) (hu : WebCalculus.Through u) (hv : WebCalculus.Bent k.val v)
    (b : Colors m) (a : Colors n) :
    (frameMatrix y * snip (x k) (x l) (coloringMatrix n m u) (coloringMatrix n m v) *
        inverseFrameMatrix x) b a =
      if b ∘ r = a then 1 else 0 := by
  have e : m = n := by simpa using Fintype.card_congr r.symm
  cases e.symm

  have : Equiv.swap k l = r := Equiv.ext fun i => Fin.ext (step i).symm
  subst r
  have f : snip (x k) (x l) (coloringMatrix n n u) (coloringMatrix n n v) =
      inverseFrameMatrix y * (flipMat (Equiv.swap k l) * frameMatrix x) := by
    ext b' a'
    rw [snip_apply, coloringMatrix_through hu hc hd, Matrix.one_apply,
        coloringMatrix_bent k l adj hv hc hd,
      normalizedFlip_apply adj x y h]
  rw [f, ← Matrix.mul_assoc (frameMatrix y), frameMatrix_inverseFrameMatrix, Matrix.one_mul,
      Matrix.mul_assoc,
    frameMatrix_inverseFrameMatrix, Matrix.mul_one]
  rfl

lemma normalizedMatrix_swap (x y : Word .bare) (k l : Fin x.n) (adj : k.val + 1 = l.val)
    (r : Fin x.n ≃ Fin y.n) (step : ∀ i, (r i).val = (Equiv.swap k l i).val)
    (h : ∀ i, y.sign (r i) = x.sign i)
    (u v : Webs x y) (hu : WebCalculus.Through u) (hv : WebCalculus.Bent k.val v)
    (b : y.cols) (a : x.cols) :
    snip (x.sign k) (x.sign l) (normalizedMatrix u) (normalizedMatrix v) b a =
      if b ∘ r = a then 1 else 0 := by
  rw [← coloringMatrix_swap (signedBoundary_n x) (signedBoundary_n y) adj _ _ r step h _ _ hu hv]
  unfold snip
  split <;> rw [Matrix.mul_sub, Matrix.sub_mul] <;> rfl

end Annulus.ParallelCores.WebMatrices

end

end OAI.Geometry.ExoticSphere
