module
public import OAI.NumberTheory.BSD.RADCOM.C02.Charge.Cert

/-! # A shared interface for pricing devices at a place -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Charge
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.RankCircuits Bose Aero
open Real Matrix


section
variable {I : Type} [Fintype I] [Nonempty I]

def lick (d : ℝ) (a : I → ℝ) : ℝ :=
  (soft d (fun i => (a i : WithBot ℝ))).unbot (by simp)

lemma coe_lick (d : ℝ) (a : I → ℝ) :
    (lick d a : WithBot ℝ) = soft d (fun i => (a i : WithBot ℝ)) :=
  WithBot.coe_unbot ..

lemma le_lick {d : ℝ} (hd : 0 ≤ d) (a : I → ℝ) (i) : a i ≤ lick d a := by
  rw [← WithBot.coe_le_coe, coe_lick]; exact le_soft hd (fun i => ↑(a i)) i


lemma lick_upper {d : ℝ} (hd : 0 ≤ d) {a : I → ℝ} {x} (h : ∀ i, a i ≤ x) :
    lick d a ≤ x + d * log (Fintype.card I) := by
  rw [← WithBot.coe_le_coe, coe_lick, WithBot.coe_add]
  exact soft_le_add_log_card hd (fun i => WithBot.coe_le_coe.mpr (h i))

lemma lick_exp {d : ℝ} (hd : 0 < d) (a : I → ℝ) :
    exp (lick d a / d) = ∑ i, exp (a i / d) := by
  have := expBot_soft hd.ne' (fun i => (a i : WithBot ℝ))
  rw [← coe_lick] at this
  simpa only [scaleBot_coe, expBot_coe, ← div_eq_inv_mul] using this

lemma lick_pos {d : ℝ} (hd : 0 < d) (a : I → ℝ) : lick d a = lse d a := by
  rw [lse, ← lick_exp hd, log_exp]
  field_simp

lemma lick_scale {s d : ℝ} (hs : 0 ≤ s) (hd : 0 < d) (a : I → ℝ) :
    lick (s * d) (fun i => s * a i) = s * lse d a := by
  obtain rfl | hs := hs.eq_or_lt
  · rw [← WithBot.coe_eq_coe, coe_lick]
    simp only [zero_mul, soft_const]
    simp
  rw [lick_pos (by positivity), lse, lse, mul_assoc]
  simp_rw [mul_div_mul_left _ _ hs.ne']

lemma lick_mass {d : ℝ} (hd : 0 < d) (a : I → ℝ) (x : ℝ) :
    exp ((lick d a - x) / d) = ∑ i, exp ((a i - x) / d) := by
  simp_rw [sub_div, exp_sub, lick_exp hd, Finset.sum_div]

lemma lick_secant {d e : ℝ} (hd : 0 ≤ d) (h : d ≤ e) (a : I → ℝ) :
    lick d a ≤ lick e a ∧
    lick e a ≤ lick d a + (e - d) * log (Fintype.card I) := by
  have he := hd.trans h
  obtain rfl | hd := hd.eq_or_lt
  · exact ⟨by simpa using lick_upper (le_refl 0) (le_lick he a),
      by simpa using lick_upper he (le_lick (le_refl 0) a)⟩
  replace he := hd.trans_le h
  constructor
  · rw [← sub_nonneg, ← div_le_div_iff_of_pos_right he, zero_div, ← one_le_exp_iff, lick_mass he]
    rw [show (1:ℝ) = exp ((lick d a - lick d a)/d) by simp, lick_mass hd]
    refine Finset.sum_le_sum fun i _ => exp_le_exp.mpr ?_
    rw [div_le_div_iff₀ hd he]
    exact mul_le_mul_of_nonpos_left h (sub_nonpos.mpr (le_lick hd.le a i))
  rw [← sub_nonpos, ← div_le_div_iff_of_pos_right he, zero_div, ← exp_le_one_iff, lick_mass he]
  calc
    _ ≤ ∑ i, (d/e * exp ((a i - lick d a)/d) + (1 - d/e) * exp (-log (Fintype.card I))) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have := convexOn_exp.2 (Set.mem_univ ((a i - lick d a)/d))
        (Set.mem_univ (-log (Fintype.card I))) (div_nonneg hd.le he.le)
        (sub_nonneg.mpr ((div_le_one he).mpr h)) (add_sub_cancel ..)
      simp only [smul_eq_mul] at this
      refine le_trans (le_of_eq (congrArg exp ?_)) this
      field_simp
      ring
    _ = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← lick_mass hd, sub_self,
        zero_div, exp_zero, exp_neg, exp_log (by positivity), Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      field_simp; ring

lemma lick_diff {d e δ : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (h : |d - e| ≤ δ) (a : I → ℝ) :
    |lick d a - lick e a| ≤ δ * log (Fintype.card I) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right h (log_nonneg (by exact_mod_cast Fintype.card_pos)))
  rcases le_total d e with h|h
  · obtain ⟨h1,h2⟩ := lick_secant hd h a
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1), abs_sub_comm d,
      abs_of_nonneg (sub_nonneg.mpr h), sub_le_iff_le_add']
  · obtain ⟨h1,h2⟩ := lick_secant he h a
    rwa [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr h),
      sub_le_iff_le_add']

end

variable {S K α : Type} [Field K] {P : Market S K}

def Inc (x y : Ledger P α) (c : ℝ) : Prop := y ≤ x + coin c

namespace Inc

variable {x y z : Ledger P α} {a b c : ℝ}

lemma mono (h : Inc x y a) (e : a ≤ b) : Inc x y b :=
  h.trans (add_le_add le_rfl (coin_mono e))

lemma trans (h : Inc x y a) (k : Inc y z b) : Inc x z (a + b) := by
  unfold Inc
  rw [map_add, ← add_assoc]
  exact le_trans k (add_le_add h le_rfl)

lemma add_left (h : Inc x y a) (d : ℝ) : Inc (x + coin d) y (a - d) := by
  rwa [Inc, add_assoc, ← map_add, add_sub_cancel]

lemma add_right (h : Inc x y a) (d : ℝ) : Inc x (y + coin d) (a + d) :=
  h.trans le_rfl

lemma of_left (h : Inc (x + coin b) y a) : Inc x y (a + b) :=
  (trans (show Inc x _ b from le_rfl) h).mono (add_comm b a).le

lemma of_right (h : Inc x (y + coin b) a) : Inc x y (a - b) := by
  rw [Inc, coin_move] at h
  rwa [Inc, sub_eq_add_neg, map_add, ← add_assoc]

lemma shift (h : Inc x y a) (d : ℝ) : Inc (x + coin d) (y + coin d) a :=
  ((h.add_right d).add_left d).mono (by simp)

end Inc

abbrev pairDev (p q : S) {I J : Type} (F : α → Matrix J I K) (a : I → ℝ)
    (b : J → ℝ) : Device S (α → K) where
  X := I × J
  loc := (Layout.atom p I).prod (Layout.atom q J)
  w x := a x.1 + b x.2
  isScore := (Layout.isScore_atom p a).prod (Layout.isScore_atom q b)
  val x k := F k x.2 x.1

open scoped Classical in
abbrev scoredWire (p q : S) {I : Type} (a : I → ℝ) : Device S (α → K) where
  X := I × I
  loc := Layout.wire p q I
  w x := a x.1
  isScore := (Layout.isScore_atom p a).pull (Layout.local_fst _ _)
  val x _ := wire I K x

def glow (t x : ℝ) : ℂ := exp (t * x)

lemma glow_add (t x y : ℝ) : glow t (x + y) = glow t x * glow t y := by
  simp only [glow, mul_add, exp_add, Complex.ofReal_mul]

def Glows {A : Type} (D : Device S A) : Prop :=
  ∀ t, D.loc.Pure (fun x => glow t (D.w x))

omit [Field K] in
lemma glows_pair (p q : S) {I J : Type} (F : α → Matrix J I K) (a b) :
    Glows (pairDev p q F a b) := by
  intro t
  simp only [pairDev, glow_add]
  exact Layout.Pure.mul
    (((Layout.at_atom p (fun i => glow t (a i))).pure).pull (Layout.local_fst _ _))
    (((Layout.at_atom q (fun i => glow t (b i))).pure).pull (Layout.local_snd _ _))

structure Counter (P : Market S K) where
  pad : ℝ
  read {α : Type} : Device S (α → K) → Ledger P α
  prod {α : Type} (D E : Device S (α → K)) :
    read (D.prod E) = read D + read E
  post {α X : Type} (L : Layout S X) (f : X → α → K) :
    read (baseDev L f) = Aero.post P L f
  iso {α : Type} {D E : Device S (α → K)} (e : D.X ≃ E.X) (hl : D.loc.Local E.loc e)
      (hw : ∀ x, D.w x = E.w (e x)) (hv : ∀ x, D.val x = E.val (e x)) : read D = read E
  wire {α I : Type} [Fintype I] [Nonempty I] (p q : S) (a : I → ℝ) :
    read (α := α) (scoredWire p q a) = coin (lick (P.q.dist p q) a)
  kernel {α : Type} {D E : Device S (α → K)} [Fintype D.X] [Fintype E.X] [Nonempty E.X]
      {c : ℝ} (hd : Glows D) (he : Glows E) (G : D.X × E.X → K) (hp : (D.loc.prod E.loc).Pure G)
      (hb : ∀ x y, G (x,y) ≠ 0 →
        E.w y + P.k * log (P.v (G (x,y))) ≤ D.w x + c)
      (hv : ∀ y, E.val y = ∑ x, G (x,y) • D.val x) :
    Inc (read D) (read E) (c + pad * log (Fintype.card E.X))

namespace Counter

variable (R : Counter P) (p q : S) {I J I' J' : Type}

def slip (F : α → Matrix J I K) (a : I → ℝ) (b : J → ℝ) : Ledger P α :=
  R.read (pairDev p q F a b)

lemma transpose (F : α → Matrix J I K) (a b) :
    R.slip p q F a b = R.slip q p (fun k => (F k)ᵀ) b a :=
  R.iso (.prodComm ..) (fun _ _ _ h => ⟨h.2,h.1⟩) (fun _ => add_comm ..) (fun _ => rfl)

variable [Fintype I] [Fintype J]

def fee (I J : Type) [Fintype I] [Fintype J] : ℝ :=
  R.pad * log (Fintype.card (I × J))

lemma row [Nonempty I] [Fintype J'] [Nonempty J']
    {F : α → Matrix J I K} {F' : α → Matrix J' I K}
    (a : I → ℝ) {b : J → ℝ} {b' : J' → ℝ}
    (M : Matrix J' J K) (h : ∀ k, M * F k = F' k) {c : ℝ}
    (hb : ∀ j' j, M j' j ≠ 0 →
      b' j' + P.k * log (P.v (M j' j)) ≤ b j + c) :
    Inc (R.slip p q F a b) (R.slip p q F' a b') (c + R.fee I J') := by
  classical
  refine R.kernel (glows_pair _ _ _ _ _) (glows_pair _ _ _ _ _)
    (fun x => (if x.1.1 = x.2.1 then 1 else 0) * M x.2.2 x.1.2) ?_ ?_ ?_
  · apply Layout.Pure.mul
    · apply Layout.At.pure (s := p)
      intro x y e; dsimp only; rw [e.1.1 rfl, e.2.1 rfl]
    · apply Layout.At.pure (s := q)
      intro x y e; dsimp only; rw [e.1.2 rfl, e.2.2 rfl]
  · rintro ⟨i,j⟩ ⟨i',j'⟩
    by_cases e : i = i'
    · subst i'; simpa [pairDev, add_assoc] using hb j' j
    · simp [e]
  · rintro ⟨i,j⟩
    ext k
    simp [pairDev, Fintype.sum_prod_type_right, Finset.sum_apply, ← h, mul_apply,
      apply_ite (fun f : α → K => f k)]

lemma col [Fintype I'] [Nonempty I'] [Nonempty J]
    {F : α → Matrix J I K} {F' : α → Matrix J I' K}
    {a : I → ℝ} {a' : I' → ℝ} (b : J → ℝ)
    (M : Matrix I I' K) (h : ∀ k, F k * M = F' k) {c : ℝ}
    (hb : ∀ i i', M i i' ≠ 0 →
      a' i' + P.k * log (P.v (M i i')) ≤ a i + c) :
    Inc (R.slip p q F a b) (R.slip p q F' a' b) (c + R.fee I' J) := by
  rw [transpose, R.transpose _ _ F',
    show R.fee I' J = R.fee J I' by simp [fee, mul_comm]]
  exact R.row q p b Mᵀ (by simp [← h]) (fun i' i => hb i i')

lemma cols [Nonempty I] [Nonempty J] (F : α → Matrix J I K)
    {a a' : I → ℝ} (b : J → ℝ) {c : ℝ} (h : ∀ i, a' i ≤ a i + c) :
    Inc (R.slip p q F a b) (R.slip p q F a' b) (c + R.fee I J) := by
  classical
  apply R.col p q b 1 (by simp)
  intro i j
  by_cases e : i = j
  · subst j; simpa using h i
  · simp [one_apply, e]

variable {X : Type} [Fintype X]

lemma stamp_eq' (x : α → X) :
    stamp P q x = labels P (.atom q X) x := by
  classical
  apply le_antisymm
  · refine post_pull Subtype.val (fun _ _ _ h e => congrArg _ (h e)) Subtype.val_injective ?_
    intro y; ext
    simp [Subtype.ext_iff]
  · refine post_push Subtype.val (fun _ _ _ h e => congrArg _ (h e)) ?_
    intro y; ext k
    rw [Finset.sum_apply, Finset.sum_eq_single (Set.rangeFactorization x k)]
    · simp [apply_ite (fun f : α → K => f k)]
    · intro z _ h; simp [apply_ite (fun f : α → K => f k), Ne.symm h]
    · simp

variable [Nonempty I] [DecidableEq I] [DecidableEq X]

lemma clean (x : α → X) (a : I → ℝ) :
    R.slip p q (fun k => slab (1 : Matrix (I × X) (I × X) K) (x k)) a 0 =
      stamp P q x + coin (lick (P.q.dist p q) a) := by
  rw [add_comm, ← R.wire, stamp_eq', labels, ← R.post, ← R.prod]
  refine R.iso (Equiv.prodAssoc ..).symm
    (fun _ _ _ h => ⟨⟨h.1, fun e => congrArg Prod.fst (h.2 e)⟩,
      fun e => congrArg (Prod.snd (α := I)) (h.2 e)⟩)
    (fun _ => rfl) ?_
  rintro ⟨i,j,y⟩; ext k
  by_cases h : i = j <;>
    simp [h, pairDev, slab, scoredWire, one_apply, OAI.NumberTheory.Transcendence.Tensor.wire, eq_comm]

variable [Nonempty X] [Nonempty J]

lemma corridor (x : α → X) {Z : Matrix J (I × X) K} {V : Matrix (I × X) J K}
    (a : I → ℝ) {b : J → ℝ} {cap z v : ℝ} (hb : ∀ j, b j ∈ Set.Icc 0 cap)
    (hvz : V * Z = 1)
    (hz : ∀ j i, Z j i ≠ 0 → P.k * log (P.v (Z j i)) ≤ z)
    (hv : ∀ i j, V i j ≠ 0 → P.k * log (P.v (V i j)) ≤ v) :
    let poor := stamp P q x + coin (lick (P.q.dist p q) a)
    let rich := R.slip p q (fun k => slab Z (x k)) a b
    Inc rich poor (v + R.fee I (I × X)) ∧
    Inc poor rich (cap + z + R.fee I J) := by
  rw [← R.clean]
  constructor
  · apply R.row p q a V
    · intro k; exact (show slab (V * Z) (x k) = _ from by rw [hvz])
    intro i j h
    simpa using add_le_add (hb j).1 (hv i j h)
  · apply R.row p q a Z
    · intro k
      exact (show slab (Z * (1 : Matrix (I × X) (I × X) K)) (x k) = _ from by rw [Matrix.mul_one])
    intro j i h
    simpa using add_le_add (hb j).2 (hz j i h)

end Counter
end OAI.NumberTheory.BSD.RADCOM.Charge
