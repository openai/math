module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PrimeSupply

/-!
# Batches of independent finite pins

A PinBatch is a controlled list of distinct primes at each index.
Its mask is a controlled pin of duration 1 at precisely those primes.
Supply lemma: enough fresh primes for pins with prescribed width
and with exponentially small positive bound on duration. Used in P4
to move widths on slots where pins of bounded duration act invertibly.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Real
open scoped Classical

variable {α β : Type}

structure PinBatch (u : α → ℝ) where
  n : α → ℕ
  prime : (i : α) → Fin (n i) ↪ Nat.Primes
  exp_n : ExpLin u (fun i => ↑(n i))
  upper : α → ℝ
  upper_nonneg (i : α) : 0 ≤ upper i
  exp_upper : ExpLin u upper
  prime_le (i : α) (j : Fin (n i)) : ((prime i j).val : ℝ) ≤ upper i

namespace PinBatch

variable {u : α → ℝ} {v : β → ℝ} (P : PinBatch u)

def reindex (r : β → α) (hr : Lin v (u ∘ r)) : PinBatch v where
  n i := P.n (r i)
  prime i := P.prime (r i)
  exp_n := (P.exp_n.comp r).mono hr
  upper i := P.upper (r i)
  upper_nonneg i := P.upper_nonneg (r i)
  exp_upper := (P.exp_upper.comp r).mono hr
  prime_le i := P.prime_le (r i)

def place (i : α) (j : Fin (P.n i)) : Place ℚ := .finite (P.prime i j)

variable (i : α) (s : Finset (Fin (P.n i)))


theorem place_size (j : Fin (P.n i)) : ((P.place i j).size : ℝ) ≤ P.upper i :=
  P.prime_le i j

theorem place_injective : Function.Injective (P.place i) :=
  fun _ _ h => (P.prime i).injective (Place.finite.inj h)

def mask : Pole := ∑ j ∈ s, Pole.atBase (P.place i j)

theorem mask_inl (x : AbsPlace) : P.mask i s (.inl x) =
    if ∃ j ∈ s, x.base = P.place i j then 1 else 0 := by
  simp only [mask, Pole.sum_apply, Pole.atBase_inl]
  split
  · next h =>
      obtain ⟨j,hj,h⟩ := h
      rw [Finset.sum_eq_single_of_mem j hj, _root_.ite_eq_left h]
      exact fun k _ hk => _root_.ite_eq_right (fun h' => hk (P.place_injective i (h'.symm.trans h)))
  · next h =>
      exact Finset.sum_eq_zero fun j hj => _root_.ite_eq_right (fun e => h ⟨j,hj,e⟩)

@[simp] theorem mask_inr (z) : P.mask i s (.inr z) = 0 := by simp [mask]

theorem mask_isPin : (P.mask i s).IsPin := P.mask_inr i s

theorem mask_nonneg : 0 ≤ P.mask i s :=
  Finset.sum_nonneg fun _ _ => Pole.atBase_nonneg _

theorem mask_le_one (x) : P.mask i s x ≤ 1 := by
  cases x <;> simp [mask_inl]; split <;> simp

@[simp] theorem mask_width : (P.mask i s).width = s.card := by simp [mask]

theorem mask_apart {t : Finset (Fin (P.n i))} (h : Disjoint s t) :
    apart (P.mask i s) (P.mask i t) := by
  rw [Pole.apart_def]
  rintro (x|z)
  · rw [mask_inl, mask_inl]
    split
    · next h' =>
        obtain ⟨j,hj,h'⟩ := h'
        right
        apply _root_.ite_eq_right
        rintro ⟨k,hk,e⟩
        obtain rfl := P.place_injective i (h'.symm.trans e)
        exact Finset.disjoint_left.mp h hj hk
    · exact .inl rfl
  · simp

theorem mask_boundedBy : (P.mask i s).BoundedBy (max 1 (P.upper i)) where
  depth x := by
    rw [abs_of_nonneg (P.mask_nonneg i s x)]
    exact le_max_of_le_left (P.mask_le_one i s x)
  size := by
    rintro (x|z) h
    · rw [mask_inl] at h
      split at h
      · next e =>
          obtain ⟨j,_,e⟩ := e
          change ((x.base.size:ℝ)) ≤ _
          rw [e]; exact le_max_of_le_right (P.place_size i j)
      · contradiction
    · simp at h

theorem mask_level (F) : (P.mask i s).AtLevel F :=
  Pole.AtLevel.sum fun _ _ => Pole.atLevel_atBase ..

theorem mask_controlled (s : ∀ i, Finset (Fin (P.n i))) :
    Controlled u (fun i => P.mask i (s i)) := by
  obtain ⟨F⟩ : Nonempty Level := inferInstance
  exact ⟨⟨F, fun i => P.mask_level i (s i) F⟩, _,
    (ExpLin.const _ 1).max P.exp_upper, fun i => P.mask_boundedBy i (s i)⟩

def total : Ctrl u Pole := ⟨_,P.mask_controlled (fun _ => Finset.univ)⟩

theorem total_apply : P.total i = P.mask i Finset.univ := rfl

@[simp] theorem total_width : (P.total i).width = P.n i := by simp [total_apply]

theorem total_nonneg : 0 ≤ P.total := fun j => P.mask_nonneg j _

def consecutive {m n : α → ℕ} (hm : ExpLin u (fun i => ↑(m i)))
    (hn : ExpLin u (fun i => ↑(n i))) : PinBatch u where
  n := n
  prime i := {
    toFun j := ⟨Nat.nth Nat.Prime (m i + j), Nat.prime_nth_prime _⟩
    inj' := fun j k h => Fin.ext (Nat.add_left_cancel
      ((Nat.nth_strictMono _root_.Nat.infinite_setOfPred_prime).injective (congrArg Subtype.val h))) }
  exp_n := hn
  upper i := Nat.nth Nat.Prime (m i + n i)
  upper_nonneg _ := by positivity
  exp_upper := ExpLin.nth_prime (by simpa using hm.add hn)
  prime_le i j := Nat.cast_le.mpr ((Nat.nth_strictMono _root_.Nat.infinite_setOfPred_prime).monotone
    (Nat.add_le_add_left j.isLt.le _))

private theorem ceil_bound {d : α → ℝ} (h : ExpLin u d) :
    ExpLin u (fun i => ↑⌈d i⌉₊) := by
  refine (h.abs.add (ExpLin.const _ 1)).of_le' (fun i => ?_)
  rw [abs_of_nonneg (by positivity)]
  exact (Nat.cast_le.mpr (Nat.ceil_mono (le_abs_self (d i)))).trans
    (Nat.ceil_lt_add_one (abs_nonneg _)).le

/-- Any exponentially bounded number of fresh primes. -/
theorem exists_fresh {n : α → ℕ} (hn : ExpLin u (fun i => ↑(n i)))
    {b : α → ℝ} (hb : ExpLin u b) :
    ∃ P : PinBatch u, P.n = n ∧ ∀ i j, b i < (P.prime i j).val := by
  refine ⟨consecutive (ceil_bound hb) hn, rfl, fun i j => (Nat.le_ceil (b i)).trans_lt ?_⟩
  exact Nat.cast_lt.mpr ((show _ < ⌈b i⌉₊ + j.val + 2 by omega).trans_le
    (Nat.add_two_le_nth_prime _))

/-- Batch containing all primes up to a controlled bound. -/
theorem exists_covers {b : α → ℝ} (hb : ExpLin u b) :
    ∃ P : PinBatch u, ∀ i (p : Nat.Primes), (p.val:ℝ) ≤ b i → ∃ j, P.prime i j = p := by
  have hn : ExpLin u (fun i => (↑(⌈b i⌉₊ + 1 : ℕ) : ℝ)) := by
    simpa using (ceil_bound hb).add (ExpLin.const _ 1)
  refine ⟨consecutive (m := fun _ => 0) (ExpLin.const _ _) hn, fun i p h => ?_⟩
  have h' : p.val ≤ ⌈b i⌉₊ := Nat.cast_le.mp (h.trans (Nat.le_ceil _))
  refine ⟨⟨Nat.count Nat.Prime p.val, Nat.lt_add_one_of_le ((Nat.count_le _).trans h')⟩,
    Subtype.ext ?_⟩
  change Nat.nth Nat.Prime (0 + Nat.count Nat.Prime p.val) = p.val
  rw [zero_add, Nat.nth_count p.property]

/-- Realize any prescribed width, with small duration and fresh primes. -/
theorem exists_supply (w : Ctrl u ℝ) (hw : 0 ≤ w) {b a : α → ℝ}
    (hb : ExpLin u b) (ha : Lin u a) :
    ∃ (P : PinBatch u) (d : Ctrl u ℝ),
      (∀ i j, b i < (P.prime i j).val) ∧
      0 ≤ d ∧ (∀ i, d i ≤ exp (a i)) ∧
      mass (d • P.total) = w := by
  let n (i) := ⌈w i * exp (-a i)⌉₊ + 1
  have hn : ExpLin u (fun i => ↑(n i)) := by
    simpa [n] using (ceil_bound (w.expLin.mul ha.neg.exp)).add (ExpLin.const _ 1)
  have hnpos (i) : 0 < (n i : ℝ) := by unfold n; positivity
  let d i := w i / n i
  have hdpos i : 0 ≤ d i := div_nonneg (hw i) (hnpos i).le
  have hd i : d i ≤ exp (a i) := by
    unfold d
    rw [div_le_iff₀ (hnpos i), mul_comm, ← div_le_iff₀ (exp_pos _),
      div_eq_mul_inv, ← exp_neg]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  obtain ⟨P,hP,hf⟩ := exists_fresh hn hb
  refine ⟨P, ⟨d,ha.exp.of_le' (fun i => (abs_of_nonneg (hdpos i)).le.trans (hd i))⟩,
    hf, hdpos, hd, Ctrl.ext (funext fun i => ?_)⟩
  simp [hP,d,(hnpos i).ne']

end PinBatch


theorem exists_thin_pin {u : α → ℝ} (w : Ctrl u ℝ) (hw : 0 ≤ w)
    {a : α → ℝ} (ha : Lin u a) (avoid : Ctrl u Pole) :
    ∃ p : Ctrl u Pole, 0 ≤ p ∧ (∀ i, (p i).IsPin) ∧ apart p avoid ∧ mass p = w ∧
      ∀ i x, p i x ≤ exp (a i) := by
  obtain ⟨b,hb,bnd⟩ := avoid.controlled.pole_bound
  obtain ⟨P,d,hP,hdpos,hd,hm⟩ := PinBatch.exists_supply w hw hb ha
  refine ⟨_, ?_, ?_, ?_, hm, ?_⟩
  · intro i x; exact mul_nonneg (hdpos i) (P.total_nonneg i x)
  · intro i; simp only [Ctrl.smul_apply, PinBatch.total_apply]
    intro; simp
  · intro i; rw [Pole.apart_def, Ctrl.smul_apply, PinBatch.total_apply]
    rintro (x|z)
    · by_cases h : avoid i (.inl x) = 0
      · exact .inr h
      left
      rw [Pole.smul_apply, P.mask_inl, _root_.ite_eq_right, mul_zero]
      rintro ⟨j,_,e⟩
      have hz : (x.base.size : ℝ) ≤ b i := (bnd i).size h
      rw [e] at hz; exact not_lt_of_ge hz (hP i j)
    · simp
  · intro i x
    change d i * P.total i x ≤ _
    exact (mul_le_of_le_one_right (hdpos i) (P.mask_le_one ..)).trans (hd i)

theorem exists_pin_batch_cover {u : α → ℝ} (p : Ctrl u Pole) (hp : ∀ i, (p i).IsPin)
    (d : Ctrl u ℝ) (hd : 0 ≤ d) (h : ∀ i x, p i x ≤ d i) :
    ∃ P : PinBatch u, p ≤ d • Ctrl.const u Pole.H + d • P.total := by
  obtain ⟨b,hb,bnd⟩ := p.controlled.pole_bound
  obtain ⟨P,hP⟩ := PinBatch.exists_covers hb
  refine ⟨P, fun i x => ?_⟩
  change p i x ≤ d i * Pole.H x + d i * P.total i x
  have h₁ := mul_nonneg (hd i) (Pole.H_nonneg x)
  have h₂ := mul_nonneg (hd i) (P.total_nonneg i x)
  by_cases e : p i x = 0
  · rw [e]; exact add_nonneg h₁ h₂
  refine (h i x).trans ?_
  cases x with
  | inr z => exact (e (hp i z)).elim
  | inl x =>
    have hs : (x.base.size : ℝ) ≤ b i := (bnd i).size e
    cases hx : x.base with
    | infinite r =>
      apply le_add_of_le_of_nonneg _ h₂
      rw [Pole.H,Pole.atBase_inl,_root_.ite_eq_left (by rw [hx]; congr 1),mul_one]
    | finite q =>
      rw [hx] at hs
      obtain ⟨j,hj⟩ := hP i q hs
      apply le_add_of_nonneg_of_le h₁
      rw [P.total_apply, P.mask_inl, _root_.ite_eq_left, mul_one]
      exact ⟨j, Finset.mem_univ _, by rw [hx, ← hj]; rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
