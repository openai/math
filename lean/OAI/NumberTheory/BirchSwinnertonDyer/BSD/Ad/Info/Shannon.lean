module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Info.Avg

/-! # Finite-label Shannon entropy and conditioning -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad





namespace Info

open Finset Real

variable {X Y A B C D : Type*}

/-- Log card (in nats, despite name). -/
def bits (X : Type*) : ℝ := log (Nat.card X)

/-- Surprise of observing the label f. -/
def surprise (f : X → A) (x : X) := -log (mass f (f x))

/-- Shannon entropy on finite label space X sampled uniformly.
f may take values in an infinite type. -/
def shannon (f : X → A) := avg (surprise f)

/-- Conditional Shannon entropy, chain rule by definition. -/
def given (f : X → A) (g : X → B) := shannon (both f g) - shannon g

section Bits

theorem bits_congr (e : X ≃ Y) : bits X = bits Y := by rw [bits, bits, Nat.card_congr e]

variable (X Y) [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

theorem card_pos : (0 : ℝ) < Nat.card X := by exact_mod_cast (Nat.card_pos (α := X))

theorem bits_nonneg : 0 ≤ bits X := log_nonneg (by exact_mod_cast (Nat.card_pos (α := X)))

theorem bits_prod : bits (X × Y) = bits X + bits Y := by
  rw [bits, Nat.card_prod, Nat.cast_mul, log_mul]
  · rfl
  · exact (card_pos X).ne'
  · exact (card_pos Y).ne'

omit [Nonempty X] in
theorem bits_pos [Nontrivial X] : 0 < bits X :=
  log_pos (by exact_mod_cast (Finite.one_lt_card (α := X)))

omit [Finite X] in
theorem bits_zero [Subsingleton X] : bits X = 0 := by
  rw [bits, Nat.card_unique, Nat.cast_one, log_one]

end Bits

section Relabel

theorem mass_relabel (e : X ≃ Y) (f : Y → A) : mass (fun x => f (e x)) = mass f :=
  funext fun a => prob_relabel e (fun y => f y = a)

theorem surprise_relabel (e : X ≃ Y) (f : Y → A) (x : X) :
    surprise (fun z => f (e z)) x = surprise f (e x) := by
  simp [surprise, mass_relabel]

theorem shannon_relabel (e : X ≃ Y) (f : Y → A) :
    shannon (fun x => f (e x)) = shannon f := by
  rw [shannon, funext (surprise_relabel e f), avg_relabel e]
  rfl

theorem given_relabel (e : X ≃ Y) (f : Y → A) (g : Y → B) :
    given (fun x => f (e x)) (fun x => g (e x)) = given f g :=
  congrArg₂ (· - ·) (shannon_relabel e (both f g)) (shannon_relabel e g)

end Relabel

variable [Finite X] [Nonempty X]

section Comparison

theorem surprise_nonneg (f : X → A) (x : X) : 0 ≤ surprise f x :=
  neg_nonneg.mpr (log_nonpos (mass_nonneg _ _) (mass_le_one _ _))

theorem shannon_nonneg (f : X → A) : 0 ≤ shannon f := avg_nonneg (surprise_nonneg _)

omit [Nonempty X] in
@[simp] theorem surprise_id [Nonempty X] (x : X) : surprise id x = bits X := by
  simp [surprise, bits, mass, prob_single]

@[simp] theorem shannon_id : shannon (@id X) = bits X := by
  rw [shannon, funext surprise_id, avg_const]

@[simp] theorem shannon_const (a : A) : shannon (fun _ : X => a) = 0 := by
  unfold shannon surprise mass
  simp

variable {f : X → A} {g : X → B}

omit [Nonempty X] in
theorem Determines.surprise_le [Nonempty X] {f : X → A} {g : X → B}
    (h : Determines f g) (x : X) : surprise g x ≤ surprise f x :=
  neg_le_neg (log_le_log (mass_pos _ _) (prob_mono fun _ e => h e))

theorem Determines.le (h : Determines f g) : shannon g ≤ shannon f :=
  avg_mono (h.surprise_le)

theorem Determines.eq (h : Determines f g) (h' : Determines g f) : shannon f = shannon g :=
  le_antisymm h'.le h.le

theorem surprise_le (x : X) : surprise f x ≤ bits X :=
  (Determines.surprise_le (Determines.comp id f) x).trans_eq (surprise_id x)

theorem shannon_le (f : X → A) : shannon f ≤ bits X := avg_le surprise_le

theorem shannon_injective (h : Function.Injective f) : shannon f = bits X :=
  ((Determines.injective h id).eq (Determines.comp id f)).trans shannon_id

theorem shannon_emb (f : X → A) {k : A → B} (h : Function.Injective k) :
    shannon (fun x => k (f x)) = shannon f :=
  Determines.eq (fun _ _ e => h e) (Determines.comp _ _)

theorem shannon_swap (f : X → A) (g : X → B) :
    shannon (both f g) = shannon (both g f) :=
  Determines.eq (.pair .right .left) (.pair .right .left)

theorem shannon_assoc (f : X → A) (g : X → B) (h : X → C) :
    shannon (both (both f g) h) = shannon (both f (both g h)) :=
  Determines.eq
    (.pair (.trans .left .left) (.pair (.trans .left .right) .right))
    (.pair (.pair .left (.trans .right .left)) (.trans .right .right))


omit [Finite X] [Nonempty X] in
theorem chain [Finite X] [Nonempty X]
    (f : X → A) (g : X → B) : shannon (both f g) = given f g + shannon g :=
  (sub_add_cancel _ _).symm

theorem given_nonneg (f : X → A) (g : X → B) : 0 ≤ given f g :=
  sub_nonneg.mpr Determines.right.le

theorem given_chain (f : X → A) (g : X → B) (h : X → C) :
    given (both f g) h = given f (both g h) + given g h := by
  simp [given, shannon_assoc]

theorem Determines.chain (h : Determines f g) : shannon f = given f g + shannon g := by
  rw [← Info.chain]
  exact (Determines.pair (.refl _) h).eq .left

theorem Determines.zero (h : Determines f g) : given g f = 0 :=
  sub_eq_zero.mpr (Determines.right.eq (.pair h (.refl _)))

theorem Determines.given_le (h : Determines f g) (k : X → C) : given g k ≤ given f k :=
  sub_le_sub ((Determines.left.trans h).pair .right).le le_rfl

@[simp] theorem given_self (f : X → A) : given f f = 0 := (Determines.refl _).zero

@[simp] theorem given_const (f : X → A) (b : B) : given f (fun _ => b) = shannon f := by
  have h : Determines f (fun _ => b) := fun _ _ _ => rfl
  simpa using h.chain.symm

end Comparison

section Cost

variable (f : X → A) (g : X → B)

omit [Nonempty X] in
theorem conditional_surprise [Nonempty X] (f : X → A) (g : X → B) (x : X) :
    surprise (both f g) x - surprise g x = -log (likelihood f g (g x) (f x)) := by
  rw [likelihood, ← both_apply f g x, log_div (mass_pos (both f g) x).ne' (mass_pos g x).ne']
  unfold surprise
  ring

theorem given_eq_cost :
    given f g = avg (fun x => -log (likelihood f g (g x) (f x))) := by
  simp_rw [← conditional_surprise, avg_sub]
  rfl

/-- Upper-bound conditional entropy by any encoding with subprobability prices. -/
theorem given_le_cost (price : B → A → ℝ)
    (hn : ∀ b a, 0 ≤ price b a)
    (hs : ∀ b s, ∑ a ∈ s, price b a ≤ 1)
    (hp : ∀ x, 0 < price (g x) (f x)) :
    given f g ≤ avg (fun x => -log (price (g x) (f x))) := by
  let ratio (b : B) (a : A) := price b a / likelihood f g b a
  have hratio : avg (fun x => ratio (g x) (f x)) ≤ 1 := by
    rw [avg_likelihood f g (s := (Set.finite_range f).toFinset) (by simp) ratio]
    refine avg_le fun x => le_trans (sum_le_sum (?_)) (hs (g x) _)
    intro a _
    by_cases h : likelihood f g (g x) a = 0
    · rw [h, zero_mul]
      apply hn
    · exact le_of_eq (mul_div_cancel₀ _ h)
  rw [given_eq_cost, ← sub_nonpos, ← avg_sub]
  refine le_trans (avg_mono (g := fun x => ratio (g x) (f x) - 1) ?_) ?_

  · intro x
    simp only [ratio, neg_sub_neg]
    rw [← log_div (hp x).ne' (likelihood_pos f g x).ne']
    exact log_le_sub_one_of_pos (div_pos (hp x) (likelihood_pos _ _ _))
  · rw [avg_sub, avg_const, sub_nonpos]
    exact hratio

theorem shannon_le_cost (price : A → ℝ)
    (hn : ∀ a, 0 ≤ price a)
    (hs : ∀ s, ∑ a ∈ s, price a ≤ 1)
    (hp : ∀ x, 0 < price (f x)) :
    shannon f ≤ avg (fun x => -log (price (f x))) := by
  simpa using given_le_cost f (fun _ => ()) (fun _ => price) (fun _ => hn) (fun _ => hs) hp

theorem sum_uniform_le [Finite A] [Nonempty A] (s : Finset A) :
    ∑ _a ∈ s, (Nat.card A : ℝ)⁻¹ ≤ 1 := by
  cases nonempty_fintype A
  rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one (card_pos _), Nat.card_eq_fintype_card]
  exact_mod_cast card_le_univ s

theorem shannon_le_bits [Finite A] : shannon f ≤ bits A := by
  let : Nonempty A := (inferInstance : Nonempty X).map f
  have h : 0 < (Nat.card A : ℝ)⁻¹ := inv_pos.mpr (card_pos _)
  simpa [bits] using shannon_le_cost f (fun _ => (Nat.card A : ℝ)⁻¹)
    (fun _ => h.le) sum_uniform_le (fun _ => h)

theorem Determines.given_anti {f : X → A} {g : X → B} (h : Determines f g) (k : X → C) :
    given k f ≤ given k g := by
  obtain ⟨d,hd⟩ := h.decode
  apply le_trans (given_le_cost k f (fun a => likelihood k g (d a))
    (fun _ => likelihood_nonneg _ _ _) (fun _ s => sum_likelihood_le k g s _)
    (fun x => by rw [hd]; apply likelihood_pos))
  simp [hd, given_eq_cost]

theorem given_le : given f g ≤ shannon f := by
  simpa using (Determines.comp g (fun _ => ())).given_anti f

end Cost

section Triangle

variable (f : X → A) (g : X → B) (k : X → C)

theorem shannon_both_le : shannon (both f g) ≤ shannon f + shannon g := by
  rw [chain]
  exact add_le_add (given_le _ _) le_rfl

theorem given_both_le : given (both f g) k ≤ given f k + given g k := by
  rw [given_chain]
  exact add_le_add (Determines.right.given_anti f) le_rfl

theorem given_tri : given f k ≤ given f g + given g k := by
  calc
    _ ≤ given (both f g) k := Determines.left.given_le _
    _ = _ := given_chain _ _ _
    _ ≤ _ := add_le_add (Determines.left.given_anti _) le_rfl

theorem shannon_le_given_add : shannon f ≤ given f g + shannon g := by
  rw [← chain]
  exact Determines.left.le


variable {I : Type*} {F : I → Type*}

private theorem given_finset (s : Finset I) (p : X → ∀ i, F i) :
    given (fun x (i : s) => p x i.val) g ≤ ∑ i ∈ s, given (p · i) g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact le_of_eq (Determines.zero fun _ _ _ => funext fun i => (notMem_empty _ i.prop).elim)
  | @insert i s hi ih =>
    rw [sum_insert hi]
    refine le_trans ?_ (add_le_add (le_refl _) ih)
    refine le_trans (Determines.given_le ?_ g) (given_both_le _ _ _)
    intro x y e
    funext ⟨j,hj⟩
    rcases mem_insert.mp hj with rfl|hj
    · exact congrArg Prod.fst e
    · exact congrFun (congrArg Prod.snd e) ⟨j,hj⟩

theorem given_pi [Fintype I] (p : X → ∀ i, F i) :
    given p g ≤ ∑ i, given (p · i) g := by
  refine le_trans (Determines.given_le ?_ g) (given_finset g univ p)
  exact fun _ _ e => funext fun i => congrFun e ⟨i, mem_univ _⟩

theorem shannon_pi [Fintype I] (p : X → ∀ i, F i) :
    shannon p ≤ ∑ i, shannon (p · i) := by
  simpa using given_pi (fun _ => ()) p

end Triangle

section Product

variable [Finite Y] [Nonempty Y] (f : X → A) (g : Y → B)

omit [Nonempty X] [Finite Y] [Nonempty Y] in
theorem mass_fst [Nonempty X] [Finite Y] [Nonempty Y] (f : X → A)
    (a : A) : mass (fun z : X × Y => f z.1) a = mass f a :=
  prob_fst (fun x => f x = a)

omit [Nonempty Y] in
theorem mass_snd [Nonempty Y] (g : Y → B)
    (b : B) : mass (fun z : X × Y => g z.2) b = mass g b :=
  prob_snd (fun y => g y = b)

theorem shannon_fst : shannon (fun z : X × Y => f z.1) = shannon f := by
  rw [shannon, shannon, ← avg_fst (Y := Y) (surprise f)]
  exact avg_congr fun z => by simp [surprise, mass_fst]

theorem shannon_snd : shannon (fun z : X × Y => g z.2) = shannon g := by
  rw [shannon, shannon, ← avg_snd (X := X) (surprise g)]
  exact avg_congr fun z => by simp [surprise, mass_snd]

theorem given_fst (k : X → C) :
    given (fun z : X × Y => f z.1) (fun z => k z.1) = given f k :=
  congrArg₂ (· - ·) (shannon_fst (both f k)) (shannon_fst k)

theorem given_snd (k : Y → C) :
    given (fun z : X × Y => g z.2) (fun z => k z.2) = given g k :=
  congrArg₂ (· - ·) (shannon_snd (both g k)) (shannon_snd k)

omit [Nonempty X] [Finite Y] [Nonempty Y] in
theorem mass_prod [Nonempty X] [Finite Y] [Nonempty Y] (f : X → A) (g : Y → B)
    (a : A) (b : B) : mass (Prod.map f g) (a,b) = mass f a * mass g b := by
  simp [mass, Prod.map_def, prob_prod (fun x => f x = a) (fun y => g y = b)]


theorem surprise_prod (z : X × Y) :
    surprise (Prod.map f g) z = surprise f z.1 + surprise g z.2 := by
  unfold surprise
  rw [Prod.map_apply, mass_prod, log_mul (mass_pos _ _).ne' (mass_pos _ _).ne']
  ring

theorem shannon_prod : shannon (Prod.map f g) = shannon f + shannon g := by
  unfold shannon
  rw [funext (surprise_prod f g), avg_add, avg_fst, avg_snd]

theorem given_prod (h : X → C) (k : Y → D) :
    given (Prod.map f g) (Prod.map h k) = given f h + given g k := by
  unfold given
  have e : shannon (both (Prod.map f g) (Prod.map h k)) =
      shannon (Prod.map (both f h) (both g k)) := by
    apply Determines.eq <;> intro x y <;> simp [Prod.map_def] <;> tauto
  rw [e, shannon_prod, shannon_prod]
  ring

omit [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] in
theorem shannon_split [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (e : X ≃ Y × B) [Finite B] [Nonempty B] :
    shannon (fun x => (e x).1) = bits Y :=
  (shannon_relabel e Prod.fst).trans ((shannon_fst id).trans shannon_id)

end Product

section Equality

omit [Nonempty X] in
private theorem prob_strict [Nonempty X] {p q : X → Prop} (h : ∀ x, p x → q x)
    (x : X) (hp : ¬p x) (hq : q x) : prob p < prob q := by
  rw [prob, prob, ← sub_pos, ← avg_sub]
  apply avg_pos
  · exact fun _ => sub_nonneg.mpr (tick_mono (h _))
  · exact ⟨x, by simp [hp,hq]⟩

theorem given_zero_iff (f : X → A) (g : X → B) :
    given f g = 0 ↔ Determines g f := by
  refine ⟨fun e x y h => ?_, Determines.zero⟩
  by_contra n
  have a : mass (both f g) (both f g y) < mass g (g y) :=
    prob_strict (fun _ e => congrArg Prod.snd e) x (fun e => n (congrArg Prod.fst e)) h
  have b : 0 < given f g := by
    rw [given, shannon, shannon, ← avg_sub]
    apply avg_pos
    · exact fun z => sub_nonneg.mpr (Determines.right.surprise_le z)
    · exact ⟨y, sub_pos.mpr (neg_lt_neg (log_lt_log (mass_pos _ _) a))⟩
  exact b.ne' e

theorem shannon_zero_iff (f : X → A) : shannon f = 0 ↔ ∀ x y, f x = f y := by
  rw [← given_const f (), given_zero_iff]
  simp [Determines]


theorem shannon_full_iff (f : X → A) : shannon f = bits X ↔ Function.Injective f := by
  have h : Determines id f := Determines.comp id f
  calc
    _ ↔ given id f = 0 := by rw [← shannon_id, h.chain]; simp
    _ ↔ Determines f id := given_zero_iff _ _
    _ ↔ _ := ⟨fun e _ _ h => e h, fun e _ _ h => e h⟩

end Equality

section Mass

omit [Nonempty X] in
theorem shannon_eq_sum [Nonempty X] (f : X → A) {s : Finset A} (hs : ∀ x, f x ∈ s) :
    shannon f = ∑ a ∈ s, negMulLog (mass f a) := by
  refine (avg_eq_mass f hs (fun a => -log (mass f a))).trans ?_
  simp [negMulLog]

theorem shannon_eq_sum_all [Fintype A] (f : X → A) :
    shannon f = ∑ a, negMulLog (mass f a) :=
  shannon_eq_sum f (fun _ => mem_univ _)

theorem shannon_mass_congr [Finite Y] [Nonempty Y] {f : X → A} {g : Y → A}
    (h : mass f = mass g) : shannon f = shannon g := by
  classical
  let s := (Set.finite_range f).toFinset ∪ (Set.finite_range g).toFinset
  rw [shannon_eq_sum f (s := s) (by simp [s]), shannon_eq_sum g (s := s) (by simp [s]), h]

end Mass
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Info
