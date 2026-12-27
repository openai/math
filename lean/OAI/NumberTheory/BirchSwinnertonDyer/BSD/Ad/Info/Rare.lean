module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Info.Shannon
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! # Encoding with rare exceptions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

namespace Info
open Finset Real

variable {X A B C : Type*}

/-- Outside the exception p, the label g determines f. -/
def Except (p : X → Prop) (g : X → B) (f : X → A) : Prop :=
  ∀ ⦃x y⦄, ¬p x → ¬p y → g x = g y → f x = f y

section Except

variable {p : X → Prop} {g : X → B} {f : X → A} {k : X → C}

theorem Determines.except (h : Determines g f) (p : X → Prop) : Except p g f :=
  fun _ _ _ _ e => h e

theorem Except.trans (h : Except p g f) (h' : Except p f k) : Except p g k :=
  fun _ _ hx hy e => h' hx hy (h hx hy e)

theorem Except.weaken (h : Except p g f) {q : X → Prop} (hpq : ∀ x, p x → q x) : Except q g f :=
  fun _ _ hx hy e => h (mt (hpq _) hx) (mt (hpq _) hy) e

theorem Except.comp (h : Except p g f) (k : A → C) : Except p g (fun x => k (f x)) :=
  h.trans ((Determines.comp f k).except p)

theorem Except.of_decode (d : B → A) (h : ∀ x, ¬p x → d (g x) = f x) : Except p g f :=
  fun x y hx hy e => by rw [← h x hx, ← h y hy, e]

theorem Except.decode [Nonempty X] (h : Except p g f) :
    ∃ d : B → A, ∀ x, ¬p x → d (g x) = f x := by
  classical
  let r (b : B) (x : X) := ¬p x ∧ g x = b
  refine ⟨fun b => f (Classical.epsilon (r b)), fun x hx => ?_⟩
  obtain ⟨hy,e⟩ := Classical.epsilon_spec (p := r (g x)) ⟨x,hx,rfl⟩
  exact h hy hx e

end Except

variable [Finite X] [Nonempty X]

theorem shannon_pred (p : X → Prop) : shannon p = binEntropy (prob p) := by
  classical
  rw [shannon_eq_sum p (s := {True, False}) (by intro x; by_cases p x <;> simp [*])]
  simp [mass, prob_not, binEntropy_eq_negMulLog_add_negMulLog_one_sub]

theorem given_event (p : X → Prop) (g : X → B) (f : X → A) :
    given f g ≤ binEntropy (prob p) + given f (both p g) := by
  rw [add_comm, ← shannon_pred]
  calc
    _ ≤ given (both f p) g := Determines.left.given_le _
    _ = _ := given_chain _ _ _
    _ ≤ _ := add_le_add le_rfl (given_le _ _)

theorem given_via (g : X → B) (a : X → C) {f : X → A} (h : Determines (both a g) f) :
    given f g ≤ given a g := by
  unfold given
  exact sub_le_sub (h.pair .right).le le_rfl

/-- Collapse complement of p. -/
def mask (p : X → Prop) (x : X) : X :=
  by classical exact if p x then x else Classical.choice (show Nonempty X from ⟨x⟩)

/-- Message cost on p, knowing only that p occurred (weighted by prob p). -/
def rare (p : X → Prop) (f : X → A) := given (fun x => f (mask p x)) p

section Message

variable {p : X → Prop} {f : X → A} {g : X → B}

theorem Except.via (h : Except p g f) (a : X → C)
    (hv : ∀ ⦃x y⦄, p x → p y → g x = g y → a x = a y → f x = f y) :
    given f g ≤ binEntropy (prob p) + rare p a := by
  refine (given_event p g f).trans (add_le_add le_rfl ?_)
  refine (given_via _ (fun x => a (mask p x)) ?_).trans (Determines.left.given_anti _)
  intro x y e
  simp only [both_apply, Prod.mk.injEq] at e
  by_cases hx : p x
  · have hy : p y := e.2.1 ▸ hx
    exact hv hx hy e.2.2 (by simpa [mask, hx, hy] using e.1)
  · exact h hx (e.2.1 ▸ hx) e.2.2

theorem Except.given (h : Except p g f) : given f g ≤ binEntropy (prob p) + rare p f :=
  h.via f fun _ _ _ _ _ e => e

variable (p f g)

theorem rare_both : rare p (both f g) ≤ rare p f + rare p g :=
  given_both_le (fun x => f (mask p x)) (fun x => g (mask p x)) p

theorem rare_pi {I : Type*} [Fintype I] {F : I → Type*} (a : X → ∀ i, F i) :
    rare p a ≤ ∑ i, rare p (fun x => a x i) :=
  given_pi p (fun x => a (mask p x))

theorem rare_mono (h : ∀ ⦃x y⦄, p x → p y → g x = g y → f x = f y) :
    rare p f ≤ rare p g := by
  unfold rare
  refine given_via _ _ ?_
  intro x y e
  simp only [both_apply, Prod.mk.injEq] at e
  by_cases hx : p x
  · have hy : p y := e.2 ▸ hx
    simpa [mask,hx,hy] using h hx hy (by simpa [mask,hx,hy] using e.1)
  · have hy : ¬p y := e.2 ▸ hx
    simp [mask,hx,hy]

theorem rare_le : rare p f ≤ shannon f := by
  unfold rare
  refine (given_via p f ?_).trans (given_le _ _)
  intro x y e
  simp only [both_apply, Prod.mk.injEq] at e
  by_cases hx : p x
  · have hy : p y := e.2 ▸ hx
    simpa [mask,hx,hy] using e.1
  · have hy : ¬p y := e.2 ▸ hx
    simp [mask,hx,hy]

theorem rare_cost (price : A → ℝ) (hn : ∀ a, 0 ≤ price a)
    (hs : ∀ s, ∑ a ∈ s, price a ≤ 1) (hp : ∀ x, p x → 0 < price (f x)) :
    rare p f ≤ avg (fun x => tick (p x) * -log (price (f x))) := by

  classical
  let fallback := f (Classical.choice (inferInstance : Nonempty X))
  let k (b : Prop) (a : A) := if b then price a else tick (a = fallback)
  have kn (b : Prop) (a : A) : 0 ≤ k b a := by
    unfold k
    split
    · apply hn
    · apply tick_nonneg
  have ks (b : Prop) (s : Finset A) : ∑ a ∈ s, k b a ≤ 1 := by
    by_cases hb : b
    · simpa [k, hb] using hs s
    · by_cases fallback ∈ s <;> simp [k, tick_eq, *]
  have kp (x : X) : 0 < k (p x) (f (mask p x)) := by
    by_cases h : p x
    · simpa [mask,k,h] using hp x h
    · simp [mask,k,h,fallback]
  refine (given_le_cost _ _ k kn ks kp).trans_eq (avg_congr fun x => ?_)
  by_cases p x <;> simp [mask,k,fallback, *]

theorem rare_bits [Finite A] : rare p f ≤ prob p * bits A := by
  let : Nonempty A := (inferInstance : Nonempty X).map f
  have h : 0 < (Nat.card A : ℝ)⁻¹ := inv_pos.mpr (card_pos _)
  simpa [bits, avg_tick_const] using rare_cost p f
    (fun _ => (Nat.card A : ℝ)⁻¹) (fun _ => h.le) sum_uniform_le (fun _ _ => h)

end Message

theorem rare_true (f : X → A) : rare (fun _ => True) f = shannon f := by
  simp [rare, mask]

theorem Except.fano [Finite A] {p : X → Prop} {f : X → A} {g : X → B} (h : Except p g f) :
    Info.given f g ≤ binEntropy (prob p) + prob p * bits A :=
  h.given.trans (add_le_add le_rfl (rare_bits p f))

theorem Except.fano_domain {p : X → Prop} {f : X → A} {g : X → B} (h : Except p g f) :
    Info.given f g ≤ binEntropy (prob p) + prob p * bits X :=
  (h.via id (fun _ _ _ _ _ e => congrArg f e)).trans (add_le_add le_rfl (rare_bits p id))

theorem log_two_le : log 2 ≤ 1 := by
  exact (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num)

section Integer

variable (p : X → Prop)

theorem rare_nat (f : X → ℕ) :
    rare p f ≤ avg (fun x => tick (p x) * (1 + (f x : ℝ))) := by
  let price (n : ℕ) := ((2:ℝ) ^ (n+1))⁻¹
  have hp (n : ℕ) : 0 < price n := by unfold price; positivity
  have hr (n : ℕ) : ∑ i ∈ range n, price i = 1 - ((2:ℝ)^n)⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      simp only [price, pow_succ, mul_inv]
      ring
  have hs (s : Finset ℕ) : ∑ i ∈ s, price i ≤ 1 := by
    obtain ⟨n,hn⟩ := s.exists_nat_subset_range
    refine (sum_le_sum_of_subset_of_nonneg hn (fun i _ _ => (hp i).le)).trans ?_
    rw [hr]
    exact sub_le_self _ (by positivity)
  refine (rare_cost p f price (fun i => (hp i).le) hs (fun _ _ => hp _)).trans ?_
  refine avg_mono fun x => tick_mul_mono fun _ => ?_
  rw [show price (f x) = _ from rfl, log_inv, log_pow, neg_neg]
  refine (mul_le_mul_of_nonneg_left log_two_le (by positivity)).trans ?_
  simp [add_comm]

theorem rare_int (f : X → ℤ) :
    rare p f ≤ avg (fun x => tick (p x) * (2 + |(f x : ℝ)|)) := by
  let a (x : X) := decide (f x < 0)
  let b (x : X) := (f x).natAbs
  refine le_trans (rare_mono p f (both a b) ?_) ?_
  · intro x y _ _ e
    simp [a,b] at e
    omega
  refine (rare_both p a b).trans ((add_le_add (rare_bits p a) (rare_nat p b)).trans ?_)
  rw [← avg_tick_const, ← avg_add]
  refine avg_mono fun x => ?_
  rw [← mul_add]
  refine tick_mul_mono fun _ => ?_
  simp [bits, Nat.card_eq_fintype_card, b]
  linarith [log_two_le]

theorem shannon_int (f : X → ℤ) :
    shannon f ≤ 2 + avg (fun x => |(f x : ℝ)|) := by
  simpa [rare_true,avg_add] using rare_int (fun _ => True) f

variable {I : Type*} [Fintype I]

theorem rare_ints (f : X → I → ℤ) :
    rare p f ≤ avg (fun x => tick (p x) * ∑ i, (2 + |(f x i : ℝ)|)) := by
  simp_rw [mul_sum]
  rw [avg_sum]
  exact (rare_pi p f).trans (sum_le_sum (fun i _ => rare_int p (f · i)))

theorem shannon_ints (f : X → I → ℤ) :
    shannon f ≤ 2 * Fintype.card I + avg (fun x => ∑ i, |(f x i : ℝ)|) := by
  simpa [rare_true, sum_add_distrib, avg_add, mul_comm] using rare_ints (fun _ => True) f

end Integer

/-- Minimum probability of missing f when predicting from g. -/
def miss (f : X → A) (g : X → B) := sInf (prob '' { p | Except p g f })

section Miss

omit [Nonempty X] in
theorem Except.miss_le [Nonempty X] {p : X → Prop} {f : X → A} {g : X → B}
    (h : Except p g f) : miss f g ≤ prob p := by
  unfold miss
  refine csInf_le ?_ ⟨p,h,rfl⟩
  exact ⟨0, by rintro _ ⟨q,_,rfl⟩; exact prob_nonneg _⟩

omit [Nonempty X] in
theorem exists_miss [Nonempty X] (f : X → A) (g : X → B) : ∃ p, Except p g f ∧ prob p = miss f g := by
  have hs : (prob '' { p | Except p g f }).Nonempty :=
    ⟨_, fun _ => True, fun _ _ h => (h trivial).elim, rfl⟩
  exact hs.csInf_mem ((Set.toFinite _).image prob)

variable (f : X → A) (g : X → B)

theorem miss_nonneg : 0 ≤ miss f g := by
  obtain ⟨p,_,e⟩ := exists_miss f g
  exact e ▸ prob_nonneg _

theorem miss_le_one : miss f g ≤ 1 := by
  obtain ⟨p,_,e⟩ := exists_miss f g
  exact e ▸ prob_le_one _

theorem miss_le (d : B → A) : miss f g ≤ prob (fun x => d (g x) ≠ f x) :=
  (Except.of_decode d (fun _ => not_not.mp)).miss_le

theorem miss_decode : ∃ d : B → A, prob (fun x => d (g x) ≠ f x) = miss f g := by
  obtain ⟨p,h,e⟩ := exists_miss f g
  obtain ⟨d,hd⟩ := h.decode
  refine ⟨d, le_antisymm ((prob_mono ?_).trans_eq e) (miss_le _ _ _)⟩
  exact fun x h => by_contra fun hx => h (hd x hx)

theorem Determines.miss_zero {f : X → A} {g : X → B}
    (h : Determines g f) : miss f g = 0 :=
  le_antisymm ((h.except (fun _ => False)).miss_le.trans_eq prob_false) (miss_nonneg _ _)

@[simp] theorem miss_self : miss f f = 0 := (Determines.refl _).miss_zero

theorem fano [Finite A] : given f g ≤ binEntropy (miss f g) + miss f g * bits A := by
  obtain ⟨p,h,e⟩ := exists_miss f g
  exact e ▸ h.fano

theorem fano_domain : given f g ≤ binEntropy (miss f g) + miss f g * bits X := by
  obtain ⟨p,h,e⟩ := exists_miss f g
  exact e ▸ h.fano_domain

theorem given_le_miss : given f g ≤ 1 + miss f g * bits X :=
  (fano_domain _ _).trans (add_le_add (binEntropy_le_log_two.trans log_two_le) le_rfl)

variable (k : X → C)

theorem miss_tri : miss f k ≤ miss f g + miss g k := by
  obtain ⟨p,h,e⟩ := exists_miss f g
  obtain ⟨q,hq,eq⟩ := exists_miss g k
  rw [← e, ← eq]
  refine le_trans (Except.miss_le ?_) (prob_or_le p q)
  exact (hq.weaken fun _ => Or.inr).trans (h.weaken fun _ => Or.inl)

theorem Determines.miss_le {f : X → A} {g : X → B}
    (h : Determines g f) (k : X → C) : miss f k ≤ miss g k := by
  simpa [h.miss_zero] using miss_tri f g k

theorem Determines.miss_anti {f : X → A} {g : X → B}
    (h : Determines g f) (k : X → C) : miss k g ≤ miss k f := by
  simpa [h.miss_zero] using miss_tri k f g

theorem miss_both : miss (both f g) k ≤ miss f k + miss g k := by
  obtain ⟨d,e⟩ := miss_decode f k
  obtain ⟨d',e'⟩ := miss_decode g k
  rw [← e, ← e']
  refine (miss_le _ _ (both d d')).trans ((prob_mono ?_).trans (prob_or_le _ _))
  simp
  tauto

variable {Y : Type*} [Finite Y] [Nonempty Y]

theorem miss_of_mass {f' : Y → A} {g' : Y → B}
    (h : mass (both f g) = mass (both f' g')) : miss f g = miss f' g' := by
  classical
  let s := (Set.finite_range (both f g)).toFinset ∪ (Set.finite_range (both f' g')).toFinset
  have e (d : B → A) : prob (fun x => d (g x) ≠ f x) = prob (fun y => d (g' y) ≠ f' y) := by
    let c (a : A × B) := tick (d a.2 ≠ a.1)
    refine (avg_eq_mass (both f g) (s := s) ?_ c).trans (Eq.trans ?_
      (avg_eq_mass (both f' g') (s := s) ?_ c).symm)

    · exact fun x => mem_union_left _ ((Set.Finite.mem_toFinset _).mpr ⟨x,rfl⟩)
    · rw [h]
    · exact fun x => mem_union_right _ ((Set.Finite.mem_toFinset _).mpr ⟨x,rfl⟩)
  obtain ⟨d,hd⟩ := miss_decode f g
  obtain ⟨d',hd'⟩ := miss_decode f' g'
  exact le_antisymm
    ((miss_le _ _ d').trans_eq ((e d').trans hd'))
    ((miss_le _ _ d).trans_eq ((e d).symm.trans hd))

theorem miss_relabel (e : Y ≃ X) (f : X → A) (g : X → B) :
    miss (fun y => f (e y)) (fun y => g (e y)) = miss f g :=
  miss_of_mass _ _ (mass_relabel e (both f g))

theorem miss_fst : miss (fun z : X × Y => f z.1) (fun z => g z.1) = miss f g :=
  miss_of_mass _ _ (funext (mass_fst (both f g)))

theorem miss_snd : miss (fun z : Y × X => f z.2) (fun z => g z.2) = miss f g :=
  miss_of_mass _ _ (funext (mass_snd (both f g)))

theorem miss_prod {D : Type*} (f' : Y → C) (g' : Y → D) :
    miss (Prod.map f f') (Prod.map g g') ≤ miss f g + miss f' g' := by
  rw [← miss_fst (Y := Y) f g, ← miss_snd (Y := X) f' g']
  exact (miss_both (fun z => f z.1) (fun z => f' z.2) (Prod.map g g')).trans
    (add_le_add (Determines.miss_anti (fun _ _ h => congrArg Prod.fst h) _)
      (Determines.miss_anti (fun _ _ h => congrArg Prod.snd h) _))

end Miss
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Info
