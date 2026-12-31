module

public import OAI.NumberTheory.Langlands.FinLaw.Pi
public import OAI.NumberTheory.Langlands.FinLaw.Uniform

/-!
# Rational laws

Precisely the laws that can be sampled on finite uniform samples.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FinLaw

/-- Rational-valued. -/
def QVal (x : ℝ) : Prop := ∃ q : ℚ, x = q

/-- A rational law. -/
def IsRat {α : Type*} (p : FinLaw α) : Prop := ∀ x, QVal (p x)

/-- `n` clears all the probabilities. Positivity of `n` is separate. -/
def Clears {α : Type*} (p : FinLaw α) (n : ℕ) : Prop :=
  ∀ x, ∃ k : ℕ, p x * n = k

variable {α β : Type*}

namespace QVal

variable {x y : ℝ}

lemma cast (q : ℚ) : QVal q := ⟨q,rfl⟩

lemma zero : QVal 0 := ⟨0, (Rat.cast_zero).symm⟩

lemma one : QVal 1 := ⟨1, (Rat.cast_one).symm⟩

lemma natCast (n : ℕ) : QVal n := ⟨n, by simp⟩

lemma add : QVal x → QVal y → QVal (x+y) := by
  rintro ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a+b, by simp⟩

lemma sub : QVal x → QVal y → QVal (x-y) := by
  rintro ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a-b, by simp⟩

lemma mul : QVal x → QVal y → QVal (x*y) := by
  rintro ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a*b, by simp⟩

lemma inv : QVal x → QVal x⁻¹ := by
  rintro ⟨a,rfl⟩; exact ⟨a⁻¹, by simp⟩

lemma div (hx : QVal x) (hy : QVal y) : QVal (x/y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

lemma sum {f : α → ℝ} {s : Finset α} (h : ∀ x ∈ s, QVal (f x)) :
    QVal (∑ x ∈ s, f x) :=
  Finset.sum_induction _ QVal (fun _ _ => add) zero h

lemma prod {f : α → ℝ} {s : Finset α} (h : ∀ x ∈ s, QVal (f x)) :
    QVal (∏ x ∈ s, f x) :=
  Finset.prod_induction _ QVal (fun _ _ => mul) one h

lemma exists_den (h : QVal x) (hx : 0 ≤ x) :
    ∃ n : ℕ, 0 < n ∧ ∃ k : ℕ, x*n = k := by
  obtain ⟨q,rfl⟩ := h
  have hqn : (q : ℝ)*q.den = q.num := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]
  have hn : (0 : ℝ) ≤ q.num := hqn ▸ mul_nonneg hx (Nat.cast_nonneg _)
  refine ⟨q.den, q.den_pos, q.num.toNat, ?_⟩
  rw [hqn]
  exact_mod_cast (Int.toNat_of_nonneg (show 0 ≤ q.num by exact_mod_cast hn)).symm

end QVal

lemma isRat_single (x : α) : (single x).IsRat := by
  classical
  intro y
  rw [single_apply]
  split
  · exact .one
  · exact .zero

lemma isRat_unif [Finite α] [Nonempty α] : (unif α).IsRat :=
  fun _ => (QVal.natCast _).inv

variable {p : FinLaw α}

lemma IsRat.expect (h : p.IsRat) {f : α → ℝ} (hf : ∀ x ∈ p.support, QVal (f x)) :
    QVal (p.expect f) :=
  QVal.sum fun x hx => (h x).mul (hf x hx)

lemma IsRat.prob (h : p.IsRat) (s : Set α) : QVal (p.prob s) := by
  classical
  rw [prob_eq_sum]
  exact QVal.sum fun x _ => h x

lemma IsRat.map (h : p.IsRat) (X : α → β) : (p.map X).IsRat := by
  intro y
  rw [map_apply]
  exact h.prob _

lemma IsRat.bind (h : p.IsRat) {q : α → FinLaw β} (hq : ∀ x ∈ p.support, (q x).IsRat) :
    (p.bind q).IsRat := by
  intro y
  rw [bind_apply]
  exact h.expect fun x hx => hq x hx y

lemma IsRat.prod (h : p.IsRat) {q : FinLaw β} (hq : q.IsRat) : (p.prod q).IsRat :=
  fun z => (h z.1).mul (hq z.2)

lemma IsRat.pi {ι : Type*} [Finite ι] {α : ι → Type*} {p : ∀ i, FinLaw (α i)}
    (h : ∀ i, (p i).IsRat) : (pi p).IsRat := by
  let := Fintype.ofFinite ι
  intro x
  rw [pi_apply]
  exact QVal.prod fun i _ => h i _

lemma IsRat.exists_clears (h : p.IsRat) : ∃ n : ℕ, 0 < n ∧ p.Clears n := by
  choose d hd hk using (fun x => (h x).exists_den (p.nonneg x))
  refine ⟨∏ x ∈ p.support, d x, Finset.prod_pos (fun x _ => hd x), fun x => ?_⟩
  by_cases hx : x ∈ p.support
  · obtain ⟨k,hk⟩ := hk x
    obtain ⟨m,hm⟩ := Finset.dvd_prod_of_mem d hx
    exact ⟨k*m, by rw [hm, Nat.cast_mul, ← mul_assoc, hk, Nat.cast_mul]⟩
  · exact ⟨0, by rw [p.eq_zero hx, zero_mul, Nat.cast_zero]⟩

lemma Clears.of_dvd {n m : ℕ} (h : p.Clears n) (hm : n ∣ m) : p.Clears m := by
  obtain ⟨d,rfl⟩ := hm
  intro x
  obtain ⟨k,hk⟩ := h x
  exact ⟨k*d, by rw [Nat.cast_mul, ← mul_assoc, hk, Nat.cast_mul]⟩

lemma Clears.isRat {n : ℕ} (h : p.Clears n) (hn : 0 < n) : p.IsRat := by
  intro x
  obtain ⟨k,hk⟩ := h x
  rw [(eq_div_iff (Nat.cast_ne_zero.mpr hn.ne')).mpr hk]
  exact (QVal.natCast _).div (.natCast _)

lemma Clears.exists_map_unif (β : Type*) [Nonempty β] [Finite β] (h : p.Clears (Nat.card β)) :
    ∃ f : β → α, (unif β).map f = p := by
  choose k hk using h
  let Ω := Σ x : p.support, Fin (k x)
  let g (z : Ω) := z.1.val
  have hex (F : α → ℝ) : ∑ z, F (g z) = Nat.card β * p.expect F := by
    rw [Fintype.sum_sigma]
    simp only [g, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hk]
    rw [expect_def, Finset.mul_sum, ← Finset.sum_attach p.support]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm _ (Nat.card β : ℝ), mul_assoc]
  have hc : Nat.card Ω = Nat.card β := by
    have := hex (fun _ => 1)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, expect_const] at this
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_injective (R := ℝ) this
  let e := equivOfCard hc.symm
  have : Nonempty Ω := Nonempty.map e inferInstance
  refine ⟨g ∘ e, ?_⟩
  rw [map_comp, map_unif_equiv]
  refine ext_expect fun F => ?_
  rw [expect_map, expect_unif, hex, hc,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

lemma clears_map_unif [Nonempty β] [Finite β] (f : β → α) :
    ((unif β).map f).Clears (Nat.card β) :=
  fun x => ⟨_, (card_fiber_map_unif f x).symm⟩

lemma IsRat.exists_map_unif (h : p.IsRat) :
    ∃ (Ω : Type) (_ : Nonempty Ω) (_ : Finite Ω) (f : Ω → α), (unif Ω).map f = p := by
  obtain ⟨n, hn, h⟩ := h.exists_clears
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact ⟨Fin n, inferInstance, inferInstance, Clears.exists_map_unif (Fin n) (by simpa using h)⟩

/-- Realize a rational law while matching a projection pointwise to
a prescribed uniform-sample realization. Pad the prescribed sample. -/
lemma IsRat.extend_map_unif [Finite β] [Nonempty β] {γ : Type*}
    (h : p.IsRat) (X : α → γ) (g : β → γ) (hg : (unif β).map g = p.map X) :
    ∃ (Ω : Type) (_ : Nonempty Ω) (_ : Finite Ω) (f : β × Ω → α),
      (unif (β × Ω)).map f = p ∧ ∀ z, X (f z) = g z.1 := by
  obtain ⟨Ω, _, _, f, hf⟩ := h.exists_map_unif
  let F := f ∘ (Prod.snd : β × Ω → Ω)
  have hF : (unif (β × Ω)).map F = p :=
    (map_comp _ _ _).trans (by rw [map_unif_snd, hf])
  obtain ⟨e,he⟩ := exists_equiv_of_map_unif (g ∘ Prod.fst) (X ∘ F) rfl (by
    rw [map_comp, map_unif_fst, hg, map_comp, hF])
  exact ⟨Ω, inferInstance, inferInstance, F ∘ e,
    by rw [map_comp, map_unif_equiv, hF], he⟩

lemma IsRat.family_map_unif {ι : Type*} [Finite ι] {α : ι → Type*} {p : ∀ i, FinLaw (α i)}
    (h : ∀ i, (p i).IsRat) :
    ∃ (Ω : Type) (_ : Nonempty Ω) (_ : Finite Ω) (f : ∀ i, Ω → α i),
      ∀ i, (unif Ω).map (f i) = p i := by
  obtain ⟨Ω, _, _, f, hf⟩ := (IsRat.pi h).exists_map_unif
  refine ⟨Ω, inferInstance, inferInstance, fun i => (fun x => x i) ∘ f, fun i => ?_⟩
  rw [map_comp, hf, map_eval_pi]

end OAI.NumberTheory.Langlands.FinLaw
