module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pin
public import OAI.NumberTheory.Langlands.PlacesRational
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Params
public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Params

/-!
# The q-pin vault

Coverage for recycling with the catalyst: cut by many q pins at once.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen
open Function Finset Filter Scale Real

lemma log_mem_basket {n : ℕ} {q : Nat.Primes} (h : q ∈ basket n) :
    win n < log q.val ∧ log q.val ≤ 2 * win n :=
  (mem_spring _ _).1 h

lemma bound_mem_basket {n : ℕ} {q : Nat.Primes} (h : q ∈ basket n) :
    (q.val : ℝ) ≤ exp (2 * win n) :=
  (log_le_iff_le_exp (by exact_mod_cast q.prop.pos)).1 (log_mem_basket h).2

lemma ae_mem_dvd : ∀ᶠ n in uf.f, ∀ q ∈ basket n, q.val ∣ dg n := by
  have hr : ∀ᶠ n in uf.f, exp (2 * win n) ≤ (roof n : ℝ) := by
    growth unfold [roof, win, l] [huge_N]
  filter_upwards [hr] with n hn q hq
  rw [← pow_one q.val]
  exact pow_dvd_dg n q.prop.pos
    (by exact_mod_cast (bound_mem_basket hq).trans hn)
    (le_trans (by simp) (le_roof n))


lemma basket_eventually {P : Nat.Primes → Prop} (h : ∀ᶠ q in cofinite, P q) :
    ∀ᶠ n in uf.f, ∀ q ∈ basket n, P q := by
  obtain ⟨r,hr⟩ := ((eventually_cofinite.mp h).image (fun q => log q.val)).bddAbove
  have hlarge : ∀ᶠ n in uf.f, r ≤ win n := by growth unfold [win, l] [huge_N]
  filter_upwards [hlarge] with n hn q hq
  by_contra hh
  exact ((log_mem_basket hq).1.not_ge ((hr (Set.mem_image_of_mem _ hh)).trans hn))

/-- Rational place associated to a prime. -/
abbrev spot (q : Nat.Primes) : Place ℚ :=
  .finite (FinPlace.ratEquiv.symm q)

lemma spot_injective : Injective spot := fun _ _ h =>
  FinPlace.ratEquiv.symm.injective (Place.finite.inj h)

lemma basket_notMem (S : Finset (Place ℚ)) :
    ∀ᶠ n in uf.f, ∀ q ∈ basket n, spot q ∉ S :=
  basket_eventually (S.finite_toSet.preimage spot_injective.injOn).eventually_cofinite_notMem

lemma basket_card :
    ∀ᶠ n in uf.f, ((basket n).card : ℝ) ≤ exp (l n ^ 200) := by
  have h : ∀ᶠ n in uf.f, exp (2 * win n) + 1 ≤ exp (l n ^ 200) := by
    growth unfold [win, l] [huge_N]
  filter_upwards [h] with n hn
  exact (card_spring _).trans hn

lemma ae_duration :
    ∀ᶠ n in uf.f, ∀ q ∈ basket n, duration n q ≤ 1 := by
  rw [uf.eventually_forall]
  intro q
  rw [Ultrafilter.eventually_imp]
  intro h


  have h1 : ∀ᶠ n in uf.f, win n < log (q n).val :=
    h.mono (fun _ hq => (log_mem_basket hq).1)
  change ∀ᶠ n in uf.f, duration n (q n) ≤ 1
  growth unfold [duration,time,win,l] [huge_N,h1]


/-- Pin with fee at chosen prime only. -/
def tag (q : Nat.Primes) (d : ℝ) : Pin :=
  d • Pin.base (spot q)

lemma tag_nonneg (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ tag q d :=
  fun x => mul_nonneg hd (Pin.base_nonneg _ x)

@[simp] lemma tag_zero (q : Nat.Primes) : tag q 0 = 0 := by simp [tag]

@[simp] lemma width_tag (q : Nat.Primes) (d : ℝ) :
    Pin.width (tag q d) = d := by simp [tag]

lemma tag_inf {p q : Nat.Primes} (hne : p ≠ q) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) :
    tag p d ⊓ tag q c = 0 := by
  ext x
  by_cases hx : x.rational = spot p
  · simp [tag, hx, spot_injective.ne hne, hd]
  · simp [tag, hx]
    split <;> simp [hc]

/-- The total Q pin: sum of q pins for the whole basket. -/
def vault (n : ℕ) : Pin := ∑ q ∈ basket n, tag q (duration n q)

lemma vault_nonneg (n : ℕ) : 0 ≤ vault n :=
  sum_nonneg fun _ _ => tag_nonneg _ (duration_nonneg ..)

lemma width_vault (n : ℕ) :
    Pin.width (vault n) = ∑ q ∈ basket n, duration n q := by
  simp [vault]


lemma ae_width_vault :
    ∀ᶠ n in uf.f, time n * l n ^ 90 ≤ Pin.width (vault n) := by
  have h : ∀ᶠ n in uf.f, 1000 ≤ win n := by growth unfold [win,l] [huge_N]
  have h1 : ∀ᶠ n in uf.f, time n*l n^90 ≤ time n/1000 * (win n/128) := by
    growth unfold [time,l,win] [huge_N]
  filter_upwards [h,h1] with n hn hn1
  rw [width_vault]
  refine (hn1.trans (mul_le_mul_of_nonneg_left (sum_spring hn)
    (div_nonneg (time_nonneg _) (by norm_num)))).trans ?_
  rw [mul_sum, basket]
  apply sum_le_sum
  intro q _
  exact (show _ = duration n q by unfold duration; ring).le

lemma qp_vault :
    QP' (fun n => Pin.width (vault n)) := by
  have h : ∀ᶠ n in uf.f, |Pin.width (vault n)| ≤ exp (l n ^ 200) := by
    filter_upwards [ae_duration, basket_card] with n h1 h2
    rw [abs_of_nonneg (Pin.width_nonneg (vault_nonneg _)), width_vault]
    apply le_trans _ h2
    simpa using sum_le_card_nsmul (basket n) (duration n) 1 h1
  growth unfold [l] [h, huge_N]



variable {I J : Type} [Fintype I]

/-- Cut assignment compatible with blocks (specified by `ρ`).
Some rows can have zero duration; their prime labels are still assigned.
Positive durations are computed from the q request width. -/
structure Layout (n : ℕ) (ρ : I → J) (q : I → Nat.Primes) (d : I → ℝ) : Prop where
  mem (i) : q i ∈ basket n
  flat {i j} : ρ i = ρ j → q i = q j
  size (i) : d i = 0 ∨ d i = duration n (q i)
  total : ∑ i, tag (q i) (d i) = vault n
  apart {i j} : i ≠ j → tag (q i) (d i) ⊓ tag (q j) (d j) = 0

namespace Layout
variable {n : ℕ} {ρ : I → J} {q : I → Nat.Primes} {d : I → ℝ}

lemma nonneg (h : Layout n ρ q d) (i : I) : 0 ≤ d i := by
  rcases h.size i with r | r
  · exact r.ge
  rw [r]
  exact duration_nonneg ..

lemma smaller (h : Layout n ρ q d) (i : I) : tag (q i) (d i) ≤ vault n := by
  rw [← h.total]
  exact single_le_sum (f:=fun i => tag (q i) (d i)) (fun j _ => tag_nonneg _ (h.nonneg j))
    (mem_univ i)


lemma trimmed (h : Layout n ρ q d) (i : I) :
    tag (q i) (d i) ⊓ (vault n - tag (q i) (d i)) = 0 := by
  ext x
  by_cases hx : tag (q i) (d i) x = 0
  · simpa [hx] using (sub_nonneg.mpr (h.smaller i) x)
  rw [← h.total]
  simp only [Voice.inf_apply, Voice.sub_apply, Voice.sum_apply, Voice.zero_apply]
  rw [sum_eq_single i, sub_self]
  · exact inf_of_le_right (tag_nonneg _ (h.nonneg i) x)
  · intro j _ hj
    have he : tag (q j) (d j) x ⊓ tag (q i) (d i) x = 0 :=
      congrArg (fun z : Pin => z x) (h.apart hj)
    rcases min_choice (tag (q j) (d j) x) (tag (q i) (d i) x) with hm|hm
    · exact hm.symm.trans he
    · exact False.elim (hx (hm.symm.trans he))
  · simp


lemma exists_of_card (n : ℕ) (ρ : I → J)
    (h : (basket n).card ≤ Nat.card (Set.range ρ)) (hne : (basket n).Nonempty) :
    ∃ q d, Layout n ρ q d := by
  classical
  have : Nonempty (basket n) := ⟨⟨_, hne.choose_spec⟩⟩
  obtain ⟨g⟩ : Nonempty ((basket n) ↪ Set.range ρ) :=
    Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using h)
  choose s hs using show ∀ q, ∃ i, ρ i = (g q).val from fun q => (g q).property


  have his : Injective s := fun a b e =>
    g.injective (Subtype.ext ((hs a).symm.trans ((congrArg ρ e).trans (hs b))))
  let l : J → basket n := invFun (Subtype.val ∘ g)
  have hl : LeftInverse l (Subtype.val ∘ g) := leftInverse_invFun
    (Subtype.val_injective.comp g.injective)
  let q (i : I) := (l (ρ i)).val
  let d (i : I) := if i ∈ Set.range s then duration n (q i) else 0
  have hq (a) : q (s a) = a.val := by
    dsimp [q]
    rw [hs]
    exact congrArg Subtype.val (hl a)
  have hd (i) : 0 ≤ d i := by
    dsimp [d]
    split
    · exact duration_nonneg ..
    · exact le_rfl
  refine ⟨q,d,?_,?_,?_,?_,?_⟩
  · exact fun i => (l (ρ i)).property
  · exact fun e => congrArg (Subtype.val ∘ l) e
  · intro i
    dsimp [d]
    split <;> simp


  · rw [vault, ← sum_attach (basket n)]
    refine (Fintype.sum_of_injective s his (fun a => tag a.val (duration n a.val))
      (fun i => tag (q i) (d i))
      (fun i hi => by simp only [d, ite_eq_right hi, tag_zero])
      (fun a => by simp only [d, hq, ite_eq_left (Set.mem_range_self a)])).symm
  · intro i j hne
    by_cases hi : i ∈ Set.range s
    · by_cases hj : j ∈ Set.range s
      · refine tag_inf ?_ (hd i) (hd j)
        obtain ⟨a,rfl⟩ := hi
        obtain ⟨b,rfl⟩ := hj
        rw [hq,hq]
        exact Subtype.val_injective.ne (ne_of_apply_ne s hne)
      · rw [show d j = 0 from ite_eq_right hj, tag_zero, inf_of_le_right (tag_nonneg _ (hd _))]
    · rw [show d i = 0 from ite_eq_right hi, tag_zero, inf_of_le_left (tag_nonneg _ (hd _))]

end Layout
end OAI.NumberTheory.Langlands.BlochKato.TP.Regen

