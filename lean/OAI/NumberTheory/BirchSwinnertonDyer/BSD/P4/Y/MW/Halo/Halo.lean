module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Tape

/-!
# Coset profiles and a pair of switches
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Halo

open Common LineBundle Finset

variable {M : Dyad} {I : Type}

abbrev Four := Fin 2 × Fin 2

section

variable {K : Type} [Field K] [Algebra ℚ K] [IsAlgClosed K] (R : Grid M K I)

abbrev Tones := Four ≃ {x : T K // (2:ℕ) • x = R.q}

def tones : Tones R := by
  have := finite_fiber 2 (by decide) R.q
  letI := Fintype.ofFinite {x : T K // (2:ℕ) • x = R.q}
  exact Fintype.equivOfCardEq (by
    simp only [← Nat.card_eq_fintype_card]
    rw [card_fiber 2 (by decide)]
    simp [Four])

variable (gamut : Tones R)

/-- Partition the grid into the four cosets at half spacing parameter. -/
def label (i : I) : Four :=
  gamut.symm ⟨(M.m / 2) • R.p i,
    by rw [← mul_smul, M.twice_half, R.mul]⟩

omit [IsAlgClosed K] in
lemma label_iff (i : I) (c : Four) :
    label R gamut i = c ↔ (M.m / 2) • R.p i = gamut c := by
  rw [label, Equiv.symm_apply_eq, Subtype.ext_iff]

lemma lift (c : Four) (x : T K) (hx : (M.m / 2) • x = gamut c) :
    ∃ i, label R gamut i = c ∧ R.p i = x := by
  obtain ⟨i, rfl⟩ := R.full (x := x) (by
    rw [← M.twice_half, mul_smul, hx]; exact (gamut c).property)
  exact ⟨i, (label_iff ..).mpr hx, rfl⟩

variable [Fintype I]
def row (c : Four) : Finset I := univ.filter fun i ↦ label R gamut i = c

omit [IsAlgClosed K] in
lemma mem (i : I) (c : Four) : i ∈ row R gamut c ↔ label R gamut i = c := by
  simp [row]

lemma card (c : Four) : (row R gamut c).card = (M.m / 2)^2 := by
  let f : row R gamut c → {x : T K // (M.m / 2) • x = gamut c} :=
    fun i ↦ ⟨R.p i, (label_iff ..).mp ((mem ..).mp i.2)⟩
  have bij : Function.Bijective f := by
    refine ⟨fun i j e ↦ Subtype.ext (R.inj (congrArg Subtype.val e)), ?_⟩
    intro x
    obtain ⟨i, hi, h⟩ := lift R gamut c x.1 x.2
    exact ⟨⟨i, (mem ..).mpr hi⟩, Subtype.ext h⟩
  have := Nat.card_congr (Equiv.ofBijective f bij)
  rw [card_fiber _ M.half_pos] at this
  simpa using this

lemma surjective : Function.Surjective (label R gamut) := by
  intro c
  obtain ⟨i, hi⟩ := Finset.card_pos.mp
    ((card R gamut c).symm ▸ pow_pos M.half_pos 2 : 0 < (row R gamut c).card)
  exact ⟨i, (mem ..).mp hi⟩

variable [DecidableEq I]

/-- Each half, optionally switching a pair of labels; choose this family before the budget. -/
def family : Set (Set I) :=
  {A | ∃ (p q : I) (t : Fin 2), A = {i | (label R gamut (Equiv.swap p q i)).1 = t}}

/-- Singleton is intersection of own half with the other half
after transposing with a member of that half. -/
lemma separates : Separates (family R gamut) := by
  intro p
  let f (i : I) := (label R gamut i).1
  obtain ⟨t, ht⟩ := exists_ne (f p)
  obtain ⟨q, hq⟩ := surjective R gamut (t, 0)
  have tq : f q = t := congrArg Prod.fst hq
  let A := {i | f i = f p}
  let B := {i | f (Equiv.swap p q i) = t}
  have hA : A ∈ family R gamut := ⟨p, p, f p, by simp; rfl⟩
  have hB : B ∈ family R gamut := ⟨p, q, t, rfl⟩
  refine ⟨fun j ↦ if j = 0 then A else B, fun j ↦ by dsimp only; split <;> assumption, ?_⟩
  ext i
  rw [Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  · intro hi
    by_contra ne
    have h1 : f i = f p := hi 0
    have h2 : f (Equiv.swap p q i) = t := hi 1
    have nq : i ≠ q := fun e ↦ ht (by subst i; exact tq.symm.trans h1)
    rw [Equiv.swap_apply_of_ne_of_ne ne nq, h1] at h2
    exact ht h2.symm
  · rintro rfl j
    split
    · exact rfl
    · change f (Equiv.swap _ _ _) = t
      rwa [Equiv.swap_apply_left]

end

variable [Fintype I]

section

variable {K : Type} [NontriviallyNormedField K] [Algebra ℚ K] [Venue K]
variable (R : Grid M K I) {D : Bud K} {b : ℝ}
variable (gamut : Tones R)

/-- The zoomed theta section, to a convenient power and shifted;
for positive weight it has exactly the zeros for the whole coset. -/
lemma zoomed (c : Four) {w : ℕ} (hw : M.m^2 ∣ w) :
    ∃ s : V K ((M.m / 2)^2 * w), ∀ x : T K,
      sz s x = g ((M.m / 2) • x - (gamut c).val) ^ w ∧
      s.order x = w * (θ K).order ((M.m / 2) • x - (gamut c).val) := by
  obtain ⟨i, hi⟩ := surjective R gamut c
  rw [label_iff] at hi
  obtain ⟨e, E⟩ := R.same_neg i (dvd_mul_of_dvd_right hw ((M.m / 2)^2))
  refine ⟨shift e ((zoom _ (θ K)).gpow w), fun x ↦ ?_⟩
  rw [E, order_shift, sz_gpow, order_gpow, (tuned.tight K).zoom,
    order_zoom M.half_pos, smul_add, smul_neg, hi, ← sub_eq_add_neg]
  exact ⟨rfl, rfl⟩

omit [Fintype I] in
lemma translated (i : I) {w : ℕ} (hw : M.m^2 ∣ w) :
    ∃ s : V K w, ∀ x : T K,
      sz s x = g (x - R.p i) ^ w ∧ s.order x = w * (θ K).order (x - R.p i) := by
  obtain ⟨e, E⟩ := R.same_neg i hw
  refine ⟨shift e (gpow' (θ K) w (one_mul _)), fun x ↦ ?_⟩
  rw [E, order_shift, sz_gpow', order_gpow', ← sub_eq_add_neg]
  exact ⟨rfl, rfl⟩

/-- Comparison in the common degree, by divisors. In metric terms this
gives the multiplicative identity including at zeros. Here `hy` lets us
certify nonvanishing of the denominator *section*; later we'll take y on
an appropriate rim. -/
lemma identity (c : Four) {w : ℕ} (hw : M.m^2 ∣ w)
    (y : T K) (hy : 0 < g ((M.m / 2) • y - (gamut c).val)) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ x : T K,
      ∏ j ∈ row R gamut c, g (x - R.p j)^w = a * g ((M.m / 2) • x - (gamut c).val)^w := by
  obtain ⟨s, hs⟩ := zoomed R gamut c hw
  choose t ht using fun j ↦ translated R j hw
  have nz : s ≠ 0 := by
    intro e
    have := (hs y).1
    rw [e, sz_zero] at this
    exact (pow_pos hy w).ne this
  have deg : (∑ _ ∈ row R gamut c, w) = (M.m / 2)^2 * w := by
    rw [sum_const, card]; simp
  have dv (x : T K) : s.order x ≤ (gprod _ t deg).order x := by
    rw [order_gprod, (hs x).2]
    by_cases e : ((M.m / 2) • x - (gamut c).val) = 0
    · obtain ⟨i, hi, p⟩ := lift R gamut c x (sub_eq_zero.mp e)
      refine le_trans ?_ (single_le_sum
        (fun _ _ ↦ zero_le) ((mem R gamut i c).mpr hi))
      rw [(ht i x).2, p, sub_self, e]
    · rw [order_theta e, mul_zero]
      exact zero_le
  obtain ⟨a, ha⟩ := proportional nz dv
  refine ⟨‖a‖, norm_nonneg _, fun x ↦ ?_⟩
  rw [← (hs x).1, ← sz_smul, ha, sz_gprod]
  exact prod_congr rfl fun j _ ↦ (ht j x).1.symm

/-- Ratio over one coset: denominator point on any rim; its image under the
half-multiplier allows a fixed lower bound after any coset shift. -/
lemma rim (h : D.Disc M b)
    (x : T K) (i : I) (t : K) (ht : ‖t‖ = 1) (c : Four)
    {w : ℕ} (hw : M.m^2 ∣ w) :
    (∏ j ∈ row R gamut c, g (x - R.p j)^w) ≤
      (b^2)^w * ∏ j ∈ row R gamut c, g (D.put t + R.p i - R.p j)^w := by
  have bp := zero_lt_one.trans h.one_lt
  let y := D.put t + R.p i
  have lo : b⁻¹ ≤ g ((M.m / 2) • y - (gamut c).val) := by
    rw [show ((M.m / 2) • y - (gamut c).val) =
        (M.m / 2) • D.put t + ((M.m / 2) • (R.p i) - (gamut c).val) by
          rw [← add_sub_assoc, ← smul_add]]
    exact h.half _ ht _ (by rw [smul_sub, ← mul_smul, M.twice_half, R.mul,
      (gamut c).property, sub_self])
  obtain ⟨a, ha, f⟩ := identity R gamut c hw y (lt_of_lt_of_le (by positivity) lo)
  rw [f, f y, mul_left_comm, ← mul_pow]
  gcongr
  · exact g_nonneg _
  refine (h.cap.high _).trans ?_
  calc
    b = b^2 * b⁻¹ := by field_simp
    _ ≤ _ := by gcongr

omit [Venue K] in
lemma cloud (v : Four → ℕ) (x : T K) :
    R.cloud (fun j ↦ v (label R gamut j)) x =
      ∏ c, ∏ j ∈ row R gamut c, g (x - R.p j) ^ v c := by
  rw [Grid.cloud, ← prod_fiberwise _ (label R gamut)]
  exact prod_congr rfl fun c _ ↦ prod_congr rfl fun j hj ↦ by
    rw [(mem R gamut j c).mp hj]

variable {S : ℕ}

/-- Coset profiles. -/
lemma base (h : D.Disc M b)
    (v : Four → ℕ) (sum : ∑ c, v c = 4*S)
    (dv : ∀ c, M.m^2 ∣ v c)
    {n : ℕ} (hn : 8 ≤ n) :
    R.Stable D b (b^n) S (fun i ↦ v (label R gamut i)) where
  dvd _ := dv _
  bound i := sum ▸ single_le_sum (fun c _ ↦ Nat.zero_le (v c)) (mem_univ (label R gamut i))
  total := by
    rw [← sum_fiberwise' _ (label R gamut) v]
    change (∑ c, ∑ _ ∈ row R gamut c, v c) = _
    simp only [sum_const, card, smul_eq_mul, ← mul_sum, sum]
    calc
      _ = (2 * (M.m / 2))^2 * S := by ring
      _ = _ := by rw [M.twice_half]
  osc x _ i t ht := by
    rw [cloud]
    refine le_trans (prod_le_prod₀ ?_
      (fun c _ ↦ rim R gamut h x i t ht c (dv c))) ?_
    · exact fun c _ ↦ prod_nonneg fun _ _ ↦ pow_nonneg (g_nonneg _) _
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, sum, ← cloud, ← pow_mul, ← mul_assoc]
    have bp := zero_lt_one.trans h.one_lt
    rw [pow_mul]
    gcongr
    · exact R.cloud_nonneg ..
    · exact h.one_lt.le
    · exact hn

lemma factor (h : D.Disc M b) (lo : b⁻¹ ≤ ‖D.δ‖)
    (x : T K) (hx : D.Cold b x) {r s : ℕ} (hr : r ≤ 2*S) (hs : s ≤ 2*S) :
    g x ^ r ≤ (b^8)^S * g x ^ s := by
  have bp := zero_lt_one.trans h.one_lt
  have lower : (b^3)⁻¹ ≤ g x := by
    rw [← mul_le_mul_iff_right₀ bp]
    apply le_trans _ hx
    calc
      _ = b⁻¹^2 := by field_simp
      _ ≤ _ := by gcongr
  calc
    _ ≤ b^r := pow_le_pow_left₀ (g_nonneg _) (h.cap.high _) _
    _ ≤ (b^8)^S * ((b^3)⁻¹)^s := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
          ← pow_mul, ← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ h.one_lt.le (by omega)
    _ ≤ _ := by gcongr

lemma pair (h : D.Disc M b) (lo : b⁻¹ ≤ ‖D.δ‖)
    {u v : I → ℕ} (hu : ∀ j, u j ≤ 2*S) (hv : ∀ j, v j ≤ 2*S)
    (p q : I) (eqn : ∀ j, j ≠ p → j ≠ q → u j = v j)
    (x : T K) (hx : R.Far D b x) :
    R.cloud u x ≤ (b^16)^S * R.cloud v x := by
  classical
  let err (j i : I) := if i = j then (b^8)^S else 1
  have one : 1 ≤ (b^8)^S := one_le_pow₀ (one_le_pow₀ h.one_lt.le)
  have E (i) : ∏ j, err i j = (b^8)^S := by simp [err]
  rw [show (b^16)^S = (b^8)^S * (b^8)^S by ring]
  nth_rw 2 [← E q]
  rw [← E p, Grid.cloud, Grid.cloud, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ ↦ pow_nonneg (g_nonneg _) _) fun j _ ↦ ?_
  have step := factor h lo _ (hx j) (hu j) (hv j)
  unfold err
  split <;> split
  · refine step.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (g_nonneg _) _))
    exact le_mul_of_one_le_right (by positivity) one
  · rwa [mul_one]
  · rwa [one_mul]
  · rw [one_mul, one_mul, eqn j ‹_› ‹_›]

variable [DecidableEq I]

/-- Perturb a profile by a transposition. The lower bound on the
disc parameter lets us crudely compare the two affected factors. -/
lemma exchange (h : D.Disc M b) (lo : b⁻¹ ≤ ‖D.δ‖)
    {w : I → ℕ} (h0 : R.Stable D b (b^8) S w)
    (hw : ∀ j, w j ≤ 2*S) (p q : I) :
    R.Stable D b (b^64) S (w ∘ Equiv.swap p q) where
  dvd i := h0.dvd _
  bound i := h0.bound _
  total := (Equiv.sum_comp (Equiv.swap p q) w).trans h0.total
  osc x hx i t ht := by
    let u := w ∘ Equiv.swap p q
    have hu j : u j ≤ 2*S := hw _
    have eqn j (hp : j ≠ p) (hq : j ≠ q) : u j = w j :=
      congrArg w (Equiv.swap_apply_of_ne_of_ne hp hq)
    let y := D.put t + R.p i
    have bp := zero_lt_one.trans h.one_lt
    calc
      _ ≤ (b^16)^S * R.cloud w x := pair R h lo hu hw p q eqn x hx
      _ ≤ (b^16)^S * ((b^8)^S * ((b^16)^S * R.cloud u y)) :=
        mul_le_mul_of_nonneg_left ((h0.osc x hx i t ht).trans
          (mul_le_mul_of_nonneg_left
            (pair R h lo hw hu p q (fun j a b ↦ (eqn j a b).symm) _
              (R.far_edge h i t ht)) (by positivity))) (by positivity)
      _ = (b^40)^S * R.cloud u y := by ring
      _ ≤ (b^64)^S * R.cloud u y := by
        gcongr
        · exact R.cloud_nonneg ..
        · exact h.one_lt.le
        · decide

lemma plays (h : D.Disc M b) (lo : b⁻¹ ≤ ‖D.δ‖) :
    R.Plays D b (b^64) (family R gamut) := by
  rintro _ ⟨p, q, t, rfl⟩ S r s - eqn dr ds w hr hs
  let v (c : Four) := if c.1 = t then r else s
  have sum : ∑ c, v c = 4*S := by
    rw [Fintype.sum_prod_type]
    fin_cases t <;> simp [Fin.sum_univ_two, v] <;> omega
  have dv c : M.m^2 ∣ v c := by unfold v; split <;> assumption
  have e : w = (fun j ↦ v (label R gamut j)) ∘ Equiv.swap p q := by
    funext j
    dsimp only [v, Function.comp_apply]
    split
    · exact hr j ‹_›
    · exact hs j ‹_›
  rw [e]
  exact exchange R h lo (base R gamut h v sum dv le_rfl)
    (by intro j; dsimp only [v]; split <;> omega) p q

end

/-- Fix the family at source; the coset labels transport on every embedding. -/
theorem globalPlayers (R : Grid M Ω I) : ∃ F, Separates F ∧
    ∀ (K : Type) [NontriviallyNormedField K] [Algebra ℚ K] [Venue K]
      (e : Ω →+* K) (D : Bud K) (b : ℝ),
      D.Disc M b → b⁻¹ ≤ ‖D.δ‖ → (R.map e).Plays D b (b^64) F := by
  classical
  let t := tones R
  refine ⟨_, separates R t, ?_⟩
  intro K _ _ _ e D b h lo
  have := finite_fiber 2 (by decide) (R.map e).q
  let f (c : Four) : {x : T K // (2:ℕ) • x = (R.map e).q} :=
    ⟨liftT e (t c), by rw [← map_nsmul, (t c).property]; rfl⟩
  let u : Tones (R.map e) := Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ p ↦ t.injective (Subtype.ext (liftT_injective e (congrArg Subtype.val p))),
     by rw [card_fiber 2 (by decide)]; simp [Four]⟩)
  have lab : label (R.map e) u = label R t := by
    funext i
    rw [label_iff, Grid.map_p, ← map_nsmul, (label_iff R t i _).mp rfl]
    rfl
  simpa only [family, lab] using plays (R.map e) u h lo

theorem haloes : Haloes := by
  classical
  intro K _ _ _ M I _ R
  let gamut := tones R
  refine ⟨?_, ?_⟩
  · intro D b h S dv
    exact base R gamut h (fun _ ↦ S) (by simp [Four]) (fun _ ↦ dv) (by decide)
  · intro D b h S dv i
    let v (c : Four) := if c = label R gamut i then 4*S else 0
    exact ⟨_, base R gamut h v (by simp [v])
      (fun c ↦ by unfold v; split; exact dvd_mul_of_dvd_right dv _; simp) (by decide),
      by simp [v]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Halo
