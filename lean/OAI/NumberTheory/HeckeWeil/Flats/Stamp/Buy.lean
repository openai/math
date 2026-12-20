module
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Minimum

/-!
# Optimal purchase via TensorPrice
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open OAI.NumberTheory.Transcendence Schanuel TensorPrice
open Filter
open scoped Classical

namespace Market

variable (M : Market)

/-- Acceptable supply. -/
structure Allow (k z : ℕ) (u : ℝ) (q : M.A → ℕ) : Prop where
  qty : qty q ≤ k
  mark : M.markHom q ≤ z
  charge : M.charge q ≤ u

/-- All acceptable supplies, viewed as TensorPrice objects. -/
def tray (k z : ℕ) (u : ℝ) :=
  bundle M.edge '' {q | M.Allow k z u q}

variable {M} {k z n : ℕ} {u : ℝ}

lemma Allow_zero (hn : 0 ≤ u) : M.Allow k z u 0 :=
  ⟨by rw [qty_zero]; exact Nat.zero_le _, by simp, by simpa⟩

lemma Allow.add {k' z' u' q q'} (h : M.Allow k z u q) (g : M.Allow k' z' u' q') :
    M.Allow (k + k') (z + z') (u + u') (q + q') :=
  ⟨by rw [qty_add]; exact add_le_add h.qty g.qty,
    by rw [map_add]; exact add_le_add h.mark g.mark,
    by rw [map_add]; exact add_le_add h.charge g.charge⟩

lemma tray_finite : (M.tray k z u).Finite := by
  apply Set.Finite.image
  exact (Set.Finite.pi (fun _ : M.A => Set.finite_Iic k)).subset (fun q h a _ =>
    (le_qty q a).trans h.qty)

open scoped Pointwise in
lemma tray_pow :
    (M.tray k z u) ^ n ⊆ M.tray (n * k) (n * z) (n * u) := by
  induction n with
  | zero =>
    rw [pow_zero]
    rintro _ rfl
    exact ⟨0, Allow_zero (by simp), bundle_zero _⟩
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
    rintro _ ⟨x, h, _, ⟨q, g, rfl⟩, rfl⟩
    obtain ⟨r, t, rfl⟩ := ih h
    exact ⟨_, t.add g, bundle_add ..⟩

/-- Buy a width with price at least the mark term for some admissible y. -/
lemma marked_supply (p : Price ℚ M.S) (z : ℕ) :
    ∃ (y : ℝ) (q : M.A → ℕ), 0 ≤ y ∧ M.Cents p y ∧
      M.Allow z z 0 q ∧ tariff p M.edge q = z * y := by
  let A := Finset.univ.filter (fun a => M.cost a = 0)
  by_cases h : A.Nonempty
  · obtain ⟨a, ha, le⟩ := Finset.exists_max_image A (fun a => distOn p (M.edge a)) h
    have ha0 : M.cost a = 0 := by simpa [A] using ha
    exact ⟨_, Pi.single a z, p.d_nonneg _ _, fun b hb => le b (by simpa [A]),
      ⟨(qty_single ..).le, by rw [mark_single, ite_eq_left ha0],
        by simp [charge_single, ha0]⟩, tariff_single ..⟩
  · exact ⟨0, 0, le_rfl, fun a ha => (h ⟨a, by simpa [A]⟩).elim,
      Allow_zero le_rfl, by simp [tariff_zero]⟩

/-- Structural constant for supply and charge. -/
structure Cushion (M : Market) (k : ℕ) : Prop where
  base : 2 ≤ k
  limit : ∃ d, M.Limit d ∧ ∀ a, M.Live a → d ≤ ((k : ℝ) - 2) * M.cost a
  round : ∀ a, (M.cost a : ℝ) ≤ k

lemma cushion_exists (M : Market) [Laws] : ∃ k, M.Cushion k := by
  obtain ⟨d, h⟩ := M.limit_exists
  have e (x : ℝ) : ∀ᶠ k : ℕ in atTop, x ≤ k :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨k, hk, h1, h2⟩ := ((eventually_ge_atTop 2).and
    ((eventually_all.mpr (fun a => e (d / (M.cost a : ℝ) + 2))).and
      (eventually_all.mpr (fun a => e (M.cost a))))).exists
  refine ⟨k, hk, ⟨d, h, fun a ha => ?_⟩, h2⟩
  have ha' : 0 < (M.cost a : ℝ) := by exact_mod_cast (show 0 < M.cost a from ha)
  exact (div_le_iff₀ ha').mp (le_sub_iff_add_le.mpr (h1 a))

variable {D : Type} [Fintype D]
    {r : Request M.S D}

lemma Cushion.nn (h : M.Cushion k) (r : Request M.S D) :
    0 ≤ M.minimum r :=
  let ⟨_, g, _⟩ := h.limit
  (g.quotes r).1

lemma Cushion.touch (h : M.Cushion k) (hr : 0 < r.mass) (p : Price ℚ M.S)
    (hp : M.Capped p) {a} (ha : M.Live a) (sat : distOn p (M.edge a) = M.cost a) :
    ∃ q, M.Allow (k * r.mass) r.mark (M.minimum r + k) q ∧
      tariff p r.edge r.width ≤ tariff p M.edge q := by
  obtain ⟨d, g, c⟩ := h.limit
  let m := ⌈M.minimum r / M.cost a⌉₊
  have ha' : 0 < (M.cost a : ℝ) := by exact_mod_cast (show 0 < M.cost a from ha)
  have mle := Nat.ceil_lt_add_one (div_nonneg (h.nn r) ha'.le)
  change (m : ℝ) < _ at mle
  have bill : (m : ℝ) * M.cost a ≤ M.minimum r + k := by
    have j := (lt_div_iff₀ ha').mp (sub_lt_iff_lt_add.mpr mle)
    linarith [h.round a]
  have sale : M.minimum r ≤ (m : ℝ) * M.cost a := (div_le_iff₀ ha').mp (Nat.le_ceil _)
  obtain ⟨y, q, hy, cp, gq, eq⟩ := marked_supply p r.mark
  refine ⟨Pi.single a m + q, ⟨?_, ?_, ?_⟩, ?_⟩
  · have t : M.minimum r / M.cost a ≤ r.mass * ((k : ℝ) - 2) :=
      (div_le_iff₀ ha').mpr ((M.minimum_le (g.quote_bound r)).trans
        (by rw [mul_assoc]; gcongr; exact c a ha))
    rw [qty_add, qty_single]
    have := gq.qty.trans r.mark_le
    have hr' : 1 ≤ (r.mass : ℝ) := by exact_mod_cast hr
    rify at this ⊢
    linarith
  · rw [map_add, mark_single, ite_eq_right (ne_of_gt ha), zero_add]
    exact gq.mark
  · rw [map_add, charge_single]
    exact (add_le_of_nonpos_right gq.charge).trans bill
  · rw [tariff_add, eq, tariff_single, sat]
    exact ((g.quotes r).2 p y hy hp cp).trans (add_le_add sale le_rfl)

lemma Cushion.compete (h : M.Cushion k) (hr : 0 < r.mass) (p : Price ℚ M.S) :
    ∃ q, M.Allow (k * r.mass) r.mark (M.minimum r + k) q ∧
      tariff p r.edge r.width ≤ tariff p M.edge q := by
  by_cases hp : ∀ a, M.Live a → distOn p (M.edge a) ≤ 0
  · obtain ⟨_, g, _⟩ := h.limit
    refine ⟨0, Allow_zero (add_nonneg (h.nn r) (by positivity)), ?_⟩
    simpa [tariff_zero] using (tariff_bound _ r.width p (fun i => g.zero p hp
      (r.edge i false) (r.edge i true)))
  push Not at hp
  obtain ⟨x, hx, dx⟩ := hp
  have pos (a) (ha : M.Live a) : 0 < (M.cost a : ℝ) := by
    exact_mod_cast (show 0 < M.cost a from ha)
  let A := Finset.univ.filter M.Live
  let f (a) := distOn p (M.edge a) / M.cost a
  have xp : 0 < f x := div_pos dx (pos x hx)
  have xm : x ∈ A := by simpa [A]
  obtain ⟨a, ha, le⟩ := Finset.exists_max_image A f ⟨x, xm⟩
  have al : M.Live a := by simpa [A] using ha
  have ap := xp.trans_le (le x xm)
  let q := p.scale (f a)⁻¹ (by positivity)
  have cap : M.Capped q := by
    intro b hb
    exact (inv_mul_le_iff₀ ap).mpr
      ((div_le_iff₀ (pos b hb)).mp (le b (by simpa [A, Live])))
  have sat : distOn q (M.edge a) = M.cost a := by
    change (f a)⁻¹ * distOn p (M.edge a) = _
    rw [inv_mul_eq_iff_eq_mul₀ ap.ne']; unfold f; rw [div_mul_cancel₀ _ (pos a al).ne']
  obtain ⟨y, g, le⟩ := h.touch hr q cap al sat
  rw [tariff_scale, tariff_scale] at le
  exact ⟨y, g, le_of_mul_le_mul_left le (by positivity)⟩

/-- TensorPrice Buy: demand from acceptable supplies. -/
lemma Cushion.buy [Laws] (h : M.Cushion k) (hr : 0 < r.mass) :
    AsymptoticSpan (bundle r.edge r.width) (M.tray (k * r.mass) r.mark (M.minimum r + k)) := by
  refine buy_of_prices _ _ tray_finite
    ⟨_, ⟨0, Allow_zero (add_nonneg (h.nn r) (by positivity)), rfl⟩, bundle_ne _ _⟩ ?_
  intro p
  obtain ⟨q, g, le⟩ := h.compete hr p
  exact ⟨_, ⟨_, g, rfl⟩, by rwa [bundle_price, bundle_price]⟩

end Market

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
