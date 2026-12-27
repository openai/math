module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve.Stack

/-!
# Stack volumes: picked and unpicked
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve

open NumberField Function Filter

variable {K L : Type} [Field K] [Field L]
variable {G : Type} [CommGroup G]
variable [Algebra K L] [Fintype G]
open scoped Classical

variable (σ : G ≃* Gal(L/K)) (w : InfinitePlace L)

@[expose] def Pick (a b : G) (ξ : Ch G) : Prop := ξ a ≠ 1 ∧ ξ b ≠ 1

omit [Fintype G] in
lemma Pick.ne {a b : G} {ξ} (h : Pick a b ξ) : ξ ≠ 1 := by rintro rfl; exact h.1 rfl

variable (a b : G) (y : Lˣ) (q : ℕ) (p : Nat.Primes)

local notation "R" => MonoidHom.range (Rill.rise L)
local notation "P" => mask (ride q σ) a b
local notation "Y" => orbitY q σ y
local notation "H" => stack σ a b y q

section Cuff
variable (ξ : Ch G)

/-- Orbit norm over a cyclic subgroup. -/
private def cuff (a : G) (x : Lˣ) : Lˣ :=
  ∏ g : Subgroup.zpowers a, un (σ g).toRingHom x

private lemma cuff_rise (a : G) {x} (hx : x ∈ (Rill.rise L).range) :
    cuff σ a x ∈ (Rill.rise L).range :=
  prod_mem fun _ _ => rise_un _ hx

private lemma cuff_fix (a : G) (x : Lˣ) :
    un (σ a).toRingHom (cuff σ a x) = cuff σ a x := by
  unfold cuff
  rw [map_prod]
  refine Fintype.prod_equiv (Equiv.mulLeft ⟨a, Subgroup.mem_zpowers a⟩) _ _ fun g => ?_
  change _ = un (σ (a * g.val)).toRingHom x
  rw [map_mul]
  exact Units.ext rfl

private lemma cuff_delta (q : ℕ) (a : G) (x : Lˣ) :
    delta (ride q σ) a (cl q (cuff σ a x)) = 0 := by
  rw [delta_apply, ride_cl, cuff_fix, sub_self]

private lemma cuff_tint (hp : p.val.Coprime (Nat.card G))
    (c : G) (hc : ξ c = 1) (x : Lˣ) :
    tint p (tone σ w ξ (cuff σ c x)) = tint p (tone σ w ξ x) := by
  have hk : Subgroup.zpowers c ≤ ξ.ker := Subgroup.zpowers_le.mpr hc
  have ee (g : Subgroup.zpowers c) : ξ g = 1 := hk g.property
  rw [cuff, tone_prod]
  simp only [tone_un, ee, Units.val_one, inv_one, one_mul, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, map_mul]
  rw [← Nat.card_eq_fintype_card, tint_nat p
    (hp.of_dvd_right (Subgroup.card_subgroup_dvd_card _)), one_mul]

lemma unpicked (hp : p.val.Coprime (Nat.card G)) (hξ : ξ ≠ 1) (hn : ¬Pick a b ξ)
    (s : Score σ w p R) (t : Score σ w p H) :
    volume σ w p H ξ = volume σ w p R ξ := by
  unfold volume
  congr 1
  apply le_antisymm
  · obtain ⟨x, hx, e⟩ := t.get ξ hξ
    exact e.symm.le.trans (s.le ξ hξ (stack_le σ a b y q hx))
  · obtain ⟨x, hx, e⟩ := s.get ξ hξ
    obtain ⟨c, hc, ez⟩ : ∃ c, ξ c = 1 ∧ P (cl q (cuff σ c x)) = 0 := by
      by_cases h : ξ a = 1
      · exact ⟨a, h, by rw [mask_apply, delta_delta, cuff_delta, map_zero]⟩
      · exact ⟨b, by_contra fun h' => hn ⟨h, h'⟩, by rw [mask_apply, cuff_delta, map_zero]⟩
    rw [← e, ← cuff_tint σ w p ξ hp c hc]
    exact t.le ξ hξ ((mem_stack ..).mpr ⟨cuff_rise σ c hx, ez.symm ▸ zero_mem _⟩)

end Cuff

variable (ξ : Ch G)

local notation:max "lamp " x:max => tint p (tone σ w ξ x)

private def faint : AddSubgroup (M L q) where
  carrier := {z | ∃ x ∈ R, cl q x = z ∧ lamp x ≤ lamp y}
  zero_mem' := ⟨1, one_mem _, cl_one q,
    by rw [tone_one, map_zero]; exact (tint p).nonneg _⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl, tx⟩ ⟨v, hv, rfl, tv⟩
    refine ⟨_, mul_mem hx hv, cl_mul q _ _, ?_⟩
    rw [tone_mul]
    exact (tint_na p _ _).trans (max_le tx tv)
  neg_mem' := by
    rintro _ ⟨x, hx, rfl, tx⟩
    refine ⟨_, inv_mem hx, cl_inv q _, ?_⟩
    rwa [tone_inv, (tint p).map_neg]

private lemma faint_of_stack (hy : y ∈ R) {x} (hx : x ∈ H) :
    P (cl q x) ∈ faint σ w y q p ξ := by
  have h : Y ≤ faint σ w y q p ξ := by
    apply orbitY_le
    intro g
    rw [ride_cl]
    refine ⟨_, rise_un _ hy, rfl, ?_⟩
    rw [tone_un, map_mul, map_inv₀, tint_char, inv_one, one_mul]
  obtain ⟨_, z, hz, e⟩ := (mem_stack ..).mp hx
  exact h (e ▸ (stable_orbitY q σ y).mask_mem _ _ _ hz)

private lemma delta_lift (hp : p.val.Coprime (Nat.card G)) (c : G) (hc : ξ c ≠ 1)
    {x} (hx : x ∈ R) :
    ∃ z ∈ R, cl q z = delta (ride q σ) c (cl q x) ∧ lamp z = lamp x := by
  refine ⟨_, mul_mem (rise_un (σ c).toRingHom hx) (inv_mem hx),
    by rw [cl_mul, cl_inv, delta_apply, ride_cl, sub_eq_add_neg], ?_⟩
  rw [tone_mul, tone_un, tone_inv, ← sub_eq_add_neg, ← sub_one_mul, map_mul]
  rw [← Units.val_inv_eq_inv_val, ← map_inv]
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  have hn : (ξ c⁻¹ : ℂ) ≠ 1 := fun e => hc (by
    simpa using (show ξ c⁻¹ = 1 from Units.ext e))
  rw [tint_root p hp (root_char ..) hn, one_mul]

variable [NumberField L]

private lemma lamp_ker [NeZero q] (hξ : ξ ≠ 1) (s : Score σ w p R)
    {x} (hx : x ∈ R) (he : cl q x = 0) :
    lamp x ≤ tint p q * loud σ w p R ξ := by
  obtain ⟨x, rfl⟩ := hx
  have h : x ∈ (Rill.ray L q).ker := he
  rw [Rill.ray_ker_eq] at h
  obtain ⟨z, hz⟩ := h
  rw [← hz, powMonoidHom_apply, map_pow, tone_pow, map_mul]
  exact mul_le_mul_of_nonneg_left (s.le ξ hξ ⟨_, rfl⟩) ((tint p).nonneg _)

private lemma picked_now [NeZero q] (hp : p.val.Coprime (Nat.card G))
    (hy : y ∈ R) (hk : Pick a b ξ) (s : Score σ w p R)
    (hq : tint p q * loud σ w p R ξ ≤ lamp y)
    (t : Score σ w p H) :
    volume σ w p H ξ = (lamp y)⁻¹ := by
  unfold volume
  congr 1
  apply le_antisymm _ (t.le ξ hk.ne (stack_y σ a b y q hy))
  obtain ⟨x, hx, ex⟩ := t.get ξ hk.ne
  obtain ⟨u, hu, eu, lo⟩ := faint_of_stack σ w a b y q p ξ hy hx
  obtain ⟨v, hv, cv, ev⟩ := delta_lift σ w q p ξ hp b hk.2 (stack_le σ a b y q hx)
  obtain ⟨z, hz, cz, ez⟩ := delta_lift σ w q p ξ hp a hk.1 hv
  have h : cl q (z * u⁻¹) = 0 := by
    rw [cl_mul, cl_inv, cz, cv, eu, mask_apply, add_neg_cancel]
  rw [← ex, ← ev, ← ez, ← inv_mul_cancel_right z u, tone_mul]
  exact (tint_na p _ _).trans
    (max_le ((lamp_ker σ w q p ξ hk.ne s (mul_mem hz (inv_mem hu)) h).trans hq) lo)

open scoped Topology

lemma picked (hp : p.val.Coprime (Nat.card G)) (hy : y ∈ R)
    (hk : Pick a b ξ) (s : Score σ w p R)
    (hne : tone σ w ξ y ≠ 0) :
    ∀ᶠ n : ℕ in atTop, Score σ w p (stack σ a b y (p.val^n)) →
      volume σ w p (stack σ a b y (p.val^n)) ξ = (lamp y)⁻¹ := by
  have hp1 : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ hp1)).mul_const (loud σ w p R ξ)
  rw [zero_mul] at h
  filter_upwards [h.eventually (gt_mem_nhds ((tint p).pos hne))] with n hn
  apply picked_now σ w a b y _ p ξ hp hy hk s
  rw [Nat.cast_pow, map_pow, tint_p]
  exact le_of_lt hn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve
