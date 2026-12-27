module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve.Sieve

/-!
# Inclusion-exclusion with two blockers
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve

open NumberField Function Filter

variable {X Y G : Type} [AddCommGroup X] [AddCommGroup Y] [CommGroup G]

@[expose] def qty (H : AddSubgroup X) : ℝ := Nat.card H

lemma qty_ne (H : AddSubgroup X) [Finite H] : qty H ≠ 0 :=
  (Nat.cast_pos.mpr Nat.card_pos).ne'

lemma qty_bot : qty (⊥ : AddSubgroup X) = 1 := by simp [qty]

lemma qty_map_mul_ker (H : AddSubgroup X) (f : X →+ Y) :
    qty (H.map f) * qty (H ⊓ f.ker) = qty H := by
  simp only [qty, ← Nat.cast_mul, ← AddSubgroup.relIndex_ker]
  rw [mul_comm, inf_comm, ← AddSubgroup.relIndex_bot_left,
    AddSubgroup.relIndex_inf_mul_relIndex, bot_inf_eq, AddSubgroup.relIndex_bot_left]

lemma qty_map (H : AddSubgroup X) [Finite H] (f : X →+ Y) :
    qty (H.map f) = qty H / qty (H ⊓ f.ker) := by
  have : Finite ↥(H ⊓ f.ker) :=
    Finite.of_injective _ (AddSubgroup.inclusion_injective inf_le_left)
  exact (eq_div_iff (qty_ne _)).mpr (qty_map_mul_ker H f)

lemma mem_of_multiple {H : AddSubgroup X} {n q : ℕ} [Module (ZMod q) X]
    (h : n.Coprime q) {x : X} (hx : n • x ∈ H) : x ∈ H := by
  let u := ZMod.unitOfCoprime n h
  have e : u • x = n • x := Nat.cast_smul_eq_nsmul _ _ _
  rw [← inv_smul_smul u x, Units.smul_def, e]
  exact ZMod.smul_mem hx _

section IE
variable (a b : G)

/-- Multiplicative inclusion-exclusion, as a ratio of ratios. -/
@[expose] def ie (f : Subgroup G → ℝ) : ℝ :=
  f ⊥ / f (.zpowers a) / (f (.zpowers b) / f (.zpowers b ⊔ .zpowers a))

lemma ie_div (f g : Subgroup G → ℝ) :
    ie a b (fun J => f J / g J) = ie a b f / ie a b g := by
  unfold ie
  rw [div_div_div_comm _ (g ⊥), div_div_div_comm _ (g (.zpowers b)), div_div_div_comm]

lemma ie_mul (f g : Subgroup G → ℝ) :
    ie a b (fun J => f J * g J) = ie a b f * ie a b g := by
  unfold ie
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]

lemma ie_const {c : ℝ} (hc : c ≠ 0) : ie a b (fun _ => c) = 1 := by
  unfold ie
  rw [div_self hc, div_one]

lemma ie_prod {ι : Type} [Fintype ι] (f : ι → Subgroup G → ℝ) :
    ie a b (fun J => ∏ i, f i J) = ∏ i, ie a b (f i) := by
  unfold ie
  simp only [Finset.prod_div_distrib]

end IE

variable (r : G →* AddMonoid.End X)

/-- Invariants under a subgroup, inside `H`. -/
def lock (H : AddSubgroup X) (J : Subgroup G) : AddSubgroup X where
  carrier := {x ∈ H | ∀ g ∈ J, r g x = x}
  zero_mem' := ⟨H.zero_mem, fun _ _ => map_zero _⟩
  add_mem' hx hy := ⟨H.add_mem hx.1 hy.1, fun g hg => by
    rw [map_add, hx.2 g hg, hy.2 g hg]⟩
  neg_mem' hx := ⟨H.neg_mem hx.1, fun g hg => by rw [map_neg, hx.2 g hg]⟩

lemma mem_lock {H : AddSubgroup X} {J : Subgroup G} {x : X} :
    x ∈ lock r H J ↔ x ∈ H ∧ ∀ g ∈ J, r g x = x := Iff.rfl

lemma lock_le (H : AddSubgroup X) (J : Subgroup G) : lock r H J ≤ H :=
  fun _ hx => hx.1

instance (H : AddSubgroup X) [Finite H] (J : Subgroup G) : Finite (lock r H J) :=
  Finite.of_injective _ (AddSubgroup.inclusion_injective (lock_le ..))

variable (H : AddSubgroup X)

private def stabil (x : X) : Subgroup G where
  carrier := {g | r g x = x}
  one_mem' := acts_one r x
  mul_mem' {g h} hg hh := by
    change r (g * h) x = x
    rw [acts_mul, show r h x = x from hh]
    exact hg
  inv_mem' {g} hg := by
    change r g⁻¹ x = x
    calc r g⁻¹ x = r g⁻¹ (r g x) := congrArg _ hg.symm
         _ = x := by rw [← acts_mul, inv_mul_cancel, acts_one]

private lemma mem_stabil (J : Subgroup G) (x : X) :
    x ∈ lock r H J ↔ x ∈ H ∧ J ≤ stabil r x :=
  (mem_lock r).trans (and_congr Iff.rfl ⟨fun h g => h g, fun h _ hg => h hg⟩)

lemma lock_bot : lock r H ⊥ = H := by ext; simp [mem_stabil]

lemma lock_z (g : G) : lock r H (.zpowers g) = H ⊓ (delta r g).ker := by
  ext
  rw [mem_stabil, Subgroup.zpowers_le, AddSubgroup.mem_inf,
    AddMonoidHom.mem_ker]
  exact and_congr Iff.rfl sub_eq_zero.symm

lemma lock_lock (J J' : Subgroup G) :
    lock r (lock r H J) J' = lock r H (J ⊔ J') := by
  ext
  rw [mem_stabil, mem_stabil, mem_stabil, sup_le_iff, and_assoc]

lemma qty_delta [Finite H] (g : G) :
    qty (H.map (delta r g)) = qty H / qty (lock r H (.zpowers g)) := by
  rw [qty_map, lock_z]

lemma stable_lock (hs : Stable r H) (J : Subgroup G) : Stable r (lock r H J) := by
  rintro g x ⟨hx, hx'⟩
  exact ⟨hs g x hx, fun t ht => by rw [← acts_mul, mul_comm, acts_mul, hx' t ht]⟩

lemma stable_delta (hs : Stable r H) (a : G) :
    Stable r (H.map (delta r a)) := by
  rintro g _ ⟨x, hx, rfl⟩
  exact ⟨_, hs g x hx, delta_acts _ _ _ _⟩

variable {q : ℕ} [Module (ZMod q) X]

lemma delta_sat (hs : Stable r H) (hq : (Nat.card G).Coprime q)
    (a : G) {x : X} (hx : delta r a x ∈ H) : delta r a x ∈ H.map (delta r a) := by
  have lift (n : ℕ) :
      n • delta r a x - delta r (a^n) x ∈ H.map (delta r a) ∧ delta r (a^n) x ∈ H := by
    induction n with
    | zero => simp [delta_apply]
    | succ n ih =>
      have e : delta r (a^(n+1)) x =
          delta r a x + delta r (a^n) x + delta r a (delta r (a^n) x) := by
        rw [pow_succ', delta_apply, acts_mul]
        simp only [delta_apply, map_sub]
        abel
      rw [e]
      refine ⟨?_, H.add_mem (H.add_mem hx ih.2) (hs.delta_mem _ _ ih.2)⟩
      rw [succ_nsmul, ← sub_sub, ← sub_sub, add_sub_cancel_right]
      exact sub_mem ih.1 ⟨_, ih.2, rfl⟩
  apply mem_of_multiple hq
  obtain ⟨he, -⟩ := lift (Nat.card G)
  rwa [pow_card_eq_one', delta_apply r 1, acts_one, sub_self, sub_zero] at he

lemma mask_sat (hs : Stable r H) (hq : (Nat.card G).Coprime q)
    (a b : G) {x : X} (hx : mask r a b x ∈ H) : mask r a b x ∈ H.map (mask r a b) := by
  have h : mask r a b x ∈ H.map (delta r b) := by
    rw [mask_apply, delta_delta] at hx ⊢
    exact delta_sat r H hs hq b hx
  obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := delta_sat r _ (stable_delta r H hs b) hq a
    (x := delta r b x) h
  exact ⟨y, hy, e⟩

lemma lock_delta (hs : Stable r H) (hq : (Nat.card G).Coprime q)
    (a : G) (J : Subgroup G) :
    lock r (H.map (delta r a)) J = (lock r H J).map (delta r a) := by
  ext x
  rw [mem_lock]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hy'⟩
    exact delta_sat r _ (stable_lock r H hs J) hq a ⟨hs.delta_mem _ _ hy, hy'⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨⟨y, lock_le r H J hy, rfl⟩, fun g hg => ?_⟩
    change r g (delta r a y) = delta r a y
    rw [← delta_acts, ((mem_lock _).mp hy).2 g hg]

lemma qty_mask [Finite H] (hs : Stable r H) (hq : (Nat.card G).Coprime q)
    (a : G) (b : G) :
    qty (H.map (mask r a b)) = ie a b (fun J => qty (lock r H J)) := by
  have e : H.map (mask r a b) = (H.map (delta r a)).map (delta r b) := by
    rw [AddSubgroup.map_map]
    apply congrArg (fun (f : X →+ X) => H.map f)
    apply AddMonoidHom.ext
    exact delta_delta r a b
  have := finite_map H (delta r a)
  rw [e, qty_delta, lock_delta r H hs hq a, qty_delta, qty_delta, lock_lock, ie, lock_bot]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve
