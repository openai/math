module

public import OAI.AlgebraicGeometry.Langlands.CFF.FunctionField.PerfectLift
public import OAI.AlgebraicGeometry.Langlands.CFF.RR

/-! # Valuations and product formula on the perfection -/

@[expose] public section

noncomputable section
open Set Filter

namespace OAI.AlgebraicGeometry.Langlands.CFF.FunctionField

variable {k : Type} [Field k] [IsAlgClosed k] (D : FunctionField k)

local notation "q" => ringExpChar k
variable (w : D.Places) {x y : D.Generic}

omit [IsAlgClosed k] in
private theorem q_pow_pos (n : ℕ) : 0 < q ^ n :=
  pow_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_right ..)) _

@[simp] theorem ord_zero : D.ord w 0 = 0 := by simpa using D.ord_incl w 0

@[simp] theorem ord_one : D.ord w 1 = 0 := by simpa using D.ord_incl w 1

theorem ord_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    D.ord w (x * y) = D.ord w x + D.ord w y := by
  obtain ⟨n, ⟨a, ea⟩, b, eb⟩ := ((D.eventually_down q x).and (D.eventually_down q y)).exists
  have ha : a ≠ 0 := (map_ne_zero_iff _ D.incl_injective).mp (ea.symm ▸ pow_ne_zero _ hx)
  have hb : b ≠ 0 := (map_ne_zero_iff _ D.incl_injective).mp (eb.symm ▸ pow_ne_zero _ hy)
  apply mul_left_cancel₀ (show ((q ^ n : ℕ) : ℚ) ≠ 0 by exact_mod_cast (q_pow_pos (k := k) n).ne')
  rw [D.ord_down w (y := a*b) (by rw [map_mul, ea, eb, mul_pow]), mul_add,
    D.ord_down w ea, D.ord_down w eb, w.ord_mul ha hb, Int.cast_add]

@[simp] theorem ord_inv (x : D.Generic) : D.ord w x⁻¹ = -D.ord w x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  exact eq_neg_of_add_eq_zero_left (by rw [← D.ord_mul w (inv_ne_zero hx) hx,
    inv_mul_cancel₀ hx, D.ord_one])

def perfectPlace : Place k D.Generic where
  ring := D.localRing w
  proper h := w.proper (top_unique fun _ _ => (D.incl_mem_localRing w).mp (h.symm ▸ trivial))
  valuation x := by
    rw [D.mem_localRing, D.mem_localRing, D.ord_inv, neg_nonneg]
    exact le_total _ _

instance : ValuationRing (D.localRing w) :=
  inferInstanceAs (ValuationRing (D.perfectPlace w).ring)

instance : IsFractionRing (D.localRing w) D.Generic :=
  inferInstanceAs (IsFractionRing (D.perfectPlace w).ring D.Generic)

def residue : D.localRing w →ₐ[k] k := D.liftLocal q w.residue

@[simp] theorem residue_incl (a) : D.residue w (D.inclLocal w a) = w.residue a :=
  D.liftLocal_incl q w.residue _

theorem isUnit_iff (x : D.localRing w) :
    IsUnit x ↔ x ≠ 0 ∧ D.ord w x = 0 := by
  have hx := (D.mem_localRing w).mp x.property
  constructor
  · intro h
    have hi := (D.mem_localRing w).mp ((D.perfectPlace w).inv_mem_unit h)
    rw [D.ord_inv, neg_nonneg] at hi
    exact ⟨h.ne_zero, hi.antisymm hx⟩
  · rintro ⟨h, h'⟩
    exact isUnit_iff_exists_inv.mpr
      ⟨⟨_, (show (x : D.Generic)⁻¹ ∈ D.localRing w by simp [D.mem_localRing, h'])⟩,
        Subtype.ext (mul_inv_cancel₀ (fun e => h (Subtype.ext e)))⟩

instance : IsLocalHom (D.residue w) :=
  let h := IsLocalHom.of_surjective (D.residue w).toRingHom
    (fun c => ⟨_, (D.residue w).commutes c⟩)
  ⟨h.map_nonunit⟩

theorem residue_ne (x : D.localRing w) :
    D.residue w x ≠ 0 ↔ x ≠ 0 ∧ D.ord w x = 0 := by
  rw [← isUnit_iff_ne_zero, isUnit_map_iff, D.isUnit_iff]

theorem finite_support (x) : {w | D.ord w x ≠ 0}.Finite := by
  obtain ⟨n, y, hy⟩ := D.down q x
  refine (principal k y).support.finite_toSet.subset fun w hw =>
    Finsupp.mem_support_iff.mpr fun h => hw ?_
  have he := D.ord_down w hy
  change w.ord y = 0 at h
  rw [h, Int.cast_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast (q_pow_pos (k := k) n).ne')

theorem sum_ord (x) (S : Finset D.Places) (h : ∀ w ∉ S, D.ord w x = 0) :
    ∑ w ∈ S, D.ord w x = 0 := by
  obtain ⟨n, y, hy⟩ := D.down q x
  have he : ∑ w ∈ S, w.ord y = 0 :=
    ((principal k y).sum_of_support_subset (by
      intro w hw
      by_contra hn
      apply Finsupp.mem_support_iff.mp hw
      simpa [h w hn] using (D.ord_down w hy).symm)
      (fun _ x => x) (fun _ _ => rfl)).symm.trans (deg_principal _)
  apply mul_left_cancel₀ (show ((q ^ n : ℕ) : ℚ) ≠ 0 by exact_mod_cast (q_pow_pos (k := k) n).ne')
  rw [Finset.mul_sum]
  simp_rw [D.ord_down _ hy]
  simp [← Int.cast_sum, he]

private theorem pow_place (v : Place k D.Generic) {n : ℕ} (hn : 0 < n) (x : D.Generic) :
    x ^ n ∈ v.ring ↔ x ∈ v.ring := by
  refine ⟨fun hx => ?_, fun hx => pow_mem hx _⟩
  obtain h | h := v.valuation x
  · exact h
  obtain rfl | hne := eq_or_ne x 0
  · exact zero_mem _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa [pow_succ', mul_assoc, hne] using mul_mem hx (pow_mem h m)

def ordinaryPlace (v : Place k D.Generic) : D.Places where
  ring := v.ring.comap D.incl
  valuation x := by simpa using v.valuation (D.incl x)
  proper h := v.proper (top_unique (by
    intro x _
    obtain ⟨n, y, hy⟩ := D.down q x
    rw [← D.pow_place v (q_pow_pos (k := k) n), ← hy]
    exact show y ∈ v.ring.comap D.incl from h.symm ▸ trivial))

@[simp] theorem ordinary_perfect : D.ordinaryPlace (D.perfectPlace w) = w := by
  ext
  exact D.incl_mem_localRing w

@[simp] theorem perfect_ordinary (v : Place k D.Generic) :
    D.perfectPlace (D.ordinaryPlace v) = v := by
  ext x
  obtain ⟨n, y, hy⟩ := D.down q x
  rw [← D.pow_place _ (q_pow_pos (k := k) n), ← D.pow_place v (q_pow_pos (k := k) n), ← hy]
  exact D.incl_mem_localRing _

theorem constant (h : ∀ w, x ∈ D.localRing w) : ∃ a : k, algebraMap k _ a = x := by
  apply CFF.const_of_regular
  intro v
  rw [← D.perfect_ordinary v]
  exact h _

theorem regular_cofinite (x : D.Generic) : ∀ᶠ w in cofinite, x ∈ D.localRing w := by
  refine (D.finite_support x).subset fun w hw e => hw ?_
  simp [D.mem_localRing, e]

theorem reg_mono : Monotone D.reg :=
  fun _ _ h _ hx => D.mem_reg.mpr fun _ hv => D.mem_reg.mp hx _ fun he => hv (h he)

end OAI.AlgebraicGeometry.Langlands.CFF.FunctionField
