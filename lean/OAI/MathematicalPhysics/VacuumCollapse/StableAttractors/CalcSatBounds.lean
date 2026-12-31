module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatTactic

/-!
# Saturation for power bounds

Saturation applications for power bounds: uniformity, overspill, boosting.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
public section
open scoped Sat.Tactic

namespace Scale

variable {K : Scale} {E : ℋ (Type*)} [∀ [Cur], Norm E] {x : ℋ E}

private theorem negl_nat : K.Negl x ↔ ∀ n : ℕ, K.Bd (-(n : ℝ)) x := by
  refine ⟨fun hx n => hx _, fun hx b => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (-b)
  exact (hx n).mono (neg_le.mp hn.le)

private theorem modt_nat : K.Modt x ↔ ∃ n : ℕ, Ev (‖x‖ ≤ K.val ^ (n : ℝ)) := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨n, hn⟩ := exists_nat_gt b
    exact ⟨n, hb _ hn⟩
  · exact fun ⟨_, hn⟩ => (Bd.of_le hn).modt

end Scale

/-! ### Rules for the `sati` tactic

Use that bounds can be tested with countably many exponents.
Scales may themselves vary with the input sequence.
-/

namespace Sat
variable {X : ℋ (Type*)} {E : (ℋ X) → ℋ (Type*)}
  [∀ x : ℋ X, ∀ [Cur], Norm (E x)] {f : ∀ x : ℋ X, ℋ (E x)} {g : (ℋ X) → ℋ ℝ}
  {K : (ℋ X) → Scale} {b : ℝ}

@[sat_rule]
theorem bd (h : ∀ q : {q : ℚ // b < q},
    Sat fun x : ℋ X => Ev (‖f x‖ ≤ (K x).val ^ (q.val : ℝ))) :
    Sat fun x : ℋ X => (K x).Bd b (f x) := by
  refine (all h).iff fun x => ⟨fun hx c hc => ?_, fun hx q => hx _ q.property⟩
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hc
  evt [hx ⟨q, hq⟩] with hx
  exact hx.trans (Real.rpow_le_rpow_of_exponent_le (K x).one_lt.le hq'.le)

@[sat_rule]
theorem lo (h : ∀ q : {q : ℚ // (q : ℝ) < b},
    Sat fun x : ℋ X => Ev ((K x).val ^ (q.val : ℝ) ≤ ‖f x‖)) :
    Sat fun x : ℋ X => (K x).Lo b (f x) := by
  refine (all h).iff fun x => ⟨fun hx c hc => ?_, fun hx q => hx _ q.property⟩
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hc
  evt [hx ⟨q, hq'⟩] with hx
  exact (Real.rpow_le_rpow_of_exponent_le (K x).one_lt.le hq.le).trans hx

@[sat_rule]
theorem dom (h : ∀ q : {q : ℚ // (0 : ℝ) < q},
    Sat fun x : ℋ X => Ev (‖f x‖ ≤ (K x).val ^ (q.val : ℝ) * |g x|)) :
    Sat fun x : ℋ X => (K x).g.Dom (f x) (g x) := by
  refine (all h).iff fun x => ⟨fun hx c hc => ?_, fun hx q => hx _ q.property⟩
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hc
  evt [hx ⟨q, hq⟩] with hx
  exact hx.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (K x).one_lt.le hq'.le) (abs_nonneg _))

-- Same rule to also match on the constructor (matching doesn't unfold `Scale.g`).

@[sat_rule]
theorem dom' (h : ∀ q : {q : ℚ // (0 : ℝ) < q},
    Sat fun x : ℋ X => Ev (‖f x‖ ≤ (K x).val ^ (q.val : ℝ) * |g x|)) :
    Sat fun x : ℋ X => (Gauge.byScale (K x)).Dom (f x) (g x) :=
  dom (K := K) (f := f) (g := g) h

@[sat_rule]
theorem negl (h : ∀ n : ℕ, Sat fun x : ℋ X => (K x).Bd (-(n : ℝ)) (f x)) :
    Sat fun x : ℋ X => (K x).Negl (f x) :=
  (all h).iff fun _ => Scale.negl_nat.symm

@[sat_rule]
theorem not_modt (h : ∀ n : ℕ,
    Sat fun x : ℋ X => ¬ Ev (‖f x‖ ≤ (K x).val ^ (n : ℝ))) :
    Sat fun x : ℋ X => ¬ (K x).Modt (f x) :=
  (all h).iff fun _ => by rw [Scale.modt_nat, not_exists]

@[sat_rule]
theorem not_ordinary (h : ∀ n : ℕ,
    Sat fun x : ℋ X => ¬ Ev (‖f x‖ ≤ n * |g x|)) :
    Sat fun x : ℋ X => ¬ ordinary.Dom (f x) (g x) := by
  refine (all h).iff fun x => ?_
  constructor
  · rintro hx ⟨c, hc⟩
    obtain ⟨n, hn⟩ := exists_nat_gt c
    apply hx n
    evt [hc]
    exact hc.trans (mul_le_mul_of_nonneg_right hn.le (abs_nonneg _))
  · exact fun hx n hn => hx ⟨_, hn⟩

end Sat

/-! ### Uniformity and overspill -/

namespace Scale

variable {K L : Scale} {X E : ℋ (Type*)} [∀ [Cur], Norm E]
  {P : (ℋ X) → Prop} {f : ℋ (X → E)}

/-- Pointwise moderateness of an internal function on a Sat locus has a
uniform bound. -/
theorem Modt.uniform (hp : Sat P) (h : ∀ x : ℋ X, P x → K.Modt (f x)) :
    ∃ b : ℝ, ∀ x : ℋ X, P x → Ev (‖f x‖ ≤ K.val ^ b) := by
  have : ∃ n : ℕ, ∀ x : ℋ X, P x → Ev (‖f x‖ ≤ K.val ^ (n : ℝ)) := by
    apply hp.uniform (Q := fun n x => Ev (‖f x‖ ≤ K.val ^ (n : ℝ)))
    · intro n
      sati
    · rintro x i j hij h
      evt [h]
      exact h.trans (Real.rpow_le_rpow_of_exponent_le K.one_lt.le (Nat.cast_le.mpr hij))
    · exact fun x hx => modt_nat.mp (h x hx)
  obtain ⟨n, hn⟩ := this
  exact ⟨n, hn⟩

/-- If a co-Sat predicate holds where an internal observable is negligible,
then it already holds where the observable satisfies some power bound. -/
theorem Negl.overspill (hp : Sat fun x : ℋ X => ¬ P x)
    (h : ∀ x : ℋ X, K.Negl (f x) → P x) :
    ∃ b : ℝ, ∀ x : ℋ X, K.Bd b (f x) → P x := by
  let Q (n : ℕ) (x : ℋ X) := K.Bd (-(n : ℝ)) (f x)
  have H (x : ℋ X) (hx : ¬ P x) : ¬ ∀ n, Q n x :=
    fun hq => hx (h x (negl_nat.mpr hq))
  obtain ⟨n, hn⟩ := hp.finite_stage (Q := Q) (by intro; unfold Q; sati) H
  exact ⟨-(n : ℝ), fun x hx => of_not_not fun hp =>
    hn x hp fun i hi => hx.mono (neg_le_neg (Nat.cast_le.mpr hi))⟩

variable {x : ℋ E}

/-! ### Boosting to a bigger scale

Call L "bigger" than K when `L.Bd 0 K.val`. This says K is subpower in L;
equivalently, L isn't K-moderate (`bigger_iff`).
-/

/-- Scale enlarged by taking max with any sequence. -/
@[expose] noncomputable def enlarge (K : Scale) (z : ℋ ℝ) : Scale where
  val := max K.val z
  one_lt := K.one_lt.trans_le (le_max_left ..)
  large c := (K.large c).mono fun h => h.trans (le_max_left ..)

/-- K-moderates are subpower at a bigger scale. -/
theorem Modt.boost (hx : K.Modt x) (h : L.Bd 0 K.val) : L.Bd 0 x := by
  obtain ⟨n, hn⟩ := modt_nat.mp hx
  have hp := h.pow n
  rw [zero_mul] at hp
  apply hp.mono_left
  evt [hn] with h
  rw [Real.rpow_natCast] at h
  exact h.trans (le_abs_self _)

-- At scale L, x decays faster than all inverse powers of K.

private theorem transfer {b : ℝ} (h : L.Bd b K.val)
    (hx : ∀ n : ℕ, ∃ a < -(b*n), L.Bd a x) : K.Negl x := by
  refine negl_nat.mpr fun n => ?_
  obtain ⟨_, ha, hx⟩ := hx n
  have hk := K.val_mag.lo.pow n
  rw [one_mul] at hk
  have hl := (h.pow n).inv hk.ne_zero
  exact hk.inv.mono_left ((hx.ev_lt hl ha).mono fun h => h.le)

/-- Decay at a bigger scale implies negligibility. -/
theorem Negl.of_boost (h : L.Bd 0 K.val) {a : ℝ} (hx : L.Bd a x) (ha : a < 0) :
    K.Negl x := by
  refine transfer h fun n => ⟨a, ?_, hx⟩
  rwa [zero_mul, neg_zero]

theorem Negl.change_scale (hx : K.Negl x) (h : K.Modt L.val) : L.Negl x := by
  obtain ⟨b, hb⟩ := h
  refine transfer hb fun n => ?_
  obtain ⟨a, ha⟩ := exists_lt (-(b*n))
  exact ⟨a, ha, hx a⟩

theorem bigger_iff : L.Bd 0 K.val ↔ ¬ K.Modt L.val := by
  constructor
  · exact fun h hm => not_le.mpr zero_lt_one (L.val_mag.lo.le (hm.boost h))
  · intro hm ε hε
    have : ¬ Ev (‖L.val‖ ≤ K.val ^ ε⁻¹) := fun h => hm (Bd.of_le h).modt
    evt [Ev.not_iff.mpr this] with h
    rw [Real.norm_of_nonneg L.pos.le] at h
    rw [Real.norm_of_nonneg K.pos.le]
    exact (Real.rpow_inv_le_iff_of_pos K.pos.le L.pos.le hε).mp (lt_of_not_ge h).le

/-- A Sat test holding for all polynomially bounded enlarged scales will also
hold at some bigger scale. Sat in the enlarged scale means Sat as a function
of `z`. -/
theorem exists_bigger (K : Scale) (P : Scale → Prop)
    (hp : Sat fun z : ℋ ℝ => P (K.enlarge z))
    (h : ∀ z : ℋ ℝ, K.Modt (K.enlarge z).val → P (K.enlarge z)) :
    ∃ L : Scale, L.Bd 0 K.val ∧ P L := by
  by_contra hn
  have hm (z : ℋ ℝ) (hz : P (K.enlarge z)) : K.Modt (K.enlarge z).val :=
    of_not_not fun hm => hn ⟨_, bigger_iff.mpr hm, hz⟩
  obtain ⟨b, hb⟩ := Modt.uniform (f := fun z => max K.val z) hp hm
  obtain ⟨c, hc⟩ := exists_gt (max 1 b)
  let z : ℋ ℝ := K.val ^ c
  have hz : K.Mag c (K.enlarge z).val := by
    refine (K.pow_mag c).congr ?_
    evt []
    exact (max_eq_right ((Real.rpow_one _).ge.trans
      (Real.rpow_le_rpow_of_exponent_le K.one_lt.le ((le_max_left ..).trans hc.le)))).symm
  have := hz.lo.le (Bd.of_le (hb z (h z hz.bd.modt)))
  exact hc.not_ge (this.trans (le_max_right ..))

/-- To test moderateness at bigger scales one can equivalently restrict to
a Sat family that contains the polynomially bounded enlarged scales. -/
theorem modt_of_boost (P : Scale → Prop)
    (hp : Sat fun z : ℋ ℝ => P (K.enlarge z))
    (h : ∀ z : ℋ ℝ, K.Modt (K.enlarge z).val → P (K.enlarge z))
    (hb : ∀ L : Scale, L.Bd 0 K.val → P L → L.Bd 0 x) :
    K.Modt x := by
  by_contra hn
  let Q (L : Scale) := P L ∧ Ev (¬ ‖x‖ ≤ ‖L.val‖)
  have hs : Sat fun z : ℋ ℝ => Q (K.enlarge z) := by
    unfold Q
    sati
  have hq : ∀ z : ℋ ℝ, K.Modt (K.enlarge z).val → Q (K.enlarge z) := by
    intro z hz
    refine ⟨h z hz, Ev.not_iff.mpr fun h => ?_⟩
    obtain ⟨_, hz⟩ := hz
    exact hn (hz.mono_left h).modt
  obtain ⟨L, hL, hp, hLx⟩ := K.exists_bigger Q hs hq
  have hx := (hb L hL hp).ev_lt L.val_mag.lo zero_lt_one
  exact Ev.not_iff.mp hLx (hx.mono fun h => h.le)

/-- Test moderateness by boosting. -/
theorem modt_iff : K.Modt x ↔ ∀ L : Scale, L.Bd 0 K.val → L.Bd 0 x :=
  ⟨fun hx _ h => hx.boost h, fun h =>
    modt_of_boost (fun _ => True) (Sat.const _) (fun _ _ => trivial) (fun L hL _ => h L hL)⟩

/-- Keep countably many negligible sequences negligible at a bigger scale. -/
theorem exists_bigger_negl (K : Scale) {ι : Type*} [Countable ι] (x : ι → ℋ E)
    (hx : ∀ i, K.Negl (x i)) :
    ∃ L : Scale, L.Bd 0 K.val ∧ ∀ i, L.Negl (x i) := by
  apply K.exists_bigger (fun L => ∀ i, L.Negl (x i)) (by sati)
  exact fun z hz i => (hx i).change_scale hz

end Scale

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
