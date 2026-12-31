module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayout
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCarrierDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRecipe
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Placement -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

-- internal

/-! # Installed carrier set

Depends on final tuned geometry, in particular downstream of the layout
builders. Not importable in defining those geometries or builders.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Far

/-- Word cutoff, an infinite hypernatural chosen sufficiently slowly
after optics, placements and tuning. -/
def Nword [Epoch] : ℋ ℕ := /-impl-/ Placement.cutoff

/-- Little-oh of word cutoff. -/
@[expose] def tightWord [Epoch] (n : ℋ ℕ) : Prop := ∀ C : ℕ, Ev (C * n ≤ Nword)

namespace CarrierData

def charges [Epoch] : ℋ (Finset Charge) := /-impl-/
  Charge.bank board book Nword
def phase [Epoch] : ℋ (Charge → X 4 → ℝ) := /-impl-/
  Placement.phase
def radius [Epoch] : ℋ (Charge → X 4 → ℝ) := /-impl-/
  Placement.radius
def mask [Epoch] : ℋ (Charge → X 4 → ℝ) := /-impl-/
  Placement.mask

end CarrierData

/-- Installed carrier set for Far.1.
Phase near core read from tuned ducts; radius = distance to core
in width units; mask a wider cutoff. Periodic copies included. -/
@[expose] def carrier [Epoch] : ℋ (Carrier Charge) where
  charges := CarrierData.charges
  lf := .lf
  flip := Charge.flip
  phase := CarrierData.phase
  radius := CarrierData.radius
  complexity q := q.length / (Nword : ℝ)
  mask := CarrierData.mask

theorem tone_lo {n : ℋ ℤ} (h : Ev (n ≠ 0)) : K.Lo 0 (n : ℋ ℝ) := /-impl-/ by
  refine (K.const_mag (one_ne_zero (α := ℝ))).lo.mono_left ?_
  evt [h]
  simpa using (Int.cast_le (R := ℝ)).mpr (show (1 : ℤ) ≤ |n| from abs_pos.mpr h)

variable [Epoch]

theorem mem_charges [Cur] {q : Charge} :
    q ∈ carrier.charges ↔ q.Valid board book ∧ q.length ≤ Nword := /-impl-/
  Charge.mem_bank

theorem Nword_infinite (n : ℕ) : Ev (n ≤ Nword) := /-impl-/
  Placement.cutoff_infinite n

theorem Nword_bd : K.Bd 0 (Nat.cast (R := ℝ) Nword) := /-impl-/
  Placement.cutoff_good.small

theorem tone_bd {n : ℋ ℤ} (h : Ev (n.natAbs ≤ Nword)) : K.Bd 0 (n : ℋ ℝ) := /-impl-/ by
  refine Nword_bd.mono_left ?_
  evt [h]
  simpa using (Nat.cast_le (α := ℝ)).mpr h

variable {n m : ℋ ℕ}

theorem tightWord_const (a : ℕ) : tightWord a :=
  fun _ => Nword_infinite _

theorem tightWord.smaller (h : tightWord n) (hm : Ev (m ≤ n)) : tightWord m := by
  intro C
  evt [h C, hm] with hn hm
  exact (Nat.mul_le_mul_left C hm).trans hn

theorem tightWord.const_mul (h : tightWord n) (a : ℕ) : tightWord (a * n) := by
  intro C
  evt [h (C * a)] with hn
  rwa [← Nat.mul_assoc]

theorem tightWord.add (h : tightWord n) (hm : tightWord m) : tightWord (n + m) := by
  intro C
  evt [h (2 * C), hm (2 * C)] with hn hm
  rw [Nat.mul_add]
  rw [Nat.mul_assoc] at hn hm
  omega

theorem tightWord.le (h : tightWord n) : Ev (n ≤ Nword) := by
  evt [h 1] with hn
  simpa using hn

theorem tight_iff (q : ℋ Charge) :
    (∀ ε : ℝ, 0 < ε → Ev (|carrier.complexity q| ≤ ε)) ↔ tightWord q.length := /-impl-/ by
  constructor
  · intro h C
    evt [h (1 / (C + 1)) (by positivity), Nword_infinite 1] with h hpos
    have hp : 0 < (Nword : ℝ) := by exact_mod_cast hpos
    have hle := le_trans (le_abs_self _) h
    change q.length / (Nword : ℝ) ≤ _ at hle
    rw [div_le_div_iff₀ hp (by positivity), one_mul, mul_comm] at hle
    have : (C : ℝ) * q.length ≤ Nword :=
      (mul_le_mul_of_nonneg_right (by simp) (by positivity)).trans hle
    exact_mod_cast this
  · intro h ε hε
    obtain ⟨C, hC⟩ := exists_nat_gt (1 / ε)
    have hc := lt_trans (by positivity) hC
    evt [h C, Nword_infinite 1] with h hpos
    have hp : 0 < (Nword : ℝ) := by exact_mod_cast hpos
    change |q.length / (Nword : ℝ)| ≤ _
    rw [abs_of_nonneg (by positivity)]
    apply le_trans (b := 1 / (C : ℝ))
    · rw [div_le_div_iff₀ hp hc, one_mul, mul_comm]
      exact_mod_cast h
    rw [div_le_iff₀ hc, mul_comm]
    exact ((div_lt_iff₀ hε).mp hC).le

theorem allowed_iff {q : ℋ Charge} {x : ℋ (X 4)} :
    K.Allowed carrier q x ↔
      Ev (q.Valid board book) ∧ tightWord q.length ∧ K.Bd 0 (carrier.radius q x) := by
  constructor
  · intro h
    refine ⟨?_, (tight_iff q).mp h.tight, h.radius⟩
    evt [h.mem] with hq
    exact (mem_charges.mp hq).1
  · rintro ⟨hv, ht, hr⟩
    refine ⟨?_, hr, (tight_iff q).mpr ht⟩
    evt [hv, ht.le] with hv hl
    exact mem_charges.mpr ⟨hv, hl⟩

open Placement -- internal

/-- Width-scale stability of allowance, directly from distance to core. -/
theorem allowed_ball {q : ℋ Charge} {x y : ℋ (X 4)} (h : K.Allowed carrier q x)
    (d : K.Bd (-a) (y - x)) : K.Allowed carrier q y := /-impl-/ by
  have b := (K.pow_mag a).bd.mul d.norm
  rw [add_neg_cancel] at b
  refine ⟨h.mem, (h.radius.add b).mono_left ?_, h.tight⟩
  evt []
  change ‖H.val * Metric.infDist y (zone q)‖ ≤
    ‖H.val * Metric.infDist x (zone q) + H.val * ‖y - x‖‖
  rw [Real.norm_of_nonneg (mul_nonneg H.pos.le Metric.infDist_nonneg)]
  refine le_trans ?_ (le_abs_self _)
  rw [← mul_add, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left Metric.infDist_le_infDist_add_dist H.pos.le

variable [Cur]

theorem carrier_phase_lf : carrier.phase .lf = 0 := /-impl-/ by
  change phase .lf = _
  funext
  simp [phase, raw]

theorem carrier_phase_flip (q : Charge) : carrier.phase q.flip = -carrier.phase q := /-impl-/ by
  funext x
  have core_eq : core q.flip = core q := by cases q <;> rfl
  have raw_eq (i) : raw q.flip i x = -raw q i x := by
    cases q <;> simp [Charge.flip, raw, form, eval_neg]
  change phase q.flip x = -phase q x
  simp only [phase, raw_eq, core_eq, mul_neg, tsum_neg]

theorem carrier_mask_flip (q : Charge) : carrier.mask q.flip = carrier.mask q := /-impl-/ by
  cases q <;> rfl

theorem carrier_radius_flip (q : Charge) : carrier.radius q.flip = carrier.radius q := /-impl-/ by
  cases q <;> rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
