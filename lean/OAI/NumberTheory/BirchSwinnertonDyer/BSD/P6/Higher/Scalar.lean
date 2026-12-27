module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Journey
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Range
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Wave
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Small

/-!
# Weight-to-scalar journey
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Plate.ExtQ Plate.Rzn TensorProduct Filter Module
open scoped Topology

open Weight (wt Fr)

namespace Scalar

def Graded (f : GalAbs ℚ → ℂ) (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ fr in Fr.filter, Wave (fun z => |wt fr.q z - n| ≤ ε) (fun k => f (fr.g ^ k))

inductive Gate (c : ℂ) : (GalAbs ℚ → ℂ) → ℂ → Prop where
  | basis {f : GalAbs ℚ → ℂ} {n : ℕ} (h : Graded f n) : Gate c f (c^n * f 1)
  | add {f g x y} (h : Gate c f x) (k : Gate c g y) : Gate c (f+g) (x+y)

variable {c x y : ℂ} {f g : GalAbs ℚ → ℂ} {m n : ℕ}

theorem Graded.mul (h : Graded f m) (k : Graded g n) : Graded (f*g) (m+n) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with _ h k
  apply h.mul k
  intro z w hz hw h k
  rw [Weight.wt_mul _ hz hw, Nat.cast_add]
  rw [abs_le] at h k ⊢
  constructor <;> linarith

theorem Gate.mul (h : Gate c f x) (k : Gate c g y) : Gate c (f*g) (x*y) := by
  induction h with
  | add _ _ h k => simpa only [add_mul] using h.add k
  | basis h =>
    induction k with
    | add _ _ h k => simpa only [mul_add] using h.add k
    | basis k => rw [mul_mul_mul_comm, ← pow_add]; exact .basis (h.mul k)

private theorem read (h : Gate c f x) :
    ∀ᶠ fr in Fr.filter, listen (fun z => c ^ (round (wt fr.q z)).toNat)
      (fun k => f (fr.g ^ k)) = x := by
  induction h with
  | add _ _ h k =>
    filter_upwards [h, k] with _ h k
    simp only [Pi.add_apply, listen_add, h, k]
  | @basis f n h =>
    filter_upwards [h (1/4) (by norm_num)] with fr hf
    rw [← pow_zero fr.g]
    apply hf.listen_eq
    intro z _ hz
    have e : round (wt fr.q z) = n := by
      rw [round_eq_iff]
      rw [abs_le] at hz
      constructor <;> push_cast <;> linarith
    rw [e, Int.toNat_natCast]

private theorem const (x : ℂ) : Graded (fun _ => x) 0 := fun _ h =>
  Eventually.of_forall fun _ => .const _ (by simp [h.le])

end Scalar

open Scalar

def scalar (c : ℂ) : Journey where
  gate := Gate c
  constant x := by simpa using Gate.basis (const x) (c := c)
  add := Gate.add
  mul := Gate.mul
  vanish h k := by
    obtain ⟨_, e, zero⟩ := ((read h).and (eventual_powers k)).exists
    rw [← e, show (fun _ => _) = (0 : ℕ → ℂ) from funext zero, map_zero]

/-- The moments journey has scalar values on *all* matrix coefficients of
a weight-one representation: in particular all polynomials over ℂ on the matrix
vanishing locally vanish at the scalar matrix. -/
theorem scalar_gate (c : ℂ)
    {V : Type} [AddCommGroup V] [Module ℚ V] {X : Rzn V}
    (hw : RangeWt X 1 1) (e : Dual ℂ (ℂ ⊗[ℚ] V)) (v) :
    (scalar c).gate (fun g => e (X.rhoC g v)) (c * e v) := by
  have := X.finite
  obtain ⟨G, h⟩ := (rhoC_localRep X).exists_repOn
  have s : Graded (fun g => e (X.rhoC g v)) 1 := by
    intro ε hε
    filter_upwards [hw ε hε, Fr.tendsto_g G.mem_nhds_one] with fr hf hg
    simp only [h.pow hg]
    exact (wave_pow (h.injective hg) e v).mono fun z _ hz => by
      obtain ⟨_, _⟩ := hf z hz
      rw [abs_le]
      constructor <;> push_cast <;> linarith
  change Gate c _ _
  simpa using Gate.basis (c := c) s

theorem scalar_travel (c : ℂ)
    {V : Type} [AddCommGroup V] [Module ℚ V] {X : Rzn V}
    (hw : RangeWt X 1 1) (hx : X.Eligible) {z} (p : X.Period z) :
    (scalar c).Travel z (c * z) := by
  obtain ⟨e, v, hv, rfl⟩ := p
  exact Journey.travel (see hx e hv) (scalar_gate c hw _ _)

open Polynomial in
theorem scalar_transcendental {K : IntermediateField ℚ ℂ} {z : ℂ} {n : ℕ}
    (hn : 0 < n) (hz : z ≠ 0)
    (h : ∀ c : ℂ, c ≠ 0 → K ≤ (scalar c).stationary ∧
      (scalar c).Travel z (c^n * z)) :
    Transcendental K z := by
  rintro ⟨p, ne, hp⟩
  apply ne
  apply eq_zero_of_infinite_isRoot
  refine (Set.finite_singleton (0 : K)).infinite_compl.mono ?_
  intro x (hx : x ≠ 0)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K ℂ x / z) hn
  obtain ⟨k, t⟩ := h c (fun e => (div_ne_zero (by simpa) hz)
    (hc.symm.trans (by rw [e, zero_pow hn.ne'])))
  have u (q : Polynomial K) :
      (scalar c).Travel (aeval z q) (aeval (c^n * z) q) := by
    induction q using Polynomial.induction_on' with
    | add _ _ a b => rw [map_add, map_add]; exact a.add b
    | monomial d a =>
      simp only [aeval_monomial]
      exact (Journey.stationary_travel (k a.prop)).mul (t.pow d)
  have := u p
  rw [hp, hc, div_mul_cancel₀ _ hz, aeval_def, eval₂_at_apply] at this
  exact (map_eq_zero _).mp this.vanish

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
