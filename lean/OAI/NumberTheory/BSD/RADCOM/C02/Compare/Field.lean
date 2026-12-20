module
public import OAI.NumberTheory.RankCircuits.Place.PadicAbsoluteValue
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Query
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Place
public import OAI.NumberTheory.BSD.RADCOM.C02.Charge.Paid
import OAI.NumberTheory.HeckeWeil.T.Basic.Norm

/-!
# Pricing world for a measured place

The registers, gates, sites of row tensors etc. don't depend on choice
of local sample. Here is the coefficient field, pricing tariff schedule
and base ultrafilter.

Also the inclusion of matrix generators on the left of comparisons.
-/

@[expose] public noncomputable section

open Filter Topology OAI.NumberTheory.RankCircuits

namespace OAI.NumberTheory.BSD.RADCOM.CT
open OAI.NumberTheory.HeckeWeil.T Stamp

lemma eventually_ui {P : Coord → Prop} :
    (∀ᶠ i in ui, P i) ↔ ∀ᶠ n in Tape.U, ∀ᶠ t in ut, ∀ᶠ k in uk, P ⟨⟨n,t⟩,k⟩ :=
  Iff.rfl

/-- Price unit at given scale and tape level. -/
abbrev roomUnit (M : Tape.WeightPlan) (i n : ℕ) : ℝ := unit M (rate i) n

lemma roomUnit_pos (M : Tape.WeightPlan) (i n : ℕ) :
    0 < roomUnit M i n :=
  unit_pos M (rate_pos i) n

abbrev tariff (p : Nat.Primes) (M : Tape.WeightPlan) (i n : ℕ) (t : ℕ+) : Tariff (Cp p) where
  abv := cpAbsoluteValue p
  arch := False
  ultra := fun _ => IsUltrametricDist.norm_add_le_max
  lam := 1 / (t : ℝ) / roomUnit M i n
  pos := div_pos (by positivity) (roomUnit_pos M i n)

lemma tariff_scalar {p : Nat.Primes} (M : Tape.WeightPlan) (i n : ℕ) (t : ℕ+) (x : Cp p)
    (hx : x ≠ 0) :
    (tariff p M i n t).scalar x =
      ↑(Real.log ‖x‖ / ((t : ℝ) * roomUnit M i n)) := by
  rw [Tariff.scalar_of_ne _ hx]
  congr 1
  change (1 / (t : ℝ) / roomUnit M i n) * Real.log ‖x‖ = _
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma tariff_scalar_small {p : Nat.Primes} (M : Tape.WeightPlan) (i : ℕ)
    (x : Cp p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in ui.toFilter, (tariff p M i j.n j.t).scalar x ≤ ↑ε := by
  by_cases hx : x = 0
  · exact Eventually.of_forall fun j =>
      le_trans (le_of_eq (Tariff.scalar_eq_bot _ |>.mpr hx)) bot_le
  refine eventually_ui.mpr (Eventually.of_forall fun n => ?_)
  have h : Tendsto (fun t : ℕ+ => Real.log ‖x‖ / ((t : ℝ) * roomUnit M i n))
      ut (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_t.mono_left ut_le).atTop_mul_const (roomUnit_pos M i n))
  filter_upwards [h.eventually (ge_mem_nhds hε)] with t ht
  refine Eventually.of_forall fun k => ?_
  rw [tariff_scalar _ _ _ _ _ hx]
  exact WithBot.coe_le_coe.mpr ht

abbrev setup (p : Nat.Primes) (M : Tape.WeightPlan) (i : ℕ) : Setup (Cp p) Coord where
  u := ui
  C j := tariff p M i j.n j.t
  na _ := id
  rat x _ := tariff_scalar_small M i (x : Cp p)

/-- The concert and its individual bells share the coefficient field and setup. -/
abbrev primeWorld (p : Nat.Primes) (M : Tape.WeightPlan) (i : ℕ) : World Coord where
  K := Cp p
  setup := setup p M i

abbrev world (F : NF) (M : Tape.WeightPlan) (A : Finset Nat.Primes)
    (i : ℕ) (v : Tape.Local F A) : World Coord :=
  primeWorld v.val.1 M i

theorem world_cost (F : NF) (M : Tape.WeightPlan) (A : Finset Nat.Primes)
    (i : ℕ) (v : Tape.Local F A) (c : Coord) (x : F) (hx : x ≠ 0) :
    ((world F M A i v).setup.C c).scalar (v.val.2 x) =
      ↑(Real.log ‖v.val.2 x‖ / ((c.t : ℝ) * roomUnit M i c.n)) :=
  tariff_scalar _ _ _ _ _ ((map_ne_zero _).mpr hx)

def Grammar.TakesPaid {F M A} (G : Grammar (world F M A)) : Prop :=
  ∀ R f (x : Spin R F), x.Paid M f → G.OK R f (fun _ v => x.act v.val.2)

end OAI.NumberTheory.BSD.RADCOM.CT
