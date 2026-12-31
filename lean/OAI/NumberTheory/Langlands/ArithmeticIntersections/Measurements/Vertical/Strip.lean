module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Price
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Wedge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Supply
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas

/-!
# The center calculation: from blocks to full price difference

The key property is `Factors`: the quote at a fixed step, capped powers,
prices like a residue wire plus a scalar block model.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Strip

open Oscillator Literal Bose _root_.MeasureTheory Filter Topology
open scoped NNRat

@[expose] public section

variable {p : ℕ} [Fact p.Prime] {N : Type}
variable (c : LocalScene p N) (a : Apt N) (o : Var) (r : Port) (t d : ℝ)

abbrev vertical (t d : ℝ) : AffineEnd Plane := (⟨0,t⟩, d)
abbrev row := vertical r.row r.bRow
abbrev power (_ : Unit) := vertical r.power r.bPower

abbrev block (q : ℚ≥0) (n k : ℕ) : EReal :=
  Scalar.model c.ordinary a.site (q:ℝ)⁻¹ (row r) (power r) (vertical t d) 0 n k

abbrev offer (q : ℚ≥0) : Offer c.s p N Unit :=
  .step c.frame (0,t) (fun _ => .X o) d q

abbrev quote (q : ℚ≥0) (k : ℕ) : Probe c.D.data Unit :=
  c.frame.quote c.reader (.single o r 0) ((offer c o t d q).powers k)

def Factors : Prop :=
  ∀ q : ℚ≥0, 0 < q → ∃ P : Probe c.D.data Unit, ∀ k,
    quote c o r t d q k = ⨆ n, P.shift (block c a r t d q n k)

end

variable {p : ℕ} [Fact p.Prime] {N : Type} {c : LocalScene p N} {a : Apt N}
variable {o : Var} {r : Port} {t d : ℝ}

private abbrev excess (r : Port) (t d : ℝ) (z : Plane) :=
  max (t * z.im + d - max (r.row * z.im + r.bRow) (r.power * z.im + r.bPower)) 0

private lemma integrable (ht : r.Active t) (hd : d < r.bRow) :
    Integrable (excess r t d) (Λ Plane) := by
  let g (z : Plane) := max (r.row * z.im + r.bRow) (r.power * z.im + r.bPower) - t * z.im
  have eq : excess r t d = fun z => max (d - g z) 0 := by
    funext z
    dsimp [excess, g]
    congr 1
    ring
  rw [eq]
  refine integrable_excess (by unfold g; fun_prop) ?_ ⟨min r.bRow r.bPower, ?_⟩
  · simpa [g] using hd.trans_le (le_max_left _ _)
  intro z
  dsimp only [g]
  rw [le_sub_iff_add_le, le_max_iff]
  rcases le_total 0 z.im with h|h
  · rcases lt_max_iff.mp ht.2 with e|e
    · left; linarith [mul_le_mul_of_nonneg_right e.le h, min_le_left r.bRow r.bPower]
    · right; linarith [mul_le_mul_of_nonneg_right e.le h, min_le_right r.bRow r.bPower]
  · rcases min_lt_iff.mp ht.1 with e|e
    · left; linarith [mul_le_mul_of_nonpos_right e.le h, min_le_left r.bRow r.bPower]
    · right; linarith [mul_le_mul_of_nonpos_right e.le h, min_le_right r.bRow r.bPower]

private lemma sup_increment [NuAPI] (ht : r.Active t) (hd : d < r.bRow) :
    (⨆ n : ℕ, (incrementPrice (fine n : ℝ)⁻¹ (row r) (power r) (vertical t d) : EReal)) =
      ↑(centerIncrement r t d) := by
  have eq (b) : incrementPrice b (row r) (power r) (vertical t d) =
      ∫ z, excess r t d z ∂(nu Plane b) := by
    have af (s v) (z : Plane) : aff (vertical s v) z = s * z.im + v := by
      simp [aff, Complex.inner, mul_comm]
    unfold incrementPrice
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only [excess]
    rw [af]; congr 2
    exact eq_of_forall_ge_iff fun x => by simp [Scalar.peak_le_iff, row, power, af]
  simp only [eq]
  have hi := integrable ht hd
  have law := NuAPI.law Plane
  apply le_antisymm
  · refine iSup_le fun _ => EReal.coe_le_coe_iff.mpr ?_
    exact integral_mono_measure (law.le _) (.of_forall fun _ => le_max_right ..) hi
  · have tend : Tendsto (fun n => (fine n : ℝ)⁻¹) atTop atTop := by
      simp [fine]
      exact tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun n => Nat.self_le_factorial _) tendsto_id)
    exact le_of_tendsto (EReal.tendsto_coe.mpr ((law.tendsto hi).comp tend))
      (.of_forall fun n => le_iSup_of_le n le_rfl)

private abbrev bare (c : LocalScene p N) (o : Var) (r : Port) : Kit c.s p N Unit :=
  ⟨.single o r 0, ∅⟩

private theorem good (h : r.Good) : (bare c o r).Good :=
  ⟨Osc.good_single_zero h, Kit.legal_empty⟩

private theorem ok (h : r.Good) : (bare c o r).Open (fun _ => .X o) := by
  let M : Osc p Unit := .single o r 0
  have ho : o ∈ M.active r.cut := by simpa [M,Osc.active,Osc.single,Osc.make] using h.active
  refine ⟨r.cut, fun l => ?_⟩
  have hv : M.Valid := Osc.valid_single_zero h
  simpa [Osc.coord,M,Osc.single,Osc.make,Osc.power,Osc.row] using
    (hv.live_coord (r := fun _ _ => True) ho).here l

variable [Tensor.ScoreAPI] [ScalarAPI] [Process] [Helpers]

private theorem step (h : r.Good) (gap : r.bPower < r.bRow)
    (hd : d < r.bRow) (f : Factors c a o r t d) {q : ℚ≥0} (hq : 0 < q) :
    bill c ((bare c o r).add {offer c o t d q}) .one =
      (bill c (bare c o r) .one).shift
        (incrementPrice (q:ℝ)⁻¹ (row r) (power r) (vertical t d)) := by
  have proper : Proper (bare c o r).osc (offer c o t d q).val :=
    (ok h).power c.frame q
  obtain ⟨P,eq⟩ := f q hq
  have price (k) :
      total c 1 (bare c o r) (((offer c o t d q).powers k).pair .one) =
        P.shift (⨆ n, block c a r t d q n k) := by
    rw [total_pair_one (good h) (Offer.legal_powers proper),
      total_one_bg, bill_empty_stock, Probe.shift_iSup]
    exact eq k
  rw [← total_one_bg, ← total_one_bg (K := bare c o r),
    total_add_singleton (good h) proper Stamp.legal_one,
    ← total_powers_zero (good h) proper Stamp.legal_one]
  simp only [price, ← Probe.shift_iSup, Probe.shift_shift]
  congr 1
  rw [← press_eq _ _ _ c a (by positivity) (fun _ => gap) hd]
  apply le_antisymm
  · exact iSup₂_le fun k n => le_iSup_of_le (max n k)
      (Scalar.model_mono c.ordinary_law (le_max_left ..) (le_max_right ..))
  · exact iSup_le fun n => le_iSup₂_of_le n n le_rfl

public theorem center [NuAPI] (h : r.Good) (ht : r.Active t)
    (gap : r.bPower < r.bRow) (hd : d < r.bRow) (f : Factors c a o r t d) :
    bill c (L := Unit) ⟨.single o r 0, full c.frame (0,t) (fun _ => .X o) d⟩ .one =
      (c.frame.quote c.reader (.single o r 0) .one).shift (centerIncrement r t d) := by
  have add (S) : (bare c o r).add S = ⟨.single o r 0, S⟩ := by simp [Kit.add]
  rw [← add, bill_add_full (good h) (ok h) Stamp.legal_one, ← sup_increment ht hd,
    Probe.shift_iSup, ← bill_empty_stock]
  exact iSup_congr fun n => step h gap hd f (fine_pos n)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Strip
