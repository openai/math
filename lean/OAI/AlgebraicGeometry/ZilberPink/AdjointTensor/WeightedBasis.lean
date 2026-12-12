module

public import OAI.AlgebraicGeometry.ZilberPink.AdjointTensor.Targets
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
import OAI.NumberTheory.Transcendence.Groups.VecDescent
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.DoubleSplitting

/-!
# Bookkeeping for weighted bases

We use the filtration library from PeriodBounds.FlagInterpolation.Tape and
PeriodBounds.FlagTests.Shows. Conceptually these proofs are linear
algebra of one or two flags.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AdjointTensor.U

open Matrix
open OAI.NumberTheory.Transcendence Groups
open OAI.NumberTheory.Transcendence PeriodBounds FlagInterpolation

variable {n : Type} [DecidableEq n] [Fintype n]
variable {d c : n → ℤ} {q r : GL n ℂ}

def flag (d : n → ℤ) (q : GL n ℂ) := push q⁻¹.val (std d)

lemma showFlag (d : n → ℤ) (q : GL n ℂ) : Shows (flag d q) d q⁻¹.val :=
  ⟨q⁻¹.isUnit, rfl⟩

lemma inFlag {v : n → ℂ} {m : ℤ} :
    v ∈ flag d q m ↔ ∀ i, d i < m → (q.val *ᵥ v) i = 0 := by
  rw [(showFlag ..).mem]; simp

lemma flag_le_iff :
    flag d q ≤ flag c r ↔
      ∀ i j, c i < d j → (r * q⁻¹).val i j = 0 := by
  rw [← maps_one_iff, (showFlag ..).maps_iff (showFlag ..)]
  simp [ShiftGE, sub_neg]

lemma flag_eq (h : ∀ i j, d i < d j → (r * q⁻¹).val i j = 0) :
    flag d q = flag d r := by
  funext m
  refine Submodule.eq_of_le_of_finrank_eq (flag_le_iff.mpr h m) ?_
  -- As in PeriodBounds.FlagInterpolation.CostBounds finrank_push.
  have rank (s : GL n ℂ) :
      Module.finrank ℂ (flag d s m) =
        Module.finrank ℂ (std (R := ℂ) d m) :=
    (s⁻¹.val.toLinearEquiv' s⁻¹.isUnit.invertible).finrank_map_eq _
  exact (rank q).trans (rank r).symm

lemma flag_pair (d : n → ℤ) (q : GL n ℂ) (c : n → ℤ) (r : GL n ℂ) :
    ∃ x y s, flag x s = flag d q ∧ flag y s = flag c r := by
  obtain ⟨x, y, A, h, g⟩ := FlagTests.shows_two (showFlag d q).finite (showFlag c r).finite
  refine ⟨x, y, h.unit.unit⁻¹, ?_, ?_⟩
  · unfold flag; rw [inv_inv]; exact h.eq
  · unfold flag; rw [inv_inv]; exact g.eq

lemma flag_sum (h : flag d q = flag c r) : ∑ i, d i = ∑ i, c i := by
  rw [← (showFlag d q).ht, h, (showFlag ..).ht]

lemma flag_perm (h : flag d q = flag c r) : ∃ e : Equiv.Perm n, c ∘ e = d := by
  have ne : (r * q⁻¹).val.det ≠ 0 := (r * q⁻¹).det.ne_zero
  rw [det_apply'] at ne
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  have nz := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul he)
  have le (i) : d i ≤ c (e i) :=
    le_of_not_gt (fun hi => nz i (Finset.mem_univ _) (flag_le_iff.mp h.le _ i hi))
  have eq : ∑ i, d i = ∑ i, c (e i) := by rw [flag_sum h, Equiv.sum_comp]
  exact ⟨e, funext fun i =>
    ((Finset.sum_eq_sum_iff_of_le (fun _ _ => le _)).mp eq i (Finset.mem_univ _)).symm⟩

lemma twist_inFlag {v : n → ℂ} {m : ℤ}
    (hv : v ∈ flag d q m) (σ : GalC) :
    twist σ v ∈ flag d (twist σ q) m := by
  rw [inFlag] at *
  intro i hi
  change (twist σ q.val *ᵥ twist σ v) i = 0
  rw [← twist_matrix_mulVec]
  change σ ((q.val *ᵥ v) i) = 0
  rw [hv i hi, map_zero]

/-- Galois descent of a filtration. -/
lemma flag_rat (h : ∀ σ : GalC, flag d (twist σ q) = flag d q) :
    ∃ c r, flag c r = flag d q ∧ IsRationalPoint ℚ r := by
  let i := algebraMap ℚ ℂ
  let F : Tape ℚ n := fun m => vecLift i (flag d q m)
  have desc (m) : vecSpan i (F m) = flag d q m :=
    DefinedOver.vecSpan_vecLift (by
      intro σ _ v hv
      exact show twist σ v ∈ flag d q m from h σ ▸ twist_inFlag hv σ)
  have ff : OAI.NumberTheory.PadicHodge.FiniteFiltration F := by
    have ff := (showFlag d q).finite
    refine { anti := fun _ _ l => vecLift_mono _ (ff.anti l), high := ?_, low := ?_ }
    · obtain ⟨m, hm⟩ := ff.high
      exact ⟨m, vecSpan_injective i (by rw [desc, hm, vecSpan_bot])⟩
    · obtain ⟨m, hm⟩ := ff.low
      exact ⟨m, vecSpan_injective i (by rw [desc, hm, vecSpan_top])⟩
  obtain ⟨c, A, B⟩ := exists_shows ff
  let b : GL n ℂ := GeneralLinearGroup.map i B.unit.unit
  have rat : IsRationalPoint ℚ b := isRationalPoint_gl_iff_range.mpr ⟨_, rfl⟩
  refine ⟨c, b⁻¹, funext fun m => ?_, rat.inv⟩
  rw [(showFlag ..).span, inv_inv, ← desc, B.span, vecSpan_span_range]
  rfl

end OAI.AlgebraicGeometry.ZilberPink.AdjointTensor.U
