module

public import OAI.NumberTheory.Langlands.BlochKato.ReverseTilt
public import OAI.NumberTheory.Langlands.BlochKato.MirrorCore
public import OAI.NumberTheory.Langlands.BlochKato.Energy

/-! # Mirror symmetry for active tilts -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Analysis.Langlands

open EN Lab _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {E : Engine B} {A : Lab finiteKit}
  {p : Nat.Primes} {M : Mesh}

lemma integral_swap_leg (f : PhasePair G p → ℝ) :
    ∫ z, f z.swap ∂legMeasure G p = ∫ z, f z ∂legMeasure G p :=
  Measure.measurePreserving_swap.integral_comp
    MeasurableEquiv.prodComm.measurableEmbedding f

namespace Surface

variable (B) (z : PhasePair G p)

lemma leg_rev (n) {r : ℝ} (hr : 0 < r) :
    B.contact z.swap (.leg (-n)) r⁻¹ * Age.u (phaseLeg (B.phi p) n z) =
      r⁻¹ * B.contact z (.leg n) r := by
  rw [contact, contact, phaseLeg_swap, Age.u_inv]
  have hu : 0 < Age.u (phaseLeg (B.phi p) n z) := Real.exp_pos _
  rw [min_mul_of_nonneg _ _ hu.le, mul_min_of_nonneg _ _ (inv_pos.mpr hr).le,
    one_mul, mul_one, mul_assoc, inv_mul_cancel₀ hu.ne', mul_one,
    ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul, min_comm]

def mirror : Beam → Beam
  | .h => .v
  | .v => .h
  | .leg n => .leg (-n)

lemma twice : Function.Involutive mirror := by intro b; cases b <;> simp [mirror]

def reverse (M : Mesh) : Tilt.Reverse (B.factors M z) (B.factors M.rev z.swap) where
  beam := ⟨mirror,mirror,twice,twice⟩
  u
    | .leg n => Age.u (phaseLeg (B.phi p) n z)
    | _ => 1
  pos b := by cases b <;> first | exact zero_lt_one | exact Real.exp_pos _
  factors b j := by
    have hp := M.pos _ j.property
    cases b with
    | h => rfl
    | v =>
      change 1 * 1 = j.val⁻¹ * j.val
      rw [inv_mul_cancel₀ hp.ne', mul_one]
    | leg n => exact B.leg_rev z n hp

set_option backward.isDefEq.respectTransparency.types false in
lemma beam_reverse (s : Script B.D A) (M : Mesh) (b) :
    s.flip.beam z.swap ((B.reverse z M).beam b) = (B.reverse z M).u b • s.beam z b := by
  cases b <;> simp [Script.beam, reverse, mirror, phaseLeg_swap]

end Surface

namespace Bend

def rev (t : Bend G M p A) : Bend G M.rev p A where
  active := Prod.swap ⁻¹' t.active
  target j z := j.val • t.target (M.revIdx.symm j) z.swap
  twice z := t.twice z.swap

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
lemma rev_target (t : Bend G M p A) (j z) :
    t.rev.target (M.revIdx j) z.swap = j.val⁻¹ • t.target j z := by simp [rev]

lemma rev_bill (t : Bend G M p A) (ht : MeasurableSet t.active) :
    t.rev.bill = t.bill := by
  rw [bill, bill, ← integral_indicator ht, ← integral_indicator (show MeasurableSet t.rev.active from measurable_swap ht),
    ← integral_swap_leg (t.active.indicator _)]
  rfl

lemma Valid.rev {t : Bend G M p A} {s : Script B.D A} {rate} (h : t.Valid rate s) :
    t.rev.Valid rate s.flip where
  active := measurable_swap h.active
  meas j := (measurable_const (a := j.val)).smul ((h.meas (M.revIdx.symm j)).comp measurable_swap)
  bounded := by
    obtain ⟨C,hb⟩ := h.bounded
    obtain ⟨d,hd⟩ := M.rev.rays.finite_toSet.bddAbove
    refine ⟨d * |C|,fun j z a b => ?_⟩
    change |j.val * _| ≤ _
    have hp := M.rev.pos _ j.property
    rw [abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left ((hb ..).trans (le_abs_self C)) hp.le |>.trans
      (mul_le_mul_of_nonneg_right (hd j.property) (abs_nonneg _))
  meas_twice := h.meas_twice.comp measurable_swap
  bounded_twice := h.bounded_twice.imp fun _ hb z => hb z.swap
  can z hz := by
    obtain ⟨z,rfl⟩ := Prod.swap_surjective z
    simp only [Bend.rev, Prod.swap_swap, Set.mem_preimage] at *
    exact (h.can z hz).rev (B.reverse z M) (B.beam_reverse z _ _) (by intro; simp)

end Bend

namespace Engine

variable (E)

lemma pull_rev (s : Script B.D A) (x) {r} (hr : 0 < r) (z : PhasePair G p) :
    E.pull s.flip x p r⁻¹ z.swap = r⁻¹ * E.flip.pull s x p r z := by
  simp only [pull, flip_Jaxis, flip_Jrel, Prod.fst_swap, Prod.snd_swap, Bool.not_false, Bool.not_true]
  rw [mul_add]
  congr 1
  · field_simp; ring
  · rw [mul_finsum]
    symm
    refine finsum_eq_of_bijective _ (Equiv.neg ℤ).bijective fun n => ?_
    rw [Equiv.neg_apply, phaseLeg_swap, Age.u_inv, ← mul_assoc, ← B.leg_rev z n hr]
    have hu : 0 < Age.u (phaseLeg (B.phi p) n z) := Real.exp_pos _
    field_simp

lemma discrepancy_rev (s : Script B.D A) (t : Bend G M p A) (x j z) :
    E.discrepancy s.flip t.rev x (M.revIdx j) z.swap =
      j.val⁻¹ * E.flip.discrepancy s t x j z := by
  have hp := M.pos _ j.property
  rw [discrepancy, discrepancy, Mesh.rev_val, E.pull_rev _ _ hp, t.rev_target, mul_sub]
  congr 1
  exact (inv_mul_cancel_left₀ hp.ne' _).symm

end Engine
end OAI.NumberTheory.Langlands.BlochKato

