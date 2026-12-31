module

public import OAI.NumberTheory.Langlands.Degree.HNAlgebra
public import OAI.NumberTheory.Langlands.ScoreCAT
public import OAI.NumberTheory.Langlands.GridAPI
public import OAI.NumberTheory.Langlands.Degree.CompatEnergy
public import OAI.NumberTheory.Langlands.Degree.LovaszUSC
public import OAI.NumberTheory.Langlands.LovaszConcave

/-!
# Concave potential from Lovász extension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped ENNReal NNReal
open MeasureTheory Set

namespace Degree

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (D : Degree L)

variable (hD : D.hn.L2)

include hD

private theorem finite_up (X : Score2 L) : D.lovasz X ≠ ⊤ :=
  (D.admissible_of_l2 hD X.l2).lovasz_ne_top

private theorem lower (X : Score2 L) (a : ℝ) :
    (a : EReal) ≤ D.lovasz X ↔ D.lovasz X ≠ ⊥ ∧ a ≤ (D.lovasz X).toReal := by
  by_cases hx : D.lovasz X = ⊥
  · simp [hx]
  rw [← EReal.coe_le_coe_iff,EReal.coe_toReal (D.finite_up hD X) hx]
  exact (and_iff_right hx).symm

theorem realizesPotential : D.IsPotential D.potential := by
  apply D.isPotential_of
  have z : D.lovasz (0 : Score2 L) ≠ ⊥ := by simp
  refine ⟨⟨{X | D.lovasz X ≠ ⊥}, fun X => (D.lovasz X).toReal,
      ⟨0,z⟩, ?_, ?_⟩, z, by simp, fun _ => Iff.rfl, fun _ => rfl⟩
  · have p (X Y : Score2 L) (hx : D.lovasz X ≠ ⊥) (hy : D.lovasz Y ≠ ⊥)
        {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
        ↑((1 - t) * (D.lovasz X).toReal + t * (D.lovasz Y).toReal) ≤
          D.lovasz (interp X Y t : Score2 L) := by
      rw [X.interp_eq Y ht ht', EReal.coe_add, EReal.coe_mul, EReal.coe_mul,
        EReal.coe_toReal (D.finite_up hD X) hx,EReal.coe_toReal (D.finite_up hD Y) hy,
        ← lovasz_scale _ _ ht, ← lovasz_scale _ _ (sub_nonneg.mpr ht')]
      exact D.lovasz_superadd_l2 hD (X.l2.scale _) (Y.l2.scale _)
    exact ⟨fun X hx Y hy _ t u => ((D.lower hD ..).mp (p X Y hx hy t u)).1,
      fun X hx Y hy _ t u => ((D.lower hD ..).mp (p X Y hx hy t u)).2⟩
  · intro a
    convert (D.upperSemicontinuous_lovasz hD).isClosed_preimage (a : EReal) using 1
    exact Set.ext fun X => (D.lower hD X a).symm

theorem mem_potential (X : Score2 L) : X ∈ D.potential.dom ↔ D.lovasz X ≠ ⊥ :=
  (D.realizesPotential hD).mem_dom X

theorem potential_eq (X : Score2 L) : D.potential X = (D.lovasz X).toReal :=
  (D.realizesPotential hD).eq X

theorem lovasz_potential {X} (hx : X ∈ D.potential.dom) :
    D.lovasz X = ↑(D.potential X) := by
  rw [D.potential_eq hD,EReal.coe_toReal (D.finite_up hD X) ((D.mem_potential hD X).mp hx)]

theorem potential_at {X : Score2 L} {r : ℝ} (e : D.lovasz X = ↑r) :
    X ∈ D.potential.dom ∧ D.potential X = r := by
  simp [D.mem_potential hD,D.potential_eq hD,e]

variable {E : Degree L}

theorem potential_sum_dom (hE : E.hn.L2) :
    (D+E).potential.dom = D.potential.dom ∩ E.potential.dom := by
  ext
  rw [mem_inter_iff,mem_potential _ (D.hn_l2_add hD hE),
    D.mem_potential hD,E.mem_potential hE,D.lovasz_add_l2 hD hE]
  simp

theorem potential_sum (hE : E.hn.L2) {X}
    (hx : X ∈ D.potential.dom ∩ E.potential.dom) :
    (D+E).potential X = D.potential X + E.potential X := by
  rw [potential_eq _ (D.hn_l2_add hD hE),D.lovasz_add_l2 hD hE,
    D.lovasz_potential hD hx.1,E.lovasz_potential hE hx.2,← EReal.coe_add,EReal.toReal_coe]

omit hD in
private theorem mul_ne_bot {a : ℝ} (ha : 0 < a) (x : EReal) :
    ↑a * x ≠ ⊥ ↔ x ≠ ⊥ := by
  induction x
  · simp [EReal.mul_bot_of_pos (EReal.coe_pos.mpr ha)]
  · simp [← EReal.coe_mul]
  · simp [EReal.mul_top_of_pos (EReal.coe_pos.mpr ha)]

theorem potential_smul_dom {a : ℝ≥0} (ha : 0 < a) :
    (a • D).potential.dom = D.potential.dom := by
  ext
  rw [mem_potential _ (D.hn_l2_smul hD a), D.mem_potential hD,lovasz_smul]
  exact mul_ne_bot (NNReal.coe_pos.mpr ha) _

theorem potential_smul (a : ℝ≥0) (X : Score2 L) :
    (a • D).potential X = a * D.potential X := by
  rw [potential_eq _ (D.hn_l2_smul hD a), D.potential_eq hD,lovasz_smul,
    EReal.toReal_mul,EReal.toReal_coe]

theorem potential_dilate (X : Score2 L) {s} (hs : 0 ≤ s) :
    D.potential (X.scale s) = s * D.potential X := by
  rw [D.potential_eq hD,D.potential_eq hD,Score2.toScore_scale,
    D.lovasz_scale _ hs,EReal.toReal_mul,EReal.toReal_coe]

theorem potential_dilate_dom (X : Score2 L) {s} (hs : 0 < s) :
    X.scale s ∈ D.potential.dom ↔ X ∈ D.potential.dom := by
  rw [D.mem_potential hD,D.mem_potential hD,Score2.toScore_scale,
    D.lovasz_scale _ hs.le, mul_ne_bot hs]

theorem potential_mix (hE : E.hn.L2) {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) :
    ((D.pairWith E).mix a b).Same (a • D + b • E).potential := by
  have d := D.hn_l2_smul hD a
  have e := E.hn_l2_smul hE b
  constructor
  · rw [potential_sum_dom _ d e,D.potential_smul_dom hD ha,E.potential_smul_dom hE hb]
    exact (D.pairWith E).mix_dom _ _
  · intro X hx
    have m : X ∈ (a • D).potential.dom ∩ (b • E).potential.dom := by
      rw [D.potential_smul_dom hD ha,E.potential_smul_dom hE hb]
      rw [DegreePair.mix_dom] at hx
      exact hx
    rw [DegreePair.mix_apply _ (NNReal.coe_pos.mpr ha) (NNReal.coe_pos.mpr hb),
      potential_sum _ d e m,D.potential_smul hD,E.potential_smul hE,pairWith_h,pairWith_v]

theorem potential_tilt_dom (X : Score2 L) :
    (D + X.degree).potential.dom = D.potential.dom := by
  ext Y
  rw [mem_potential _ (D.tilt_l2 hD X), D.mem_potential hD,
    D.lovasz_add_l2 hD (pairing_degree_l2 X),lovasz_pairing]
  simp

theorem potential_tilt (X : Score2 L) {Y} (hy : Y ∈ D.potential.dom) :
    (D + X.degree).potential Y = D.potential Y + pairing X Y := by
  rw [potential_eq _ (D.tilt_l2 hD X), D.lovasz_add_l2 hD (pairing_degree_l2 X),
    lovasz_pairing,D.lovasz_potential hD hy,← EReal.coe_add,EReal.toReal_coe]

theorem potential_hn : D.hn2 ∈ D.potential.dom ∧ D.potential D.hn2 = D.energy.toReal := by
  rw [D.energy_toReal_dist hD]
  exact D.potential_at hD (D.lovasz_hn2 hD)

theorem potential_le_pairing {X} (hx : X ∈ D.potential.dom) :
    D.potential X ≤ pairing D.hn2 X := by
  rw [← EReal.coe_le_coe_iff, ← D.lovasz_potential hD hx]
  exact D.lovasz_le_pairing hD X

end Degree

end OAI.NumberTheory.Langlands
