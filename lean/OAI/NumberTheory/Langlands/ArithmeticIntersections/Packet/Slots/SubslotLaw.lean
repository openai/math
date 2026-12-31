module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SlotDivisor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SecantTheory

/-!
# Deductions from the subslot law
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots

open Set Filter TimeGroup
open scoped Topology

open scoped NNReal

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space} {A : Slots G ι S}

def SubslotLaw (A : Slots G ι S) [A.DivisorAlgebra] : Prop :=
  ∀ {D : A.Divisor} {B}, D ≤ A.slotDivisor B → ∃ X, X ≤ B ∧ A.slotDivisor X = D

namespace SubslotLaw

open Langlands

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
private lemma restriction (X V : MP G ι) (a : ℝ≥0) :
    ∃ Z ≤ X, (Z ⊓ a • V) + a • (X - V) ≤ a • Z := by
  let f i := (X i).restrict (measurableSet_lt (V i).measurable (X i).measurable)
  have l i : f i ≤ X i := Set.indicator_le_self' (fun _ _ => (X i).nonneg _)
  have s i (n : f i ≠ 0) : i ∈ X.support := Finsupp.mem_support_iff.mpr fun e =>
    n (le_antisymm ((l i).trans e.le) bot_le)
  let Z := Finsupp.onFinset _ _ s
  have e i : Z i = f i := rfl
  refine ⟨Z,l,fun i x => ?_⟩
  simp [e,f]
  by_cases h : (V i) x < (X i) x
  · rw [Set.indicator_of_mem (by exact h), max_eq_left (sub_nonneg.mpr h.le),
      mul_sub, add_comm, sub_add_eq_add_sub, sub_le_iff_le_add]
    exact add_le_add le_rfl (min_le_right ..)
  · rw [Set.indicator_of_notMem (by exact h),
      max_eq_right (sub_nonpos.mpr (le_of_not_gt h)), mul_zero,add_zero]
    exact min_le_left ..

variable [Infinite ι] [A.DivisorAlgebra]

/-- P1 :enclose. Here the larger profile is the parameter. -/
lemma enclose (s : A.SubslotLaw) (m : A.MDS)
    (D : A.Divisor) (V : MP G ι) {a : ℝ≥0} (pa : 0 < a) (la : a ≤ 1) :
    D ≤ A.slotDivisor V ↔
      ∀ J : A.Divisor, J ≤ D →
        (a : ℝ) * J.deg ≤ (J ⊓ A.slotDivisor (a • V) : A.Divisor).deg := by
  constructor
  · intro d J l
    obtain ⟨X,x,rfl⟩ := s (l.trans d)
    rw [← m.slotDivisor_inf,A.deg_slotDivisor,A.deg_slotDivisor,← MP.mass_smul]
    refine MP.mass_le_mass (le_inf ?_ ?_)
    · intro i y
      exact mul_le_of_le_one_left ((X i).nonneg y) la
    · intro i y
      exact mul_le_mul_of_nonneg_left (x i y) a.coe_nonneg
  intro g
  have pos : (0:ℝ) < a := pa
  have sub (X) (x : A.slotDivisor X ≤ D) : A.slotDivisor X ≤ A.slotDivisor V := by
    obtain ⟨Z,z,small⟩ := restriction X V a
    have gm := g _ ((m.slotDivisor_mono z).trans x)
    rw [← m.slotDivisor_inf,A.deg_slotDivisor,A.deg_slotDivisor] at gm
    have sm := MP.mass_le_mass small
    rw [MP.mass_add,MP.mass_smul,MP.mass_smul] at sm
    rw [m.slotDivisor_le_iff]
    refine le_antisymm ((mul_le_mul_iff_right₀ pos).mp ?_) (MP.mass_nonneg _)
    linarith only [gm, sm]
  let T := D ⊓ A.slotDivisor V
  obtain ⟨X,-,x⟩ := s (show T ≤ _ from inf_le_right)
  let R := D - T
  let U := R ⊓ A.slotDivisor (a • V)
  obtain ⟨Y,-,y⟩ := s (show U ≤ _ from inf_le_right)
  have e : A.slotDivisor (X+Y) = T+U := by rw [m.slotDivisor_add,x,y]
  have d : T + R = D := add_tsub_cancel_of_le inf_le_left
  have l : T + U ≤ D := (add_le_add le_rfl inf_le_left).trans d.le
  have tiny : T + U ≤ T := le_inf l (e.ge.trans (sub _ (e.le.trans l)))
  have n := Divisor.deg_mono tiny
  dsimp only at n
  rw [Divisor.deg_add] at n
  have r : R.deg ≤ 0 :=
    (mul_le_mul_iff_right₀ pos).mp (by rw [mul_zero]; exact (g R tsub_le_self).trans (by linarith))
  have r0 : R = 0 := le_antisymm (DivisorAlgebra.least _ (le_antisymm r R.nonneg) _) bot_le
  rw [← d,r0,add_zero]
  exact inf_le_right

variable [T2Space G] [SecondCountableTopology G] [Zoom] [ZoomGeometry]
variable [A.ArrowLaws] [A.DetectionLaws] [A.SecantLaws]

/-- P1 :visible in the scene conventions. Profiles ordered up to null sets,
here buffer-limited by width e rather than only testing inside V. -/
lemma visible (s : A.SubslotLaw) (h : A.Scene)
    {d e : ℝ} {V : MP G ι} {W : Chart G ι → Cut S}
    (w : A.Invariant d W)
    (le : ∀ P, P.width = d → W P ≤ A.slot P V)
    (l : V.mass < e) (r : V.mass < d - e) :
    ∃ X ≤ V,
      (∀ P, P.width = d → W P ≤ A.slot P X) ∧
      (∀ Y : MP G ι, Y.mass < e → (∀ P, P.width = d → W P ≤ A.slot P Y) →
        (X - Y).mass = 0) ∧
      ∀ Q : Chart G ι, Q.width = e →
        A.Carrier d W Q (A.slot Q X) ∧
        ∀ Z, A.Carrier d W Q Z → A.slot Q X ≤ Z := by
  obtain ⟨D,m,g⟩ := h.secant_under w (D := A.slotDivisor V) (by simpa) (t := e) (by simpa) (by simpa)
  obtain ⟨X,b,rfl⟩ := s m
  refine ⟨X,b,fun P p => ?_, fun Y y cov => ?_, fun Q q => ?_⟩
  · simpa using g.contains p
  · obtain ⟨Q,rfl⟩ := Chart.exists_width G ι e
    have fit : (A.slotDivisor Y).deg < Q.width := by simpa
    rw [← h.mds.slotDivisor_le_iff, Divisor.le_iff h fit]
    exact g.least rfl (h.carrier_divisor (by simpa) fit
      (sub_pos.mp ((MP.mass_nonneg V).trans_lt r)))
  · rw [← A.slotDivisor_apply]
    exact ⟨g.carrier q, fun _ => g.least q⟩

end SubslotLaw

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots
