module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting.Scene

/-!
# Place events
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise

variable {F L : Level} {C : Casting} {ω : Sample}

/-- The event where a given place has positive duration. -/
def Lit (C : Casting) (ω : Sample) (w : Place F) : Prop := ω ∈ C.event F w

def residual (C : Casting) : Set Sample := {ω | ∀ {F : Level} (w : Place F), ¬ C.Lit ω w}

variable {v w : Place F} {x : Place L}

lemma unlit (h : ¬ C.Lit ω w) : C.e F w ω = 0 :=
  (not_lt.mp h).antisymm (C.e_nonneg ..)

namespace Lit

lemma pos (h : C.Lit ω w) : 0 < C.e F w ω := h

lemma unique (h : C.Lit ω w) (k : C.Lit ω v) : w = v := by
  by_contra ne
  exact (lt_min h.pos k.pos).ne (C.e_disjoint ne ω).symm

lemma other (h : C.Lit ω w) (ne : v ≠ w) : C.e F v ω = 0 :=
  unlit fun k => ne (k.unique h)

lemma e_below (h : C.Lit ω x) (le : F ≤ L) :
    C.e F (Level.below le x) ω = C.e L x ω := by
  rw [C.e_below le]
  rw [finsum_eq_single _ x]
  · simp
  · intro y ne
    simp [h.other ne]

lemma below (h : C.Lit ω x) (le : F ≤ L) : C.Lit ω (Level.below le x) :=
  h.pos.trans_eq (h.e_below le).symm

lemma lift (h : C.Lit ω w) (le : F ≤ L) :
    ∃ x, C.Lit ω x ∧ Level.below le x = w := by
  have a := h.pos.ne'
  rw [C.e_below le] at a
  obtain ⟨x,hx,ne⟩ := exists_ne_zero_of_finsum_mem_ne_zero a
  exact ⟨x, by_contra fun n => ne (unlit n), hx⟩

lemma atLevel (h : C.Lit ω w) (L : Level) :
    ∃ x : Place L, C.Lit ω x ∧ x.below ℚ = w.below ℚ ∧ C.e L x ω = C.e F w ω := by
  have fl : F ≤ F ⊔ L := le_sup_left
  obtain ⟨y,k,rfl⟩ := h.lift fl
  exact ⟨_, k.below le_sup_right, by rw [Level.below_base,Level.below_base],
    by rw [k.e_below,k.e_below]⟩

end Lit

lemma case (C : Casting) (ω : Sample) (F : Level) : ω ∈ C.residual ∨ ∃ w : Place F, C.Lit ω w := by
  refine or_iff_not_imp_right.mpr fun h L x k => ?_
  obtain ⟨w,l,-⟩ := k.atLevel F
  exact h ⟨w,l⟩

lemma dark (h : ω ∈ C.residual) (w : Place F) : C.e F w ω = 0 :=
  unlit (h w)

lemma measurable_residual (C : Casting) : MeasurableSet C.residual := by
  simp only [residual,_root_.Set.ofPred_forall]
  exact MeasurableSet.iInter fun F => MeasurableSet.iInter fun w =>
    (C.measurable_event F w).compl

lemma paid_e (C : Casting) (F w) :
    Paid C.P (fun ω => ENNReal.ofReal (C.e F w ω)) (ENNReal.ofReal (F.mass w)) := by
  refine ⟨(C.e_measurable F w).ennreal_ofReal.aemeasurable, ?_⟩
  rw [← C.e_mean, ofReal_integral_eq_lintegral_ofReal (C.e_integrable F w)
    (ae_of_all _ (C.e_nonneg F w))]

lemma Law.press_one (h : C.Law) (mass : F.mass w = 1) {c} (hc : UnitPaid C.P c)
    (eq : ∀ᵐ ω ∂C.P, C.Lit ω w → C.OnLine F w ω (c ω)) :
    ∀ᵐ ω ∂C.P, C.e F w ω = c ω := by
  have int : Integrable c C.P := by
    refine ⟨hc.meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hc.nonneg), hc.paid.mean]
    simp
  have le := h.pressure F w c hc.nonneg hc.meas int eq
  have p := C.paid_e F w
  rw [mass,ENNReal.ofReal_one] at p
  filter_upwards [p.saturate hc.paid ENNReal.one_ne_top (le.mono fun _ => ENNReal.ofReal_le_ofReal)]
    with ω he
  exact (ENNReal.ofReal_eq_ofReal_iff (C.e_nonneg ..) (hc.nonneg _)).mp he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
