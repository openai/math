module

public import OAI.NumberTheory.Langlands.PrimeFact

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slot
import OAI.ArithmeticGeometry.Langlands.PairIntersectionFormula
import OAI.ArithmeticGeometry.Langlands.DirectedLengthGap
import OAI.NumberTheory.Langlands.FirstInk
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cover
public import OAI.NumberTheory.Langlands.Digit.OrdinaryModel

/-!
# Slot shell validity and depth subdivision at the ordinary scale
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands
open OrdFrame Digit Filter

variable {p : Nat.Primes} {o : OrdFrame}
  {F : GField} (ι : F →+* Cp p) (m : Axes o) (W : Width o)
  {X : Profile F.G} (v : ℕ → ℕ) {H : ℝ}

local notation "T" => AinfOrder p F
local notation "g" => o.digitScale.geom p (vec F m W)

lemma slotIdeal_step (hx : X.Step) (i : ℕ) :
    StepOn (slotIdeal ι X v H i) (slit p) :=
  (rollN_step p _ hx).map₂ (stepOn_roundDepth ..)
    (fun r d => boxSlice p ((p.val : T) ^ v i * word ι r) d)

lemma slotV_round (hH : 0 ≤ H) :
    o.digitScale.RoundBounds 0 H (slotV ι m W X v H) := by
  filter_upwards [depth_nonneg (o:=o) (p:=p) hH] with i hi u _
  rw [Scale.rounded_zero]
  refine ⟨?_,readInk_le_std m W _ _ _⟩
  change qshift _ (std p _) ≤ ink p F _ (W.L i) (slotIdeal ..)
  rw [← ink_top, ink_qshift _ _ (hi u)]
  apply ink_mono
  rintro _ ⟨x,_,rfl⟩
  exact Ideal.mul_mem_left _ x (boxPair_right _ _)

lemma slotV_valid (hx : X.Step) (hH : 0 ≤ H) :
    o.digitScale.Valid (slotV ι m W X v H) := by
  apply (slotV_round ι m W v hH).valid
  filter_upwards [depth_nonneg (o:=o) (p:=p) hH] with i hi
  refine ⟨fun _ => slotV ι m W X v H i, fun _ => (slotIdeal_step ι v hx i).map _, ?_, ?_⟩
  · exact fun _ u _ => ⟨0,_,ink_between _ _ (hi u) (boxPair_right _ _) le_rfl⟩
  · refine Eventually.of_forall fun u => ?_
    simp only [Geometry.rank, fiber, boxGap, boxOut_self, ENNReal.toReal_zero, add_zero]
    exact tendsto_const_nhds

lemma slot_valid (hx : X.Step) (hH : 0 ≤ H) :
    o.digitScale.Valid (slot ι m W X H) :=
  slotV_valid ι m W 0 hx hH

lemma vec_digitRate :
    o.digitScale.Rate (vec F m W) :=
  ⟨o.digitFiniteRate (vecLab F m W).lab⟩

lemma slotV_window [API] (hw : W.Pure p) (hx : X.Step) (hH : 0 ≤ H) :
    (g).Window 0 H (slotV ι m W X v H) := by
  have := hw.vec F m
  have := vec_digitRate (F:=F) m W
  exact (slotV_round ι m W v hH).window (slotV_valid ι m W v hx hH)

lemma slot_window [API] (hw : W.Pure p) (hx : X.Step) (hH : 0 ≤ H) :
    (g).Window 0 H (slot ι m W X H) :=
  slotV_window ι m W 0 hw hx hH

variable (X) {h : ℝ}

lemma slotIdeal_mono (hk : h ≤ H) :
    ∀ᶠ i in o.U.f, ∀ u, slotIdeal ι X v H i u ≤ slotIdeal ι X v h i u := by
  filter_upwards [depth_le (o:=o) (p:=p) hk] with i hi u
  exact boxPair_mono dvd_rfl (boxScale_dvd _ _ (hi u))

/-- Slot prefix by capping. -/
lemma slotV_cap (hh : 0 ≤ h) (hk : h ≤ H) :
    ∀ᶠ i in o.U.f, ∀ u, (slotV ι m W X v H ⊔ o.digitScale.rounded h (g).std) i u =
      slotV ι m W X v h i u := by
  filter_upwards [depth_nonneg (o:=o) (p:=p) hh,
    slotIdeal_mono (o:=o) ι X v hk] with i hi he u
  change ink p F _ _ _ ⊔ qshift _ (std p _) = ink p F _ _ _
  rw [← ink_top, ink_qshift _ _ (hi u), ← ink_sup]
  congr 1
  apply le_antisymm
  · refine sup_le (he u) ?_
    rintro _ ⟨x,_,rfl⟩
    exact Ideal.mul_mem_left _ x (boxPair_right _ _)
  · refine (boxPair_le _).mpr ⟨Submodule.mem_sup_left (boxPair_left _ _),
      Submodule.mem_sup_right ⟨1,trivial,one_mul _⟩⟩

lemma slotV_progress {t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) (hk : H ≤ h + t) :
    ∀ᶠ i in o.U.f, ∀ u, o.digitScale.rounded t (slotV ι m W X v h) i u ≤
      slotV ι m W X v H i u := by
  filter_upwards [depth_nonneg (o:=o) (p:=p) hh,depth_nonneg (o:=o) (p:=p) ht,
    slotIdeal_mono (o:=o) ι X v hk] with i hi ht' he u
  change qshift _ (ink p F _ _ (slotIdeal ..)) ≤ ink p F _ _ _
  rw [ink_qshift _ _ (ht' u)]
  apply ink_mono
  refine le_trans (Submodule.map_le_iff_le_comap.mpr ((boxPair_le _).mpr ⟨?_,?_⟩)) (he u)
  · rw [Submodule.mem_comap]
    exact Ideal.mul_mem_right _ _ (boxPair_left _ _)
  · rw [Submodule.mem_comap, slotIdeal, roundDepth_add, boxSlice, boxScale_add p T (hi u) (ht' u)]
    exact boxPair_right _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
