module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Slots
public import OAI.NumberTheory.Langlands.Profile.Mass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Lattice API of scalar slots

Within the mass domain, binary meets and joins are exact and distances
scale exactly. Without a mass bound, distances still contract (up to the
rank multiplier). In particular slots depend only on a.e. profile.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.IsSlots

open TimeGroup

variable {R : Arith}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {X : R.Bundle} {r w : ℝ} {P : Profile G → X.Cut}
  (h : IsSlots X r w P)
  {f g : Profile G}

include h

lemma rk_top : rk (⊤ : X.Cut) = r * w :=
  (Sb.rk_top _).trans h.rank

lemma rk_slot (f) : rk (P f) = r * min w f.mass :=
  h.slot_rank f

lemma rk_slot_of_mass (hf : f.mass ≤ w) : rk (P f) = r * f.mass := by
  rw [h.rk_slot, min_eq_right hf]

lemma slot_top (hf : w ≤ f.mass) : P f = ⊤ := by
  apply eq_of_le_of_rk_ge le_top
  rw [h.rk_top, h.rk_slot, min_eq_left hf]

lemma slot_bot (hf : f.mass = 0) : P f = ⊥ := by
  symm
  apply eq_of_le_of_rk_ge bot_le
  rw [h.rk_slot, hf, min_eq_right h.width_nonneg, mul_zero, Sb.rk_bot]

lemma slot_zero : P 0 = ⊥ := h.slot_bot Profile.mass_zero

lemma slot_eq_of_le (hle : f ≤ g) (hm : f.mass = g.mass) : P f = P g := by
  apply eq_of_le_of_rk_ge (h.mono hle)
  rw [h.rk_slot, h.rk_slot, hm]

lemma slot_inf (hw : (f ⊔ g).mass ≤ w) : P (f ⊓ g) = P f ⊓ P g := by
  apply eq_of_le_of_rk_ge (le_inf (h.mono inf_le_left) (h.mono inf_le_right))
  have hf := (Profile.mass_le_mass le_sup_left).trans hw
  have hg := (Profile.mass_le_mass le_sup_right).trans hw
  have hm := (Profile.mass_le_mass (show f ⊓ g ≤ f from inf_le_left)).trans hf
  suffices rk (P f ⊔ P g) + rk (P f ⊓ P g) =
      rk (P f ⊔ P g) + rk (P (f ⊓ g)) from (add_left_cancel this).le
  rw [rk_sup_add_rk_inf, ← h.slot_sup, h.rk_slot_of_mass hw, h.rk_slot_of_mass hm,
    h.rk_slot_of_mass hf, h.rk_slot_of_mass hg, ← mul_add, ← mul_add,
    Profile.mass_sup_add_mass_inf]

lemma gap_slot_le (f g) : gap (P f) (P g) ≤ r * (f - g).mass := by
  rw [gap_eq, ← h.slot_sup, h.rk_slot, h.rk_slot, Profile.mass_sup, ← mul_sub]
  refine mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr ?_) h.mult_nonneg
  rw [← min_add_add_left]
  exact min_le_min (le_add_of_nonneg_left (Profile.mass_nonneg _)) le_rfl

lemma gap_slot (hw : (f ⊔ g).mass ≤ w) : gap (P f) (P g) = r * (f - g).mass := by
  have hg := (Profile.mass_le_mass le_sup_right).trans hw
  rw [gap_eq, ← h.slot_sup, h.rk_slot_of_mass hw, h.rk_slot_of_mass hg, Profile.mass_sup,
    ← mul_sub, add_sub_cancel_right]

lemma dist_slot_le (f g) : dist (P f) (P g) ≤ r * dist f g := by
  rw [Profile.dist_eq_mass_sub_add, mul_add]
  exact add_le_add (h.gap_slot_le f g) (h.gap_slot_le g f)

lemma dist_slot (hw : (f ⊔ g).mass ≤ w) : dist (P f) (P g) = r * dist f g := by
  rw [Profile.dist_eq_mass_sub_add, mul_add, ← h.gap_slot hw,
    ← h.gap_slot (f := g) (g := f) (by rwa [sup_comm])]
  rfl

lemma lipschitzWith_slot : LipschitzWith ⟨r, h.mult_nonneg⟩ P :=
  LipschitzWith.of_dist_le_mul h.dist_slot_le

lemma continuous_slot : Continuous P := h.lipschitzWith_slot.continuous

lemma slot_le_of_ae (hle : ⇑f ≤ᵐ[kappa G] ⇑g) : P f ≤ P g := by
  rw [← (f.mass_sub_eq_zero_iff g)] at hle
  rw [← gap_eq_zero]
  exact le_antisymm ((h.gap_slot_le f g).trans (by rw [hle, mul_zero])) (gap_nonneg ..)

lemma slot_eq_of_ae (he : ⇑f =ᵐ[kappa G] ⇑g) : P f = P g :=
  le_antisymm (h.slot_le_of_ae he.le) (h.slot_le_of_ae he.ge)

lemma slot_le_iff (hr : 0 < r) (hg : g.mass < w) :
    P f ≤ P g ↔ ⇑f ≤ᵐ[kappa G] ⇑g := by
  refine ⟨fun hfg => (f.mass_sub_eq_zero_iff g).mp ?_, h.slot_le_of_ae⟩
  rw [← gap_eq_zero, gap_eq, ← h.slot_sup, h.rk_slot_of_mass hg.le, h.rk_slot,
    sub_eq_zero, mul_right_inj' hr.ne', min_eq_iff] at hfg
  rcases hfg with ⟨he, _⟩ | ⟨he, _⟩
  · exact (hg.ne he.symm).elim
  · rwa [Profile.mass_sup, add_eq_right] at he

lemma slot_add (dis : (f ⊓ g).mass = 0) : P (f + g) = P f ⊔ P g := by
  rw [← h.slot_sup]
  symm
  apply h.slot_eq_of_le
  · rw [← Profile.sup_add_inf]
    exact le_add_of_nonneg_right bot_le
  · rw [Profile.mass_add, ← Profile.mass_sup_add_mass_inf, dis, add_zero]

lemma slot_disjoint (dis : (f ⊓ g).mass = 0) (hw : (f + g).mass ≤ w) :
    Disjoint (P f) (P g) := by
  rw [Profile.mass_add] at hw
  rw [disjoint_iff, ← h.slot_inf ((f.mass_sup_le_add g).trans hw), h.slot_bot dis]

lemma slot_finset_sup {ι : Type*} (s : Finset ι) (a : ι → Profile G) :
    P (s.sup a) = s.sup (fun i => P (a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Finset.sup_empty]; exact h.slot_zero
  | insert i s hi ih => rw [Finset.sup_insert, h.slot_sup, ih, Finset.sup_insert]

variable {a b : Profile G}

lemma slot_diamond_inf (dis : (a ⊓ b).mass = 0) (hw : (f + a + b).mass ≤ w) :
    P (f + a) ⊓ P (f + b) = P f := by
  have he : (f + a) ⊓ (f + b) = f + (a ⊓ b) := by
    ext
    exact min_add_add_left _ _ _
  have hx : (f + a) ⊔ (f + b) ≤ f + a + b :=
    sup_le (le_add_of_nonneg_right bot_le) (add_le_add (le_add_of_nonneg_right bot_le) le_rfl)
  rw [← h.slot_inf ((Profile.mass_le_mass hx).trans hw), he]
  exact (h.slot_eq_of_le (le_add_of_nonneg_right bot_le)
    (by rw [Profile.mass_add, dis, add_zero])).symm

lemma slot_diamond_sup (dis : (a ⊓ b).mass = 0) :
    P (f + a) ⊔ P (f + b) = P (f + a + b) := by
  have he : (f + a) ⊔ (f + b) = f + (a ⊔ b) := by
    ext
    exact max_add_add_left _ _ _
  rw [← h.slot_sup, he, add_assoc, ← Profile.sup_add_inf a b, ← add_assoc]
  exact h.slot_eq_of_le (le_add_of_nonneg_right bot_le)
    (by rw [Profile.mass_add (f + _), dis, add_zero])

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.IsSlots
