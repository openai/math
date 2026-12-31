module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotBase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
public import OAI.NumberTheory.Langlands.RankPP.Ranked

/-!
# Interpolation calculus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
lemma MP.add_sup (f g k : MP G ι) : f + (g ⊔ k) = (f + g) ⊔ (f + k) := by
  ext; exact _root_.add_sup ..

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {L : Type} [Lattice L] [Ranked L]

/-- Interpolation at width `w` and scale `c`. Width can be negative
(slots then constant). The scale accounts for repeating coordinates. -/
structure Interpolates (x : MP G ι → L) (w c : ℝ) : Prop where
  pos : 0 < c
  sup (f g) : x (f ⊔ g) = x f ⊔ x g
  diff (f g) : c * (rk (x f) - rk (x g)) = min w f.mass - min w g.mass

namespace Interpolates

variable {x : MP G ι → L} {w c : ℝ} (h : Interpolates x w c) {f g : MP G ι}
include h

lemma mono : Monotone x := by
  intro f g e
  rw [← sup_eq_right, ← h.sup, sup_eq_right.mpr e]

lemma growth (f) :
    c * (rk (x f) - rk (x 0)) = min (max w 0) f.mass := by
  rw [h.diff, MP.mass_zero]
  rcases le_total w 0 with e|e
  · rw [max_eq_right e, min_eq_left (e.trans (MP.mass_nonneg _)),
      min_eq_left e, sub_self, min_eq_left (MP.mass_nonneg _)]
  · rw [min_eq_right e, max_eq_left e, sub_zero]

lemma gap_formula (f g) :
    c * gap (x f) (x g) = min w (f ⊔ g).mass - min w g.mass := by
  rw [gap_eq, ← h.sup, h.diff]

lemma gap_le (f g) : c * gap (x f) (x g) ≤ (f - g).mass := by
  rw [h.gap_formula, MP.mass_sup, sub_le_iff_le_add, add_min]
  exact min_le_min (le_add_of_nonneg_left (MP.mass_nonneg _)) le_rfl

lemma le (e : (f - g).mass = 0) : x f ≤ x g :=
  gap_nonpos.mp (nonpos_of_mul_nonpos_right ((h.gap_le ..).trans_eq e) h.pos)

lemma le_full (f) (e : w ≤ g.mass) : x f ≤ x g := by
  apply gap_nonpos.mp
  apply nonpos_of_mul_nonpos_right _ h.pos
  rw [h.gap_formula, min_eq_left e]
  exact sub_nonpos.mpr (min_le_left ..)

lemma zero (e : f.mass = 0) : x f = x 0 :=
  le_antisymm (h.le (by rw [tsub_zero, e])) (h.mono (by exact bot_le))

lemma inf (e : (f ⊔ g).mass ≤ w) : x (f ⊓ g) = x f ⊓ x g := by
  apply eq_of_le_of_rk_ge (le_inf (h.mono inf_le_left) (h.mono inf_le_right))
  have e₁ : f.mass ≤ w := (MP.mass_le_mass le_sup_left).trans e
  have e₂ : g.mass ≤ w := (MP.mass_le_mass le_sup_right).trans e
  have e₃ : (f ⊓ g).mass ≤ w := (MP.mass_le_mass inf_le_left).trans e₁
  suffices gap (x f) (x g) = rk (x f) - rk (x (f ⊓ g)) by
    exact (sub_right_inj.mp this).le
  apply mul_left_cancel₀ h.pos.ne'
  rw [h.gap_formula, h.diff, min_eq_right e, min_eq_right e₂, min_eq_right e₁, min_eq_right e₃]
  linarith [MP.mass_sup_add_mass_inf f g]

lemma cut (f) : Interpolates (fun g => x (f + g)) (w - f.mass) c where
  pos := h.pos
  sup g k := by rw [MP.add_sup, h.sup]

  diff g k := by
    have e (r : ℝ) : min w (f.mass + r) = f.mass + min (w - f.mass) r := by
      rw [add_min, add_sub_cancel]
    rw [h.diff, MP.mass_add, MP.mass_add, e, e, add_sub_add_left_eq_sub]

variable [MetricSpace L] [RankMetric L]

lemma dist_le (f g) : c * dist (x f) (x g) ≤ dist f g := by
  rw [RankMetric.dist_eq_rdist, rdist, mul_add, MP.dist_eq_mass_sub_add]
  exact add_le_add (h.gap_le ..) (h.gap_le ..)

lemma lipschitz : LipschitzWith c⁻¹.toNNReal x := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr h.pos.le), le_inv_mul_iff₀ h.pos]
  exact h.dist_le ..

lemma continuous : Continuous x := h.lipschitz.continuous

end Interpolates


namespace Interpolates

variable {x : MP G ι → L} {w c : ℝ} (h : Interpolates x w c) {f g : MP G ι}
include h

lemma congr (e : f ≤ g) (hm : g.mass ≤ f.mass) : x f = x g := by
  apply eq_of_le_of_rk_ge (h.mono e)
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_right _ h.pos
  rw [h.diff]
  exact sub_nonpos.mpr (min_le_min le_rfl hm)

lemma add_of_mass (hfg : (f ⊓ g).mass = 0) : x (f + g) = x f ⊔ x g := by
  rw [← h.sup]
  refine (h.congr ?_ ?_).symm
  · rw [← MP.sup_add_inf]
    exact le_add_of_nonneg_right bot_le
  · rw [← MP.sup_add_inf, MP.mass_add,hfg,add_zero]

lemma add (hfg : Disjoint f g) : x (f + g) = x f ⊔ x g :=
  h.add_of_mass (by rw [hfg.eq_bot]; exact MP.mass_zero)

end Interpolates

namespace UnitMDS

variable {S : RankPP Mat} {slot : Pack → MP G ι → S.pred Mat.one}
variable (h : UnitMDS S slot) (p : Pack)
include h

lemma interp : Interpolates (slot p) p.size p.size where
  pos := p.size_pos
  sup := h.sup p
  diff f g := by rw [S.rk_eq, S.rk_eq, mul_sub, h.len, h.len]

lemma mono : Monotone (slot p) := (h.interp p).mono

lemma zero : slot p 0 = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [S.rk_bot, S.rk_eq]
  apply nonpos_of_mul_nonpos_right _ p.size_pos
  rw [h.len, MP.mass_zero]
  exact min_le_right ..

lemma full (hone : S.len (⊤ : S.pred Mat.one) = 1)
    {f} (hf : p.size ≤ f.mass) : slot p f = ⊤ := by
  refine eq_of_le_of_rk_ge le_top ?_
  apply le_of_mul_le_mul_left _ p.size_pos
  rw [S.rk_eq, S.rk_eq, hone, h.len,mul_one]
  exact le_min le_rfl hf

end UnitMDS

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
