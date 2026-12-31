module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Era
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Trip.Corners
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Span
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Apart
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rudder.ErasePixel

/-! Sharp guard, payment and testing rectangle pullback. -/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

/-! Uniform sharp coefficient on expiry charge in stamp guards. -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

open Studio Scale
open scoped Slices

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable (era : Pixel.EraAPI K)
variable {I : ℕ → Type} {E : HS I K} {c : HT I} {r : ℝ} {h : HB I}
  {R : Type} [Ring R] {P : Panel K} {F : Fabric R (HD I K)} {x y : ℕ}

include era

lemma spray (use : P.Use F) (ne : x ≠ y) (dab : E.Dab c r h)
    (S : Finset (Place ℚ)) :
    ∃ C : ℝ, ∀ {a b : HB I}, 0 ≤ b → 100 * (HB.const I C * h + c.back * b) ≤ a →
      F.Guard (insert (mark y (HP.stamp S b)) {seam x y E})
        (mark x (HP.stamp S a)) := by
  obtain ⟨C, hC, hS⟩ := Rudder.max_period S
  refine ⟨C, fun {a b} hb ha => ?_⟩
  rw [Set.pair_comm]
  apply use.guard (.seam_mark ne dab.nonneg (HP.stamp_nonneg _ hb) dab.short)
  ultra [dab, hb, ha] with n dn bn an i
  exact Rudder.erase_pixel era ne (dn i) hC hS (bn i) (an i)

lemma can_spray (use : P.Use F) (ne : x ≠ y) (dab : E.Dab c r h)
    (S : Finset (Place ℚ)) {b : HB I} (hb : 0 ≤ b) :
    ∃ a : HB I, 0 ≤ a ∧
      F.Guard (insert (mark y (HP.stamp S b)) {seam x y E})
        (mark x (HP.stamp S a)) := by
  obtain ⟨_, q⟩ := spray era use ne dab S
  exact ⟨_, le_sup_left, q hb le_sup_right⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

/-! Payment across the edge. -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

open Studio Scale
open scoped Slices

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace Trip

variable {I : Batch} {t : Trip K I}
  {R : Type} [Ring R] {P : Panel K} {F : Fabric R (HD I K)}

namespace Road

variable (h : t.Road) (era : Pixel.EraAPI K) (use : P.Use F)
include h

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma cut_nonneg : 0 ≤ t.cut := seam_nonneg h.dab.nonneg

include use

lemma regular (i) {p : HP I K} (hp : 0 ≤ p) :
    F.Monic {t.cut} (mark i p) :=
  use.monic (.mark_seam h.ne hp h.dab.nonneg h.dab.short)

lemma monic (i) {a} (ha : 0 ≤ a) : F.Monic {t.cut} (t.stamp i a) :=
  h.regular use i (HP.stamp_nonneg _ ha)

include era

lemma ferry : F.Guard (insert (t.stamp t.x (3*t.p^10)) {t.cut}) (t.stamp t.y (t.q^10)) := by
  obtain ⟨C, cross⟩ := spray era use h.ne.symm h.dab.turn t.S
  rw [seam_turn, HT.back_neg] at cross
  exact cross (mul_nonneg (by norm_num) (h.swell _)) (h.headwind C)

lemma freeze_guard :
    F.Guard (insert (t.stamp t.y (t.p^3)) {t.cut}) (t.stamp t.x (t.p^5)) := by
  obtain ⟨C, cross⟩ := spray era use h.ne h.dab t.S
  exact cross (h.swell _) (h.speedy.backward C)

lemma paid : t.d.Paid F t.x t.y t.l t.k := by
  have relay := (h.monic use t.x (mul_nonneg (by norm_num) (h.swell _))).relay_ok
      (h.ferry era use)
  refine ⟨_, _, _, relay, ?_, ?_, h.allowance⟩ <;> simp [stamp]

end Road

end Trip
end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

/-! Pullback of the testing rectangle. -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

open Studio Scale
open scoped Slices

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace Trip

variable {I : Batch} {t : Trip K I}
  {R : Type} [Ring R] {P : Panel K} {F : Fabric R (HD I K)}

namespace Road

variable (h : t.Road) (use : P.Use F)
include h use

lemma apart_spend (i : ℕ) (u : HP I K) (nn : 0 ≤ t.d.spend i u)
    {a : HB I} (ha : 0 ≤ a) :
    Apart F {t.cut} (t.stamp i a) (t.d.spend i u) := by
  have tn := mark_nonneg.mp nn
  apply apart_crt (h.monic use i ha) (h.regular use i tn)
  apply use.loom.covered
  rw [inf_comm]
  apply HP.tag_inf_stamp
  · exact Filter.Eventually.of_forall fun _ _ => (Infinite.exists_notMem_finset t.S).choose_spec
  · simpa only [HP.width_tag, map_zero] using HP.width_mono tn
  · exact ha

variable (era : Pixel.EraAPI K)
include era

lemma apart_x {a : HB I} (ha : 0 ≤ a) :
    Apart F {t.cut} (t.stamp t.x a) t.lag := by
  obtain ⟨c, hc, pay⟩ := can_spray era use h.ne.symm h.dab.turn t.S ha
  rw [seam_turn] at pay
  have x := h.apart_spend use _ _ h.ax_pos ha
  have y := (h.apart_spend use _ _ h.ay_pos hc).guard (h.monic use t.x ha) pay
  exact (x.add_right x).add_right (y.add_right y)

lemma apart_y {a : HB I} (ha : 0 ≤ a) :
    Apart F {t.cut} (t.stamp t.y a) t.lag := by
  obtain ⟨c, hc, pay⟩ := can_spray era use h.ne h.dab t.S ha
  have x := (h.apart_spend use _ _ h.ax_pos hc).guard (h.monic use t.y ha) pay
  have y := h.apart_spend use _ _ h.ay_pos ha
  exact (x.add_right x).add_right (y.add_right y)

lemma apart_dx : Apart F {t.cut} t.dx t.lag := by
  have hx := h.apart_x use era (h.valid.window_width I t.x)
  have le := h.valid.bound_head I t.x
  exact ⟨hx.left.of_le h.head_pos le, hx.right, hx.clean.of_le h.head_pos le⟩

end Road

namespace Run

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma box (h : t.Run) : Box t.bx t.g t.w t.v :=
  ⟨h.bx_g, h.bx_w, h.g_v, h.w_v⟩

lemma apart (h : t.Run) (era : Pixel.EraAPI K) (use : P.Use F) :
    Apart F {t.cut} (t.g - t.bx) t.lag := by
  have e : t.g - t.bx =
      t.dx + t.stamp t.x (t.p^10) + t.stamp t.x t.sun + t.stamp t.y t.sun := by
    rw [h.toRoad.bx_eq]
    change t.base + _ + _ - (t.base - t.dx - _) = _
    abel
  rw [e]
  exact (((h.toRoad.apart_dx use era).add_left
      (h.toRoad.apart_x use era (h.toRoad.swell _))).add_left
      (h.toRoad.apart_x use era h.sun_pos)).add_left
      (h.toRoad.apart_y use era h.sun_pos)

lemma pullback (h : t.Run) (era : Pixel.EraAPI K) (use : P.Use F) :
    (h.box.cross F {t.cut}).Pullback :=
  (h.apart era use).pullback h.box rfl (by unfold v w; abel) (by unfold v; abel)

end Run

end Trip
end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing
