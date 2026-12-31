module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Kiln
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Tests

/-!
# Tag laws
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open ID _root_.NumberField Filter
open scoped Finset

variable {μ L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {a : μ → ℝ}

open Classical in
def label (d : Pin) : Dial μ :=
  if 0 < d then .pin d else .const 1

namespace Kiln

variable (B : Kiln a L) {d e : Pin}

theorem tag_eq (d : Pin) : tag B.c d = B.cut (label d) 1 := by
  unfold tag label cut
  split
  · rfl
  simp

theorem tag_clear (d : Pin) : B.clear (tag B.c d) := by
  unfold tag
  split
  · exact B.cpin ..
  exact B.ctop

theorem lit_label (F : GField) (hd : 0 ≤ d) :
    (label d).lit B.u F B.p a 1 = deck B.u F (B.p - d) a := by
  unfold label
  split
  · rw [Dial.lit_pin ‹_›,tuck,max_eq_left zero_le_one,one_smul]
  rename_i h
  rw [Dial.lit_const, ite_eq_left le_rfl, ← hd.eq_or_lt.resolve_right h, sub_zero]

variable [Finite μ] [SceneAPI]

theorem tag_sup (hd : 0 ≤ d) (he : 0 ≤ e) :
    tag B.c (d ⊔ e) = tag B.c d ⊓ tag B.c e := by
  rw [tag_eq,tag_eq,tag_eq]
  apply B.align (e:=Dial.min ..) (t:=1)
  intro F
  rw [lit,lit,Dial.lit_min,B.lit_label F (hd.trans le_sup_left),
    B.lit_label F hd,B.lit_label F he,deck_inf,sub_sup]

theorem tag_cut (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t) :
    tag B.c (t • d) = B.cut (.pin d) t := by
  rw [tag_eq]
  refine B.align fun F => ?_
  rw [lit,lit,B.lit_label F,Dial.lit_pin hd,tuck,max_eq_left ht]
  exact fun v => mul_nonneg ht (hd.le v)

theorem tag_rank (hd : 0 ≤ d) :
    rk (tag B.c d) = max (B.w - Pin.width d) 0 := by
  obtain ⟨F,hF,hF'⟩ := ((label (μ:=μ) d).eventually_over.and (B.p-d).eventually_galois).exists
  rw [tag_eq,cut,Cartridge.TellsFor.ge_rate (B.tells.part F) B.hu
     (sky_through _ _) (sky_width B.w) hF]
  change _ * rate _ ((label d).lit _ _ B.p _ _) = _
  rw [B.lit_label F hd,rate_deck B.hu hF',← mul_assoc,B.unit,map_sub,p,sky_width,one_mul]

theorem tag_gap (hd : 0 ≤ d) {k m} (hw : m ≤ B.w - Pin.width d)
    (hk : B.anchor k m) :
    gap (tag B.c d) k = m := by
  obtain ⟨F,hF,hF'⟩ := ((label (μ:=μ) d).eventually_over.and (B.p-d).eventually_galois).exists
  have hold : (label d).Holds B.u F B.p a 1 m B.r (gap (tag B.c d) k) := by
    rw [tag_eq]; exact B.bills hk _ _ hF (sky_through _ _) (sky_width _)
  have prop := hold.bounds _ hF' 0 a 1 (regular_one B.hu)
    (mem_over.mpr (Eventually.of_forall fun _ => overAt_one))
  dsimp only at prop
  rw [times_one,B.lit_label F hd,deck,gapW_of_le _ le_rfl,sub_zero,add_zero,
    debit,← mul_assoc,B.unit,map_sub,p,sky_width,min_eq_left (hw.trans (le_max_left ..)),one_mul] at prop
  exact prop.2.antisymm prop.1

end Kiln

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
