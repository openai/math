module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.AFBasic

/-! # Evaluation kernels preserve joins-to-meets -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G}
variable [LengthComplete R.G]

theorem SlotOK.kernel_rat (hl : l.Valid) (ht : t.Valid)
    {w f} (h : l.SlotOK w f) (hw : 0 ≤ w) :
    (t.T w).Rational (l.kernel w f) :=
  h.regular.kernel_rat hl ht hw

namespace HasSlots

variable (h : l.HasSlots) (hl : l.Valid) (ht : t.Valid)
include h hl ht

theorem eval_ker_sup {w f g}
    (hw : 0 ≤ w) (hf : l.SlotOK w f) (hg : l.SlotOK w g) (hs : l.SlotOK w (f ⊔ g)) :
    (l.eval w (f ⊔ g)).ker = (l.eval w f).ker ⊓ (l.eval w g).ker := by
  rw [h.valid.eval_ker hs hw, h.valid.eval_ker hf hw, h.valid.eval_ker hg hw,
    (hl.kernel_laws ht hw).sup, (hf.kernel_rat hl ht hw).sat_inf (hg.kernel_rat hl ht hw)]

theorem res_monic {w f g}
    (hw : (f ⊔ g : Profile G).mass < w)
    (hf : l.SlotOK w f) (hg : l.SlotOK w g) (hs : l.SlotOK w (f ⊔ g)) :
    (bip.lift (l.slots.res w (f ⊔ g) f) (l.slots.res w (f ⊔ g) g)).Monic := by
  have pos : 0 ≤ w := (f ⊔ g).mass_nonneg.trans hw.le
  rw [Mor.monic_iff_ker]
  apply (h.valid.eval_epic hs hw).pull_injective
  rw [← Mor.ker_seq, Mor.pull_bot, bip.seq_lift,
    h.valid.eval_res ⟨hf,hs,le_sup_left⟩ pos,
    h.valid.eval_res ⟨hg,hs,le_sup_right⟩ pos, bip.ker_lift,
    h.eval_ker_sup hl ht pos hf hg hs]

end HasSlots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
