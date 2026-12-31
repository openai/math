module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.WickAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Cartridge.Tell
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.BlendIff

/-!
# Wick transfer over a cartridge
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open ID _root_.NumberField Filter
open scoped Finset

variable {μ L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {a : μ → ℝ}

/-- A wick-testing environment. -/
structure Kiln (a : μ → ℝ) (L : Type) [CompleteLattice L] [Ranked L] [CutOK L] where
  u : Ultrafilter ℕ
  hu : (u : Filter ℕ) ≤ atTop
  w : ℝ
  r : ℝ
  unit : r * breadth 0 a = 1
  clear : L → Prop
  anchor : L → ℝ → Prop
  c : Cartridge μ L
  tells : c.Tells u w a r
  bills {k m} : anchor k m → c.TellsAt u w a r k m
  ctop : clear ⊤
  cinf {x y} : clear x → clear y → clear (x ⊓ y)
  csite (i x t) : clear ((c.site i x).ge t)
  cpin (p t) : clear ((c.pin p).ge t)

namespace Kiln

variable (B : Kiln a L)

abbrev p := sky B.w
abbrev cut (d : Dial μ) (t : ℝ) := (B.c.eval d).ge t
abbrev lit (F : GField) (d : Dial μ) (t : ℝ) := d.lit B.u F B.p a t

private theorem aisle (f g : Score L) (s t : ℝ) :
    (f+g).ge (s+t) ≤ f.ge s ⊔ g.ge t := by
  let h := f.addConst (-s) ⊔ g.addConst (-t)
  have e : f.ge s ⊔ g.ge t = h.ge 0 := by simp [h]
  rw [e,h.ge_eq]
  refine le_iInf₂ fun r hr => ?_
  dsimp only [h]
  rw [Score.ge_sup,Score.ge_addConst,Score.ge_addConst]
  refine ((f+g).ge_le_gt (show (r - -s) + (r - -t) < s+t by linarith)).trans ?_
  rw [Score.gt_add]
  refine iSup₂_le fun z hz => ?_
  rcases le_or_gt (r - -s) z.1 with h|h
  · exact le_sup_of_le_left (inf_le_left.trans (f.ge_antitone h))
  · exact le_sup_of_le_right (inf_le_right.trans (g.ge_antitone (by linarith)))

variable [Finite μ] [SceneAPI]

theorem triangle {d e f : Dial μ} {r s t : ℝ}
    (h : ∀ᶠ F in atTop, ∀ x y, x+y < s+t →
      B.lit F d r ≤ B.lit F e x ⊔ B.lit F f y) :
    B.cut d r ≤ B.cut e s ⊔ B.cut f t :=
  (B.tells.ge_le B.hu (sky_width _) (h.mono fun _ hF =>
    (Dial.le_lit_plus_iff B.hu).mpr hF)).trans (aisle ..)

theorem align {d e : Dial μ} {s t : ℝ}
    (h : ∀ F, B.lit F d s = B.lit F e t) :
    B.cut d s = B.cut e t :=
  (B.tells.ge_le B.hu (sky_width _) (Eventually.of_forall fun F => (h F).le)).antisymm
    (B.tells.ge_le B.hu (sky_width _) (Eventually.of_forall fun F => (h F).ge))

end Kiln

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
