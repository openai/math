module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Trio
import OAI.NumberTheory.Langlands.Score.ThresholdSum

/-! Cellwise cuts for the lower bound. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)

open FundamentalCurve.Toric Terrace Tile
variable [Venue B] {t} {ι : Type} {k : Keys t ι}
  {E U : B.R.Bundle}

namespace Trio
variable (r : Trio k E U)

abbrev part (i a) := (r.u i).ge (a-r.b)
abbrev pale (i a) := (r.lo i).ge (a-r.b)
abbrev quiet (i a) := ambL E U (r.pale i a)
abbrev dark (i a) := (r.hi i).ge (a-r.b)

abbrev tip (i a x) := (r.bonus i x).ge (a+r.pen-r.b)
def echo (i a) := (r.part i a ⊓ ambR E U (r.alt i)) ⊓ r.tip i a r.mark

def noise (i a) := rdist (r.tip i a r.mark) (r.tip i a (r.alt i))

lemma perk (i a x) :
    r.tip i a x = r.part i (a+r.pen) ⊔ r.part i a ⊓ ambR E U x := by
  rw [tip,bonus,Score.ge_add_scale_ind _ _ r.ppen,
    show a+r.pen-r.b-r.pen=a-r.b by ring]

lemma echo_size (h : r.Fitting) (i a) :
    r.frac * rk (r.part i a) - r.noise i a ≤ rk (r.echo i a) := by
  rw [← h.share,echo, sub_le_comm,←gap,noise,rdist_comm]
  exact le_trans (gap_mono_left (by rw [r.perk]; exact le_sup_right) _) (gap_le_rdist ..)

lemma pale_tip (i a) : r.quiet i a ≤ r.tip i a r.mark := by
  rw [perk]
  refine le_trans ?_ le_sup_left
  rw [part,show a+r.pen-r.b=a-r.b+r.pen by ring]
  exact r.floor ..

lemma echo_alt (i a) : r.echo i a ≤ (r.dark i a).tensor (r.alt i) := by
  rw [← amb_inf E U]
  exact inf_le_left.trans (inf_le_inf (r.roof ..) le_rfl)

lemma front (h : r.Fitting) (i a) {x k'} (m : Part U x k') :
    r.frac * rk (r.part i a) + (k'-r.frac)*rk (r.quiet i a) - r.noise i a ≤
      rk (r.echo i a ⊔ (r.pale i a).tensor x) := by
  rw [add_sub_right_comm]
  exact (add_le_add (r.echo_size h i a) le_rfl).trans
    (Tile.fee (h.portion i) m _ (inf_le_left.trans inf_le_right))

lemma soft (I i a) :
    (k.cell I 0 i).tensor (r.tip i a r.mark) ≤ r.dry I a := by
  have head (x) :
      (k.cell I 0 i).tensor (r.part i x) ≤ r.main x I 0 := by
    unfold main Keys.music Keys.finger etch
    exact le_iSup_of_le i le_rfl
  rw [r.perk,Sb.tensor_sup]
  apply sup_le ((head _).trans le_sup_left)
  refine le_trans (le_inf ((Sb.tensor_mono le_rfl inf_le_left).trans (head _)) ?_) le_sup_right
  exact (Sb.tensor_mono le_top inf_le_right).trans (ambR_eq _ _ _).ge

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Trio
