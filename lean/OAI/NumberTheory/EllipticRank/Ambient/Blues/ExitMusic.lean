module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Headset
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Rebound

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open DeskTheory
namespace Production.Panel
variable {P : Production} {S : P.Shape} (F : P.Panel S)
  {B : P.Shape} (x : P.Ore B)

variable [PrismAPI] [Spectrum.WAPI] [Laws P.theater.P]
    {I : Type} [Fintype I] {s : I → Stamp} {u : ℝ} {x}

/-- If stamps reach, a listener in the inset box which has silent colors
 simultaneously for these stamps has controlled hearing cost at that desk. -/
lemma washed_out (r : P.Reach s u) (cover : P.Curtained)
    {d : P.Row x} {f : B.Hom S}
    (h : F.Tight x (P.n * (u - P.fold)) f)
    (w : ∀ i, F.dye x f ∈ F.wash d (s i)) :
    P.tOh x d f ≤ Nat.card F.T * (1/(P.n : ℝ)) := by
  rw [tOh, div_le_iff₀ (P.stage.E_pos _),mul_assoc,← Gate.FSum.const]
  rw [show P.hear x f = F.record ∘ F.voiced x f from funext fun _ => (F.voiced_record ..).symm]
  apply (d.ctx.ent_comp_le _ _).trans
  apply (subadd d.ctx _).trans
  apply FSum.le
  intro j
  rw [←div_le_iff₀ (P.stage.E_pos _)]
  exact r.quiet cover.height (fun i => (P.shade_sing ..).mp (w i j)) (fun a => h a j)
