module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash.Gap
public import OAI.NumberTheory.Langlands.LatticeModifications.Apron
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Cost

/-! Plugging in the cargo. Depending only on the viewed arrow, surjectivity gap scales exactly. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash

open scoped Ac
open LatticeModifications Bench Filter

variable {B : Bench} {H : Heart} (e : B.Eye H)
  (P : Apron B.N) {X Y : B.N} {f g : B.Arr X Y}
  {f' g' : B.Arr (P.plug X) (P.plug Y)}

lemma seen (h : P.Sees B.A f f') :
    e.map (B.A.wl P.body f) ≫ₐ e.eval.map (P.fit Y).hom =
    e.eval.map (P.fit X).hom ≫ₐ e.map f' := by
  simpa only [Eye.map_seq, Eye.map_passive] using congrArg e.map h

lemma eq_sees (h : P.Sees B.A f f') (k : P.Sees B.A g g')
    (a : e.map f = e.map g) :
    e.map f' = e.map g' := by
  apply (e.eval.map_isIso (P.fit X).hom_isIso).cancel_left.mp
  rw [← seen e P h, ← seen e P k, e.map_wl, e.map_wl, a]

lemma gap_wl (Z : B.N) :
    gap (e.map (B.A.wl Z f)) = gap (e.map f) * B.rank Z := by
  have c := e.cost_wl Z f
  rw [Eye.cost, Eye.cost, div_mul_eq_mul_div,
    div_left_inj' e.scale_pos.ne'] at c
  rw [gap, gap, c, e.len_eval, e.len_eval, B.rank_tensor]
  ring

lemma gap_sees (h : P.Sees B.A f f') :
    gap (e.map f') = gap (e.map f) * B.rank P.body := by
  rw [← gap_wl]
  exact (gap_eq (e.eval.iso (P.fit X)) (e.eval.iso (P.fit Y)) (seen e P h)).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash
