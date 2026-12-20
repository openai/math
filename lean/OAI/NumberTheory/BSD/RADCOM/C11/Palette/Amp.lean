module
public import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Amp
public import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Interchange
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Plus

/-!
# Amplification with a tensor spectator
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Ob Arr

variable {W : Coh} [W.Strict]
variable {S T X Y Z : W.G.Ob} {A B C : W.C.Ob}

omit [W.Strict] in
theorem Stable.isom_of_inc {ι : Type*} [Finite ι] {s t : W.G.Stack ι}
    {a b : ι → W.C.Ob} (h : W.Stable s a A) (k : W.Stable t b B)
    {g : ι → W.G.Arr} (hg : ∀ i, W.Isom (a i) (b i) (g i))
    {f} (hf : f :ₒ s.total ⟶ t.total)
    (comm : ∀ i, f ⊚ s.inc i = t.inc i ⊚ g i) :
    W.Isom A B f := by
  have hon := fun i => (hg i).on_form (h.part i) (k.part i)
  have eq := s.inc_ext hf (s.diag_on t g) (fun i => by rw [comm, s.diag_inc t hon])
  exact eq.symm ▸ h.isom_diag k hg

namespace Form

theorem amp_left_one (h : W.Form A (S * X)) :
    W.amp (X.oneCol.tensorLeft S) A = A := by
  have e : (X.oneCol.tensorLeft S).stack = (S * X).oneCol.stack := by
    refine Stack.ext_inc _ _ rfl rfl (funext fun i => ?_)
    exact (id_mul _ _).symm
  change W.total (X.oneCol.tensorLeft S).stack _ = A
  rw [e]
  exact h.amp_oneCol

theorem amp_left_plus (h : W.Form A (S * X)) (p q : X.Col) :
    W.Isom (W.amp ((p.plus q).tensorLeft S) A)
      (W.amp (p.tensorLeft S) A ⊞ W.amp (q.tensorLeft S) A)
      (S.mulPlus p.total q.total) := by
  have hp := h.stable_amp (p.tensorLeft S)
  have hq := h.stable_amp (q.tensorLeft S)
  refine (h.stable_amp _).isom_of_inc (hp.plus hq) (g := fun _ => (S*X).id)
    ?_ (mulPlus_on ..) ?_
  · rintro (_|_) <;> exact h.isom_id
  · rintro (i|i)
    · change _ ⊚ S.id * (p.total.inl q.total ⊚ p.inc i) =
        ((S*p.total).inl (S*q.total) ⊚ S.id * p.inc i) ⊚ _
      have ep := p.inc_on i
      rwₒ [comp_id]
      conv_lhs => rw [← id_comp (show S.id.tgt = S by wt)]
      rwₒ [comp_mul_comp, ← comp_assoc, mulPlus_inl]
    · change _ ⊚ S.id * (p.total.inr q.total ⊚ q.inc i) =
        ((S*p.total).inr (S*q.total) ⊚ S.id * q.inc i) ⊚ _
      have eq := q.inc_on i
      rwₒ [comp_id]
      conv_lhs => rw [← id_comp (show S.id.tgt = S by wt)]
      rwₒ [comp_mul_comp, ← comp_assoc, mulPlus_inr]

theorem amp_left_change (h : W.Form A (S * X)) (k : W.Form B (T * X))
    {g} (hg : g :ₒ S ⟶ T) (e : W.Isom A B (g * X.id)) (p : X.Col) :
    W.Isom (W.amp (p.tensorLeft S) A) (W.amp (p.tensorLeft T) B) (g * p.total.id) := by
  refine (h.stable_amp (p.tensorLeft S)).isom_of_inc (k.stable_amp (p.tensorLeft T)) (fun _ => e)
    (hg.mul (show p.total.id :ₒ p.total ⟶ p.total by wt)) ?_
  intro i
  change _ ⊚ S.id * p.inc i = T.id * p.inc i ⊚ _
  have ep := p.inc_on i
  rwₒ [← comp_mul_comp, ← comp_mul_comp, id_comp, id_comp, comp_id, comp_id]

theorem amp_left_box {f} (hf : f :ₒ Z ⟶ X * Y) (hi : f.Iso)
    (ha : W.Form A (S * X)) (hb : W.Form B (T * Y))
    (hc : W.Form C ((S*T) * Z))
    (e : W.Isom C (A * B) (S.interchange T X Y ⊚ (S*T).id * f))
    (p : X.Col) (q : Y.Col) :
    W.Isom (W.amp (((columnBox hf hi).box p q).tensorLeft (S*T)) C)
      (W.amp (p.tensorLeft S) A * W.amp (q.tensorLeft T) B)
      (S.interchange T p.total q.total) := by
  refine (hc.stable_amp _).isom_of_inc
    ((ha.stable_amp (p.tensorLeft S)).tensor (hb.stable_amp (q.tensorLeft T)))
    (fun _ => e) (interchange_on ..) ?_
  intro i
  change _ ⊚ (S*T).id * (p.inc i.1 * q.inc i.2 ⊚ f) =
    (S.id * p.inc i.1) * (T.id * q.inc i.2) ⊚ _
  have p1 := p.inc_on i.1
  have p2 := q.inc_on i.2
  rwₒ [← comp_assoc, ← interchange_nat_on (show S.id :ₒ S ⟶ S by wt)
    (show T.id :ₒ T ⟶ T by wt) p1 p2, comp_assoc,
    ← Ob.id_mul, ← comp_mul_comp, id_comp]

end Form
end OAI.NumberTheory.BSD.RADCOM.Coh
