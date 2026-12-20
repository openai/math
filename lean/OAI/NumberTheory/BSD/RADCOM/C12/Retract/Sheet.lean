module

public import OAI.NumberTheory.BSD.RADCOM.Cat.Wt

/-!
# Retracts

`Retract X Y i p` expresses that `X` is a retract of `Y` along inclusion
`i` and projection `p`. `R.Sq S f g` expresses that `f` is a retract of
`g`, i.e. the arrows are well typed and both squares commute. Retracts of
short exact sequences remain short exact.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

open Arr Ob Cut

variable {C : Sheet} {X Y Z X' Y' Z' : C.Ob} {i j k p q r f g f' g' : C.Arr}

structure Retract (X Y : C.Ob) (i p : C.Arr) : Prop where
  left : i :ₒ X ⟶ Y
  right : p :ₒ Y ⟶ X
  comp : p ⊚ i = X.id

namespace Retract
variable (R : Retract X X' i p)

theorem refl (X : C.Ob) : Retract X X X.id X.id := ⟨by wt, by wt, by rwₒ [comp_id]⟩

section
include R

theorem mono : i.Mono :=
  mono_of_left_inv (R.left.src.symm ▸ R.comp)

theorem epi : p.Epi :=
  epi_of_right_inv (R.right.tgt.symm ▸ R.comp)

theorem comp_left : (i ⊚ p) ⊚ i = i := by rw [comp_assoc, R.comp, comp_id R.left.src]

theorem comp_right : p ⊚ i ⊚ p = p := by rw [← comp_assoc, R.comp, id_comp R.right.tgt]

theorem idem : (i ⊚ p) ⊚ i ⊚ p = i ⊚ p := by rw [← comp_assoc, R.comp_left]

theorem im : (i ⊚ p).im = i.im := R.epi.im_comp (R.right.tgt.trans R.left.src.symm)

theorem ker : (i ⊚ p).ker = p.ker := R.mono.ker_comp (R.right.tgt.trans R.left.src.symm)

theorem trans (S : Retract X' Y j q) : Retract X Y (j ⊚ i) (p ⊚ q) := by
  rcases R with ⟨a,b,c⟩
  rcases S with ⟨d,e,u⟩
  refine ⟨by wt, by wt, ?_⟩
  rwₒ [comp_assoc, ← comp_assoc q, u, id_comp, c]

theorem plus (S : Retract Y Y' j q) :
    Retract (X ⊞ Y) (X' ⊞ Y') (i ⊞ j) (p ⊞ q) := by
  rcases R with ⟨a,b,c⟩
  rcases S with ⟨d,e,u⟩
  refine ⟨by wt, by wt, ?_⟩
  rwₒ [plus_comp_plus, c, u, id_plus_id]

end

structure Sq (_R : Retract X X' i p) (_S : Retract Y Y' j q)
    (f f' : C.Arr) : Prop where
  on : f :ₒ X ⟶ Y
  on' : f' :ₒ X' ⟶ Y'
  left : j ⊚ f = f' ⊚ i
  right : f ⊚ p = q ⊚ f'

theorem sq_id : R.Sq R X.id X'.id :=
  ⟨by wt, by wt, by rw [comp_id R.left.src, id_comp R.left.tgt],
    by rw [id_comp R.right.tgt, comp_id R.right.src]⟩

theorem sq_slice (S : Retract Y Y' j q) (hf : f' :ₒ X' ⟶ Y')
    (h : f' ⊚ i ⊚ p = (j ⊚ q) ⊚ f') :
    R.Sq S (q ⊚ f' ⊚ i) f' := by
  have hi := R.left
  have hq := S.right
  refine ⟨by wt, hf, ?_, ?_⟩
  · rw [← comp_assoc, ← comp_assoc, ← h, comp_assoc, R.comp_left]
  · rw [comp_assoc, comp_assoc f', h, ← comp_assoc, S.comp_right]

namespace Sq
variable {R} {S : Retract Y Y' j q} {T : Retract Z Z' k r}

theorem eq_slice (h : R.Sq S f f') : f = q ⊚ f' ⊚ i := by
  rw [← h.left, ← comp_assoc, S.comp, id_comp h.on.tgt]

theorem eq_of_eq (h : R.Sq S f f') (e : R.Sq S g g') (u : f' = g') : f = g := by
  rw [h.eq_slice, e.eq_slice, u]

theorem comm (h : R.Sq S f f') : f' ⊚ i ⊚ p = (j ⊚ q) ⊚ f' := by
  rw [← comp_assoc, ← h.left, comp_assoc, h.right, comp_assoc]

theorem comp (hg : S.Sq T g g') (hf : R.Sq S f f') : R.Sq T (g ⊚ f) (g' ⊚ f') := by
  refine ⟨⟨hf.on.src,hg.on.tgt⟩, ⟨hf.on'.src,hg.on'.tgt⟩, ?_, ?_⟩
  · rw [← comp_assoc, hg.left, comp_assoc, hf.left, comp_assoc]
  · rw [comp_assoc, hf.right, ← comp_assoc, hg.right, comp_assoc]

theorem neg (hf : R.Sq S f f') : R.Sq S (-f) (-f') := by
  rcases hf with ⟨a,b,c,d⟩
  exact ⟨by wt, by wt, by rw [comp_neg, neg_comp, c], by rw [neg_comp, comp_neg, d]⟩

theorem add (hf : R.Sq S f f') (hg : R.Sq S g g') : R.Sq S (f+g) (f'+g') := by
  rcases hf with ⟨a,b,c,d⟩
  rcases hg with ⟨a',b',c',d'⟩
  exact ⟨by wt, by wt, by rwₒ [comp_add, add_comp, c, c'], by rwₒ [add_comp, comp_add, d, d']⟩

theorem pair (hf : R.Sq S f f') (hg : R.Sq T g g') :
    R.Sq (S.plus T) (f.pair g) (f'.pair g') := by
  rcases hf with ⟨a,b,c,d⟩
  rcases hg with ⟨a',b',c',d'⟩
  rcases S with ⟨_,_,_⟩
  rcases T with ⟨_,_,_⟩
  exact ⟨by wt, by wt, by rwₒ [plus_pair, pair_comp, c, c'],
    by rwₒ [pair_comp, plus_pair, d, d']⟩

theorem copair (hf : R.Sq T f f') (hg : S.Sq T g g') :
    (R.plus S).Sq T (f.copair g) (f'.copair g') := by
  rcases hf with ⟨a,b,c,d⟩
  rcases hg with ⟨a',b',c',d'⟩
  rcases R with ⟨_,_,_⟩
  rcases S with ⟨_,_,_⟩
  exact ⟨by wt, by wt, by rwₒ [comp_copair, copair_plus, c, c'],
    by rwₒ [copair_plus, comp_copair, d, d']⟩

theorem mono (hf : R.Sq S f f') (h : f'.Mono) : f.Mono := by
  apply Mono.of_comp (g := j)
  rw [hf.left]
  exact h.comp R.mono (R.left.tgt.trans hf.on'.src.symm)

theorem epi (hf : R.Sq S f f') (h : f'.Epi) : f.Epi := by
  apply Epi.of_comp (f := p)
  rw [hf.right]
  exact S.epi.comp h (hf.on'.tgt.trans S.right.src.symm)

theorem iso (hf : R.Sq S f f') (h : f'.Iso) : f.Iso := ⟨hf.mono h.1,hf.epi h.2⟩

end Sq
end Retract

variable {R : Retract X X' i p} {S : Retract Y Y' j q} {T : Retract Z Z' k r}

theorem Exact.retract (h : Exact f' g') (hf : R.Sq S f f') (hg : S.Sq T g g') :
    Exact f g := by
  refine .of_el (hf.on.tgt.trans hg.on.src.symm) (fun x _ => ?_) ?_
  · have H := (hg.comp hf).eq_slice
    rw [h.comp] at H
    change (g ⊚ f) x = 0
    rw [H]
    exact map_zero r.run
  · intro y hy hgy
    have hp := R.right
    have hj := S.left
    rcases hf with ⟨_,_,_,pf⟩
    rcases hg with ⟨_,_,ig,_⟩
    have : g' (j y) = 0 := by
      change (g' ⊚ j) y = 0
      rw [← ig, comp_apply, hgy, map_zero]
    obtain ⟨x,_,hx⟩ := h.lift (by wt) this
    refine ⟨p x, by wt, ?_⟩
    change (f ⊚ p) x = y
    rwₒ [pf, comp_apply, hx, ← comp_apply, S.comp, id_apply]

theorem ShortExact.retract (h : ShortExact f' g') (hf : R.Sq S f f') (hg : S.Sq T g g') :
    ShortExact f g :=
  ⟨h.toExact.retract hf hg, hf.mono h.mono, hg.epi h.epi⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet
