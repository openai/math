module
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.AlgebraTask
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.RectLimit
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Below
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Kernel
import OAI.NumberTheory.BSD.RADCOM.Cat.Meets.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Algebra and continuity of diagonals
-/

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Ob Arr Filter Topology

namespace Kernel


variable {W : Coh} [W.Metric] {G : QGroup}
variable {T S : Kernel W G} (hT : T.Basic) (hS : S.Basic)

omit [W.Metric] in
private theorem zero_rect {F H : Profile G} (r : (0 : Profile G).Rect F H) :
    F = 0 ∨ H = 0 := by
  by_cases h : ∃ x, 0 < F x
  · obtain ⟨x, hx⟩ := h
    right
    ext y
    refine le_antisymm ?_ (H.nonneg y)
    by_contra! hy
    have he := r hx hy
    rw [Profile.zero_apply, mul_zero] at he
    exact (add_pos (mul_pos x.R_pos hx) (mul_pos y.R_pos hy)).not_ge he
  · left
    push Not at h
    ext x
    exact le_antisymm (h x) (F.nonneg x)

include hT hS

private theorem continuous_diag
    {p : ℕ → Profile G} {P : Profile G} (hp : ∀ n, (p n).Lsc)
    (hm : Monotone p) (hl : ∀ z, Tendsto (fun n => p n z) atTop (𝓝 (P z))) :
    Tendsto (fun n => T.diag S (p n)) atTop (𝓝 (T.diag S P)) := by
  suffices T.diag S P = ⨅ n, T.diag S (p n) by
    rw [this]
    exact tendsto_atTop_ciInf (fun _ _ h => T.diag_antitone S (hm h)) (by bddDefault)
  set U := ⨅ n, T.diag S (p n)
  apply le_antisymm
  · exact le_ciInf fun n =>
      T.diag_antitone S (fun z => Monotone.ge_of_tendsto (fun _ _ h => hm h z) (hl z) n)
  · apply T.le_diag
    intro F H r
    have hc : IsClosed {q : Profile G × Profile G | U ≤ T.rect S q.1 q.2} :=
      isClosed_le continuous_const ((hT.continuous_ker.comp continuous_fst).obCross _ _
        (hS.continuous_ker.comp continuous_snd))
    change (F,H) ∈ {q : Profile G × Profile G | U ≤ T.rect S q.1 q.2}
    refine closure_minimal ?_ hc (r.mem_closure hp hm hl)
    rintro q ⟨-, -, n, hn⟩
    exact (show U ≤ T.diag S (p n) from ciInf_le (by bddDefault) n).trans
      (T.diag_le_rect S hn)

/-- Proof of algebraic properties. -/
private theorem algebra [W.Strict] : T.DiagAlgebra S := by
  have rect_le (F H : Profile G) : T.rect S F H ≤ ((W.η.ob T.obj) * (W.η.ob S.obj)).full :=
    cross_le_full (hT.ker_le _) (hS.ker_le _)
  have diag_le (P : Profile G) : T.diag S P ≤ (W.η.ob (T.obj*S.obj)).full := by
    rw [W.η.ob_mulT]
    exact (T.diag_le_rect S (default : P.Box).rect).trans (rect_le ..)
  refine ⟨diag_le, ?_, ?_, fun hp hm hl => continuous_diag hT hS hp hm hl,
    ?_, ?_, ?_, ?_⟩
  · refine le_antisymm (diag_le 0) (T.le_diag S ?_)
    intro F H r
    rw [W.η.ob_mulT, rect, Coh.cyl]
    rcases zero_rect r with rfl | rfl
    · rw [hT.ker_zero, cross_full_left _ (hS.ker_le _)]
    · rw [hS.ker_zero, cross_full_right (hT.ker_le _)]
  · intro P
    have e (F H : Profile G) :
        ((W.η.ob T.obj).swap (W.η.ob S.obj)).map (T.rect S F H) = S.rect T H F :=
      map_swap_cross (hT.ker_le _) (hS.ker_le _)
    apply le_antisymm
    · apply S.le_diag
      intro H F r
      rw [← e]
      have r' := r.rev
      rw [Profile.rev_rev] at r'
      exact map_mono _ (T.diag_le_rect S r')
    · conv_rhs => rw [diag]
      rw [(iso_swap ..).mono.map_iInf]
      apply le_ciInf
      intro b
      rw [e]
      exact S.diag_le_rect T b.rect.rev
  · intro T' _ f hf hk P
    apply T'.le_diag
    intro F H r
    refine (map_mono _ (T.diag_le_rect S r)).trans ?_
    have e := map_mul_cross_le (f := f) (g := (W.η.ob S.obj).id)
      (hf.src.symm ▸ hT.ker_le F) ((src_id (W.η.ob S.obj)).symm ▸ hS.ker_le H)
    rw [hf.src, hf.tgt, src_id, tgt_id, Ob.map_id, inf_eq_left.mpr (hS.ker_le _)] at e
    exact e.trans (cross_mono _ _ (hk F) le_rfl)
  · intro T' hT' f hf hk P
    rw [diag, Arr.comap_iInf, diag]
    apply iInf_congr
    intro b
    have e := comap_mul_id_cross (f := f)
      (hf.tgt.symm ▸ hT'.ker_le b.left) (hS.ker_le b.right)
    rw [hf.src, hf.tgt, hk] at e
    exact e
  · intro T' S' _ _ f g hf hi hk hg hj hl P
    rw [diag, (hi.mul hj).mono.map_iInf, diag]
    apply iInf_congr
    intro b
    have e := hi.epi.map_mul_cross hj.epi
      (hf.src.symm ▸ hT.ker_le b.left) (hg.src.symm ▸ hS.ker_le b.right)
    rw [hf.src, hf.tgt, hg.src, hg.tgt, hk, hl] at e
    exact e
  · intro A P
    rw [diag, diag, Cut.mul_iInf_cut le_rfl (fun _ => rect_le ..)]
    apply iInf_congr
    intro b
    rw [rect, Coh.cyl, amplify_ker, amplify_obj, W.η.ob_mulT,
      ← cross_bot_left, cross_assoc, cross_bot_left]
    rfl

end Kernel

public theorem algebraTheory : C08.AlgebraTheory where
  diag_algebra hT hS := Kernel.algebra hT hS

end OAI.NumberTheory.BSD.RADCOM
