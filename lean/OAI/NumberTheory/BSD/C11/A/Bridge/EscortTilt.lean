module

public import OAI.NumberTheory.BSD.C11.A.Bridge.Escort
public import OAI.NumberTheory.BSD.Prob.Degree.Tilt
import OAI.NumberTheory.BSD.C05.Flags.Push
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsPush

/-! Tilt through an escort. -/

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD

variable {L M : Type*} [RankLat L] [RankLat M]

namespace C11

open Degree Penalty

private lemma tilt_list {g : Levels} (D : Degree L) {A : F L} (hA : g.Supports A) :
    D.tilt A =
      (D.penalize (ofFamily g.jump fun i => cut A (g i.succ))).shift g.hi := by
  refine Degree.ext _ _ (fun _ => Iff.rfl) (fun x hx => ?_)
  rw [D.d_tilt hx, pair_comm, indic, hA.pair_ind_eq, (D.penalize _).d_shift hx, D.d_penalize hx,
    ofFamily_cost]
  simp only [max_eq_left (g.jump_pos _).le, gap_eq, inf_comm x, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, g.sum_jump]
  ring

namespace Escort

variable {D : Degree L} {E : Degree M} {f : L → M} (h : Escort f D E)
include h

public lemma penalize (p : Penalty L) :
    Escort f (D.penalize p) (E.penalize (p.push f)) where
  embed := h.embed
  agree x hx := by
    obtain ⟨hy,d⟩ := h.agree x hx
    refine ⟨hy,?_⟩
    rw [E.d_penalize hy, D.d_penalize hx, d, push_cost]
    simp only [h.embed.gap_eq, one_mul]
    rfl
  pressure t q := by
    rw [Degree.pressure, Degree.pressure, ← penalize_add, ← penalize_add, ← add_push]
    exact h.pressure t (p+q)

public lemma tilt {A : F L} (hA : ShaFiniteness.Simple A) :
    Escort f (D.tilt A) (E.tilt (pushF f A)) := by
  obtain ⟨g,hg⟩ := hA.levels
  have hg' : g.Supports (pushF f A) := hg.push h.embed.toPush
  rw [tilt_list D hg, tilt_list E hg']
  have r := (h.penalize (ofFamily g.jump fun i => cut A (g i.succ))).shifted g.hi
  simpa only [h.embed.toPush.cut_pushF, ofFamily_push] using r

public lemma put : E.put = D.put := by
  have hd := (h.agree _ D.reg_top).2
  rw [h.embed.top] at hd
  have hl := h.embed.len_eq ⊤
  rw [h.embed.top, one_mul] at hl
  funext s
  have ht : total M = total L := hl
  rw [put_eq, put_eq, h.call, hd, ht]

end Escort
end C11
end OAI.NumberTheory.BSD
