module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Anti.Clash
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Anti.GazeVal
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Anti.ClashUpper
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Part
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.FocusProof

/-!
# Endpoint test transport. The clash contradiction.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Paired.Player.Clash

open Sheet Ob Arr Coh

variable {T : Tower} {W : Coh} [W.Zonal] [EvalTheory] {J : Type}
  {m : Matchup T W J} {L H : Player m}
  {f : HMat ℕ → W.C.Arr} {s : ℝ}

private lemma hit_of_part
    {r : RP} {A : W.C.Ob} {U V : W.C.Cut} {S : Zone r}
    {ω : (W.place r).Ev} (loc : (W.place r).Local A)
    (mem : ω.focus ∈ S) (u : U ≤ A.full) (h : W.part S A U ≤ V) :
    ω.len.gap U V ≤ 0 := by
  rw [ω.len.gap_eq, ← ω.len_part_of_mem loc mem u]
  exact sub_nonpos.mpr (ω.len.mono (((ω.local_full loc).of_le u).inf_left)
    (le_inf (W.part_le S loc U) h))

omit [EvalTheory] in
private lemma zone_map
    {r : RP} {A A' B C : W.C.Ob} {g : W.C.Arr}
    {U U' I V Z : W.C.Cut} {S : Zone r}
    (loc : (W.place r).Local A) (loc' : (W.place r).Local A')
    (on : g :ₒ A' ⟶ A)
    (u : U' ≤ A'.full) (v : V ≤ C.full)
    (i : I ≤ A'.cross C U' V)
    (le : (g ⊚ W.project S A').map U' ≤ U) :
    W.part S (A*B*C) ((g * C.swap B).map (I * B.full)) ≤
      (A*B).cross C (A.cross B U Z) V := by
  have n := W.project_natural S loc' loc on
  rwₒ [part, ← map_comp, mul_assoc A B, W.project_left S loc, ← comp_mul_comp,
    id_comp, n, cross_assoc]
  have small : I * B.full ≤ A'.cross (C*B) U' (C.cross B V ⊥) := by
    rw [← cross_assoc, cross_bot_right]
    exact mul_le_mul' i le_rfl
  have m := map_mul_cross_le (f := g ⊚ W.project S A') (g := C.swap B)
    (U := U') (by wt) (V := C.cross B V ⊥) (by wt)
  rw [src_comp, tgt_comp, (W.project_on S A').src, on.tgt, src_swap, tgt_swap, map_swap_cross v bot_le] at m
  exact (map_mono _ small).trans (m.trans
    (cross_mono _ _ le (cross_mono _ _ bot_le le_rfl)))

private lemma seen (c : L.Clash H f s) (j) :
    ∃ i, m.ω.len.gap (L.joint H f m.finish)
        ((L.endY * L.z).cross H.z (L.endY.cross L.z (L.up.rect j) (L.across.rect j))
          (H.across.rect i)) ≤ 0 := by
  obtain ⟨i,S,mem,le⟩ := c.link.matchRect j
  have hd := c.duration.le
  have loc := (L.killed_plus H hd m.finish).isLocal
  refine ⟨i, hit_of_part loc mem (c.link.joint_le c.lo c.hi.finish) ?_⟩
  rw [joint, W.part_sup]
  apply sup_le
  · exact (W.part_le S loc _).trans ((mul_le_mul' (c.lo.seen j) le_rfl).trans le_sup_left)
  · exact zone_map (L.killed_y hd _).isLocal (H.killed_y hd _).isLocal
      (c.link.hom.on c.hi.finish) (c.hi.up.rect_le i) (c.hi.across.rect_le i) (c.hi.seen i) le

public lemma impossible [Infinite J] [T.Laws] [Pen.Steps] (c : L.Clash H f s) : False := by
  have lower := triple m.ω c.duration.le c.lo.end_bundle c.lo.horiz_bundle c.hi.horiz_bundle
    c.lo.up c.lo.across c.hi.across (c.link.joint_le c.lo c.hi.finish) c.seen
  have le := lower.trans c.upper
  rw [c.final] at le
  have pos := mul_pos (mul_pos (mul_pos c.duration c.pos) c.lo.horiz_pos) c.hi.horiz_pos
  norm_num [wide,copies] at le
  linarith only [pos,le]

end OAI.NumberTheory.BSD.RADCOM.Paired.Player.Clash
