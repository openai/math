module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Vine
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.ScoreProd2
import OAI.NumberTheory.Langlands.IsoA.MapFlag

/-!
# Vine equations through sums and annexation
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open scoped Ac
open MeasureTheory Tile bip

variable {O : Arith} {I : O.B → Type} {x : Run I} {h : Hub O} {H K : h.R.G}
  {s : Sheet h.F I H} {r : Reach x h @s} {A : O.B}

theorem Mirrors.annex (m : Mirrors r A) (B : O.B) : Mirrors (r.annex B) A := by
  let f : RankHom (Sb (H ⊗ₒ h.F A)) (Sb ((H ⊗ₒ h.F B) ⊗ₒ h.F A)) :=
    (h.F.joiner H B A).symm.rankHom.comp (broadcast h.F B)
  have fc (p) : f p = Tile.annex h.F B p := rfl
  have eq (u : Vine x A) : u.read (r.annex B) = f.mapScore2 (u.read r) := by
    induction u with
    | atom a =>
      refine Score2.ext (funext fun t => ?_)
      rw [Vine.read, Vine.read, a.ge_read]
      exact ((congrArg f (a.ge_read r t)).trans (fc _)).symm
    | add u v ih jh =>
      rw [Vine.read, Vine.read, ih, jh]
      exact Score2.toScore_injective (f.mapScore_add ..).symm
  refine ⟨?_, fun hu hv e => by rw [eq, eq, m.eq hu hv e]⟩
  intro u hu D p
  refine le_trans (le_of_eq ?_) (m.flat hu (pack h.F H B D p))
  rw [eq, (test_density ..).2, (test_density ..).2]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have eg : (f.mapScore2 (u.read r)).ge t = _ := fc ((u.read r).ge t)
  rw [density, density, eg, ← rk_pack, pack_rect_annex,
    (plates h.F H).rk_map_hom, rk_pack]

private def joint (z : h.Flag H A) (w : h.Flag K A) : h.Flag (bip H K) A :=
  ((tRight (h.F A)).bipIso H K).symm.rankHom.mapScore2 (z.prod w)

private theorem ge_joint (z : h.Flag H A) (w : h.Flag K A) (t : ℝ) :
    (joint z w).ge t = Tile.merge h.F (z.ge t) (w.ge t) :=
  ((tRight (h.F A)).prodSb_eq ..).symm

private theorem joint_add (z z' : h.Flag H A) (w w' : h.Flag K A) :
    joint (z + z') (w + w') = joint z w + joint z' w' := by
  have e : (z + z').prod (w + w') = z.prod w + z'.prod w' :=
    Score2.toScore_injective (Score.prod_add ..)
  unfold joint
  rw [e]
  exact Score2.toScore_injective (RankHom.mapScore_add ..)

private theorem joint_flat {z : h.Flag H A} {w : h.Flag K A}
    (hz : Flat h.F z) (hw : Flat h.F w) : Flat h.F (joint z w) := by
  intro B p
  refine le_trans ?_ (add_nonpos (hz (back h.F inl p)) (hw (send h.F snd p)))
  obtain ⟨i,e⟩ := test_density h.F (joint z w) p
  obtain ⟨j,f⟩ := test_density h.F z (back h.F inl p)
  obtain ⟨k,g⟩ := test_density h.F w (send h.F snd p)
  rw [e, f, g, ← integral_add j k]
  apply integral_mono i (j.add k)
  intro t
  dsimp only [Pi.add_apply]
  rw [density, density, density, ge_joint, sub_add_sub_comm, ite_add_ite,
    add_zero, rk_split h.F p, add_mul]
  exact sub_le_sub (rk_rect_merge_le ..) le_rfl

theorem Mirrors.merge {q : Sheet h.F I K} {r' : Reach x h @q}
    (m : Mirrors r A) (n : Mirrors r' A) : Mirrors (r.merge r') A := by
  have eq (u : Vine x A) : u.read (r.merge r') = joint (u.read r) (u.read r') := by
    induction u with
    | atom a =>
      refine Score2.ext (funext fun t => ?_)
      rw [Vine.read, Vine.read, Vine.read, ge_joint, a.ge_read, a.ge_read, a.ge_read]
    | add u v ih jh =>
      rw [Vine.read, Vine.read, Vine.read, ih, jh, joint_add]
  exact {
    flat hu := by rw [eq]; exact joint_flat (m.flat hu) (n.flat hu)
    eq hu hv e := by rw [eq, eq, m.eq hu hv e, n.eq hu hv e] }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
