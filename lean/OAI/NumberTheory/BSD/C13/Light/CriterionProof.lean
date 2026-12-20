module

public import OAI.NumberTheory.BSD.C13.Light.Criterion
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.C06.Lex.Site
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.AG.Pos.Setup
public import OAI.NumberTheory.BSD.AG.Pos.Diag
import OAI.NumberTheory.BSD.C06.LexCut.Grid
import OAI.NumberTheory.BSD.C13.Frame.Good
import OAI.NumberTheory.BSD.C06.Lex.WidthGrid
import OAI.NumberTheory.BSD.C06.Lex.SquareChain
import OAI.NumberTheory.BSD.C12.BLex.Width

/-!
# Split rank criteria

For BSD. For inclusion and rationality, propagate the hypothesis
on marker diagonals to a full grid using equality of lengths.
For goodness, propagate from below using positive definite shifts.
-/

namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo)
open ShaFiniteness Stage Obj HeckeWeil.AR AG
open scoped ComplexOrder

namespace SplitRankProof

variable {E : Geo} {J : Scope} {C : Stage} {A : AC} {S : Split J}
variable {b : Axis → ℚ}

lemma grid (P : Width → Prop)
    (diag : ∀ ⦃a⦄, S.Positive (a-b) → P (S.diag a))
    (step : ∀ ⦃x i⦄, GoodWidthIn J x → i ∈ S.u → P x → P (x + 2 • i.sq)) :
    ∃ D, IsGrid J D ∧ ∀ x ∈ D, P x := by
  let D := {x | GoodWidthIn J x ∧ ∀ a, 0 ≤ a → P (x + S.diag a)}
  refine ⟨D, ⟨?_, fun _ hx => hx.1, ?_⟩, ?_⟩
  · refine ⟨_, S.good_diag (b+1), fun a ha => ?_⟩
    rw [← S.diag_add]
    apply diag
    rw [add_assoc, add_sub_cancel_left]
    exact fun i _ => add_pos_of_pos_of_nonneg one_pos (ha i)
  · intro x i hx hi
    refine ⟨hx.1.add (.step hi), fun a ha => ?_⟩
    rw [add_right_comm]
    rcases S.m_or_u hi with hi | hi
    · rw [add_assoc, ← S.diag_bump_two _ hi]
      refine hx.2 _ (add_nonneg ha (fun j => ?_))
      simp [Pi.single_apply]
      split <;> norm_num
    · exact step (hx.1.add (S.good_diag _)) hi (hx.2 a ha)
  · intro x hx
    simpa using hx.2 0 le_rfl

lemma mm (x : Width) {i : Axis} (hi : i ∈ S.u) :
    S.mm (x + 2 • i.sq) = S.mm x := by
  rw [map_add, S.mm_of_u (GoodWidthIn.step hi).2, add_zero]

variable [LexLength]

lemma good [stage.GradeAPI] [stage.PDDAPI] [LexSiteAPI] [C.Strict]
    (F : LexMod (widthChart E J) C) (h : F.Blind S)
    (ha : S.SepTwo b (fun a => (F.eval (S.diag a)).vol))
    (x : Width) (hx : S.inTail (S.diag b) x) :
    F.Good x := by
  obtain ⟨a, y, hp, hy, he, hd⟩ := hx.lower_diag
  exact (F.good_of_diagAffine hy.1 (h.diagAffine hp ha hy.1 he)).of_pd hx.1 hd

lemma le_grid [C.Strict] {F : LexMod (widthChart E J) C} {X Y : F.Cut}
    (h : F.Blind S)
    (ha : ∀ ⦃a⦄, S.Positive (a-b) → X.eval (S.diag a) ≤ Y.eval (S.diag a)) :
    ∃ D, IsGrid J D ∧ ∀ x ∈ D, X.eval x ≤ Y.eval x := by
  refine grid _ ha fun x i hx hi => ?_
  exact (X.eval_le_iff_of_blind Y h (hx.add (.step (S.u_sub hi))) hx (mm _ hi)).mpr

lemma rational_grid [MarkAPI] (F : BLex (widthChart E J) A)
    {X : F.gen.Cut} (h : F.gen.Blind S)
    (ha : ∀ ⦃a⦄, S.Positive (a-b) → (F.eval (S.diag a)).Good (X.eval (S.diag a))) :
    ∃ D, IsGrid J D ∧ ∀ x ∈ D, (F.eval x).Good (X.eval x) := by
  refine grid _ ha fun x i hx hi hX => ?_
  have hs := SquareStep.axis (S.u_sub hi)
  have hy := hx.add hs.good
  obtain ⟨s, hs, t, ht, nb⟩ := hs.pencil E
  have e := (F.gen.eq_of_pencil hx hy rfl hs ht nb
    (X.act_map_le ..) (X.act_map_le ..) (X.len_eq_of_blind h hy hx (mm x hi)).le).2
  rw [← e]
  exact (hX.map (F.act _ _ s)).sup (hX.map (F.act _ _ t))

end SplitRankProof

open SplitRankProof

public theorem splitRank [LexLength] [stage.GradeAPI] [stage.PDDAPI]
    [LexSiteAPI] [stage.SetupAPI] [MarkAPI] : SplitRank where
  good_of_sepTwo F h _ ha x := good F h ha x
  le_of_diag h b ha := by
    obtain ⟨D, hd, h⟩ := le_grid h ha
    exact LexMod.Cut.le_of_grid hd h
  rational_of_diag F _ h b ha := by
    obtain ⟨D, hd, h⟩ := rational_grid F h ha
    exact BLex.Rational.of_grid hd h

end OAI.NumberTheory.BSD
