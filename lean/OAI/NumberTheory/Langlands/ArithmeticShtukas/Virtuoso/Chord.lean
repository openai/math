module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso.Coda
public import OAI.NumberTheory.Langlands.Spec
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Graphs that stay graphs under flat specialization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso

open scoped Ac

variable {C : Ac} [Tensor C] {S T : WireSys C} {X Y : C}

/-- Specialization with flat outputs. -/
structure Tone (S T : WireSys C) extends S.Spec T where
  flat {X : C} (x : S.pred X) : T.Flat (sp x)

def Tone.pre {S' : WireSys C} (s : Tone S T) (i : S'.Emb S) : Tone S' T where
  toSpec := s.toSpec.comp i.spec
  flat _ := s.flat _

theorem Tone.mass (s : Tone S T) : T.mass = S.mass := by
  funext X
  simpa only [s.sp_top] using! s.rk_sp (⊤ : S.pred X)

structure Chord (r : S.pred (bip X Y)) : Prop where
  rank : rk r = S.mass X
  fst {T : WireSys C} (s : Tone S T) : T.map bip.fst (s.sp r) = ⊤

theorem Chord.emb {r : S.pred (bip X Y)} (h : Chord r) (i : S.Emb T) : Chord (i r) where
  rank := by rw [i.rk_app, h.rank, i.mass_eq]
  fst s := h.fst (s.pre i)

theorem Coda.chord [S.Independent] (c : Coda S) : Chord c.rel where
  rank := c.rk_rel
  fst {T} s := by
    apply top_unique
    have h : T.map c.f (T.ten.cyl c.W (s.sp c.x)) ≤ s.sp c.rel := by
      rw [← s.sp_cyl]
      exact s.inc _ le_rfl
    rw [← c.fst T s.mass (s.sp c.x) (by rw [s.rk_sp, c.massY]) (s.flat _)]
    exact T.map_mono _ h

abbrev bow (p : Mor X Y) (x : S.pred X) : S.pred (bip Y X) :=
  S.map (bip.lift p (aid X)) x

theorem bow_snd (p : Mor X Y) (x : S.pred X) : S.map bip.snd (bow p x) = x := by
  rw [bow, ← S.map_seq, bip.lift_snd, S.map_aid]

theorem bow_emb (i : S.Emb T) (p : Mor X Y) (x : S.pred X) :
    i (bow p x) = bow p (i x) := i.app_map _ _

theorem bow_chord (tr : UniversalTransverse S.mass) (x : S.pred X) :
    ∃ (W Y : C) (p : Mor (X ⊗ₒ W) Y), S.mass W = 1 ∧ Chord (bow p (S.ten.cyl W x)) := by
  obtain ⟨Y, hY⟩ := tr.all_sizes _ (S.rk_nonneg x)
  obtain ⟨W, p, hW, hp⟩ := tr.projection X Y
  refine ⟨W, _, p, hW, ?_, ?_⟩
  · have le := rk_map_le bip.snd (bow p (S.ten.cyl W x))
    rw [bow_snd] at le
    rw [le_antisymm (rk_map_le _ _) le, S.rk_cyl, S.mass_tensor, hY]
  · intro T s
    have le : bow p (T.ten.cyl W (s.sp x)) ≤ s.sp (bow p (S.ten.cyl W x)) := by
      rw [← s.sp_cyl]
      exact s.inc _ le_rfl
    apply top_unique
    refine le_trans ?_ (T.map_mono _ le)
    rw [bow, ← T.map_seq, bip.lift_fst]
    refine (eq_of_le_of_rk_ge le_top ?_).ge
    rw [hp T s.mass _ (s.flat x), T.rk_top, s.mass, S.mass_tensor, hW, mul_one,
      s.rk_sp, hY, min_self]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso
