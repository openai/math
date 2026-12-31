module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ConjugationTor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ConjugationPlace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalWindowCut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalEval

/-!
# Conjugation: compatibility on windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Conjugation

open scoped Ac

variable {R : Arith} {S R' S' : Arith}

variable {r : Reversal R R'} {s : Reversal S S'}
  {m : TMap R S} {n : TMap R' S'}
  (z : Conjugation r s m n)

variable {v : R.Place} {w : S.Place} {v' : R'.Place} {w' : S'.Place}
  {p q : ℝ → ℝ → Prop} (hr : r.Reflects v v') (hs : s.Reflects w w')
  (hm : m.Reshape p v w) (hn : n.Reshape q v' w')
  {a b c d a' b' c' d' : ℝ} (ha : p a a') (hb : p b b') (hc : q c c') (hd : q d d')
  (had : a + d = 0) (hbc : b + c = 0) (had' : a' + d' = 0) (hbc' : b' + c' = 0)
  (A : R.Bundle) (B : S.Bundle) (i : IsoA (m.c A.obj) B.obj)

theorem carries_shiftIso :
    n.c.Carries (hn.shiftCmp hd (z.compare A B i))
      (z.compare (A.shift v a) (B.shift w a') (hm.shiftCmp ha i))
      (hr.shiftIso A had).hom (hs.shiftIso B had').hom := by
  rw [n.carries_iff ((r.bundle A).shift v' d) (r.bundle (A.shift v a))
    ((s.bundle B).shift w' d') (s.bundle (B.shift w a')),
    hn.cmp_shift, z.cmp_compare, z.cmp_compare, hm.cmp_shift, hr.map_shiftIso, hs.map_shiftIso]
  exact n.g.carries_aid _

theorem carries_reduceIso :
    n.c.Carries (hn.reduceCmp hc hd (z.compare A B i)) (z.torCompare (hm.reduceCmp ha hb i))
      (hr.reduceIso had hbc A).hom (hs.reduceIso had' hbc' B).hom := by
  rcases le_total b a with hab|hab
  · have t := n.c.map_isZero (v'.reduce_isZero (show d ≤ c by linarith) (r.bundle A).obj)
    exact (t.eq_from _).trans (t.eq_from _).symm
  have hab' := (hm.le ha hb).mp hab
  have he : (m.pres (v.reducePres hab A)).Comm (w.reducePres hab' B)
      (hm.shiftCmp ha i).hom (hm.shiftCmp hb i).hom (hm.reduceCmp ha hb i).hom :=
    ⟨hm.carries_trans ha hb i, hm.carries_proj ha hb i⟩
  unfold AF.Carries
  apply (n.exactC.map_epic (v'.proj_epic c d (r.bundle A).obj)).cancel.mp
  rw [← Mor.seq_assoc, ← AF.map_seq,
    raₐ% (hn.carries_proj hc hd (z.compare A B i)).comm,
    hr.reduceIso_proj had hbc A hab, hs.reduceIso_proj had' hbc' B hab']
  have k : n.c.Carries (z.compare (A.shift v a) (B.shift w a') (hm.shiftCmp ha i))
      (z.torCompare (hm.reduceCmp ha hb i)) (r.markOf (v.reducePres hab A))
      (s.markOf (w.reducePres hab' B)) := by
    have := z.carries_markOf he
    exact this
  exact ((z.carries_shiftIso hr hs hm hn ha hd had had' A B i).seq k).comm

theorem subVia_windowCut (U : Sb (v.reduce a b A.obj)) :
    n.c.subVia (hn.reduceCmp hc hd (z.compare A B i)) (hr.windowCut had hbc A U) =
      hs.windowCut had' hbc' B (m.c.subVia (hm.reduceCmp ha hb i) U) := by
  unfold Reversal.Reflects.windowCut
  rw [(z.carries_reduceIso hr hs hm hn ha hb hc hd had hbc had' hbc' A B i).subVia_pull n.exactC,
    z.subVia_torCut]

include z

/-- Transport of an evaluation match through arbitrary maps comparing lengths. -/
theorem matches_of_len {e : v.Eval} {f : v'.Eval} {g : w.Eval} {k : w'.Eval}
    (h : hs.Matches g k)
    (t : ℝ) (he : ∀ X, e.len X = t * g.len (m.c X))
    (hf : ∀ Y, f.len Y = t * k.len (n.c Y)) :
    hr.Matches e f := by
  constructor
  intro X _
  rw [hf, ← k.isState.iso (z.tor X), h.len, he]

omit z in
theorem eval [EvalMPAPI] [EvalSimplex]
    {m : Map R S} {n : Map R' S'} (z : Conjugation r s m.toTMap n.toTMap)
    (hm : m.place v = w) (hn : n.place v' = w') (e : w.Eval) :
    hr.eval (m.eval v w e) = n.eval v' w' (hs.eval e) :=
  (z.matches_of_len hr hs (hs.matches_eval e) 1
    (fun X => (m.eval_len hm e X).trans (one_mul _).symm)
    (fun Y => (n.eval_len hn _ Y).trans (one_mul _).symm)).eval_eq

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Conjugation
