module

public import OAI.NumberTheory.BSD.C06.LexCut.Width
public import OAI.NumberTheory.BSD.C06.Lex.Length

/-!
# Rank properties of compatible cuts

For BSD. See `LexLength`.
-/

public section

namespace OAI.NumberTheory.BSD.LexMod.Cut

open RankCircuits.EC (Geo)
open ShaFiniteness Stage Obj HeckeWeil.AR
open scoped ComplexOrder

variable [LexLength] {E : Geo} {J : Scope} {C : Stage}
variable {F : LexMod (widthChart E J) C} {x y p : Width}

lemma mem_of_pencil (X : F.Cut) {u : F.eval x} {s t : MarkVal}
    (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (h : y = x + p)
    (hs : s ∈ marks E p) (ht : t ∈ marks E p) (nb : NoBase s t)
    (hs' : F.act x y s u ∈ X.eval y) (ht' : F.act x y t u ∈ X.eval y) :
    u ∈ X.eval x :=
  LexLength.mem_of_pencil_obj X hx hy h hs ht nb hs' ht'

lemma mem_of_psd (X : F.Cut) {u : F.eval x}
    (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (hle : x ≤ y)
    (h : ∀ s ∈ marks E (y - x), F.act x y s u ∈ X.eval y) :
    u ∈ X.eval x :=
  LexLength.mem_of_psd_obj X hx hy hle h

lemma iInf_comap_eval [C.Full] (X : F.Cut)
    (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (hle : x ≤ y) :
    (⨅ s, ⨅ (_ : s ∈ marks E (y - x)), (F.act x y s).comap (X.eval y)) = X.eval x := by
  apply le_antisymm
  · intro u hu
    exact X.mem_of_psd hx hy hle fun s hs =>
      show u ∈ (F.act x y s).comap (X.eval y) from
        iInf₂_le (f := fun t _ => (F.act x y t).comap (X.eval y)) s hs hu
  · exact le_iInf₂ fun s _ _ hu => X.act_mem x y s hu

lemma gap_le_of_pencil (X : F.Cut)
    {U : (F.eval x).Cut} {V : (F.eval y).Cut} {s t : MarkVal}
    (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (h : y = x + p)
    (hs : s ∈ marks E p) (ht : t ∈ marks E p) (nb : NoBase s t)
    (hs' : (F.act x y s).map U ≤ V) (ht' : (F.act x y t).map U ≤ V) :
    gap U (X.eval x) ≤ gap V (X.eval y) :=
  LexLength.gap_le_of_pencil_obj X hx hy h hs ht nb hs' ht'

lemma gap_mono (Y X : F.Cut)
    (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (h : x ≤ y) :
    gap (Y.eval x) (X.eval x) ≤ gap (Y.eval y) (X.eval y) :=
  LexLength.gap_mono_obj Y X hx hy h

lemma len_interval_mono {X Y : F.Cut} (hXY : X ≤ Y)
    (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (h : x ≤ y) :
    len (Y.eval x) - len (X.eval x) ≤ len (Y.eval y) - len (X.eval y) := by
  rw [← gap_of_ge (eval_mono hXY x), ← gap_of_ge (eval_mono hXY y)]
  exact Y.gap_mono X hx hy h

lemma len_mono_psd (X : F.Cut)
    (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (h : x ≤ y) :
    len (X.eval x) ≤ len (X.eval y) := by
  simpa only [sub_eval_vol] using X.sub.vol_mono hx hy h

lemma len_convex (X : F.Cut) (hx : GoodWidthIn J x) (hp : SquareStep J p) :
    2 * len (X.eval (x + p)) ≤ len (X.eval x) + len (X.eval (x + p + p)) := by
  simpa only [sub_eval_vol] using X.sub.vol_convex hx hp

lemma Good.len_affine {X : F.Cut} (hx : X.Good x) (hp : SquareStep J p) :
    2 * len (X.eval (x + p)) = len (X.eval x) + len (X.eval (x + p + p)) := by
  simpa only [sub_eval_vol] using hx.sub.vol_affine hp

lemma Good.diagAffine_len {X : F.Cut} (hx : X.Good x) :
    DiagAffine J x (fun y => len (X.eval y)) := by
  simpa only [sub_eval_vol] using hx.sub.diagAffine

lemma good_of_diagAffine [C.Strict] (X : F.Cut) (hx : GoodWidthIn J x)
    (ha : DiagAffine J x (fun y => len (X.eval y))) : X.Good x := by
  refine X.sub.good_of_diagAffine hx ?_
  simpa only [sub_eval_vol] using ha

end OAI.NumberTheory.BSD.LexMod.Cut
