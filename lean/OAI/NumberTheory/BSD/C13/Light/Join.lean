module

public import OAI.NumberTheory.BSD.C13.Light.Blind
public import OAI.NumberTheory.BSD.C13.Light.Sep
public import OAI.NumberTheory.BSD.C06.LexCut.FiniteJoin

/-!
# Blind rank of pointwise joins; criterion by bare marker diagonals
-/

public section
namespace OAI.NumberTheory.BSD.LexMod.Cut

open RankCircuits.EC (Geo)
open ShaFiniteness Stage Obj HeckeWeil.AR

variable [LexLength] [LexJoin] {E : Geo} {J : Scope} {C : Stage} [C.Full]
variable {F : LexMod (widthChart E J) C} {S : Split J} {x y : Width}
variable {ι : Type} [Finite ι] (X : ι → F.Cut)

lemma blind_len_iSup_eval (h : F.Blind S) :
    S.Blind (fun x => len (⨆ i, (X i).eval x)) := by
  let := Fintype.ofFinite ι
  obtain ⟨G,K,hk⟩ := LexJoin.exists_iSup_kernel X
  have hg : G.Blind S := by
    intro u v hu hv he
    dsimp only
    rw [(hk u).1, (hk v).1]
    exact Finset.sum_congr rfl fun i _ => (X i).blind_len h hu hv he
  intro x y hx hy he
  dsimp only
  rw [(hk x).2, (hk y).2]
  exact hg.sub (K.blind_len hg) hx hy he

/-- Transport of inclusion into a pointwise finite join between any two
valid widths agreeing on the marker block. -/
lemma le_iSup_eval_of_blind (Y : F.Cut) (h : F.Blind S)
    (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (e : S.mm x = S.mm y)
    (hxy : Y.eval x ≤ ⨆ i, (X i).eval x) :
    Y.eval y ≤ ⨆ i, (X i).eval y := by
  let Z : Option ι → F.Cut := fun i => i.elim Y X
  have hl (w : Width) : (⨆ i, (X i).eval w) ≤ ⨆ i, (Z i).eval w :=
    iSup_le fun i => le_iSup (fun i => (Z i).eval w) (some i)
  have hz : (⨆ i, (X i).eval y) = ⨆ i, (Z i).eval y := by
    apply eq_of_len (hl y)
    refine (blind_len_iSup_eval Z h hx hy e).symm.le.trans (le_trans ?_
      (blind_len_iSup_eval X h hx hy e).le)
    apply len_mono
    refine iSup_le ?_
    rintro (_|i)
    · exact hxy
    · exact le_iSup (fun i => (X i).eval x) i
  rw [hz]
  exact le_iSup (fun i => (Z i).eval y) none

lemma le_sup_eval_of_blind (X Y Z : F.Cut) (h : F.Blind S)
    (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (e : S.mm x = S.mm y)
    (hxy : X.eval x ≤ Y.eval x ⊔ Z.eval x) :
    X.eval y ≤ Y.eval y ⊔ Z.eval y := by
  let U (b : Bool) := cond b Z Y
  have eq (w : Width) : (⨆ b, (U b).eval w) = Y.eval w ⊔ Z.eval w :=
    le_antisymm (iSup_le (by rintro (_|_); exact le_sup_left; exact le_sup_right))
      (sup_le (le_iSup (fun b => (U b).eval w) false) (le_iSup (fun b => (U b).eval w) true))
  rw [← eq] at hxy ⊢
  exact le_iSup_eval_of_blind U X h hx hy e hxy

/-- The finite join is pointwise and good over a tail when each cut is good
there and rank of the pointwise join at marker diagonals is separately affine. -/
lemma iSup_sepTwo {b : Axis → ℚ} (h : F.Blind S)
    (g : ∀ i, ∀ ⦃w⦄, S.inTail (S.diag b) w → (X i).Good w)
    (ha : S.SepTwo b (fun a => len (⨆ i, (X i).eval (S.diag a))))
    (hx : S.inTail (S.diag b) x) :
    (⨆ i, X i).Good x ∧ (⨆ i, X i).eval x = ⨆ i, (X i).eval x := by
  obtain ⟨a,w,hp,hw,e,d⟩ := hx.lower_diag
  exact LexJoin.iSup_diagAffine_lift X hw.good (fun i => g i hw)
    ((blind_len_iSup_eval X h).diagAffine hp ha hw.good e)
    hx.good (.inr d)

end OAI.NumberTheory.BSD.LexMod.Cut
