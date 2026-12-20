module

public import OAI.NumberTheory.BSD.RADCOM.C12.Line.Summand
import Mathlib.Tactic.Abel

/-!
# Restricting product comparisons

Given retracts on unary actions and corresponding retract on
a pair action, and compatibility with the product comparison,
`Product.retract` gives a product comparison on the retracts. The
restricted comparison satisfies `Matches`, allowing restriction of
`Compat`, including with spectators.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.LineAction
open Sheet Arr Ob CategoryTheory
attribute [local wt] src_map tgt_map

variable {X Y P : AG.Space KB} {W : Coh}
  {G G' : W.LineAction P} {i p : W.G.Arr}
  {γ γ' : AG.Line X → AG.Line Y → W.C.Arr}

namespace Retract

/-- Each arrow is the restriction of its counterpart. -/
structure Matches (R : G.Retract G' i p)
    (γ γ' : AG.Line X → AG.Line Y → W.C.Arr) : Prop where
  sq (L M) : R.gen.Sq R.gen (W.η.arr (γ L M)) (W.η.arr (γ' L M))

variable {R : G.Retract G' i p}

theorem Matches.compat (m : R.Matches γ γ') {f f'} (h : R.gen.Sq R.gen f f')
    (hf : G'.Compat γ' f') : G.Compat γ f :=
  ⟨R.acts h hf.acts, fun L M =>
    ((m.sq L M).comp h).eq_of_eq (h.comp (m.sq L M)) (hf.comm L M)⟩

theorem Matches.amp [W.Strict] (m : R.Matches γ γ') {A A' j q} (S : W.IRetract A A' j q) :
    (R.amp S).Matches (fun L M => γ L M * A.id) (fun L M => γ' L M * A'.id) := by
  constructor
  intro L M
  rwₒ [W.η.arr_mul, W.η.arr_mul, W.η.arr_idT, W.η.arr_idT]
  exact ((m.sq L M).mul S.gen.sq_id).retype

end Retract

/-- Restrict a comparison. -/
def restrictProduct (γ : AG.Line X → AG.Line Y → W.C.Arr) (i p : W.G.Arr)
    (L : AG.Line X) (M : AG.Line Y) : W.C.Arr :=
  W.lift (γ L M).tgt (W.retract (γ L M).tgt i p) p ⊚ γ L M ⊚
    W.lift (W.retract (γ L M).src i p) (γ L M).src i

theorem split_mem (l : P ⟶ X) (r : P ⟶ Y) {L L' : AG.Line X} {M M' : AG.Line Y}
    {s t} (hs : s ∈ (L'-L).sects) (ht : t ∈ (M'-M).sects) :
    l.comap s * r.comap t ∈
      (L'.pull l + M'.pull r - (L.pull l + M.pull r)).sects := by
  have e : L'.pull l + M'.pull r - (L.pull l + M.pull r) =
      (L'-L).pull l + (M'-M).pull r := by
    rw [AG.Line.pull_sub, AG.Line.pull_sub]
    abel
  rw [e]
  exact AG.Line.mul_mem ((L'-L).comap_mem l hs) ((M'-M).comap_mem r ht)

variable [W.Strict]
  {l : P ⟶ X} {r : P ⟶ Y}
  {F F' : W.LineAction X} {H H' : W.LineAction Y}
  {j q k u : W.G.Arr}

theorem Product.retract (pr : G'.Product l r F' H' γ')
    (S : F.Retract F' j q) (T : H.Retract H' k u)
    (R : G.Retract G' (j*k) (q*u))
    (h : G'.Compat γ' ((j*k) ⊚ (q*u))) :
    G.Product l r F H (restrictProduct γ' (j*k) (q*u)) ∧
    R.Matches (restrictProduct γ' (j*k) (q*u)) γ' := by
  let γ := restrictProduct γ' (j*k) (q*u)
  change G.Product l r F H γ ∧ R.Matches γ γ'
  have lift (L : AG.Line X) (M : AG.Line Y) :
      ((S.obj L).mul (T.obj M)).lift.Sq (R.obj (L.pull l + M.pull r)).lift
        (γ L M) (γ' L M) := by
    have a := (S.obj L).mul (T.obj M)
    have b := R.obj (L.pull l + M.pull r)
    dsimp only [γ, restrictProduct]
    rw [(pr.on L M).src, (pr.on L M).tgt, a.retract_eq, b.retract_eq]
    apply (a.sq_iff b (by wt) (pr.on L M)).mpr
    exact a.sq_slice b (pr.on L M) (h.comm L M)
  have on (L M) := (lift L M).on
  have m : R.Matches γ γ' := by
    constructor
    intro L M
    exact ((((S.obj L).mul (T.obj M)).sq_iff
      (R.obj _) (on L M) (pr.on L M)).mp (lift L M)).retype
  refine ⟨⟨on, fun L M => (lift L M).iso (pr.iso L M), ?_⟩, m⟩
  intro L L' M M' s t hs ht
  have sq : R.gen.Sq R.gen (W.η.arr (F.map L L' s * H.map M M' t))
      (W.η.arr (F'.map L L' s * H'.map M M' t)) := by
    rwₒ [W.η.arr_mul, W.η.arr_mul]
    exact ((S.square L L' hs).mul (T.square M M' ht)).retype
  apply (R.obj (L'.pull l + M'.pull r)).left.ext (A := F.obj L * H.obj M) (by wt) (by wt)
  rwₒ [W.η.arr_compT, W.η.arr_compT]
  apply ((R.square _ _ (split_mem l r hs ht)).comp (m.sq L M)).eq_of_eq ((m.sq L' M').comp sq)
  have on₁ := pr.on L M
  have on₂ := pr.on L' M'
  rwₒ [← W.η.arr_compT, ← W.η.arr_compT, pr.natural L L' M M' hs ht]

end OAI.NumberTheory.BSD.RADCOM.Coh.LineAction
