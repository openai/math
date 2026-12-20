module

public import OAI.NumberTheory.BSD.C06.Lex.DiagAffine
public import OAI.NumberTheory.BSD.AG.Marks.API
import OAI.NumberTheory.BSD.AG.Widths.Square

/-!
# Square-step chains for PSD comparisons
-/

public section

namespace OAI.NumberTheory.BSD.SquareStep

open RankCircuits.EC (Geo)
open scoped ComplexOrder

variable {J : Scope} {x y p : Width}

lemma pencil [MarkAPI] (hp : SquareStep J p) (E : Geo) :
    ∃ s ∈ marks E p, ∃ t ∈ marks E p, NoBase s t := by
  cases hp with
  | @axis i _ =>
    exact ⟨_, rowZ_sq_mem E (i.agRow (t := true)),
      _, markX_mem E true i, (markZX_noBase E i).pow_left _⟩
  | smul_outer h hq =>
    exact MarkAPI.exists_row_pencil E h.1 hq

lemma chain (R : Width → Width → Prop)
    (hx : GoodWidthIn J x) (hy : GoodWidthIn J y) (h : x ≤ y)
    (trans : ∀ ⦃u v w⦄, R u v → R v w → R u w)
    (step : ∀ ⦃u p⦄, GoodWidthIn J u → SquareStep J p → R u (u+p)) :
    R x y := by
  have zero : SquareStep J 0 := by
    simpa using outer (GoodRowIn.zero (J := J) (c := .E))
  suffices ∀ u, GoodWidthIn J u → R u (u+(y-x)) by
    simpa using this x hx
  refine (hy.sub hx).psd_induction (P := fun d =>
      ∀ u, GoodWidthIn J u → R u (u+d)) (sub_nonneg.mpr h) ?_ ?_ ?_ ?_
  · exact fun _ hu => step hu zero
  · intro a b ha _ ih _ _ ih' u hu
    rw [← add_assoc]
    exact trans (ih u hu) (ih' _ (hu.add ha))
  · intro i hi _ u hu
    rw [← Axis.csmul_sq, two_smul ℂ, ← two_smul ℕ]
    exact step hu (.axis hi)
  · exact fun _ _ hr _ hu => step hu (.outer hr)

end OAI.NumberTheory.BSD.SquareStep
