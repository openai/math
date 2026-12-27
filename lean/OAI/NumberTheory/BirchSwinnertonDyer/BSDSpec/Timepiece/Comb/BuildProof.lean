module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Weft.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Total
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Net.Slopes

/-!
# Net construction proofs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P3.Radial
open scoped Classical

universe v u

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C} {I : Type} [Fintype I]

namespace Net

lemma law_of_consequence_impl (D : Geometry I X) (w : Edge I → ℝ → ℝ → LM I (End X))
    (h : ∀ t s, Consequence.{v,u} t s → Term.eval D.cut w t = Term.eval D.cut w s) :
    Law D w := by
  refine ⟨⟨D, w, fun e r a => ?_, fun e r a => ?_,
    fun hr e a b => ?_, fun e r a b => ?_,
    fun {e f} away r s a b => ?_, fun path bound a b c => ?_,
    fun {e k} away r a t => ?_, fun e r a t => ?_⟩, rfl, rfl⟩
  all_goals
    try unfold Commute SemiconjBy
    simp only [← Term.eval_cut D.cut w, ← Term.eval_wr D.cut w, ← map_mul]
    apply h
    intro _ _ _ _ _ J _ N i
    simp only [map_mul, Term.onAxes_cut, Term.onAxes_wr, eval_cut, eval_wr]
  · exact N.range (e.map i) r a
  · exact N.fix (e.map i) r a
  · exact N.shrink hr ..
  · exact N.rev ..
  · exact N.leaf ((f.away_map i _).mpr away) ..
  · exact N.triangle (path.map i) bound ..
  · exact N.spec ((e.away_map i _).mpr away) ..
  · exact N.raises_wr (f := total.comp (restrict i)) (by simp) (by simp) r a t

end Net

namespace Weft

variable [Length.Complete C] {G : Grid (End X)}
variable (W : Weft G) (F : G.Frame I)

lemma netLaw_impl : Net.Law F.geo (W.w F) := by
  refine ⟨⟨F.geo, W.w F, fun e r a => ?_, fun e r a => ?_,
    fun h => W.w_shrink F h, W.w_mul_rev F,
    fun {e f} away r s a b => ?_, fun h le => W.w_triangle F h le,
    fun {e k} away r a => ?_, fun e r a => ?_⟩, rfl, rfl⟩
  · rw [← F.strip_eq, W.w_range]
  · rw [← F.strip_eq, W.w_fix]
  · exact W.w_leaf F away (fun apart => F.commute_disjoint ((e.apart_iff f).mp apart)
      ((W.slot _ r).supported false a) ((W.slot _ s).supported false b))
  · exact F.level_spectator e.emb ((W.slot _ r).supported false a)
      ((e.away_iff k).mp away)
  · exact (F.raises_onAxes_total e.emb ((W.slot _ r).supported false a)).mpr
      ((W.slot _ r).filtered false a).raises_zero

end Weft

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
