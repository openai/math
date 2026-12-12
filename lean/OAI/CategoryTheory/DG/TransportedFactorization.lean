import OAI.CategoryTheory.DG.DerivedTensor
import OAI.CategoryTheory.DG.PointedIteration

/-!
An equivalence transports a functorial cofibration factorization.
-/

/-! ## Transporting track across an equivalence -/

namespace OAI.CategoryTheory.DG.TransportedFactorization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DG _root_.CategoryTheory Category Functor Limits MorphismProperty

universe u v u' v'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

variable (e : C ≌ D)

@[implicit_reducible]
def adjunctionFamily : AdjunctionFamily C (fun _ : Unit => D) where
  R _ := e.functor
  L _ := e.inverse
  adj _ := e.symm.toAdjunction

local instance (i : Unit) : PreservesColimitsOfShape ℕ ((adjunctionFamily e).R i) :=
  inferInstanceAs (PreservesColimitsOfShape ℕ e.functor)

variable [HasColimitsOfSize.{0, 0} C] [HasColimitsOfSize.{0, 0} D] [HasCofFactorization D]

@[implicit_reducible]
def hasCofFactorization : HasCofFactorization C := (adjunctionFamily e).projective

lemma trivialFib_iff {x y : C} (f : x ⟶ y) :
    letI := hasCofFactorization e
    trivialFib C f ↔ trivialFib D (e.functor.map f) :=
  ⟨fun h => h (), fun h _ => h⟩

lemma preservesCof : letI := hasCofFactorization e; cof C ≤ (cof D).inverseImage e.functor := by
  let := hasCofFactorization e
  intro x y f hf a b g hg
  apply (e.toAdjunction.hasLiftingProperty_iff f g).mpr
  refine hf _ ((trivialFib_iff e _).mpr ?_)
  apply ((trivialFib D).arrow_mk_iso_iff _).mpr hg
  exact Arrow.isoMk (e.counitIso.app _) (e.counitIso.app _) (by
    exact (e.counitIso.hom.naturality _).symm)

variable [Relative C] [Relative D]
variable (w : ∀ ⦃x y : C⦄ (f : x ⟶ y), WeakEq f ↔ WeakEq (e.functor.map f))
include w

lemma cofCategory [CofCategory D] : letI := hasCofFactorization e; CofCategory C := by
  let := hasCofFactorization e
  exact cofCategory_detect (fun _ : Unit => e.functor)
    (fun _ => PreservesConnectedColimits.of_preserves _) (by intros; simp only [w, forall_const])
    (fun _ _ _ h => (w _).mpr (trivialFib_weakEq ((trivialFib_iff e _).mp h)))
    (fun _ => preservesCof e)

lemma leftProper [LeftProper D] : letI := hasCofFactorization e; LeftProper C := by
  let := hasCofFactorization e
  exact ⟨fun p h k => (w _).mpr
    (LeftProper.cobase (p.map e.functor) (preservesCof e _ h) ((w _).mp k))⟩

end

end OAI.CategoryTheory.DG.TransportedFactorization
