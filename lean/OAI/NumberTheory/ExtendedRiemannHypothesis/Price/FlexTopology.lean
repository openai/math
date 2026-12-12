module

public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Limit

/-!
# Pointwise topology for flexible prices

Here the field and absolute value are fixed. The object `TensorPrice.Raw` is
used just as an index set of placed tensors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Set Topology

variable {S K X : Type} [Field K] {v : AbsoluteValue K ℝ}

/-- A flexible price viewed as a function on placed tensors. -/
def pointwise (P : FlexPrice S v) (T : Raw K S) : WithBot ℝ := P.val T.lay T.val

instance : TopologicalSpace (FlexPrice S v) :=
  .induced pointwise inferInstance

lemma isEmbedding_pointwise : IsEmbedding (pointwise (S := S) (v := v)) :=
  ⟨⟨rfl⟩, by
    rintro ⟨f, _⟩ ⟨g, _⟩ h
    suffices @f = @g by cases this; rfl
    funext X _ L T
    exact congrFun h (.of L T)⟩

instance : T2Space (FlexPrice S v) :=
  isEmbedding_pointwise.t2Space

@[fun_prop]
lemma continuous_val [Finite X] (L : Layout S X) (T : X → K) :
    Continuous (fun P : FlexPrice S v => P.val L T) :=
  (continuous_apply (.of L T)).comp isEmbedding_pointwise.continuous

lemma continuous_of_val {Y : Type*} [TopologicalSpace Y] {p : Y → FlexPrice S v}
    (h : ∀ {X : Type} [Finite X] (L : Layout S X) T, Continuous fun y => (p y).val L T) :
    Continuous p :=
  isEmbedding_pointwise.continuous_iff.2 (continuous_pi fun _ => h _ _)

@[fun_prop]
lemma continuous_real [Finite X] (L : Layout S X) (T : X → K) :
    Continuous (fun P : FlexPrice S v => P.real L T) := by
  by_cases h : T = 0
  · exact continuous_const.congr (f := fun _ => (⊥ : WithBot ℝ).unbotD 0)
      (fun P => congrArg (WithBot.unbotD 0) (P.val_eq_bot.2 h).symm)
  exact (WithBot.continuousOn_unbotD 0).comp_continuous
    (continuous_val L T) fun P => mt P.val_eq_bot.1 h

open Filter

lemma isClosedEmbedding_pointwise :
    IsClosedEmbedding (pointwise (S := S) (v := v)) where
  toIsEmbedding := isEmbedding_pointwise
  isClosed_range := by
    refine isClosed_iff_frequently.mpr fun y hy => ?_
    let l := comap (pointwise (v := v)) (𝓝 y)
    have : l.NeBot := comap_neBot_iff_frequently.2 hy
    have t : Tendsto pointwise l (𝓝 y) := tendsto_comap
    have m : Price.Model l (fun _ => @id K) := by constructor <;> simp
    exact ⟨m.flexPrice (w := fun _ => v) (fun _ => .of_forall fun _ => rfl) id
      (fun L T => y (.of L T))
      (fun L T => tendsto_pi_nhds.mp t (.of L T)), rfl⟩

/-- A closed set of flexible prices that is bounded above at each tensor is compact. -/
lemma isCompact_of_bddAbove {C : Set (FlexPrice S v)} (hc : IsClosed C)
    (h : ∀ {X : Type} [Finite X] (L : Layout S X) (T : X → K),
      ∃ z, ∀ p ∈ C, p.val L T ≤ z) :
    IsCompact C := by
  choose hi bdd using fun T : Raw K S => h T.lay T.val
  exact (isClosedEmbedding_pointwise.isCompact_preimage
    (isCompact_univ_pi fun T => isCompact_Icc (a := ⊥) (b := hi T))).of_isClosed_subset hc
      (fun p hp T _ => ⟨bot_le, bdd T p hp⟩)

end OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
