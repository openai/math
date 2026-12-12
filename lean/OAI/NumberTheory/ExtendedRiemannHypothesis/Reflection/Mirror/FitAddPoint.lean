module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Pages

/-!
# Adding a point: fitting the spectral constraints

Interface for the first application of the fitting argument (ERH manuscript Lemma
`t:capacity`). Sites of type `Option Plane` are interpreted so that `some` embeds the
original plane, and `none` is the new point.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/-- Extend price `p` on the plane by a point whose distance to `tip` is at most `M`, and
whose addition to the controls `S` does not increase their width.

It suffices that the upper bounds obtained by multiplying the corresponding constraints
(the `M` bound for a binary wire, `wid p S` bound for a binary shared label, old-site
prices) pay for any individual old-site tensor they can produce by ordinary restriction.

Over finite fields or, more generally, fields which are not number fields (we will need
an ordinary-restriction comparison consequence of pointwise price comparisons; cf. the
`TensorPrice` conventions for `Price`). -/
def AddPoint : Prop :=
  ∀ {K : Type} [Field K], (¬ NumberField K) →
  ∀ {S : Finset Plane}, Controls S →
    ∀ p : Price K Plane, p.d = dist →
      ∀ M : ℝ,
        (∀ x y : Obj K Plane, x ≠ 0 → y ≠ 0 → ∀ a b : ℕ,
          (Obj.map some y *
            (Raw.label K (Option.map (Subtype.val : S → Plane)) (Fin 2)).obj ^ a *
            (Raw.edge K none (some tip) (Fin 2)).obj ^ b).Res (Obj.map some x) →
          p x ≤ p y + a * wid p S + b * M) →
        ∃ q : Price K (Option Plane),
          q.pull some = p ∧
          wid q (insert none (S.image some)) ≤ wid p S ∧
          q.d none (some tip) ≤ M

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
