module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Cost
import OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.Reveal
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.API

/-!
# Cost to reveal locally available information

We transfer `Price.val_reveal` to the view language. This realizes t:reveal
for our price axioms (nats) and context convention: expand every summand
in coordinates on the non-classical legs too, keeping track of the original
summand via the view label. If x is only readable on the support, one can
use `val_reveal` directly.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor

/-- If x is available on the sites s, reveal it to sites t at a cost
controlled by the width increment. -/
public theorem cost_reveal {S K X A : Type} [Field K] [Finite X]
    [Finite A] [Nonempty A] [DecidableEq S] {W : Finset S → ℝ}
    (p : Price W (trivAV K))
    (V : View S X) (T : X → K) (x : X → A)
    (s t : Finset S) (hs : s.Nonempty) (hx : ∀ i ∈ s, V.Has i x) :
    p.cost (V ⊔ View.copies t x) T ≤
      p.cost V T + ↑((W (s ∪ t) - W s) * Real.log (Nat.card A)) := by
  classical
  obtain ⟨i, hi⟩ := hs
  -- Read x using site i to extend it to the layout indices.
  let x' : V.Space → A := fun z => Quotient.lift x (fun _ _ h => hx i hi h) (z i)
  have x'e (a) : x' (V.encode a) = x a := rfl
  let f (z : V.Space) := (z, fun _ : t => x' z)
  let L := V.layout.prod (Layout.shared (fun j : t => j.val) A)
  have hView : V ⊔ View.copies t x = (L.view.comap f).comap V.encode := by
    ext j a b
    simp only [View.rel_sup, View.rel_copies, View.rel_comap, L, f, Layout.rel_view,
      Layout.rel_prod, View.rel_layout_encode, Layout.shared, Layout.rel_pi, Layout.rel_atom,
      x'e]
    constructor
    · rintro ⟨h, g⟩
      refine ⟨h, ?_⟩
      rintro k rfl
      exact g k.property
    · rintro ⟨h, g⟩
      exact ⟨h, fun hj => g ⟨j, hj⟩ rfl⟩
  -- Factor the relabeling through V's layout, then attach copies.
  have hpush : View.push f (V.expand T) = fun z =>
      if ∀ j, z.2 j = x' z.1 then V.expand T z.1 else 0 := by
    funext ⟨a, b⟩
    let := Fintype.ofFinite V.Space
    rw [View.push_apply, Finset.sum_eq_single a]
    · simp [f, funext_iff, eq_comm]
    · intro c _ h
      exact ite_eq_right (fun e => h (congrArg Prod.fst e))
    · simp
  rw [hView, cost_comap, cost_comap, cost_view, ← View.expand, hpush]
  -- At all eligible sites, x' is readable on the support of V.expand T.
  refine p.val_reveal V.layout (V.expand T) x' s t ⟨i, hi⟩ ?_
  intro j hj a b ha hb hab
  obtain ⟨a, rfl, _⟩ := V.expand_apply_ne_zero ha
  obtain ⟨b, rfl, _⟩ := V.expand_apply_ne_zero hb
  rw [x'e, x'e]
  exact hx j hj ((V.rel_layout_encode ..).mp hab)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
