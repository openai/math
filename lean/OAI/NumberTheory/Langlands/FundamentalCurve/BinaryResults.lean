module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Laws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Far

/-!
# Statements on wire operators

* `Selection` is part of `fc:binary:selection`: eligibility and
  residue compatibility, (1)–(3). Intended together with the laws
  of `Wires` and `Denoms`, so in particular `Quotient` means exactly
  the paper's formula (denominator invertible off outer plateau,
  and numerator vanishes on outer plateau).
* `Horizon` is for `fc:binary:horizon` and thus
  `fc:binary:selection` (4), and includes `fc:binary:weaker` in
  the direction of sufficiency. `Ground.farOrder` is the limit
  of `fc:binary:criterion` (the probes/germ are specified here just
  via an ultrafilter on `Ground.Far`). We use a weak image-length
  test on all strictly smaller windows; recall
  `Scores.q` on positive durations is the image length divided
  by duration.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}

namespace Wires

/-- Invertibility (generic and tangent) required by the selection
theorem. -/
def TotalIso {X Y : W.C} (f : Mor X Y) : Prop :=
  (∃ e : IsoA X Y, e.hom = f) ∧ ∀ p, ∃ e : IsoA X Y, e.hom = W.score.tan p f

namespace Denoms

structure Selection (D : W.Denoms) : Prop where
  eligible {X Y : W.C} {f : G.Z → G.Z → Mor X Y} :
    D.Selected f → W.score.Eligible f
  left {X Y : W.C} {s : Mor X Y} :
    W.score.Strict s → D.Selected (fun x _ => W.score.tr x s)
  right {X Y : W.C} {s : Mor X Y} :
    W.score.Strict s → D.Selected (fun _ y => W.score.tr y s)
  add {X Y : W.C} {f g : G.Z → G.Z → Mor X Y} :
    D.Selected f → D.Selected g → D.Selected (f + g)
  seq {X Y T : W.C} {f : G.Z → G.Z → Mor X Y} {g : G.Z → G.Z → Mor Y T} :
    D.Selected f → D.Selected g → D.Selected (fun x y => f x y ≫ₐ g x y)
  tensor {X Y X' Y' : W.C} {f : G.Z → G.Z → Mor X Y} {g : G.Z → G.Z → Mor X' Y'} :
    D.Selected f → D.Selected g → D.Selected (fun x y => f x y ⊗ₐ g x y)
  shift {X Y : W.C} {f : G.Z → G.Z → Mor X Y} :
    D.Selected f → ∀ u v, D.Selected (fun x y => f (u * x) (v * y))
  flip {X Y : W.C} {f : G.Z → G.Z → Mor X Y} :
    D.Selected f → D.Selected (fun x y => f y x)
  inverse {X Y : W.C} {f : G.Z → G.Z → Mor X Y} :
    D.Selected f → (∀ x y, TotalIso (f x y)) →
      ∃ g, D.Selected g ∧ ∀ x y, f x y ≫ₐ g x y = aid _ ∧ g x y ≫ₐ f x y = aid _
  limit {X Y : W.C} {g : G.Z → G.Z → Mor X Y} :
    (∀ ε : ℝ, 0 < ε → ∃ f, D.Selected f ∧ ∀ x y, W.score.rank (f x y - g x y) < ε) →
    (∀ x y, W.score.Strict (g x y)) →
    D.Selected g
  amp {X Y : W.C} {f : G.Z → G.Z → Mor X Y} :
    D.Selected f → ∀ V, D.Selected (fun x y => f x y ▷ₐ V)
  of_amp {X Y V : W.C} {f : G.Z → G.Z → Mor X Y} :
    0 < W.size V → D.Selected (fun x y => f x y ▷ₐ V) → D.Selected f
  divide {X Y T : W.C} {f : G.Z → G.Z → Mor X T} {d : G.Z → G.Z → Mor Y T} {U F} :
    D.Selected f → D.Has U d → U.Envelope F → G.Tests W.score.nu F f →
      ∃ q, D.Selected q ∧ Quotient U d f q
  tensor_divide {X Y X' Y' : W.C} {f : G.Z → G.Z → Mor X Y} {d : G.Z → G.Z → Mor X' Y'} {U F} :
    D.Selected f → D.Has U d → U.Envelope F → G.Tests W.score.nu F f →
      ∃ q, D.Selected q ∧ Quotient U (fun x y => Y ◁ₐ d x y) (fun x y => f x y ▷ₐ Y') q

end Denoms
end Wires

open Filter Topology Ground

variable [G.Places]

namespace Scores

variable {M : Type}

def FarImage (s : Scores A M) (γ : Ultrafilter G.Far)
    (f : G.Z → G.Z → M) (F : Pattern G.Z) (a : G.Z) : Prop :=
  ∀ b : ℝ, 0 < b → b < F a →
    Tendsto (fun i : G.Far =>
      s.q (A.inc i.pt) (i.duration a * b) (f (a / i.jump) 1)) γ (𝓝 0)

/-- Horizon criterion including the image-length variant. -/
structure Criterion [Zero M] (s : Scores A M) (γ : Ultrafilter G.Far)
    (f : G.Z → G.Z → M) (F : Pattern G.Z) : Prop where
  forward : G.Tests s.nu F f → ∀ a, (F a : EReal) ≤ farOrder γ s.nu f a
  weak (a) : (F a : EReal) ≤ farOrder γ s.nu f a → s.FarImage γ f F a
  strong : {a | 0 < F a} ⊆ closure {a | s.FarImage γ f F a} → G.Tests s.nu F f

namespace Criterion

variable [Zero M] {s : Scores A M} {γ : Ultrafilter G.Far}
  {f : G.Z → G.Z → M} {F : Pattern G.Z}
  (h : s.Criterion γ f F)
include h

theorem of_dense (d : {a | 0 < F a} ⊆ closure {a | (F a : EReal) ≤ farOrder γ s.nu f a}) :
    G.Tests s.nu F f :=
  h.strong (d.trans (closure_mono (fun a => h.weak a)))

theorem iff_tests :
    G.Tests s.nu F f ↔ ∀ a, (F a : EReal) ≤ farOrder γ s.nu f a :=
  ⟨h.forward, fun e => h.of_dense fun {a} _ => subset_closure (e a)⟩

open TimeGroup _root_.MeasureTheory

theorem of_ae
    (d : ∀ᵐ a ∂kappa G.K, 0 < F a → (F a : EReal) ≤ farOrder γ s.nu f a) :
    G.Tests s.nu F f := by
  apply h.strong
  have e : ∀ᵐ a ∂kappa G.K, s.FarImage γ f F a := by
    filter_upwards [d] with a ha
    exact fun b hb hb' => h.weak _ (ha (hb.trans hb')) _ hb hb'
  exact fun a _ => Measure.dense_of_ae e a


end Criterion
end Scores

namespace Wires.Denoms

structure Horizon (D : W.Denoms) (γ : Ultrafilter G.Far) : Prop where
  criterion {X Y : W.C} {f : G.Z → G.Z → Mor X Y} {F : Pattern G.Z} :
    D.Selected f → F.IsCutoff → W.score.Criterion γ f F

end Wires.Denoms
end OAI.NumberTheory.Langlands.FundamentalCurve
