module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Modular
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic

/-!
# Spatial geometry

For ordinary prices; and modularity persisting where applicable.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

def JointConvexity : Prop :=
  ∀ {K S T : Type} [Field K] (p : Rates K T)
    (x : Obj K S) (f g h : S → T) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 →
    (∀ i, p.d (f i) (h i) ≤ t * p.d (f i) (g i)) →
    (∀ i, p.d (h i) (g i) ≤ (1 - t) * p.d (f i) (g i)) →
    p (Obj.map h x) ≤ (1 - t) * p (Obj.map f x) + t * p (Obj.map g x)

def SpatialExtension : Prop :=
  ∀ {K S : Type} [Field K] (p : Rates K S),
    ∃ (T : Type) (_ : MetricSpace T) (_ : CompleteSpace T)
      (_ : CAT.Space T) (q : Rates K T) (e : S → T),
      q.d = dist ∧ (∀ a b, dist (e a) (e b) = p.d a b) ∧
      (∀ x, q (Obj.map e x) = p x) ∧ (IsModRates p → IsModRates q)

/-- CAT among geodesic spectral spaces. Even one metric-between
point for any two endpoints and parameter suffices; also the
CAT inequality holds on any configuration. -/
class SpatialCAT : Prop where
  space {K S : Type} [Field K] [MetricSpace S] (p : Rates K S) (_ : p.d = dist)
    (_ : ∀ (a b : S) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 →
      ∃ c, dist a c ≤ t * dist a b ∧ dist b c ≤ (1-t) * dist a b) :
    CAT.Space S
  cn {K S : Type} [Field K] (p : Rates K S)
    (a b c z : S) (t : ℝ) (_ : t ∈ Set.Icc (0:ℝ) 1)
    (_ : p.d a c ≤ t * p.d a b) (_ : p.d b c ≤ (1-t) * p.d a b) :
    p.d z c ^ 2 ≤ (1 - t) * p.d z a ^ 2 + t * p.d z b ^ 2 - t * (1-t) * p.d a b ^ 2

open Filter Topology

/-- Admissible sequences for metric pointed ultralimit.
(Compare Schanuel.CAT.UL.) -/
abbrev NearCenter {I : Type} (u : Ultrafilter I) {S : I → Type} [∀ i, MetricSpace (S i)]
    (o : ∀ i, S i) : Type :=
  {f : ∀ i, S i // ∃ C, ∀ᶠ i in (u : Filter I), dist (f i) (o i) ≤ C}

class SpatialStability : Prop where
  pull {K S T : Type} [Field K] (p : Rates K S) (f : T → S) :
    ∃ q : Rates K T, (∀ x, q x = p (Obj.map f x)) ∧ (IsModRates p → IsModRates q)
  separate {K S : Type} [Field K] (p : Rates K S) :
    ∃ (T : Type) (_ : MetricSpace T) (q : Rates K T) (e : S → T),
      q.d = dist ∧ Function.Surjective e ∧ (∀ a b, dist (e a) (e b) = p.d a b) ∧
      (∀ x, q (Obj.map e x) = p x) ∧ (IsModRates p → IsModRates q)
  scale {K S : Type} [Field K] (p : Rates K S) (r : ℝ) (_ : 0 ≤ r) :
    ∃ q : Rates K S, (∀ x, q x = r * p x) ∧
      (∀ a b, q.d a b = r * p.d a b) ∧ (IsModRates p → IsModRates q)

  completion {K S T : Type} [Field K] [MetricSpace T]
    (p : Rates K S) (e : S → T) (_ : DenseRange e) (_ : ∀ a b, dist (e a) (e b) = p.d a b) :
    ∃ q : Rates K T, q.d = dist ∧ (IsModRates p → IsModRates q) ∧
      (∀ x, q (Obj.map e x) = p x) ∧
      ∀ {I J : Type} (x : Obj K J) (l : Filter I)
        (f : I → J → S) (g : J → T), (∀ j, Tendsto (fun i => e (f i j)) l (𝓝 (g j))) →
          Tendsto (fun i => p (Obj.map (f i) x)) l (𝓝 (q (Obj.map g x)))

  ultralimit {K I : Type} [Field K] (u : Ultrafilter I)
    (S : I → Type) [∀ i, MetricSpace (S i)] (o : ∀ i, S i)
    (p : ∀ i, Rates K (S i)) (_ : ∀ i, (p i).d = dist) :
    ∃ (T : Type) (_ : MetricSpace T) (e : NearCenter u o → T) (q : Rates K T),
      q.d = dist ∧ ((∀ i, IsModRates (p i)) → IsModRates q) ∧
      Function.Surjective e ∧
      (∀ a b : NearCenter u o, Tendsto (fun i => dist (a.val i) (b.val i))
        u (𝓝 (dist (e a) (e b)))) ∧
      ∀ {J : Type} (x : Obj K J) (f : J → NearCenter u o),
        Tendsto (fun i => p i (Obj.map (fun j => (f j).val i) x))
          u (𝓝 (q (Obj.map (e ∘ f) x)))

def Point.d {K S : Type} [Field K] (φ : Point K S) (a b : S) : ℝ :=
  Real.logb 2 (φ (Raw.edge K a b (Fin 2)).obj)

def SegmentInsertion : Prop :=
  ∀ {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (φ : Point K S), φ.Modular → ∀ (a b : S) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 →
      ∃ ψ : Point K (Option S), ψ.Modular ∧ (∀ x, ψ (Obj.map some x) = φ x) ∧
        ψ.d (some a) none = t * φ.d a b ∧ ψ.d (some b) none = (1 - t) * φ.d a b

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
