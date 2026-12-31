module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Run
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Seats

/-!
# Transport spans

Like REC's Step, but asking a single comparison rather than port
comparison. We ask for **all** versions. Coherence and availability
on our slots let us check any one version.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open Scale Studio REC Fabric.Op CX

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {R : Type} [Ring R] {J : Type} [Fintype J]
  {F : Fabric R (HD I K)}

abbrev Voice (F : Fabric R (HD I K)) (J : Type) (a : HD I K) :=
  J → (F.slot ∅ a).H 1

def see (L : Set (HD I K)) {a} :
    Voice F J a →ₗ[R] J → (F.slot L a).H 1 :=
  LinearMap.pi fun j => (F.res (Set.empty_subset L) a).H 1 ∘ₗ LinearMap.proj j

def Span {L a b r} (f : Mat F J L r) (va : Voice F J a) (vb : Voice F J b) : Prop :=
  ∀ ⦃s⦄ (g : Mat F J L s), Same pureFees f g → ∀ p : b + s ≤ a,
    mh g 1 p (see L vb) = see L va

section

variable {L : Set (HD I K)} {a b r} {f : Mat F J L r}
  {u u' : Voice F J a} {v v' : Voice F J b}

lemma Span.zero : Span f (0 : Voice F J a) (0 : Voice F J b) := by
  intro _ g _ p
  rw [map_zero, map_zero, map_zero]

lemma Span.sub (h : Span f u v) (h' : Span f u' v') : Span f (u-u') (v-v') := by
  intro _ g s p
  rw [map_sub, map_sub, map_sub]
  exact congrArg₂ (· - ·) (h _ s _) (h' _ s _)

lemma Span.add (h : Span f u v) (h' : Span f u' v') : Span f (u+u') (v+v') := by
  intro _ g s p
  rw [map_add, map_add, map_add]
  exact congrArg₂ (· + ·) (h _ s _) (h' _ s _)

lemma Span.smul (t : R) (h : Span f u v) : Span f (t • u) (t • v) := by
  intro _ g s p
  rw [map_smul, map_smul, map_smul]
  exact congrArg (t • ·) (h _ s _)

end

lemma span_iff {L a b r s} {f : Mat F J L r} {va : Voice F J a} {vb : Voice F J b}
    (strong : Strong pureFees F L)
    {g : Mat F J L s} (h : Same pureFees f g) (p : b + s ≤ a) :
    Span f va vb ↔ mh g 1 p (see L vb) = see L va := by
  refine ⟨fun m => m g h _, ?_⟩
  intro m _ i hi q
  rw [(hi.symm.trans h).mh_eq strong q p]
  exact m

/-- Readiness for a transport test with this fee: an edge relay,
paid/compared meromorphically with pure fees. -/
def Ready (F : Fabric R (HD I K)) (L : Set (HD I K)) (r a b : HD I K) : Prop :=
  ∃ e t, ∃ i : F.Op F L e,
    i.Relay t ∧ t ∈ pureFees ∧ (t - e) ∈ pureFees ∧ b + (e + r) ≤ a

namespace Desk

variable (d : Desk K)

abbrev Mark (F : Fabric R (HD I K)) (J : Type) (x : ℕ) (k : ℕ → ℕ) :=
  Voice F J (d.bill I x k)

/-- Horizontal match at a label and Gear scale. -/
abbrev Match (M : Roll F J) (x y : ℕ) (l : ℕ → Label K) (k : ℕ → ℕ)
    (va : d.Mark F J x k) (vb : d.Mark F J y (following l k)) : Prop :=
  Span (M.move x y (path I l) (fee I d.S x k)) va vb

abbrev Paid (F : Fabric R (HD I K)) (x y : ℕ) (l : ℕ → Label K) (k : ℕ → ℕ) : Prop :=
  Ready F {seam x y (path I l)} (fee I d.S x k) (d.bill I x k)
    (d.bill I y (following l k))

end Desk

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
