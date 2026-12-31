module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Parcel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Shape
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Roll
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Dot
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Telegraph

/-!
# END tickets

Interface from CX to Archive. We use hyper row fields, not full
ports or their environments; one field `ζ` per payload.
A ticket promises, for each `ζ` (X-side), singleton port approximants
(P-side) related linearly across both vertex and edge incidences.
What the relation controls: agreement on vanishing of tests.
It also promises a deeper witness per edge, common to both sides
of the edge; this addresses a crucial "two lowerings" need.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : ℕ → Type}

variable {R : Type} [Ring R]
   {X P : Fabric R (HD I K)} {J : Type} {S : Finset (Place ℚ)}

def Mail (a : HS I K) : Prop := ∃ e, Postcard e ∧ a = HS.const I e

inductive Star (active : ℕ → Prop) : ℕ → Set (HD I K) → Prop where
  | vertex (x : ℕ) (hx : active x) : Star active x ∅
  | root (x y : ℕ) (a : HS I K) (hx : active x) (hy : active y) (ne : x ≠ y)
      (post : Mail a) : Star active x {seam x y a}
  | leaf (x y : ℕ) (a : HS I K) (hx : active x) (hy : active y) (ne : x ≠ y)
      (post : Mail a) : Star active y {seam x y a}

abbrev Wharf (F : Fabric R (HD I K)) (J : Type) (S : Finset (Place ℚ))
    (x : ℕ) (k : Set (HD I K)) := J → (F.slot k (port S x)).H 1

abbrev Ship (F : Fabric R (HD I K)) (J : Type) (S : Finset (Place ℚ)) :=
  ∀ x, Wharf F J S x ∅

abbrev Cell (F : Fabric R (HD I K)) (J : Type) (S : Finset (Place ℚ))
    (x y : ℕ) (k : Set (HD I K)) := J → (F.slot k (cellar S x y)).H 1

def incident {x : ℕ} (w : Wharf P J S x ∅) (k : Set (HD I K)) : Wharf P J S x k :=
  fun j => (P.res (empty_subset k) _).H 1 (w j)

abbrev Crossing (P X : Fabric R (HD I K)) (J : Type) (S : Finset (Place ℚ)) :=
  ∀ x k, Submodule R (Wharf P J S x k × Wharf X J S x k)

def test (S : Finset (Place ℚ)) (t : Roll P MonoT) (x z : ℕ) (k : Set (HD I K))
    (h : HS I K) (d e : ℝ) (p : Wharf P J S x k) :
    J → (P.slot (insert (seam x z h) k) (float S x d e)).H 1 :=
  have c := P.covers_subset (singleton_subset_iff.mpr (mem_insert (seam x z h) k))
  fun j => ((t.atom x z h (tax S x) c).map (port_tax_le_float S x d e)).H 1
    ((P.cut k _ _).H 1 (p j))

def wMove [Fintype J] (S : Finset (Place ℚ)) (v : Roll P J) (x y : ℕ) (a : HS I K)
    (w : Cell P J S x y {seam x y a}) : Wharf P J S x {seam x y a} :=
  fun i => ∑ j, ((v.move x y a (tax S x) i j).map (cellar_tax_le S x y)).H 1 (w j)

def wUp (S : Finset (Place ℚ)) (x y : ℕ) (k : Set (HD I K))
    (w : Cell P J S x y k) : Wharf P J S y k :=
  fun i => (P.up k (cellar_le S x y)).H 1 (w i)

def Ticket {I : Batch} {X P : Fabric R (HD I K)} [Fintype J]
    (S : Finset (Place ℚ)) (trial : HS I K → Prop) (active : ℕ → Prop)
    (z : ℕ) (v : Roll P J) (tp : Roll P MonoT) (tx : Roll X MonoT)
    (sp : P.Spin) (A : Set (Ship X J S)) : Prop :=
  ∃ r : Crossing P X J S,
    (∀ x k, Star active x k → ∀ p a, (p, a) ∈ r x k →
      ∀ h, trial h → ∀ d e, 0 < d → 0 < e →
        (test S tp x z k h d e p = 0 ↔ test S tx x z k h d e a = 0)) ∧
    ∀ ζ ∈ A,
      (∀ x, active x → ∃ p : Wharf P J S x ∅, (∀ i, p i ∈ sp.dot ∅ (port S x) 1) ∧
         ∀ k, Star active x k → (incident p k, incident (ζ x) k) ∈ r x k) ∧
      ∀ x y a, active x → active y → x ≠ y → Mail a →
        ∃ w, (wMove S v x y a w, incident (ζ x) _) ∈ r x {seam x y a} ∧
          (wUp S x y _ w, incident (ζ y) _) ∈ r y {seam x y a}

def read (x : ℕ) (d : ℝ) :
    Ship X J S →ₗ[R] J → (X.slot ∅ (float S x d 0)).H 1 :=
  LinearMap.pi fun i =>
    (((X.up ∅ (port_le_float ..)).H 1).comp (LinearMap.proj i)).comp (LinearMap.proj x)

theorem read_apply (x : ℕ) (d : ℝ) (w : Ship X J S) (i : J) :
    read x d w i = (X.up ∅ (port_le_float S x d 0)).H 1 (w x i) := rfl

variable {Z : Point} {F : Fabric Z.R (HD I K)}

def Bounty (x : ℕ) (A : Set (Ship F J S)) (b : ℝ≥0∞) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (M : Submodule Z.R (Ship F J S)) (d : ℝ), 0 ≤ d ∧
    (M : Set _) ⊆ A ∧ b ≤ Z.length (M.map (read x d)) + ENNReal.ofReal ε

theorem Bounty.pile {x : ℕ} {A : Set (Ship F J S)} {b : ℝ≥0∞} (h : Bounty x A b)
    {Δ : Type} [Fintype Δ] {B : Set (Ship F (J × Δ) S)}
    (i : ∀ ζ, (∀ d, (fun y j => ζ y (j,d)) ∈ A) → ζ ∈ B) :
    Bounty x B (Nat.card Δ * b) := by
  let c : ℝ := Fintype.card Δ + 1
  have hc : 0 < c := by dsimp [c]; positivity
  intro ε he
  obtain ⟨M,d,hd,j,r⟩ := h _ (div_pos he hc)
  let batch : (Δ → M) →ₗ[Z.R] Ship F (J × Δ) S :=
    LinearMap.pi fun y => LinearMap.pi fun a => (LinearMap.proj a.1).comp <|
      (LinearMap.proj y).comp <| M.subtype.comp (LinearMap.proj a.2)
  refine ⟨batch.range,d,hd,?_,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact i _ fun k => j (t k).property
  conv_lhs => rw [Nat.card_eq_fintype_card]
  refine le_trans (mul_le_mul' le_rfl r) ?_
  rw [mul_add, ← LinearMap.range_comp]
  apply add_le_add
  · rw [show M.map (read x d) = ((read x d).comp M.subtype).range by
          rw [LinearMap.range_comp, Submodule.range_subtype]]
    apply replicate Z _ _ LinearMap.id
    intro t ht k
    exact funext fun j => congrFun ht (j,k)
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_div_assoc, div_le_iff₀ hc,mul_comm]
    dsimp [c]
    linarith

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
