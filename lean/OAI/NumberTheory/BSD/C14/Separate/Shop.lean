module

public import OAI.NumberTheory.BSD.C14.Separate.Lights
public import OAI.NumberTheory.BSD.C14.Separate.Bargain
public import OAI.NumberTheory.BSD.C14.Dual.TensorDefs

/-!
# Priced flags

Bundle-local pricing and marker-testing principles.
Isolate the arithmetic lattice arguments from register bookkeeping.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14.Separate
open ShaFiniteness Stage Obj HeckeWeil.AR
open scoped HeckeWeil.AR.DualLen

variable {A : AC}

structure Offer (K : A.Bundle) {V : Type} (p : V → F K.DCut) : Prop where
  neutral : K.Neutral
  simple (i) : Simple (p i)

variable [A.Tensor] {V : Type} [Fintype V]

/-- Pricing on bundle flags. -/
structure Shop (s : StageLights A V) where
  pay (K : A.Bundle) : (V → F K.DCut) → F K.DCut
  zero (K) : K.Neutral → pay K (fun _ => 0) = 0
  trace {K p} : Offer K p → len (pay K p) = ∑ i, (s.place i).n * len (p i)
  arrow {K L} (f : K ⟶ᵦ L) {p q} :
    Offer K p → Offer L q →
    (∀ i x, f.fiber.dmap (cut (q i) x) ≤ cut (p i) x) →
    ∀ x, f.fiber.dmap (cut (pay L q) x) ≤ cut (pay K p) x
  external {K L p q} {U : L.DCut} {t : ℝ} :
    Offer K p → Offer (K ⊗ᵦ L) q → L.DClear U →
    (∀ i x, cut (p i) x ⊗ᵈ U ≤ cut (q i) (x+t)) →
    ∀ x, cut (pay K p) x ⊗ᵈ U ≤ cut (pay (K ⊗ᵦ L) q) (x+t)
  cheap {K p} : Offer K p → (∀ i, Boxed (p i)) →
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, Bargain K 3 (cut (pay K p) x)
  cheap_pair {B T K p} (f : B ⟶ᵦ T) {c} : T.Semistable c → c ≤ 1 →
    Offer K p → (∀ i, Boxed (p i)) →
    ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      Bargain (B ⊗ᵦ K) 3 (f.fiber.drange ⊗ᵈ cut (pay K p) x)
  /-- The block budgets alone supply an upper envelope for rectangles. -/
  shadow {B K u d r} (l : Lighting s B u d r) {err} (q : V → l.Block → F K.DCut) :
    B.Neutral → K.Neutral → 0 ≤ err → err ≤ 1 →
    (∀ i b, Simple (q i b)) → (∀ i b, Boxed (q i b)) →
    (∀ i b, len (q i b) ≤ err * K.rank) →
    ∃ y : F (B ⊗ᵦ K).DCut, anchor (-3) ≤ y ∧ y ≤ anchor 3 ∧
      len y ≤ (err + err) * (B ⊗ᵦ K).rank ∧
      ∀ g p, Offer K p → (∀ i, Boxed (p i)) →
        (∀ i b, l.near i b g → p i ≤ q i b) →
        ∀ J, l.Generator err g J →
          ∀ x, J ⊗ᵈ cut (pay K p) x ≤ cut y x

end OAI.NumberTheory.BSD.C14.Separate
