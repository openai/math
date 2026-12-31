module

public import OAI.NumberTheory.Langlands.BlochKato.Hedge.TransverseAPI
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Seed

/-!
# Combined result at the level of Variance Leaves
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Hedge
open Section Fam _root_.MeasureTheory _root_.Filter _root_.Topology Transverse Sheets
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {p : Nat.Primes} {n : ℕ}

variable (R : Radar F) (M : F.Model) (L : Filter ℝ) (c : ℝ)

/-- The slab through-gap assay at the actual strip X recovers the same
integrated readings (on every patch) as Y in the limit on L. After this first
limit use Y's laws verbatim, including exhaustion over slab windows. -/
structure SameTest {j : Mesh} (X Y : j.Index → Strip F p)
    (C : FlagChain F.Generic n) (s : j.Index) (i : Fin n) : Prop where
  finite (K a t) : ∀ᵐ z ∂legMeasure G p,
    (shadow R M p z).through s.val (X s z) C i K a t ≠ ⊤
  integrable (K a) : ∀ᶠ t in atTop,
    Integrable ((basin X).raw R M C s i K a t) (legMeasure G p)
  limit (K a u) : Tendsto
    (fun t => ∫ z in u, (basin X).raw R M C s i K a t z ∂legMeasure G p) L
    (𝓝 (∫ z in u, (basin Y).shine R M C s i K a z ∂legMeasure G p))

variable {S : Finset Nat.Primes} {m : S → Mesh}

structure Reading (X Y : Strips F m) (A : Shape m) (d : ℝ) : Prop
    extends Recovered R M L c X Y where
  certificate : Permit.Certificate R M (trial Y) (panels Y A) d
  bound {n : ℕ} (C : FlagChain F.Generic n) (hc : RegularFlag C) :
    (trial Y).Bound R M C (panels Y A) d
  assays {n : ℕ} (C : FlagChain F.Generic n) (hc : RegularFlag C) (p : S) (s i) :
    (trial Y p).Moments R M C s i ∧
    (trial Y p).Mirrors R M C s i ∧
    SameTest R M L (X p) (Y p) C s i

def Readings :=
  ∀ {S : Finset Nat.Primes} {m : S → Mesh} {X : Strips F m} {A d},
    Tilt R M L c X → Certificate R M L c X A d →
      ∃ Y, Reading R M L c X Y A d

end OAI.NumberTheory.Langlands.BlochKato.Hedge
