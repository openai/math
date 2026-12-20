module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.Frame
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Sheaf
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.HasClass
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.Frob
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Approx

/-!
# Compression: interface

For an admissible label α we provide:
* a representing strict gerbe, after the fixed multiple in the deformation lemma;
* a finite series of twisted carrier bundles;
* for arbitrarily high Frobenius, one small catalog and simultaneous
  approximation for all these bundles.

The frames and letters described in `Frame` are the output. As input
to that part we allow any coordinatization, i.e. any neutral twisted
bundle representing the Frobenius-pushed sheaf.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier

open Filter Coding

section

variable {k : Type} [Field k] {d h l : ℕ} (P : Panel k d)
variable [Fact (ringChar k).Prime]

/-- Approximation after a Frobenius iterate. We allow any neutral
coordinatization of the pushed module on `hD`. -/
def HitsCarrier (hh : 0 < h) (N : ℕ) (C : Catalog k (Letters d h l)) (σ : k ≃+* k)
    (e : ℕ) {r : ℕ} (G : P.X.TB (Fin r)) : Prop :=
  ∀ {M : Type} [Fintype M] [DecidableEq M],
    Fintype.card M = r * (ringChar k ^ e) ^ 2 →
    ∀ E : (P.D h).TB M, E.Neutral →
      (E.sheaf.Equiv ((G.pull (P.ι _)).sheaf.fwd (P.frobD e h))) →
      ∃ T : Letters d h l → Matrix M M k, Framed P hh E T ∧
        App C (1/N) (ofMatrices (fun i => (T i).map σ))

/-- A family with polynomial-size catalogs, simultaneous in the family. -/
def Compressed (A : ℕ) {n r : ℕ} (G : Fin n → P.X.TB (Fin r)) : Prop :=
  ∀ {h l N : ℕ} (hh : 0 < h), d * (h+6) ≤ l → 0 < N →
    ∃ᶠ e : ℕ in atTop,
      ∃ (σ : k ≃+* k) (C : Catalog k (Letters d h l)),
        C.size ≤ (h + l + N) ^ A ∧
          ∀ i, HitsCarrier P hh N C σ e (G i)

end

class Compression : Prop where
  compress {k : Type} [Field k] [IsAlgClosed k] [Fact (ringChar k).Prime]
      {d : ℕ} (P : Panel k d) (D : DeformationData P) :
    ∃ A : ℕ, ∀ {n : ℕ}, 0 < n → (ringChar k).Coprime n → D.Sufficient n →
      ∀ (z : KummerRoot.On n (Sp k)) (α : P.F.pair.H (ZMod n) 2),
        (∀ (C : SchFT k) (f : C.X ⟶ P.X), f ≫ P.π = C.π →
          IsProjective C.π → Smooth C.π → IsIntegral C.X → Order.krullDim C.X = 1 →
          Et.pullH (ZMod n) f 2 (P.F.pair.π (ZMod n) 2 α) = 0) →
        ∃ (g : P.X.Gerb) (r : ℕ) (G : Fin n → P.X.TB (Fin r)),
          g.HasPairClass (z.pull P.π) (D.scalar • α) ∧
          0 < r ∧ (∀ i, (G i).Charge (g ^ i.val)) ∧
          Compressed P A G

end OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier
