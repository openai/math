module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Impact.Recipe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Scope

/-!
# Sharp comparison ranges

More about comparison and its cokernel in terminal degrees.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent

open CategoryTheory Limits HomologicalComplex SAC Impact

section
variable {C : Type 1} [LargeCategory C] [Abelian C] {V : Type}

/-- The boundary map from slot v, induced by inserting in the second
summand. Characterized by a commuting square on cycles and cohomology. -/
def Connects {X : Cpx C} {Y : V → Cpx C} {loc : ∀ v, X ⟶ Y v}
    (F : Fiber loc) (v : V) (i : ℤ)
    (δ : (Y v).homology i ⟶ F.obj.homology (i+1)) : Prop :=
  ∃ z : (Y v).cycles i ⟶ F.obj.cycles (i+1),
    (Y v).homologyπ i ≫ δ = z ≫ F.obj.homologyπ (i+1) ∧
    z ≫ F.obj.iCycles (i+1) ≫ F.fst.f (i+1) = 0 ∧
    z ≫ F.obj.iCycles (i+1) ≫ F.snd v (i+1) i rfl = (Y v).iCycles i ∧
    ∀ w ≠ v, z ≫ F.obj.iCycles (i+1) ≫ F.snd w (i+1) i rfl = 0

/-- Joint image is kernel of summation. The cokernel test:
relations among slots are precisely those from summation. -/
def SumsExactly [Fintype V] {X Q : C} (f : V → (X ⟶ Q)) : Prop :=
  (∑ v, f v) = 0 ∧
  ∀ {T : C} (g : V → (Q ⟶ T)), (∑ v, f v ≫ g v) = 0 → ∀ i j, g i = g j

end

variable {P : Plaza} {B : Wire P}

def Larger (G : Alphabet P) (Q : P.Δ) (R : ℝ) : Prop :=
  G.S.entropy (G.F.obj Q) ≠ ⊤ ∧ R < (G.S.entropy (G.F.obj Q)).toReal

/-- Arbitrarily large finite-entropy quotients Q of compact comparison
cokernel in degree r, reached from each place, with joint meromorphic
image exactly the kernel of summation. -/
def Overflowing (G : Alphabet P) {L : Lobby} {Y : Source L} (X : Expansion B Y)
    (r : ℕ) : Prop :=
  ∀ [Fintype L.V] (M : Coeff L.Q), L.Allowed M → Nontrivial M.B →
  ∀ i : ℤ, i + 1 = r →
  ∀ R : ℝ, ∃ Q, Larger G Q R ∧
    ∃ q : (X.compact M).obj.homology (i+1) ⟶ P.out.obj (P.inside.obj Q),
      Epi q ∧ X.comparison M (i+1) ≫ q = 0 ∧
      ∃ δ : ∀ v, ((X.laur v).obj (M.res (L.loc v))).homology i ⟶
          (X.compact M).obj.homology (i+1),
        (∀ v, Connects (X.compact M) v i (δ v) ∧ Epi (δ v ≫ q)) ∧
        SumsExactly (fun v => homologyMap (X.expand M v) i ≫ δ v ≫ q)

variable {S : Finset Nat.Primes} {W : World S} {K : Type} [Field K] [NumberField K]

/-- Sharp ranges and quotients, with r active axes. -/
structure Summit (G : Alphabet P) (N : Nation W K) {Y : Source (arena N)}
    (X : Expansion B Y) (r : ℕ) : Prop where
  overflow : Overflowing G X r
  /-- Laurent: at finite places, prime-to-residue-characteristic coefficient. -/
  away (v) (p : ℕ) (M : Coeff ((arena N).D v)) :
    Padic p (base (N.place v).val) → Nat.Coprime (Nat.card M.B) p →
      (∀ i : ℤ, i < (r : ℤ)-1 → IsIso (alpha B.W ((X.laur v).eval M) i)) ∧
      Mono (alpha B.W ((X.laur v).eval M) ((r : ℤ)-1))
  /-- Laurent: arbitrarily large quotients of top cokernel,
  at any place in the packet with any nonzero finite local coefficient. -/
  surplus (v) (M : Coeff ((arena N).D v)) (i : ℤ) :
    i + 1 = r → Nontrivial M.B →
      ∀ R : ℝ, ∃ Q, Larger G Q R ∧
        ∃ q : ((X.laur v).obj M).homology i ⟶ P.out.obj (P.inside.obj Q),
          Epi q ∧ alpha B.W ((X.laur v).eval M) i ≫ q = 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent
