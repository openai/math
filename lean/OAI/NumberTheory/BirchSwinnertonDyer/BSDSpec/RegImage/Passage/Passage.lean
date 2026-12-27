module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Cech
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Reader.Cup


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Passage
open Reader

/-! ### Formal complexes -/

/-- Table of integral combinations of arrows.
The entries `(i,j)` are formal sums on arrows from `D[i]` to `E[j]`.
Written with a list of terms in each row. -/
structure Table (D E : Test) where
  K : D.I → Type
  [terms (i : D.I) : Fintype (K i)]
  dst (i : D.I) : K i → E.I
  c (i : D.I) : K i → ℤ
  arrow (i : D.I) (k : K i) : (D.X i).Hom (E.X (dst i k))

attribute [instance] Table.terms

variable {D E F : Test}

def δ (D : Test) : Table D D where
  K := D.E
  dst := D.dst
  c := D.c
  arrow := D.arrow

/-- Read a row via any function on arrows; in particular,
can read any coefficient at any specified arrow. -/
def Table.atRow (m : Table D E) (i : D.I)
    (φ : ∀ j, (D.X i).Hom (E.X j) → ℤ) : ℤ :=
  ∑ k, m.c i k * φ (m.dst i k) (m.arrow i k)

def Table.thenRow (m : Table D E) (n : Table E F) (i : D.I)
    (φ : ∀ j, (D.X i).Hom (F.X j) → ℤ) : ℤ :=
  m.atRow i fun j u => n.atRow j fun k v => φ k (v.comp u)

/-- Only edges lowering degree by n occur:
pair with functions vanishing at such edges. -/
def Table.Degree (m : Table D E) (n : ℤ) : Prop :=
  ∀ i φ, (∀ j, D.deg i = E.deg j + n → ∀ u, φ j u = 0) → m.atRow i φ = 0

def sign (n : ℤ) : ℤ := if Even n then 1 else -1

/-- Genuine formal complex:
the differential is of homological degree −1, square zero. -/
def Valid (D : Test) : Prop :=
  (δ D).Degree 1 ∧ ∀ i φ, (δ D).thenRow (δ D) i φ = 0

/-- Homogeneous chain map, degree `n` (cohomological). -/
def Table.Arrow (m : Table D E) (n : ℤ) : Prop :=
  m.Degree n ∧ ∀ i φ, (δ D).thenRow m i φ = sign n * m.thenRow (δ E) i φ

/-- Chain map to tensor product E⊗F with just one arrow in each row
(in particular, we have this when D is the tensor product itself). -/
structure Fork (D E F : Test) where
  l : D.I → E.I
  r : D.I → F.I
  L (i : D.I) : (D.X i).Hom (E.X (l i))
  R (i : D.I) : (D.X i).Hom (F.X (r i))
  degree (i) : D.deg i = E.deg (l i) + F.deg (r i)
  chain (i) (φ : ∀ j k, (D.X i).Hom (E.X j) → (D.X i).Hom (F.X k) → ℤ) :
    (δ D).atRow i (fun h u => φ _ _ ((L h).comp u) ((R h).comp u)) =
      (δ E).atRow (l i) (fun _ v => φ _ _ (v.comp (L i)) (R i)) +
      sign (E.deg (l i)) * (δ F).atRow (r i) (fun _ w => φ _ _ (L i) (w.comp (R i)))

/-! ### Transport on cohomology (graph on cocycles) -/

def Table.pull (m : Table D E) (T : Theory) (x : T.Total E) : T.Total D :=
  fun i => ∑ k, m.c i k • T.pull (D.term i) (E.term (m.dst i k)) (m.arrow i k) (x (m.dst i k))

variable {j j' : Qbar →+* ℂ}

def Scaled (S : Singular j ℂ) (a : ℂ) (x y : S.T.Total D) : Prop :=
  ∀ i b c, (D.X i).SmoothCube j c →
    S.eval (D.term i) b (y i) c = a * S.eval (D.term i) b (x i) c

/-- Cup on diagrams, pulled back along the fork:
cup termwise, with Koszul sign. -/
def Fork.Product (f : Fork D E F) (S : Singular j ℂ)
    (x : S.T.Total E) (y : S.T.Total F) (z : S.T.Total D) : Prop :=
  ∀ i b c, (D.X i).SmoothCube j c →
    let u := S.T.pull (D.term i) (E.term _) (f.L i) (x (f.l i))
    let v := S.T.pull (D.term i) (F.term _) (f.R i) (y (f.r i))
    let ev := S.eval (D.term i)
    ev b (z i) c = Cubical.diag
      (fun p q s t => (sign (p * F.deg (f.r i)) • ev p u s) * ev q v t) b c

def Exact (T : Theory) (x : T.Total D) : Prop := ∃ y, T.d D y = x

/-- Graded, complex-linear isomorphism on cohomology.
We ask for a relation on (possibly inhomogeneous) cocycles
inducing such an isomorphism. -/
structure Bridge (S : Singular j ℂ) (S' : Singular j' ℂ) (D : Test) where
  rel : S.T.Total D → S'.T.Total D → Prop
  closed (x x') : rel x x' → S.T.d D x = 0 ∧ S'.T.d D x' = 0
  exact_iff (x x') : rel x x' → (Exact S.T x ↔ Exact S'.T x')
  left (x) : S.T.d D x = 0 → ∃ x', rel x x' ∧ ∀ n, S.T.Deg D n x → S'.T.Deg D n x'
  right (x') : S'.T.d D x' = 0 → ∃ x, rel x x'
  sub (x x' y y') : rel x x' → rel y y' → rel (x-y) (x'-y')
  scale (a x x' y y') : rel x x' → Scaled S a x y → Scaled S' a x' y' → rel y y'

/-- Isomorphisms compatible with chain maps and products. -/
structure Actor (S : Singular j ℂ) (S' : Singular j' ℂ) where
  act (D : Test) : Valid D → Bridge S S' D
  natural {D E : Test} (d e) (f : Table D E) (n) : f.Arrow n →
    ∀ x x', (act E e).rel x x' → (act D d).rel (f.pull S.T x) (f.pull S'.T x')
  tensor {D E F : Test} (d e h) (f : Fork D E F) (x x' y y' z z') :
    (act E e).rel x x' → (act F h).rel y y' →
    f.Product S x y z → f.Product S' x' y' z' → (act D d).rel z z'

open scoped TensorProduct Abelian

variable {S : Models} {D₁ D₂ : Diagram} {n₁ n₂ : ℤ} {P₁ P₂ : Packet}

abbrev On (S : Models) (j j' : Qbar →+* ℂ) := Actor (S.singular j ℂ) (S.singular j' ℂ)

/-- Reading out an actor on cohomology for a diagram over ℚ (ignoring Tate twists). -/
def Moves (a : On S j j') (R : Basis S j D₁ n₁ P₁)
    (u : Module.End ℂ (ℂ ⊗[ℚ] P₁.space)) : Prop :=
  ∃ d : Valid D₁.geo, ∀ v, ∃ x y,
    (a.act D₁.geo d).rel x y ∧ R.Read j v id x ∧ R.Read j' (u v) id y

/-- Certificate for a surjection from the dual of P₂ (untwisted)
to P₁ (twist adjusted via the one-dimensional quotient pr). -/
structure Certificate (R₁ : Basis S j D₁ n₁ P₁) (pr : P₁.space →ₗ[ℚ] ℚ)
    (R₂ : Basis S j D₂ n₂ P₂) where
  transfer : Module.Dual ℚ P₂.space →ₗ[ℚ] P₁.space
  surjective : Function.Surjective transfer
  over (K : Type) [Field K] [CharZero K] :
    Module.Dual K (K ⊗[ℚ] P₂.space) →ₗ[K] K ⊗[ℚ] P₁.space
  extends_transfer (K : Type) [Field K] [CharZero K]
    (x : Module.Dual ℚ P₂.space) (y : Module.Dual K (K ⊗[ℚ] P₂.space)) :
    (∀ v, y (1 ⊗ₜ v) = x v) → over K y = 1 ⊗ₜ transfer x
  filtration (n : ℤ) :
    P₁.F n = (P₂.F (1-n)).dualAnnihilator.map (over ℂ)
  galois (p : Nat.Primes) (g : G) (x) :
    P₁.gal p g (over ℚ_[p] (x.comp (P₂.gal p g))) = over ℚ_[p] x
  actors (g : G) (a : On S j (j.comp g.toAlgHom.toRingHom)) :
    ∃ u v, ∃ c : ℂ, Moves a R₁ u ∧ Moves a R₂ v ∧ c ≠ 0 ∧
      (pr.baseChange ℂ).comp (c • u) = pr.baseChange ℂ ∧
      ∀ x, c • u (over ℂ (x.comp v)) = over ℂ x

/-- Surjective path presentation in depth d, with transfer
intertwining transport by actors. -/
def Pass (d : ℕ) (L : Basis S j D₁ n₁ P₁) (pr : P₁.space →ₗ[ℚ] ℚ) : Prop :=
  ∃ (D : Diagram) (_ : PathDiagram d D) (P : Packet)
    (R : Reads S j D 0 0 P), Nonempty (Certificate L pr R.toBasis)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Passage
