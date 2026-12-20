module
public import OAI.NumberTheory.HeckeWeil.G.Stage
public import OAI.NumberTheory.HeckeWeil.G.Power

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR

variable {P : Type} {ν : P → ℝ} {S : Bare ν}

/-- A test family of pairs (generic point, local points). Outside a
mandatory finite set of places the local points are solar.
Membership is closed under operations. All local points are required
centered modulo scalars, with mean matching that of the generic point. -/
structure Tests (S : Bare ν) where
  must : Finset P
  test : ∀ {A}, S.X A → (∀ v, S.Y v A) → Prop
  aligned {A} {m : S.X A} {z} (h : test m z) (v : P) (hv : v ∉ must) :
    z v = S.R v m
  centered {A} {m : S.X A} {z} (h : test m z) (v : P) :
    Center (shift (z v) (-len m))

  anchor (A) (t : ℝ) : test (AR.anchor t : S.X A) (fun _ => AR.anchor t)
  act {A B} {m : S.X A} {z} (g : A ⟶ᵍ B) (h : test m z) :
    test (g ▷ᵍ m) (fun v => g ▷ᵍ z v)
  ten {A B} {m : S.X A} {m' : S.X B} {z z'} (h : test m z) (h' : test m' z') :
    test (m ⊗ᵍ m') (fun v => z v ⊗ᵍ z' v)
  stack {A} (I : Slots) (m : I → S.X A) (z : I → ∀ v, S.Y v A)
      (h : ∀ i, test (m i) (z i)) :
    test (BlockData.stack I m) (fun v => BlockData.stack I (fun i => z i v))
  mix {A} (I : Slots) (g : I.GLQ) {m : S.X (S.F.copy I ▣ A)} {z} (h : test m z) :
    test (BlockData.mix I g m) (fun v => BlockData.mix I g (z v))

/-- Charge (a lower bound). Uses the positive-sign pairing convention
of `AR.charge`. -/
def Bare.fee (S : Bare ν) (s : Finset P) {A} (x m : S.X A) (z : ∀ v, S.Y v A) : ℝ :=
  ∑ v ∈ s, ν v * (charge (S.R v) x (z v) - pair x m)

abbrev Quotes (S : Bare ν) := ∀ {A}, S.X A → ℝ → Prop

/-- Feasibility in product-closed form. No closure under gates or
limiting prices is required. -/
structure Feasible (T : Tests S) (q : Quotes S) : Prop where
  zero (A) : q (0 : S.X A) 0
  ticks (A) (I : Slots) (f : I → ℝ) : q (stack I (fun i => (anchor (f i) : S.X A))) 0
  ten {A B} {x : S.X A} {y : S.X B} {a b} :
    q x a → q y b → q (x ⊗ᵍ y) (a + b)
  fee_le {A} {x : S.X A} {a} (hx : q x a) {s} (hs : T.must ⊆ s) {m z}
      (hm : T.test m z) :
    S.fee s x m z ≤ a

/-- Extra properties after a reset: lower bounds and witnesses. -/
structure Witnessed (T : Tests S) (h : HeightFn S) : Prop where
  lower {A} (x : S.X A) {s} (hs : T.must ⊆ s) {m z} (hm : T.test m z) :
    (S.fee s x m z : WithTop ℝ) ≤ h x
  witness {A} (x : S.X A) (a : ℝ) (ha : (a : WithTop ℝ) < h x) :
    ∃ (n : ℕ) (_ : 0 < n) (B : S.F) (y : S.X B) (s : Finset P) (_ : T.must ⊆ s), ∃ m z,
      T.test m z ∧
      ↑(n * a : ℝ) + h y < (S.fee s (powPt x n ⊗ᵍ y) m z : WithTop ℝ)

/-- Transfer height lower bounds to perturbations of tensor powers. -/
def Robust (R : Stage ν) : Prop :=
  ∀ {A} (x : R.X A) (a : ℝ), (a : WithTop ℝ) < R.h x →
    ∃ C : ℝ, ∀ (n : ℕ) (y : R.X (powReg A n)),
      ((n * a - C * Real.sqrt n * dist y (powPt x n) : ℝ) : WithTop ℝ) ≤ R.h y

/-- Height reset interface. -/
class ResetAPI : Prop where
  exists_height {P : Type} {ν : P → ℝ} {S : Bare ν} {T : Tests S} {q : Quotes S}
      (hq : Feasible T q) :
    ∃ h : HeightFn S, IsHeight S h ∧ Witnessed T h ∧
      ∀ {A} {x : S.X A} {a : ℝ}, q x a → h x ≤ ↑a
  robust {P : Type} {ν : P → ℝ} (R : Stage ν) (T : Tests R.toBare) :
    Witnessed T R.h → Robust R

end OAI.NumberTheory.HeckeWeil.G
