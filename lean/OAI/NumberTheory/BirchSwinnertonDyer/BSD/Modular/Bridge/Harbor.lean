module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bridge.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Vectors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Mode
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Mini

/-!
# Patch interface

Transport torsion systems of eigenvalues between components and levels.

The `safe` subgroups are an abstraction over auxiliary congruence
subgroups and augmentation depths. A lighting condition, deliberately
formulated with no mention of auxiliary primes: roughly, we can witness
our mode condition in a tame-level box, in a sufficiently uniform way
at the auxiliary levels. In particular an honest witness spherical
outside the original set of primes suffices (`Harbor.lit`).

Lighting unlocks two patching conclusions:

* synthetic data: any allowed local lifts show up, modulo arbitrary
  powers, in the safe groups;
* for an allowed global lift, similarly, and we can descend at
  auxiliary primes and bound augmentation depth linearly.

In the global case, `Harbor.restore` gives a symbol of order p^r,
spherical outside S, of depth at most C·r. The same C works for every
positive r. The existence theorem is
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bridge.exists_harbor`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bridge

open Auto Filter
open Nat (Primes)

variable {p : Primes} (X : Start p) (S : Finset Primes)

abbrev Modes (p : Primes) := (q : Primes) → Mode p q

def ModesValid (c : Modes p) : Prop :=
  ∀ q ∈ S, q ≠ p → (c q).Valid (X.r.loc q)

/-- Expression cutting out the desired mode condition on eigenpackets. -/
def Selector (b : Box) (c : Modes p) (F : B.Expr p Gℚ) : Prop :=
  ∀ ρ, X.Occurs {x | b.Has p S x} ρ → F.eval ρ.tr ≠ 0 →
    ∀ q ∈ S, q ≠ p → (c q).Allows (ρ.loc q)

/-- Lighting, relative to the safe groups. -/
def Lit (safe : ℕ → ℕ → AddSubgroup X.H) (b : Box) (c : Modes p) : Prop :=
  ∃ d, ∀ᶠ m in atTop, ∃ x ∈ safe m d, b.Has p S x ∧
    ∃ F, Selector X S b c F ∧ F.op X.t x ≠ 0

/-- Abstract auxiliary system with patching properties. -/
structure Harbor where
  safe : ℕ → ℕ → AddSubgroup X.H
  map {m d : ℕ} {x : X.H} (hx : x ∈ safe m d) (f : AddMonoid.End X.H)
    (hp : LocalComm p f) (hout : ∀ q ∉ S, LocalComm q f) :
    f x ∈ safe m d
  old {m d : ℕ} {q : Primes} (hq : q ∈ S) (hne : q ≠ p)
    {x y : X.H} (hx : FixedAt q ⊤ x) (hy : FixedAt q ⊤ y)
    (h : x + weyl q • y ∈ safe m d) : x ∈ safe m d ∧ y ∈ safe m d
  eventually {x : X.H} (hx : ∀ q ∉ S, FixedAt q ⊤ x) :
    ∃ d, ∀ᶠ m in atTop, x ∈ safe m d
  /-- Patching into given local data. -/
  synthetic {b : Box} {c} (hb : b.Valid p S) (hc : ModesValid X S c) (hl : Lit X S safe b c)
    (y : (q : Primes) → GRep (Gq q) ℤ_[p])
    (hy : ∀ q ∈ S, LocalRestore (X.r.loc q) (y q))
    (ha : ∀ q ∈ S, q ≠ p → (c q).Allows (y q)) (r : ℕ) (hr : 0 < r) :
    ∃ d, ∀ᶠ m in atTop, ∃ x ∈ safe m d, b.Has p S x ∧ addOrderOf x = p.val^r ∧
      ∃ ρ : GRep Gℚ (Mini p r), X.MiniLift ρ ∧ Mini.Eigen X.t ρ x ∧
        ∀ q ∈ S, Mini.Fits ρ (y q)
  /-- Patching into a given global representation. -/
  restore {b : Box} {c} (hb : b.Valid p S) (hc : ModesValid X S c) (hl : Lit X S safe b c)
    (ρ : GRep Gℚ ℤ_[p]) (hr : X.Restore ρ)
    (hu : ∀ q ∉ S, ρ.UnramAt q)
    (ha : ∀ q ∈ S, q ≠ p → (c q).Allows (ρ.loc q)) :
    ∃ C : ℕ, ∀ r : ℕ, 0 < r → ∃ x, b.Has p S x ∧ addOrderOf x = p.val^r ∧
      (∀ g, X.t g x = ρ.tr g • x) ∧
      (∀ q ∉ S, FixedAt q ⊤ x) ∧ B.Shallow p (ballAct p) (C*r) x

variable {X S} {q : Primes} {b : Box} {c : Modes p} {x : X.H}

namespace Harbor

variable (A : Harbor X S) {m d : ℕ}

/-- Lighting from a single fixed witness. -/
lemma lit (hx : ∀ q ∉ S, FixedAt q ⊤ x) (hb : b.Has p S x)
    {F} (hF : Selector X S b c F) (hne : F.op X.t x ≠ 0) :
    Lit X S A.safe b c := by
  obtain ⟨d,hd⟩ := A.eventually hx
  exact ⟨d,hd.mono fun _ h => ⟨_,h,hb,F,hF,hne⟩⟩

lemma smul {R : Type*} [DistribSMul R X.H] [SMulCommClass G R X.H]
    (hx : x ∈ A.safe m d) (r : R) : r • x ∈ A.safe m d :=
  A.map hx (DistribSMul.toAddMonoidHom _ r)
    (fun _ y => (smul_comm _ _ y).symm) fun _ _ _ y => (smul_comm _ _ y).symm

lemma translate (hx : x ∈ A.safe m d) (g : G) (hp : g p = 1)
    (hout : ∀ q ∉ S, g q = 1) : g • x ∈ A.safe m d :=
  A.map hx (shift g) (LocalComm.of_shift g hp) fun q h => LocalComm.of_shift g (hout q h)

end Harbor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bridge
