module

public import OAI.AlgebraicGeometry.Langlands.TrCurve.Clock
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Frob
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete

/-!
Geometric Frobenius action on a stalk.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory
open TrCurve CategoryTheory NumberTheory.Langlands.AG.Space

variable {X Y : Spc} {Ω : Type} [Field Ω] [IsAlgClosed Ω]

abbrev geoPt (x : spec Ω ⟶ X) : etale.Pt X :=
  ⟨GeoFld.of Ω,x⟩

variable {p : ℕ} [Fact p.Prime] [CharP Ω p] {n m : ℕ}
  {x : spec Ω ⟶ X}

namespace GFFixed

def step (hx : GFFixed p n x) : (geoPt x).Step (geoPt x) :=
  ⟨_, hx⟩

def clock (hx : GFFixed p n x) : Clock etale X where
  p := geoPt x
  turn := hx.step

lemma step_zero : (gfFixed_zero p x).step = .refl _ := by
  ext1
  exact spGF_zero (Ω := Ω) (p := p)

lemma add (hx : GFFixed p n x) (hy : GFFixed p m x) : GFFixed p (n+m) x := by
  rw [GFFixed, spGF_add, Category.assoc, hy, hx]

lemma step_add (hx : GFFixed p n x) (hy : GFFixed p m x) :
    (hx.add hy).step = hy.step.trans hx.step := by
  ext1
  exact spGF_add (Ω := Ω) (p := p) (n := n) (m := m)

end GFFixed

namespace Adic
variable {ℓ : ℕ} (A : Adic ℓ etale X)

/-- Action on the stalk tower. -/
def gf (hx : GFFixed p n x) : (A.pt (geoPt x)).Hom (A.pt (geoPt x)) :=
  A.pass hx.step

lemma pull_gf (u : Y ⟶ X) {y : spec Ω ⟶ Y} (hy : GFFixed p n y) :
    (A.pull u).gf hy = A.gf (hy.comp u) :=
  (A.pass_map u hy.step).symm

lemma gf_const (hx : GFFixed p n x) (T : Tower ℓ) :
    (const etale X T).gf hx = T.id :=
  pass_const T hx.step

lemma gf_zero : A.gf (gfFixed_zero p x) = (A.pt (geoPt x)).id := by
  rw [gf, GFFixed.step_zero, pass_refl]

lemma gf_add (hx : GFFixed p n x) (hy : GFFixed p m x) :
    A.gf (hx.add hy) = (A.gf hx).comp (A.gf hy) := by
  rw [gf, GFFixed.step_add, pass_trans]; rfl

lemma gf_pow [Fact ℓ.Prime] (hx : GFFixed p n x) (k : ℕ) :
    (A.gf (hx.mul k)).Q = ((A.gf hx).Q : Module.End ℚ_[ℓ] _) ^ k := by
  suffices ∀ k (hy : GFFixed p (n*k) x),
      (A.gf hy).Q = ((A.gf hx).Q : Module.End ℚ_[ℓ] _) ^ k from this k _
  intro k
  induction k with
  | zero =>
    rw [Nat.mul_zero]
    intro hy
    rw [gf_zero, Tower.id_Q, pow_zero]
    rfl
  | succ k ih =>
    rw [Nat.mul_succ]
    intro hy
    rw [A.gf_add (hx.mul k) hx, Tower.Hom.comp_Q, ih, pow_succ]
    rfl

end Adic
open NumberTheory.Langlands.AG

/-- Lefschetz formula over a finite-field base: action on image stalks
of the unit. Used as input to the curve trace theorem. -/
class ClockLefschetz : Prop where
  formula {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (h : ℓ ≠ p)
    {k : Type} [Field k] [Finite k] [CharP k p]
    {Z : Spc} [IsScheme Z] (f : Z ⟶ spec k) (hs : Smooth f) (hp : Proper f)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω p]
    {n : ℕ} (hn : n ≠ 0) {x : spec Ω ⟶ spec k} (hx : GFFixed p n x) :
    let A := Adic.unit ℓ etale Z
    Finite (hx.clock.Fixed f) ∧ ∀ s : Finset ℕ,
      (∀ i, i ∉ s → Subsingleton ((A.image f i).pt (geoPt x)).Q) →
      ∑ i ∈ s, (-1)^i * LinearMap.trace ℚ_[ℓ] _ ((A.image f i).gf hx).Q =
        Nat.card (hx.clock.Fixed f)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
