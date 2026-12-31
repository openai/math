module

public import OAI.NumberTheory.Langlands.BZ.Irr.Basic
public import OAI.NumberTheory.Langlands.LocalChar.Exponent
public import OAI.NumberTheory.Langlands.SmRep.Twists
public import OAI.NumberTheory.Langlands.MGL.DetC
public import OAI.MeasureTheory.Langlands.MatrixGroupMeasurable
public import OAI.Topology.Langlands.TotallyDisconnected

/-!
# Character twists, duals and central characters for GL
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K] {n : ℕ}

/-- Character on GL obtained via determinant. -/
abbrev detChar (χ : LocalChar K) : MGL n K →ₜ* ℂˣ :=
  χ.comp MGL.detC

lemma detChar_apply (χ : LocalChar K) (g : MGL n K) :
    detChar χ g = χ (MGL.det g) := rfl

/-- The center acts via the indicated character. -/
def HasCentral (π : SmRep (MGL n K)) (χ : LocalChar K) : Prop :=
  ∀ (a : Kˣ) (v : π), π.ρ (MGL.scalar (Fin n) a) v = (χ a : ℂ) • v


open scoped Classical in
/-- Central character if one exists (otherwise 1).
This is well-defined and unique for irreducibles. -/
def central (π : SmRep (MGL n K)) : LocalChar K :=
  if h : ∃ χ, HasCentral π χ then h.choose else 1

lemma hasCentral_central {π : SmRep (MGL n K)} {χ : LocalChar K}
    (h : HasCentral π χ) : HasCentral π (central π) := by
  have hex : ∃ χ, HasCentral π χ := ⟨_, h⟩
  rw [central, dite_eq_left hex]
  exact hex.choose_spec

section

variable [LocalFld K] [IsUltrametricDist K]

/-- Twist by a character via determinant. -/
abbrev _root_.OAI.NumberTheory.Langlands.SmRep.detTwist (π : SmRep (MGL n K)) (χ : LocalChar K) :
    SmRep (MGL n K) := π.twist (detChar χ)

lemma _root_.OAI.NumberTheory.Langlands.SmRep.detTwist_ρ (π : SmRep (MGL n K)) (χ : LocalChar K)
    (g : MGL n K) (v : π) :
    (π.detTwist χ).ρ g v = (χ (MGL.det g) : ℂ) • π.ρ g v := rfl

end

namespace Irr

/-- Central character of an irreducible. -/
def central (x : Irr K) : LocalChar K := BZ.central x.rep

/-- Smooth dual. -/
@[instance_reducible]
def dual (x : Irr K) : Irr K := ofRep x.rep.dual

@[simp] lemma rank_dual (x : Irr K) : x.dual.rank = x.rank := rfl

/-- Complex conjugate. -/
@[instance_reducible]
def conjugate (x : Irr K) : Irr K := ofRep x.rep.conjugate

@[simp] lemma rank_conjugate (x : Irr K) : x.conjugate.rank = x.rank := rfl

variable [LocalFld K]

/-- Slope, i.e. real central exponent divided by rank. -/
def slope (x : Irr K) : ℝ := x.central.exponent / x.rank

variable [IsUltrametricDist K]

/-- Twist by a character via determinant. -/
@[instance_reducible]
def twist (x : Irr K) (χ : LocalChar K) : Irr K := ofRep (x.rep.detTwist χ)

@[simp] lemma rank_twist (x : Irr K) (χ : LocalChar K) : (x.twist χ).rank = x.rank := rfl

/-- Twist by a power of the normalized absolute value of determinant. -/
@[instance_reducible]
def nu (x : Irr K) (s : ℂ) : Irr K := x.twist (.normPow K s)

@[simp] lemma rank_nu (x : Irr K) (s : ℂ) : (x.nu s).rank = x.rank := rfl

/-- Rank one, from a local character. -/
@[instance_reducible]
def ofChar (χ : LocalChar K) : Irr K :=
  ofRep (.char (detChar (n := 1) χ))

@[simp] lemma rank_ofChar (χ : LocalChar K) : (ofChar χ).rank = 1 := rfl

end Irr

end OAI.NumberTheory.Langlands.BZ
