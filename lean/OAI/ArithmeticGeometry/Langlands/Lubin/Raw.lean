module

public import OAI.NumberTheory.Langlands.ClosureHom.LocalLabel
public import OAI.ArithmeticGeometry.Langlands.Lubin.Period
public import OAI.NumberTheory.Langlands.LocalArtin
public import OAI.NumberTheory.Langlands.RamificationIndices

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Lubin

open GroupTheory.Langlands NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime]

local notation "k" => QpBar p
local notation "S" => Cris p
local notation "f" => resDegree ℚ_[p] K

def emb (h : (resChar K).val = p) : K →+* k :=
  (pClosure K p h).emb (finite_pClosure K p h)

theorem isometry_emb (h : (resChar K).val = p) : Isometry (emb h) :=
  fun x y => (pClosure K p h).isometry_fixedBaseEquiv (isometry_pClosure K p h) x y

/-- The label evaluated at σ. -/
def target (h : (resChar K).val = p) (σ : Gp p) : PEmbedding p K :=
  ⟨σ.symm.toRingHom.comp (emb h), (isometry_of_isAlgebraic σ.symm.toAlgHom).comp (isometry_emb h)⟩

theorem target_apply (h : (resChar K).val = p) (σ : Gp p) (x : K) :
    (target h σ).1 x = σ.symm (emb h x) := rfl

open Classical in
def delta (τ : PEmbedding p K) (σ : Gp p) : ℤ :=
  if target τ.resChar_eq σ = τ then 1 else 0


variable [PeriodRings]

def RawStatement (π : Kˣ) (g : AbsGal K) (τ : PEmbedding p K) : Prop :=
  ∃ x : S, (phi p ^ f) x = algebraMap k S (τ.1 π) * x ∧
    IsRegular x ∧
    (∀ σ (n : ℕ), eval σ ((phi p ^ n) x) ∈ BdR.fil p 0) ∧
    (∀ σ, eval σ x ∈ BdR.fil p (delta τ σ)) ∧
    act (pGal K p τ.resChar_eq g) x = x

/-- Weak Lubin periods. The period is regular, not assumed a unit.
We require invariance by a single Artin element, no character. -/
class RawPeriods : Prop where
  exists_raw {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime] (π : Kˣ) (hπ : IsUnif (π : K)) (g : AbsGal K)
    (hg : artLocal K π = TopAb.mk _ g) (τ : PEmbedding p K) : RawStatement π g τ

end OAI.ArithmeticGeometry.Langlands.Lubin

