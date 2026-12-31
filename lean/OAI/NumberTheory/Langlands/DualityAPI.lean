module

public import OAI.NumberTheory.Langlands.FRep.Dagger
public import OAI.NumberTheory.Langlands.FRep.DPlus
public import OAI.NumberTheory.Langlands.FRep.Positive
public import OAI.NumberTheory.Langlands.PeriodOps
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.SelmerGlobal
import OAI.NumberTheory.Langlands.GlobalMap

/-!
# Numeric consequences of Poitou–Tate and local Bloch–Kato theory

Interfaces `FiniteSelmer`, `LocalBK`, `GlobalBK`. Theorems below
provide dot notation and corollaries, all assuming the relevant interface.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands

open Module

variable {F : Type} [Field F] [NumberField F]
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {p : ℕ} [Fact p.Prime] [PeriodRings]

namespace FRep

open ArithmeticGeometry.Langlands

variable (X : FRep (QpBar p) (AbsGal K))

/-- Local condition dimension. -/
def hCondition (b : BK) : ℕ := finrank (QpBar p) (X.localCondition p b)

/-- Dimension of the φ=1 subspace in Dcris (away from p: dimension of local invariants). -/
def poleDim : ℕ :=
  if h : (resChar K).val = p then finrank (QpBar p) (X.DCrisFixed (pGal K p h))
  else X.h0

theorem poleDim_at (h : (resChar K).val = p) :
    X.poleDim = finrank (QpBar p) (X.DCrisFixed (pGal K p h)) := dite_eq_left h

theorem poleDim_away (h : (resChar K).val ≠ p) : X.poleDim = X.h0 := dite_eq_right h

end FRep

/-- Selmer finiteness. -/
class FiniteSelmer [PeriodRings] : Prop where
  finite_selmerBy
    {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (hX : X.Geometric)
    (T : Finset (FinPlace F)) (b : FinPlace F → BK)
    (hb : ∀ v ∉ T, b v = .f) :
    FiniteDimensional (QpBar p) (X.selmerBy p b)

/-- Local identities and finiteness (`mx:local`). -/
class LocalBK [PeriodRings] : Prop where
  finite_H1
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal K)} (hX : X.LocalGeometric) :
    FiniteDimensional (QpBar p) X.H1
  dim_f
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal K)} (hX : X.LocalGeometric) :
    X.hCondition .f = X.h0 + X.localPosHT
  dim_e
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal K)} (hX : X.LocalGeometric) :
    X.hCondition .f = X.hCondition .e + X.poleDim
  dim_g
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal K)} (hX : X.LocalGeometric) :
    X.hCondition .g = X.hCondition .f + X.dagger.poleDim
  dim_H1
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal K)} (hX : X.LocalGeometric) :
    finrank (QpBar p) X.H1 = X.hCondition .f + X.dagger.hCondition .f

/-- General Greenberg–Wiles formula with finitely many conditions changed. -/
class GlobalBK [PeriodRings] : Prop extends FiniteSelmer, LocalBK where
  gw
    {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (hX : X.Geometric)
    (T : Finset (FinPlace F)) (b : FinPlace F → BK)
    (hb : ∀ v ∉ T, b v = .f) :
    (finrank (QpBar p) (X.selmerBy p b) : ℤ) - X.h0 -
      ((finrank (QpBar p) (X.dagger.selmerBy p (BK.dual ∘ b)) : ℤ) - X.dagger.h0) =
    (X.posHT : ℤ) - X.dPlus +
      ∑ v ∈ T, (((X.loc v).hCondition (b v) : ℤ) - (X.loc v).hCondition .f)

namespace FRep

variable {X : FRep (QpBar p) (AbsGal F)}

theorem Geometric.finite_selmer [FiniteSelmer] (hX : X.Geometric) (T : Finset (FinPlace F)) :
    FiniteDimensional (QpBar p) (X.selmer T) :=
  FiniteSelmer.finite_selmerBy hX T _ fun _ => BK.gOn_notMem

/-- Greenberg–Wiles (`mx:gw`). -/
theorem Geometric.gw_finrank [GlobalBK] (hX : X.Geometric) :
    (finrank (QpBar p) (X.selmer ∅) : ℤ) - X.h0 -
      ((finrank (QpBar p) (X.dagger.selmer ∅) : ℤ) - X.dagger.h0) =
    (X.posHT : ℤ) - X.dPlus := by
  have he : BK.dual ∘ BK.gOn (F := F) ∅ = BK.gOn ∅ := funext fun v => by simp
  have h := GlobalBK.gw hX ∅ (BK.gOn ∅) (fun v _ => BK.gOn_empty v)
  rw [he, Finset.sum_empty, add_zero] at h
  exact h

private theorem selmer_dual_gOn (T : Finset (FinPlace F))
    (h : ∀ v ∈ T, ∀ z ∈ X.selmer ∅, X.locH1 v z ∈ (X.loc v).localCondition p .e) :
    X.selmerBy p (BK.dual ∘ BK.gOn T) = X.selmer ∅ := by
  ext z
  rw [mem_selmerBy]
  constructor
  · intro hz
    rw [mem_selmer_empty]
    intro v
    specialize hz v
    by_cases hv : v ∈ T
    · rw [Function.comp_apply, BK.gOn_mem hv] at hz
      exact localCondition_e_le_f p _ hz
    · rwa [Function.comp_apply, BK.gOn_notMem hv] at hz
  · intro hz v
    by_cases hv : v ∈ T
    · rw [Function.comp_apply, BK.gOn_mem hv]
      exact h v hv z hz
    · rw [Function.comp_apply, BK.gOn_notMem hv]
      exact (X.mem_selmer_empty z).mp hz v

/-- Increment formula. If the dual localizations satisfy e, relaxing f to g
increases the global dimension by the sum of local dimensions of g/f. -/
theorem Geometric.selmer_increment [GlobalBK] (hX : X.Geometric)
    (T : Finset (FinPlace F))
    (h : ∀ v ∈ T, ∀ z ∈ X.dagger.selmer ∅,
      X.dagger.locH1 v z ∈ (X.dagger.loc v).localCondition p .e) :
    finrank (QpBar p) (X.selmer T) =
      finrank (QpBar p) (X.selmer ∅) + ∑ v ∈ T, (X.dagger.loc v).poleDim := by
  have hT := GlobalBK.gw hX T _ (fun _ => BK.gOn_notMem)
  have sum_eq :
      ∑ v ∈ T, (((X.loc v).hCondition (BK.gOn T v) : ℤ) - (X.loc v).hCondition .f) =
      ↑(∑ v ∈ T, (X.dagger.loc v).poleDim) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [BK.gOn_mem hv, LocalBK.dim_g (hX.loc v), Nat.cast_add, add_sub_cancel_left]
    have : X.dagger.loc v = (X.loc v).dagger := X.galRes_dagger _
    rw [this]
  rw [selmer_dual_gOn T h, sum_eq, ← hX.gw_finrank] at hT
  change (finrank (QpBar p) (X.selmer T) : ℤ) - _ - _ = _ at hT
  omega

theorem Geometric.finite_selmerWith [FiniteSelmer] (hX : X.Geometric)
    (T : Finset (FinPlace F)) (m : X.LocalFamily)
    (hm : ∀ v ∉ T, m v ≤ (X.loc v).localCondition p .f) :
    FiniteDimensional (QpBar p) (X.selmerWith m) := by
  classical
  let b : FinPlace F → BK := fun v => if v ∈ T then .relaxed else .f
  have hb : ∀ v ∉ T, b v = .f := fun _ hv => ite_eq_right hv
  have := FiniteSelmer.finite_selmerBy hX T b hb
  apply Submodule.finiteDimensional_of_le (S₂ := X.selmerBy p b)
  apply X.selmerWith_mono
  intro v
  change _ ≤ (X.loc v).localCondition p (b v)
  by_cases hv : v ∈ T
  · simp [b, hv]
  · rw [hb v hv]
    exact hm v hv

omit [PeriodRings] in
private theorem selmer_le_aux
    {k : Type} [Field k] {H : Type} [AddCommGroup H] [Module k H]
    (S L : Submodule k H) [FiniteDimensional k S] [FiniteDimensional k L]
    {ι : Type} (T : Finset ι)
    {E : ι → Type} [∀ v, AddCommGroup (E v)] [∀ v, Module k (E v)]
    [∀ v, FiniteDimensional k (E v)]
    (g : (v : ι) → H →ₗ[k] E v) (m : (v : ι) → Submodule k (E v))
    (h : ∀ x ∈ S, (∀ v ∈ T, g v x ∈ m v) → x ∈ L) :
    finrank k S ≤ finrank k L + ∑ v ∈ T, finrank k (E v ⧸ m v) := by
  let f : S →ₗ[k] ((v : T) → E v ⧸ m v) := LinearMap.pi fun v =>
    (m v).mkQ ∘ₗ g v ∘ₗ S.subtype
  rw [← f.finrank_range_add_finrank_ker, add_comm]
  apply Nat.add_le_add
  · refine LinearMap.finrank_le_finrank_of_injective
      (f := (S.subtype ∘ₗ f.ker.subtype).codRestrict _ ?_)
      (fun x y h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :)))
    intro x
    exact h _ x.val.property fun v hv =>
      (Submodule.Quotient.mk_eq_zero _).mp (congrFun x.property ⟨v,hv⟩)
  · refine f.range.finrank_le.trans ?_
    rw [finrank_pi_fintype, ← T.sum_attach]
    exact le_rfl

private theorem selmer_le [GlobalBK] (hX : X.Geometric)
    (T : Finset (FinPlace F)) (m : X.LocalFamily)
    (hm : ∀ v ∉ T, m v = (X.loc v).localCondition p .f)
    (b : FinPlace F → BK) (hb : ∀ v ∉ T, b v = .f) :
    finrank (QpBar p) (X.selmerBy p b) ≤
      finrank (QpBar p) (X.selmerWith m) +
        ∑ v ∈ T, finrank (QpBar p) ((X.loc v).H1 ⧸ m v) := by
  have := FiniteSelmer.finite_selmerBy hX T b hb
  have := hX.finite_selmerWith T m fun v hv => (hm v hv).le
  have (v : FinPlace F) := LocalBK.finite_H1 (hX.loc v)
  refine selmer_le_aux _ _ T X.locH1 m ?_
  intro x hx hg
  rw [mem_selmerWith]
  intro v
  by_cases hv : v ∈ T
  · exact hg v hv
  · rw [hm v hv, ← hb v hv]
    exact (mem_selmerBy ..).mp hx v

/-- Lower bound with arbitrary local conditions on the finite set `T`. -/
theorem Geometric.selmer_lower [GlobalBK] (hX : X.Geometric)
    (T : Finset (FinPlace F)) (m : X.LocalFamily)
    (hm : ∀ v ∉ T, m v = (X.loc v).localCondition p .f) :
    (X.h0 : ℤ) - X.dagger.h0 + ((X.posHT : ℤ) - X.dPlus) +
      ∑ v ∈ T, ((finrank (QpBar p) (m v) : ℤ) - (X.loc v).hCondition .f) ≤
    finrank (QpBar p) (X.selmerWith m) := by
  classical
  let b : FinPlace F → BK := fun v => if v ∈ T then .relaxed else .f
  have hb : ∀ v ∉ T, b v = .f := fun _ hv => ite_eq_right hv
  have gw := GlobalBK.gw hX T b hb
  have h := selmer_le hX T m hm b hb
  have sum_eq :
      ∑ v ∈ T, (((X.loc v).hCondition (b v) : ℤ) - (X.loc v).hCondition .f) =
      ↑(∑ v ∈ T, finrank (QpBar p) ((X.loc v).H1 ⧸ m v)) +
      ∑ v ∈ T, ((finrank (QpBar p) (m v) : ℤ) - (X.loc v).hCondition .f) := by
    rw [Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have := LocalBK.finite_H1 (hX.loc v)
    rw [show b v = .relaxed from ite_eq_left hv, hCondition, localCondition_relaxed, finrank_top,
      ← (m v).finrank_quotient_add_finrank, Nat.cast_add, add_sub_assoc]
  rw [sum_eq] at gw
  omega

end FRep
end OAI.NumberTheory.Langlands
