module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.BPencil
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Extraction
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Balance
import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.BalanceLayer
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.TestCone

/-!
# Full trace through B grades

Here BPencil degrees pay at record grade cuts. Combine A-trace total with
B-axis totals. And the full trace has a simple common price, depending
only on record, because A-trace has price zero by exact calibration.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac Matrix.Norms.Elementwise

open Recording Var Pivot Entangle Extract
namespace Pencil

open CategoryTheory.Langlands Probability.Langlands

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Tensor C] [Abel C] [Measured C]
  [LengthComplete C]
variable {S : Stage M N C} {w : Ctx Noise} [DecidableEq w.pos]
  {J σ : Type} [Fintype J] [DecidableEq J] [Fintype σ]
variable {κ : Fin 2 → ℝ} {Pro : Provenance C}
  {X : σ → C} {r : Roots S w X}
  {p : σ → Equiv.Perm J} {A : Room J N} {P : A.PairLayers Bool}

variable (M w J) in
def full : Test (Ports w J) := fullTrace (Pivot.scale M ∘ w.lab)

private theorem sum_probe {ι : Type} [Fintype ι] {α : Type}
    (t : Finset α) (b : Fin 2) (v : α → ι → ℝ) :
    ∑ i ∈ t, probe b (v i) ∈ tests ι := by
  classical
  induction t using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    intro d
    simpa using (Matrix.PosSemidef.zero (R := ℝ) (n := ι))
  | insert _ _ h ih =>
    rw [Finset.sum_insert h]
    exact (tests_cone _).add (probe_mem _ _) ih

theorem full_mem : full M w J ∈ tests (Ports w J) :=
  (tests_cone _).add (sum_probe _ _ _) (sum_probe _ _ _)

private theorem decomp (L : Test (Ports w J) →ₗ[ℝ] ℝ)
    {g : M.Sq w.pos} {t : ℝ}
    (h : ∀ v, L (probe 0 v) = bill M (twist M w) g t (v ∘ Sum.inl)) :
    L (full M w J) = traceBill M w g t +
      ∑ j : J ⊕ J, L (probe 1 (Pi.single (.inr j) 1)) := by
  rw [full, fullTrace, map_add, map_sum, map_sum]
  congr 1
  unfold traceBill
  apply Finset.sum_congr rfl
  intro i _
  rw [h]
  congr 1
  ext j
  simp [Pi.single_apply]

private theorem bsum (L : Test (Ports w J) →ₗ[ℝ] ℝ)
    {π : Equiv.Perm J} {c : J → ℝ}
    (h : ∀ v, L (probe 1 v) = ∑ i, c i *
      (v (.inr (.inl i)) + v (.inr (.inr (π i))))^2) :
    ∑ j : J ⊕ J, L (probe 1 (Pi.single (.inr j) 1)) = ∑ i, c i * 2 := by
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  congr 1
  have h1 (a b : J) : Sum.inl a ≠ Sum.inr b := by simp
  have h2 (a b : J) : Sum.inr a ≠ Sum.inl b := by simp
  simp [Fintype.sum_sum_type, Pi.single_apply, h1,h2,ite_pow]
  norm_num

theorem Plate.total {D : Placard X (Ports w J)}
    (h : Plate κ Pro r (twist M w) D)
    {U} (hu : D.chart.reg U) (hv : r.Regular U) :
    D.chart.d (full M w J) U = r.trace U +
      ∑ j : J ⊕ J, D.chart.d (probe 1 (Pi.single (.inr j) 1)) U :=
  decomp (D.chart.deg U) (h.price hu hv)

variable {D : Collection p P S w X}

theorem Resource.full_price (h : Resource p P κ Pro r (twist M w) D)
    (z : Both J) (s) :
    (D z).slope s (full M w J) = -4 * ∑ i, bipolar (z.left i) := by
  rw [decomp _ ((h.plate z).left s), traceBill_mean, zero_add,
    bsum _ (h.right z s), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [TensorExact C]

/-- Total grade earnings cover the prepass A trace on any regular input
cut; this uses that A degrees agree also on non-sector cuts. -/
theorem Resource.collect (h : Resource p P κ Pro r (twist M w) D)
    (hb : Balanced S) (hr : r.Valid) {U} (hu : r.Regular U) :
    let g := fun z => cut p (A.viaPairs P S.amp) z U
    (∀ z, (D z).chart.reg (g z)) ∧
      r.trace U * len C (A.via S.amp).slot ≤
        ∑ z, (D z).chart.d (full M w J) (g z) := by
  intro g
  obtain ⟨after, pay⟩ := hb.layers hr p P (Both.label p) hu
  obtain ⟨reg, nonneg⟩ := h.earnings hu after
  refine ⟨reg,pay.trans ?_⟩
  have eq (z) : (D z).chart.d (full M w J) (g z) =
      (r.after p P (Both.label p) z).trace (g z) +
      ∑ j : J ⊕ J, (D z).chart.d (probe 1 (Pi.single (.inr j) 1)) (g z) :=
    (h.plate z).total (reg z) (after z)
  simp_rw [eq]
  rw [Finset.sum_add_distrib]
  apply le_add_of_nonneg_right
  rw [Finset.sum_comm]
  exact Finset.sum_nonneg fun _ _ => nonneg _
