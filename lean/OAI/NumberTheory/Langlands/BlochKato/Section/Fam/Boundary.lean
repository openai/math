module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam
public import OAI.NumberTheory.Langlands.BlochKato.Section.Gap.Reg
public import OAI.NumberTheory.Langlands.BlochKato.Section.Gap.Sat

/-!
# Boundary gaps of a family system

The axis (band) gap is the other-width normalized first limit. Its
normalized limit again is the generic gap `genGap`; its unnormalized
limit is the boundary gap `beta`. We regularize all limits to define
these globally.

Definitions are total on `Fam`; the intended theory assumes `Valid`
and then guard conditions always hold. This makes model and generic
lattice types depend only on `F`, not needing theory for definitions.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter
open scoped ENNReal

namespace Fam

variable {D : DivSys} (F : Fam D)

/-- First limit, keeping axis-i width a. -/
def band (i : Bool) (a : ℝ) : Gap F :=
  Gap.reg atTop fun b => ENNReal.ofReal (1 / b) • F.ell (wp i a b)

/-- Boundary gap along axis i. -/
def beta (i : Bool) : Gap F :=
  Gap.reg atTop (F.band i)

def rawGen (i : Bool) : Gap F :=
  Gap.reg atTop fun a => ENNReal.ofReal (1 / a) • F.band i a

/-- Generic gap, with a guard for finiteness. -/
def genGap : Gap F :=
  if F.rawGen false ⊤ ⊥ ≤ 1 then F.rawGen false else 0

/-- Combined gap for boundary saturation. -/
def bdGap : Gap F := F.genGap + F.beta false + F.beta true

theorem lower_band (i a) : (F.band i a).Lower := Gap.lower_reg _ _
theorem lower_beta (i) : (F.beta i).Lower := Gap.lower_reg _ _
theorem lower_gen : F.genGap.Lower := by
  unfold genGap
  split
  · exact Gap.lower_reg _ _
  · exact Gap.lower_zero

theorem lower_bdGap : F.bdGap.Lower :=
  Gap.Lower.add (Gap.Lower.add F.lower_gen (F.lower_beta _)) (F.lower_beta _)

theorem genGap_le (x y) : F.genGap x y ≤ 1 := by
  refine (F.genGap.mono le_top bot_le).trans ?_
  unfold genGap
  split
  · assumption
  · simp

theorem genGap_finite (x y) : F.genGap x y < ⊤ := (F.genGap_le x y).trans_lt ENNReal.one_lt_top

theorem bdGap_zero {x y} : F.bdGap x y = 0 ↔
    F.genGap x y = 0 ∧ ∀ i, F.beta i x y = 0 := by
  simp [bdGap, and_assoc]

open Classical in
/-- Boundary saturation, guarded for scalar closedness. -/
def bd : ClosureOperator F :=
  if (∀ d, F.bdGap.sat (F.scalar d) = F.scalar d) ∧ F.bdGap.sat ⊥ = ⊥
  then Gap.Lower.closure F.lower_bdGap
  else ClosureOperator.id F

theorem bd_of {x} (h : ∀ d, F.bdGap.sat (F.scalar d) = F.scalar d)
    (hb : F.bdGap.sat ⊥ = ⊥) :
    F.bd x = F.bdGap.sat x := by
  rw [bd, ite_eq_left ⟨h,hb⟩]
  rfl

theorem bd_le_sat (x) : F.bd x ≤ F.bdGap.sat x := by
  unfold bd
  split
  · exact le_rfl
  · exact F.bdGap.le_sat x

theorem bd_zero (x) : F.bdGap (F.bd x) x = 0 :=
  (Gap.Lower.le_sat_iff F.lower_bdGap).mp (F.bd_le_sat x)

theorem genGap_bd (x) : F.genGap (F.bd x) x = 0 := (F.bdGap_zero.mp (F.bd_zero x)).1

theorem beta_bd (i x) : F.beta i (F.bd x) x = 0 := (F.bdGap_zero.mp (F.bd_zero x)).2 i

theorem le_bd (x) : x ≤ F.bd x := F.bd.le_closure _

@[simp] theorem bd_bot : F.bd ⊥ = ⊥ := by
  unfold bd
  split
  · rename_i h; exact h.2
  · rfl

@[simp] theorem bd_scalar (d) : F.bd (F.scalar d) = F.scalar d := by
  unfold bd
  split
  · rename_i h; exact h.1 d
  · rfl

theorem bd_inf (x y) : F.bd (x ⊓ y) = F.bd x ⊓ F.bd y := by
  unfold bd
  split
  · exact Gap.Lower.sat_inf F.lower_bdGap _ _
  · rfl

theorem band_def (i a) : F.band i a =
    Gap.reg atTop (fun b => ENNReal.ofReal (1 / b) • F.ell (wp i a b)) := by rfl

theorem beta_def (i) : F.beta i = Gap.reg atTop (F.band i) := by rfl

theorem rawGen_def (i) : F.rawGen i =
    Gap.reg atTop (fun a => ENNReal.ofReal (1 / a) • F.band i a) := by rfl

theorem genGap_of (h : F.rawGen false ⊤ ⊥ ≤ 1) : F.genGap = F.rawGen false := by
  rw [genGap, ite_eq_left h]

theorem small_bd {x} (hx : F.Small x) : F.Small (F.bd x) := by
  obtain ⟨p,hp⟩ := hx
  exact ⟨p, (F.bd.monotone hp).trans_eq (F.bd_scalar _)⟩

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
