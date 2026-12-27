module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Record
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobPer

/-!
# Smooth periods directly on raw forms

Composite of `record` (arbitrary linear extension to raw forms) and `per`.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage
open Sing

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (M : Stage X) (N : Stage Y)

/-- Smooth period (arbitrary linear extension from forms satisfying `Holds`). -/
@[expose] def period : M.Form →ₗ[ℂ] Betti X ℂ :=
  M.per_linear.map.comp M.record

lemma period_def (a) : M.period a = M.per (M.record a) := rfl

variable {a b : M.Form}

lemma period_val {x : M.dR} (h : M.dR.Cycle x) :
    M.period x.val = M.per (M.dR.cl x h) := by
  rw [period_def, M.record_val h]

lemma period_d (ha : ∀ x, M.Good a x) : M.period (M.d a) = 0 := by
  rw [period_def, M.record_d ha, map_zero]

lemma period_cl (ha : M.Holds a) :
    M.period a = M.per (M.dR.cl ha.form ha.cycle) := by
  rw [period_def, M.record_cl ha]

lemma period_deg (ha : M.Holds a) {i} (hd : M.Deg i a) :
    (Betti X ℂ).Deg i (M.period a) := by
  rw [period_def]
  exact (M.per.deg (M.record_deg ha hd)).cast (add_zero _)

lemma period_one : M.period 1 = bOne X ℂ := by
  rw [period_def, record_one, per_one]

lemma period_part (ha : M.Holds a) (i) :
    M.period (M.part i a) = (Betti X ℂ).part i (M.period a) := by
  rw [period_def, period_def, M.record_part ha, DG.Hom.part_apply, sub_zero]

lemma period_mul (ha : M.Holds a) (hb : M.Holds b) :
    M.period (a*b) = bCup X ℂ (M.period a) (M.period b) := by
  rw [period_def, M.record_mul ha hb, per_dRCup]
  rfl

lemma period_bar (ha : M.Holds a) :
    M.period (M.bar a) = bCoeff X (starRingEnd ℂ).toAddMonoidHom (M.period a) := by
  rw [period_def, M.record_bar ha, per_dRBar]; rfl

lemma period_pull {b : N.Form} (hb : N.Holds b) {f} (hf : M.Smooth N f) :
    M.period (M.pull N f b) = bPull hf.continuous ℂ (N.period b) := by
  rw [period_def, M.record_pull hb hf, per_dRPull]; rfl

lemma period_eq_iff : M.period a = M.period b ↔ M.record a = M.record b :=
  M.per_bijective.1.eq_iff

lemma period_eq_zero_iff (ha : M.Holds a) :
    M.period a = 0 ↔ ∃ b, (∀ x, M.Good b x) ∧ M.d b = a := by
  rw [← M.period.map_zero, period_eq_iff, map_zero, M.record_eq_zero_iff ha]

lemma period_rep (x : Betti X ℂ) : ∃ a, M.Holds a ∧ M.period a = x := by
  obtain ⟨y,rfl⟩ := M.per_bijective.2 x
  obtain ⟨a,ha,rfl⟩ := M.record_rep y
  exact ⟨a,ha,rfl⟩

lemma period_rep_deg {x : Betti X ℂ} {i} (h : (Betti X ℂ).Deg i x) :
    ∃ a, M.Holds a ∧ M.Deg i a ∧ M.period a = x := by
  obtain ⟨a,ha,rfl⟩ := M.period_rep x
  exact ⟨_, ha.part i, M.deg_part _ _, (M.period_part ha i).trans h.eq⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage
