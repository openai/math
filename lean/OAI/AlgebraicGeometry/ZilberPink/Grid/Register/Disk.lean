module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Pivot

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.RegisterModel
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard ValuedLattice ComplexAPI

variable [M : World] [Arith M] [PivotKit M] {ρ : ★ ℝ} {t : Temp}
variable {a : ★ Arena} {A B C : Wire} {x : A.Register a} {y : B.Register a}
variable {b : RegisterModel ρ a t} {X Z : ★ ℂ → b.Obj A} {R : ★ ℝ}

omit [PivotKit M] in
lemma radial_le {R : ★ ℝ} {z : ★ ℂ} (p : 0 < R) (hz : cnorm z ≤ 1) :
    cnorm ((R : ★ ℂ)*z) ≤ R := by
  rw [cnorm_mul,cnorm_real,max_eq_left (by linarith : -R ≤ R)]
  exact mul_le_of_le_one_right p.le hz

lemma diskRep_iff : b.DiskRep R X ↔
    ∀ (_ : 0 < R) (z), cnorm z ≤ 1 →
      b.Centers (fun w => X ((R : ★ ℂ)*(w.pivot z).z)) (X ((R : ★ ℂ)*z)) := by
  rcases le_or_gt R 0 with p|p
  · exact ⟨fun _ h => (p.not_gt h).elim,fun _ => diskRep_nonpos p⟩
  have n : cnorm (R : ★ ℂ) = R := by rw [cnorm_real,max_eq_left]; linarith
  have nz : (R : ★ ℂ) ≠ 0 := fun h => p.ne' (n.symm.trans (cnorm_eq_zero.mpr h))
  constructor
  · exact fun h _ => diskRep_unit.mp (h.rescale R (by rw [mul_one,n]))
  · intro h
    have y : b.DiskRep 1 (fun z => X ((R : ★ ℂ)*z)) := diskRep_unit.mpr (h p)
    simpa [nz] using y.rescale (R := R) (R : ★ ℂ)⁻¹ (by rw [cnorm_inv,n,inv_mul_cancel₀ p.ne'])

namespace DiskRep

lemma prod {Y : ★ ℂ → b.Obj B} (hx : b.DiskRep R X) (hy : b.DiskRep R Y) :
    b.DiskRep R (fun z => prod (X z) (Y z)) :=
  diskRep_iff.mpr fun p z hz => (diskRep_iff.mp hx p z hz).prod (diskRep_iff.mp hy p z hz)

lemma push (hx : b.DiskRep R X) (f : Hom A B) {d : ★ ℝ}
    (cost : ∀ z, cnorm z ≤ R → size (push f (X z)) - size (X z) = d) :
    b.DiskRep R (fun z => push f (X z)) :=
  diskRep_iff.mpr fun p z hz => (diskRep_iff.mp hx p z hz).push f fun _ =>
    (cost _ (radial_le p (RimKit.spoke_norm _).le)).trans (cost _ (radial_le p hz)).symm

lemma pull (hx : b.DiskRep R X) (f : Hom B A) {d : ★ ℝ}
    (cost : ∀ z, cnorm z ≤ R → size (pull f (X z)) - size (X z) = d) :
    b.DiskRep R (fun z => pull f (X z)) :=
  diskRep_iff.mpr fun p z hz => (diskRep_iff.mp hx p z hz).pull f fun _ =>
    (cost _ (radial_le p (RimKit.spoke_norm _).le)).trans (cost _ (radial_le p hz)).symm

lemma sup (hx : b.DiskRep R X) (hz : b.DiskRep R Z) {d : ★ ℝ}
    (cost : ∀ z, cnorm z ≤ R → size (X z ⊔ Z z) = d) :
    b.DiskRep R (fun z => X z ⊔ Z z) :=
  diskRep_iff.mpr fun p z h => (diskRep_iff.mp hx p z h).sup (diskRep_iff.mp hz p z h) fun _ =>
    (cost _ (radial_le p (RimKit.spoke_norm _).le)).trans (cost _ (radial_le p h)).symm

lemma inf (hx : b.DiskRep R X) (hz : b.DiskRep R Z) {d : ★ ℝ}
    (cost : ∀ z, cnorm z ≤ R → size (X z ⊓ Z z) = d) :
    b.DiskRep R (fun z => X z ⊓ Z z) :=
  diskRep_iff.mpr fun p z h => (diskRep_iff.mp hx p z h).inf (diskRep_iff.mp hz p z h) fun _ =>
    (cost _ (radial_le p (RimKit.spoke_norm _).le)).trans (cost _ (radial_le p h)).symm

lemma push_inj (hx : b.DiskRep R X) {f : Hom A B} (h : f.Inj) :
    b.DiskRep R (fun z => ValuedLattice.push f (X z)) :=
  hx.push f (d := 0) fun _ _ => sub_eq_zero.mpr (size_push_inj h _)

lemma push_iso (hx : b.DiskRep R X) {f : Hom A B} (h : f.kernel.mass ρ = 0) :
    b.DiskRep R (fun z => ValuedLattice.push f (X z)) :=
  hx.push f (d := 0) fun _ _ => sub_eq_zero.mpr (size_push_iso h _)

end DiskRep

end OAI.AlgebraicGeometry.ZilberPink.Grid.RegisterModel
