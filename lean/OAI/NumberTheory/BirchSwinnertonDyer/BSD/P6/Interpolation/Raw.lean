module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Decomposition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SectionFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Short

/-!
# Raw potentials, restoration and their isomorphism invariance
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open Filter Set

open _root_.CategoryTheory CategoryTheory Common P4 P5 P3.Potential
open Filter Set MeasureTheory


open Classical in
/-- Raw section potential totalized to zero for convenience in statements.
We usually only care about it for Guarded S with the entry condition. -/
def raw (B : Basin) (Y : Primary) (S : Finset Nat.Primes) : ℂ → ℝ :=
  if h : Guarded S ∧ Entry S Y then sectionPotential B S h.1 Y h.2 else 0

variable {B : Basin} {Y : Primary} {E : Euler Nat.Primes} {S : Finset Nat.Primes}
  {σ : ℝ} {P : ℂ → ℝ}

lemma raw_eq (B : Basin) (hs : Guarded S) (hy : Entry S Y) :
    raw B Y S = sectionPotential B S hs Y hy := by
  rw [raw,dite_eq_left ⟨hs,hy⟩]

open OpenPort Relative

lemma raw_plots (B : Basin) (hs : Guarded S) (hy : Entry S Y) :
    Plots default (𝟙 ((analytic B S hs).obj ⟨Y,hy⟩)) (raw B Y S) := by
  rw [raw_eq B hs hy,sectionPotential_eq_def]
  simpa only [P3.Paired.Pair.mask_id] using plots_potential default
    (Category.id_comp (𝟙 _))
    (by rw [P3.Paired.Pair.mask_id]; exact (analytic_ready B S hs).strict ⟨Y,hy⟩)

lemma raw_iso (B : Basin) {Z : Primary} (hs : Guarded S) (hy : Entry S Y)
    (e : Y.obj ≅ Z.obj) :
    raw B Y S =ᵐ[volume] raw B Z S := by
  let hz : Entry S Z := hy.of_iso e
  let e₁ : (⟨Y,hy⟩ : Entries S) ≅ ⟨Z,hz⟩ :=
    ObjectProperty.isoMk _ (ObjectProperty.isoMk _ e)
  exact (raw_plots B hs hz).unique ((raw_plots B hs hy).of_iso
    (fun D n => (diskH _ D n).mapIso ((analytic B S hs).mapIso e₁))
    (by simp)) |>.symm

lemma Restores.iso (r : Restores B S Y E σ P) {Z : Primary} (e : Y.obj ≅ Z.obj) :
    Restores B S Z E σ P := by
  refine ⟨r.neg,r.good,r.real,?_⟩
  obtain ⟨hs,hy,h⟩ := r.picks
  refine ⟨hs,hy.of_iso e,?_⟩
  rw [← raw_eq ..] at h ⊢
  filter_upwards [h,raw_iso B hs hy e] with z he hz'
  rw [← he,restore, restore,hz']

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
