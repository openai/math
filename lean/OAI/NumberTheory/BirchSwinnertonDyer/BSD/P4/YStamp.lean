module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.Plane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Psi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Shows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Plot.Shows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TestF
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ShowsColumns


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory Log

/-- Prime for the dyadic codes. -/
abbrev Y.dyad : Nat.Primes := ⟨2, Nat.prime_two⟩

namespace Bead

variable {C : Context} (B : Bead C)

def register (i : Y.letter.obj.ι) :
    B.S.real ⟶ (B.J Y.letter).real :=
  B.psiInv Y.letter i ≫ (B.projJ Y.letter).real

def stampY : ℂ →ₗ[ℝ] (B.S.real ⟶ (B.J Y.letter).real) where
  toFun z := ∑ i, Y.period.symm z i • B.register i
  map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intros
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
      Finset.smul_sum, RingHom.id_apply]

lemma stampY_apply (z) :
    B.stampY z = ∑ i, Y.period.symm z i • B.register i := rfl

def rowY (V : Primary) (r : V.obj.ι → ℂ) : (B.F V).real ⟶ (B.J Y.letter).real :=
  (B.incF V).real ≫ ∑ i, B.psi V i ≫ B.stampY (r i)

lemma stampY_single (i : Y.letter.obj.ι) :
    B.stampY (Y.period (Pi.single i 1)) = B.register i := by
  rw [stampY_apply, LinearEquiv.symm_apply_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, one_smul]
  · intro j _ h
    rw [Pi.single_eq_of_ne h]
    exact zero_smul ℝ (B.register j)
  · simp

lemma sum_register :
    ∑ i, (B.incJ Y.letter).real ≫ B.psi Y.letter i ≫ B.register i = 𝟙 _ := by
  unfold register
  simp only [← Preadditive.comp_sum, ← Category.assoc (B.psi ..),
    ← Preadditive.sum_comp, B.sum_psi_psiInv, Category.id_comp]
  rw [← Proj.Hom.real_comp, (B.bipro Y.letter).jp, Proj.Hom.real_id]

variable (C)

lemma shows_register (s : Spec) (i : Y.letter.obj.ι) :
    ArchShows C (fun x => (s.on C x).register i) :=
  (shows_psiInv C s _ i 1).comp (s.shows_projJ C _).real

lemma shows_stampY (s : Spec) (z : ℂ) :
    ArchShows C (fun x => (s.on C x).stampY z) := by
  simp only [ArchShows, stampY_apply]
  exact Plot.Shows.sum _ (s.shows_S C).fits (s.shows_J C _).fits
    (fun i _ => (shows_register C s i).rsmul _)

lemma shows_rowY (s : Spec) (V : Primary) (r : V.obj.ι → ℂ) :
    ArchShows C (fun x => (s.on C x).rowY V r) := by
  unfold ArchShows rowY
  exact (s.shows_incF C _).real.comp (Plot.Shows.sum _
    (s.shows_D C _).fits (s.shows_J C _).fits
    (fun i _ => (shows_psi C s V i 1).comp (shows_stampY C s (r i))))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
