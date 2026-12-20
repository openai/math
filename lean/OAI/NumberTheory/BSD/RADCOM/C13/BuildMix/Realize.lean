module
public import OAI.NumberTheory.BSD.RADCOM.C13.BuildMix.Seed
public import OAI.NumberTheory.BSD.RADCOM.Mix.EnergySpec
public import OAI.NumberTheory.BSD.RADCOM.Mix.QInc
import OAI.NumberTheory.BSD.RADCOM.Mix.Joint
import OAI.NumberTheory.BSD.RADCOM.Mix.Variation

/-!
# Pure auxiliary frames in the spectrum

Given the choice of Mix from seeds realizing quartet directions
on each lane, all its pure auxiliary frames realize those same
directions. In particular they satisfy the auxiliary energy law,
and have the corresponding quaternionic Gram matrix.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open C12
open scoped RealInnerProductSpace

variable {T : Tower} {W : Coh} {a : ℕ}
  {M : Mix T W a} {S : Spectrum T W a} {b : Frame a}

/-- All pure auxiliary frames realize the assigned vectors. -/
def Realizes (M : Mix T W a) (S : Spectrum T W a) : Prop :=
  ∀ ⦃b : Frame a⦄, b.mark = ∅ → S.Shows (M.pen b) (row a)

theorem Frame.matrix_row (b : Frame a) :
    Spectrum.matrix b.aux (row a) = b.qinc := by
  apply QMat.ext
  intro i k
  rw [Spectrum.matrix_apply]
  split
  · next hi =>
      obtain ⟨l, hl, j, rfl⟩ := mem_μsupp.mp hi
      rw [row_μ, b.qinc_μ hl, Pi.single_apply]
      simp only [eq_comm]
  · next hi => exact (b.rows_qinc.eq_zero hi k).symm

variable [W.Strict] [M.Laws]

theorem Realizes.gram {Y : Tests T W.C} (h : M.Realizes S) (hY : S.Calibrated Y)
    (hm : b.mark = ∅) :
    (M.pen b).gram Y W.d 0 = b.qinc.cov := by
  rw [hY.gram (h hm), M.supp_aux hm, b.matrix_row]

variable [W.C.Linear KB] [S.Laws]

theorem Realizes.auxEnergy (h : M.Realizes S) : M.AuxEnergy where
  rank hq hm := (h hm).rank (hq.mem M)
  semi {b} _ hq hm := by
    have hs := (h hm).semi (hq.mem M)
    rw [M.supp_aux hm, b.matrix_row] at hs
    rw [hq.inner_gram_eq hm (fun i _ j _ => b.re_cov_qinc i j)]
    exact hs

variable [M.Linear]

theorem realizes_of_lanes
    (h : ∀ l, S.Shows (M.pen ⟨∅,{l}⟩) (row a)) :
    M.Realizes S := by
  rintro ⟨i,s⟩ hm
  change i = ∅ at hm
  subst i
  induction s using Finset.induction with
  | empty => exact S.of_one M.isOne _
  | @insert l s hl ih =>
    have hd : (Frame.mk ∅ {l}).Apart ⟨∅,s⟩ := by simp [Frame.apart_iff, hl]
    have e : Frame.mk ∅ {l} ⊔ ⟨∅,s⟩ = ⟨∅,insert l s⟩ :=
      Frame.ext (by simp) (by simp)
    rw [← e]
    exact (h l).joint ih (M.joint hd) (M.family (by simp))

end OAI.NumberTheory.BSD.RADCOM.Mix
