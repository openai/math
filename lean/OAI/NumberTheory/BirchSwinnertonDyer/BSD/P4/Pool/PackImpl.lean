module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Constants
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Over
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Scope
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.AlphaShows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.Col

/-!
# Packed Betti data

Implementation via colored-edge packing of jointly tame local data.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool

open _root_.CategoryTheory CategoryTheory Log P3.Vol
variable {C : Context} (P : Pool C)
local notation "Ω" => AlgebraicClosure ℚ
local notation "Sect" => LocallyConstant ArchSector ℂ

open Pack

namespace Packed

/-- Trial restriction. -/
private def root (j : Pool C × ℕ) : C.model.axes := j.1.root j.2

noncomputable def alphaHom (P : Pool C) (x : Ω) :
    (Raw.unit C.R.A).rational ⟶ (Raw.unit C.R.A).rational :=
  P.patchS.rational.pack P.patchS.rational
    (fun n => (P.trial n).alpha x)

variable (C) in
private lemma trial_alphaHom (x : Ω) :
    TrialGood C.R.W.plotAQ C.R.paletteAQ.live
      (fun (P : Pool C) n => (P.trial n).alpha x) :=
  (C.horiz.shows_alpha C x (Or.inl rfl)).reindex root

lemma has_alphaHom (x : Ω) :
    P.patchS.rational.Has P.patchS.rational
      (fun n => (P.trial n).alpha x) (alphaHom P x) :=
  (armedRational C).has (alignS C).rational (alignS C).rational
    (trial_alphaHom C x) P

variable (C) in
lemma shows_alphaHom (x : Ω) :
    C.R.W.plotAQ.Shows (Budget.basic 0)
      (fun P => C.R.paletteAQ.live P.supp)
      (fun P : Pool C => alphaHom P x) :=
  (armedRational C).shows (alignS C).rational (alignS C).rational
    (trial_alphaHom C x)

noncomputable def thetaHom (P : Pool C) (x : Sect) :
    (Raw.unit C.R.A).real ⟶ (Raw.unit C.R.A).real :=
  P.patchS.real.pack P.patchS.real
    (fun n => (P.trial n).theta x)

variable (C) in
private lemma trial_thetaHom (x : Sect) :
    TrialGood (archPlot C.R.W.arch) C.R.paletteReal.live
      (fun (P : Pool C) n => (P.trial n).theta x) :=
  (C.horiz.shows_theta C x (Or.inl rfl)).reindex root

lemma has_thetaHom (x : Sect) :
    P.patchS.real.Has P.patchS.real
      (fun n => (P.trial n).theta x) (thetaHom P x) :=
  (armedReal C).has (alignS C).real (alignS C).real
    (trial_thetaHom C x) P

variable (C) in
lemma shows_thetaHom (x : Sect) :
    (archPlot C.R.W.arch).Shows (Budget.basic 0)
      (fun P => C.R.paletteReal.live P.supp)
      (fun P : Pool C => thetaHom P x) :=
  (armedReal C).shows (alignS C).real (alignS C).real
    (trial_thetaHom C x)

noncomputable def psi (V : Primary) (i : V.obj.ι) :
    (P.D V).real ⟶ (Raw.unit C.R.A).real :=
  (P.patchD V).real.pack P.patchS.real
    (fun n => (P.trial n).psi V i)

variable (C) in
private lemma trial_psi (V : Primary) (i : V.obj.ι) :
    TrialGood (archPlot C.R.W.arch) C.R.paletteReal.live
      (fun (P : Pool C) n => (P.trial n).psi V i) :=
  (Bead.shows_psi C C.horiz V i 1).reindex root

lemma has_psi (V : Primary) (i : V.obj.ι) :
    (P.patchD V).real.Has P.patchS.real
      (fun n => (P.trial n).psi V i) (psi P V i) :=
  (armedReal C).has (alignD C V).real (alignS C).real
    (trial_psi C V i) P

variable (C) in
lemma shows_psi (V : Primary) (i : V.obj.ι) :
    (archPlot C.R.W.arch).Shows (Budget.basic 0)
      (fun P => C.R.paletteReal.live P.supp)
      (fun P : Pool C => psi P V i) :=
  (armedReal C).shows (alignD C V).real (alignS C).real
    (trial_psi C V i)

noncomputable def psiInv (V : Primary) (i : V.obj.ι) :
    (Raw.unit C.R.A).real ⟶ (P.D V).real :=
  P.patchS.real.pack (P.patchD V).real
    (fun n => (P.trial n).psiInv V i)

variable (C) in
private lemma trial_psiInv (V : Primary) (i : V.obj.ι) :
    TrialGood (archPlot C.R.W.arch) C.R.paletteReal.live
      (fun (P : Pool C) n => (P.trial n).psiInv V i) :=
  (Bead.shows_psiInv C C.horiz V i 1).reindex root

lemma has_psiInv (V : Primary) (i : V.obj.ι) :
    P.patchS.real.Has (P.patchD V).real
      (fun n => (P.trial n).psiInv V i) (psiInv P V i) :=
  (armedReal C).has (alignS C).real (alignD C V).real
    (trial_psiInv C V i) P

variable (C) in
lemma shows_psiInv (V : Primary) (i : V.obj.ι) :
    (archPlot C.R.W.arch).Shows (Budget.basic 0)
      (fun P => C.R.paletteReal.live P.supp)
      (fun P : Pool C => psiInv P V i) :=
  (armedReal C).shows (alignS C).real (alignD C V).real
    (trial_psiInv C V i)

lemma alphaHom_one : alphaHom P 1 = 𝟙 _ :=
  (has_alphaHom P 1).eq_of_eq ((armedRational C).sep P) (.id _)
    (fun _ => Bead.alpha_one _ (Or.inl rfl))

lemma alphaHom_add (x y) :
    alphaHom P (x + y) = alphaHom P x + alphaHom P y :=
  (has_alphaHom P _).eq_of_eq ((armedRational C).sep P)
    ((has_alphaHom P x).add (has_alphaHom P y))
    (fun _ => Bead.alpha_add ..)

lemma alphaHom_mul (x y) :
    alphaHom P (x * y) = alphaHom P y ≫ alphaHom P x := by
  rw [mul_comm]
  exact (has_alphaHom P _).eq_of_eq ((armedRational C).sep P)
    ((has_alphaHom P y).comp (has_alphaHom P x))
    (fun _ => Bead.alpha_mul ..)

lemma alphaHom_smul (r : ℚ) (x) :
    alphaHom P (r • x) = r • alphaHom P x :=
  (has_alphaHom P _).eq_of_eq ((armedRational C).sep P)
    ((has_alphaHom P x).smul r)
    (fun _ => Bead.alpha_smul ..)

lemma thetaHom_one : thetaHom P 1 = 𝟙 _ :=
  (has_thetaHom P 1).eq_of_eq ((armedReal C).sep P) (.id _)
    (fun _ => Bead.theta_one _ (Or.inl rfl))

lemma thetaHom_add (x y) :
    thetaHom P (x + y) = thetaHom P x + thetaHom P y :=
  (has_thetaHom P _).eq_of_eq ((armedReal C).sep P)
    ((has_thetaHom P x).add (has_thetaHom P y))
    (fun _ => Bead.theta_add ..)

lemma thetaHom_mul (x y) :
    thetaHom P (x * y) = thetaHom P y ≫ thetaHom P x := by
  rw [mul_comm]
  exact (has_thetaHom P _).eq_of_eq ((armedReal C).sep P)
    ((has_thetaHom P y).comp (has_thetaHom P x))
    (fun _ => Bead.theta_mul ..)

lemma thetaHom_smul (r : ℝ) (x) :
    thetaHom P (r • x) = r • thetaHom P x :=
  (has_thetaHom P _).eq_of_eq ((armedReal C).sep P)
    ((has_thetaHom P x).smul r)
    (fun _ => Bead.theta_smul ..)

lemma thetaHom_eval (x) :
    thetaHom P (ArchSector.eval x) = (alphaHom P x).toReal :=
  (has_thetaHom P _).eq_of_eq ((armedReal C).sep P)
    ((has_alphaHom P x).map C.R.W.archAQ)
    (fun _ => Bead.theta_eval ..)

lemma psiInv_psi (V : Primary) (i j) :
    psiInv P V i ≫ psi P V j = if i = j then (𝟙 _) else 0 := by
  have h := (has_psiInv P V i).comp (has_psi P V j)
  split
  · exact h.eq_of_eq ((armedReal C).sep P) (.id _)
      (fun n => by rw [Bead.psiInv_psi, ite_eq_left ‹_›])
  · exact h.eq_of_eq ((armedReal C).sep P) .zero
      (fun n => by rw [Bead.psiInv_psi, ite_eq_right ‹_›])

lemma sum_psi_psiInv (V : Primary) :
    ∑ i, psi P V i ≫ psiInv P V i = 𝟙 _ :=
  (Patch.Has.sum Finset.univ (fun i _ => (has_psi P V i).comp (has_psiInv P V i))).eq_of_eq
    ((armedReal C).sep P) (.id _) (fun _ => Bead.sum_psi_psiInv ..)

lemma dmap_psi (V W : Primary) (f : V.obj.GeoMap W.obj) (i) :
    (P.dmap V W f).real ≫ psi P W i =
    ∑ j, psi P V j ≫ thetaHom P ((f.label i j).map fun z : ℤ => (z : ℂ)) :=
  ((P.has_dmap V W f).real.comp (has_psi P W i)).eq_of_eq
    ((armedReal C).sep P)
    (.sum _ (fun j _ => (has_psi P V j).comp (has_thetaHom P _)))
    (fun n => by simp only [Bead.dmap_psi, Bead.theta_int _ _ (.inl rfl)])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Packed
