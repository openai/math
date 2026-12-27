module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Thick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Negative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Integral

/-!

# Applying descent to the Lie comparisons

Packages the approximation theorem, basis-integrality and archimedean tameness.
Both descents, with mobility for both legs.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Vol P2 SharedCat P4 Log Common Filter Module
open scoped ENNReal

variable {C : Context} (P : Pool C) (Y : GS ℚ) [Y.IsSplitSemiAV]
  {j : Type} (b : Basis j ℚ Y.Lie)

theorem gentle_cols : Gentle (P.crInv Y b) := by
  intro a i
  exact ScaledWeight.tame (Pool.shows_archLie_col C Y.emptyMotive (b i)).good.tame ⟨P,a,()⟩

theorem gentle_rows : Gentle (P.cr Y b) := by
  intro i a
  exact ScaledWeight.tame (Pool.shows_archLie_row C Y.emptyMotive (b.coord i)).good.tame ⟨P,(),a⟩

variable [Fintype j] [DecidableEq j]

def readings : Readings C.R (P.J Y.primary).shape j where
  E := (P.J Y.primary).rational.proj
  rows := P.cr Y b
  cols := P.crInv Y b
  row p := P.cp Y p b
  col p := P.cpInv Y p b
  rows_cols := P.cr_crInv ..
  cols_rows := P.crInv_cr ..
  row_col _ := P.cp_cpInv ..
  col_row _ := P.cpInv_cp ..
  trials _ := P.trials ..
  mobile p := positive_motion P p Y b

theorem good :
    ∀ᶠ p in cofinite, (readings P Y b).Good p := by
  filter_upwards [Pool.integral_jetJ C Y.primary] with p hp
  let X := P.jetJ Y.primary p
  have ord (e g : Basis j ℚ_[p] (Y.primary.tangent p)) :
      Ordinary (X.coord e () * X.embed g ()) := by
    rw [← X.coord_change g, Matrix.mul_assoc,X.coord_embed _ _ (Pool.cp_unit_diag p),
      Matrix.mul_one]
    exact fun _ _ => ⟨_,rfl⟩
  let : Subsingleton ((Raw.unit C.R.A).finite p).shape := inferInstanceAs (Subsingleton Unit)
  let t := Y.emptyMotive.tangentBasis p b
  obtain ⟨e,he⟩ := hp t
  exact ⟨X.coord e (),X.embed e (), fun a i => (he P).row a () i,
    fun i a => (he P).col a i (), X.embed_coord e (), ord e t, ord t e⟩

theorem result :
    ∃ m n,
      Matrix.map m C.R.W.archAQ = P.cr Y b ∧ Matrix.map n C.R.W.archAQ = P.crInv Y b ∧
      ∀ p, Matrix.map n (C.R.af p) = P.cpInv Y p b := by
  obtain ⟨⟨m,hm⟩,n,hn⟩ := (readings P Y b).descend
    (good P Y b) (gentle_rows P Y b) (gentle_cols P Y b)
    (fun n hn => ⟨⟨2,Nat.prime_two⟩, negative P _ Y b n (hn.fin _) hn.arch⟩)
  exact ⟨m,n,hm.arch,hn.arch,hn.fin⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
