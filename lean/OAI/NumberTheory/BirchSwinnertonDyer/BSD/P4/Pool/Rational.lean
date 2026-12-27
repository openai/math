module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.AbsoluteEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.AtReal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.AtFinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Naturality
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns.ColumnTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ShowsColumns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TestF
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.ShiftJoint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Joint


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool

open _root_.CategoryTheory CategoryTheory Log Common Module

variable {C : Context} (P Q : Pool C)
  {Y : GS ℚ} [Y.IsSplitSemiAV] {a : Shape} (M : OneMotive Y a)

/-! ## Compatibility with change of pool -/

lemma lie_shiftJ (x) :
    (P.lie M).col x ≫ (P.shiftJ Q M.primary).hom = (Q.lie M).col x := by
  apply Proj.Hom.toFinite_inj ⟨2, Nat.prime_two⟩
  rw [Proj.Hom.toFinite_comp, lie_col_toFinite, lie_col_toFinite, jetJ_shiftJ]


/-! ## Arithmetic evaluation -/

variable (Y) {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ Y.Lie)

/-- The Lie isomorphism in the rational category. -/
def cQ :
    C.R.qEval.obj (P.J Y.primary).rational ≅
      C.R.qEval.obj (Raw.free C.R.AQ (.of ι)) :=
  C.R.qEval.mapIso (P.cIso Y b)

theorem lie_qform :
    C.R.SeeArch (P.cQ Y b).hom (P.cr Y b) ∧
      (∀ p, C.R.SeeFin (P.cQ Y b).hom p (P.cp Y p b)) ∧
      ∀ g, C.R.SeeArch g (P.cr Y b) → g = (P.cQ Y b).hom := by
  have h : C.R.SeeArch (P.cQ Y b).hom (P.cr Y b) := by
    rw [← c_cr]
    exact C.R.seeArch_map (P.cIso Y b).hom
  refine ⟨h,fun p => ?_,fun g hg => hg.unique h⟩
  rw [← c_cp]
  exact C.R.seeFin_map (P.cIso Y b).hom p


/-! ## Headline: absolute descent over the rationals -/

open Filter P2.Realization

/-- Joint support ring at a pool. -/
abbrev chartRing (P : Pool C) := C.R.paletteAQ.live P.supp

variable {Y}

/-- Descent assertions (see also `lie_qform`). For any motive,
including empty motive on any split semiabelian variety. -/
structure LieDescent (C : Context) {Y : GS ℚ} [Y.IsSplitSemiAV] {a : Shape}
    (M : OneMotive Y a) : Prop where
  arch (P : Pool C) :
    (P.lie M).push (Raw.baseChange C.R.W.archAQ) = P.archLie M
  fin (P : Pool C) (p : Nat.Primes) :
    (P.lie M).push (Raw.baseChange (C.R.af p)) = P.finLie M p
  natural (P : Pool C) {Z : GS ℚ} [Z.IsSplitSemiAV] {c : Shape}
      (N : OneMotive Z c) (u : Y ⟶ Z) (d) (h : M.IsMap N u d) (x) :
    (P.lie M).col x ≫ (P.jmap M.primary N.primary (M.map N u d h).geo).rational =
      (P.lie N).col (u.lie x)
  switch (P Q : Pool C) (x) :
    (P.lie M).col x ≫ (P.shiftJ Q M.primary).hom = (Q.lie M).col x
  switch_joint : C.R.W.plotAQ.Shows (.basic 0)
    (fun i : Pool C × Pool C => C.R.paletteAQ.live (i.1.supp ∪ i.2.supp))
    (fun i => (i.1.shiftJ i.2 M.primary).hom)
  joint : C.R.W.plotAQ.ShowsColumns (.basic 0) chartRing (fun P : Pool C => P.lie M)

  denominator {ι : Type} [Fintype ι] (b : Basis ι ℚ Y.Lie) :
    ∀ᶠ n : ℕ in atTop, ∀ i,
      Cleared chartRing (fun P : Pool C => n.factorial • (P.lie M).row (b.coord i)) ∧
      Cleared chartRing (fun P : Pool C => n.factorial • (P.lie M).col (b i))

theorem absolute_lie_rat (C : Context) (M : OneMotive Y a) : LieDescent C M := by
  have j : C.R.W.plotAQ.ShowsColumns (.basic 0) chartRing (fun P : Pool C => P.lie M) :=
    shows_lie C M
  exact {
    arch := fun P => P.lie_toReal M
    fin := fun P => P.lie_toFinite M
    natural := fun P _ _ _ _ u _ h => P.lie_col_map u h
    switch := fun P Q => P.lie_shiftJ Q M
    switch_joint := shows_shiftJ C M.primary Prod.fst Prod.snd
    joint := j
    denominator := by intro ι hi b; exact eventually_all.mpr fun _ =>
      (eventually_cleared (j.row _)).and (eventually_cleared (j.col _)) }

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
