module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Absolute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Bridge.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TwoUnits
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.AbsoluteCell


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer

open CategoryTheory Limits SharedCat


open Depth P3.Stars

variable {ι G : Type} [Group G] {p : Aster ι G → Prop}

abbrev cell {C : Type*} [Category* C] (X : Subtype p ⥤ C) (c : BinaryCut ι G)
    (h : c.Within p) : Square C where
  f₁₂ := arrow X c.toRight h.parent h.right
  f₁₃ := arrow X c.toLeft h.parent h.left
  f₂₄ := arrow X c.rightMeet h.right h.meet
  f₃₄ := arrow X c.leftMeet h.left h.meet
  fac := by simp [arrow, ← X.map_comp]

variable {C : Type*} [Category* C] [Preadditive C] [RankCat C]
    {T : TameSys C} [T.Law] [T.RankComplete] [Sums T]
    [LinearOrder ι] {ℓ : ℝ} {b : ι → ℝ}

/-- Diagonal criteria at a fixed root, in a system with the emptiness condition. -/
structure Bands (X : Subtype p ⥤ Tri T) (ℓ : ℝ) (b : ι → ℝ) : Prop where
  empty : ∀ A, A.val.mask = ∅ → IsZero (X.obj A)
  shrink : AbsShrink (X ⋙ diag)
  insert : AbsInsert (X ⋙ diag) ℓ b
  cut : ∀ (c : BinaryCut ι G) (h : c.Within p),
    ∃ n, Test ((retain n).mapSquare.app (cell X c h))

private lemma two {J : Finset ι} (Y : Subsets J ⥤ Tri T) (n : ℤ)
    (a : AbsoluteExactAt ((cubeFr J).cochain (Y ⋙ diag)) n)
    (b : AbsoluteExactAt ((cubeFr J).cochain (Y ⋙ diag)) (n+1)) :
    AbsoluteExactAt ((cubeFr J).cochain Y) n ∧ AbsoluteExactAt ((cubeFr J).cochain Y) (n+1) :=
  AbsoluteExactAt.reflect_pair diag
    (a.onIso ((cubeFr J).cochainIso diag Y).symm)
    (b.onIso ((cubeFr J).cochainIso diag Y).symm)

variable {X : Subtype p ⥤ Tri T}

lemma Bands.shrink_tri (h : Bands X ℓ b) : AbsShrink X :=
  fun _ e n hn => (two (e.diagram X) n (h.shrink e n hn) (h.shrink e _ (by omega))).1

lemma Bands.insert_tri (h : Bands X ℓ b) : AbsInsert X ℓ b := by
  intro J e he n hn
  simpa using (two (e.diagram X) (n-1)
    (h.insert e he _ (by omega)) (h.insert e he _ (by omega))).2

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

theorem Bands.fast_test [HasFiniteBiproducts (Fast (Roll T))]
    (h : Bands X ℓ b) :
    Abs12 (X ⋙ fast) ℓ b where
  empty A e := fast.map_isZero (h.empty A e)
  shrink := h.shrink_tri.map fast
  insert := h.insert_tri.map fast
  pullback c k := by
    let s := cell X c k
    have : IsSplitEpi s.f₃₄ := h.shrink_tri.split_single _ c.single_leftMeet
    obtain ⟨n,j⟩ := h.cut c k
    have : IsIso (fast.map (Bridge.g s)) :=
      win_iso n _ (Bridge.left s j) (Bridge.right s j)
    exact (Bridge.pull s fast).flip

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer
