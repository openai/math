module

public import OAI.ArithmeticGeometry.Langlands.Scribe.Weight
public import OAI.NumberTheory.Langlands.CutsRealization
public import OAI.NumberTheory.Langlands.RankQuot
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.RealizationRank
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.ArithmeticGeometry.Langlands.Scribe.Measure

/-!
# Adjoin a diagonal measured by weight
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Scribe

open NumberTheory.Langlands

open scoped Ac
open bip

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {C E : Ac.{0}} [Abel E] [Measured E] (H : AF C E)
variable {U W V : C} {X Y Z : E}

local notation "m" => Length.sb (len E)

private lemma realize [HasRealizations.{0}] [RankQuotients.{0}] :
    ∃ (D : Ac.{0}) (_ : Abel D) (_ : Measured D)
      (L : AF E D) (q : (page H).Hom L.pp),
      ∀ {X} (p : (page H).pred X), (len D).sb (q p) = size H p := by
  obtain ⟨T,⟨g⟩⟩ := (size_mono H).exists_quot
  obtain ⟨D,_,_,L,R,h⟩ := T.exists_measured_realization
  exact ⟨D,_,_,L,R.hom.comp g.toHom,fun p => (h (g p)).trans (g.len_app _)⟩

section
variable {D : Ac.{0}} [Abel D] [Measured D]

/-- Diagonal subobject in an enlargement. The intersection with
kernels determines all needed sizes. -/
structure Diagonal (L : AF E D) where
  scale : L.Scales 1
  cut (W : C) : Sb (L (H W))
  natural {W V : C} (f : Mor W V) : cut W ≤ (L.map (H.map f)).pull (cut V)
  volume {W : C} {X : E} (a : Mor (H W) X) :
    (len D).sb (cut W ⊓ (L.map a).ker) = wt H (aid _) a.ker

variable {L : AF E D}

omit [Measured E] [Measured D] in
private lemma cut_ker (q : (page H).Hom L.pp) (a : Mor X Y) :
    q ((page H).pre a ⊥) = (L.map a).ker := by
  rw [q.app_pre, q.app_bot]
  exact (L.map a).pull_bot

private lemma scales (q : (page H).Hom L.pp)
    (hq : ∀ {X} (p : (page H).pred X), (len D).sb (q p) = size H p) : L.Scales 1 := by
  have h {X Y} (f : Mor X Y) : (len D).sb (L.map f).ker = m f.ker :=
    calc
      _ = (len D).sb (q _) := congrArg _ (cut_ker H q f).symm
      _ = _ := (hq _).trans (size_ker H f)
  rw [AF.scales_one_iff_rk]
  intro X Y f
  have j : len D (L X) = len E X := by simpa using h (0 : Mor X X)
  apply add_left_cancel (a := (len D).sb (L.map f).ker)
  rw [Length.ker_add_rk, h, Length.ker_add_rk, j]

end

theorem diagonal [HasRealizations.{0}] [RankQuotients.{0}] :
    ∃ (D : Ac.{0}) (_ : Abel D) (_ : Measured D)
      (L : AF E D), Nonempty (Diagonal H L) := by
  obtain ⟨D,_,_,L,q,h⟩ := realize H
  refine ⟨D,_,_,L,⟨⟨scales H q h,
    fun W => q (inscription H W (aid _).graph), ?_, ?_⟩⟩⟩
  · intro W V f
    change _ ≤ L.pp.pre (H.map f) (q _)
    rw [← q.app_pre]
    exact q.mono (diagonal_mark H W V f)
  · intro W X a
    rw [← cut_ker H q a]
    erw [← q.app_inf, h]
    exact size_graph H _ _

end OAI.ArithmeticGeometry.Langlands.Scribe
