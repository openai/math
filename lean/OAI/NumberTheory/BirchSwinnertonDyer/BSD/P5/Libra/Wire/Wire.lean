module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Box
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.JetLaws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.BeadHdr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Activate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Support
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.AtReal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.AtFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.HdrTangent

/-!
# Activating Lie coordinates
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Wire
open _root_.CategoryTheory CategoryTheory Module Common P4 Graph Log
open scoped _root_.Matrix ComplexConjugate

open Knot Proj.Hom

variable {C : Context} (B : Bead C) (P : Pool C)
variable (Y : GS ℚ) [Y.IsSplitSemiAV] {ι : Type} [Fintype ι]
variable (b : Basis ι ℚ Y.Lie) (hd : Disjoint B.support P.supp)

local notation "M" => Y.emptyMotive
local notation "V" => Y.emptyMotive.primary
local notation "K" => P.hdr (B.native V)

def lead (i : ι) : (B.S 1).rational ⟶ (B.D V).rational :=
  (waist _ _).map K (𝟙 _) ((P.lie M).col (b i) ≫ (P.incJ V).rational)

def tail (i : ι) : (B.D V).rational ⟶ (B.S 1).rational :=
  (K).map (waist _ _) (𝟙 _) ((P.projJ V).rational ≫ (P.lie M).row (b.coord i))

local notation "t" => tail B P Y b
local notation "l" => lead B P Y b

include hd in
lemma delta [DecidableEq ι] (i j : ι) :
    l i ≫ t j = if i = j then 𝟙 _ else 0 := by
  have g := B.hdrLaw P V hd
  have s : (P.incJ V).rational ≫ (P.projJ V).rational = 𝟙 _ := by
    rw [← rational_comp, Pool.incJ_projJ, rational_id]
  rw [lead, tail, g.tight.map_comp _ _ (C.R.paletteAQ.live.crossUnion hd)
    g.src g.src.id ((P.rational_projJ_over V).comp (P.lie_row_over M _)),
    Category.id_comp, Category.assoc, ← Category.assoc _ _ ((P.lie M).row _), s,
    Category.id_comp]
  have e : (P.lie M).col (b i) ≫ (P.lie M).row (b.coord j) =
      if i = j then 𝟙 _ else 0 := ((P.lie M).onBasis b).col_row i j
  rw [e]
  split
  · exact ((simple_unit.push _).tight _).map_id
  · exact map_zero₂ ..

include hd in
lemma tail_fin (p) (i) :
    (t i).toFinite p = (B.projJ V).finite p ≫
      (B.jetJ V p).row ((M).tangentBasis p b |>.coord i) := by
  unfold tail toFinite
  rw [push_map, push_waist, CategoryTheory.Functor.map_id, Functor.map_comp, ←toFinite, ←toFinite,
    P.lie_row_basis_toFinite, P.projJ_jetJ, (B.hdrLaw P V hd).read]
  refine (B.jetD V p).col_ext (fun x => ?_)
  rw [B.jetD_projJ_assoc, Bead.native, Columns.col_row, Columns.col_row]
  rfl

def row (i) := (B.incJ V).rational ≫ t i
def col (i) := l i ≫ (B.projJ V).rational

local notation "c" => col B P Y b
local notation "r" => row B P Y b

section
include hd

lemma row_fin (p) (i) :
    (r i).toFinite p = (B.jetJ V p).row ((M).tangentBasis p b |>.coord i) := by
  rw [row, toFinite_comp, tail_fin B P Y b hd, ← Category.assoc,
    ← finite_comp p (B.incJ V), (B.bipro V).jp, finite_id, Category.id_comp]

lemma proj (i) : (B.projJ V).rational ≫ r i = t i := by
  apply toFinite_inj default
  rw [toFinite_comp, row_fin B P Y b hd]
  exact (tail_fin B P Y b hd default i).symm

lemma through [DecidableEq ι] (i j) :
    c i ≫ r j = if i = j then 𝟙 _ else 0 := by
  rw [col, Category.assoc, proj B P Y b hd, delta B P Y b hd]

lemma full : ∑ i, r i ≫ c i = 𝟙 _ := by
  classical
  let p : Nat.Primes := default
  apply toFinite_inj p
  refine ((B.jetJ V p).onBasis ((M).tangentBasis p b)).row_ext (fun i => ?_)
  rw [Columns.onBasis_row, ← row_fin B P Y b hd, ← toFinite_comp, ← toFinite_comp]
  simp only [Preadditive.sum_comp, Category.assoc, through B P Y b hd]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ h => by rw [ite_eq_right h, Limits.comp_zero]),
    ite_eq_left rfl, Category.comp_id, Category.id_comp]

lemma tail_arch (i) :
    (B.projJ V).real ≫ (r i).toReal = B.period M (b.coord i) := by
  rw [← toReal_comp (B.projJ V).rational, proj B P Y b hd]
  unfold tail toReal
  rw [push_map, push_waist, CategoryTheory.Functor.map_id, Functor.map_comp, ← toReal, ← toReal,
    P.lie_row_toReal, P.projJ_archLie_row]
  exact P.activate_period B M hd _ (.inl rfl)

lemma rim : ∃ f, Rimmed B Y b f := by
  classical
  let f : Fixture ι (B.S 1).rational (B.J V).rational :=
    ⟨c, r, fun i => by rw [through B P Y b hd, ite_eq_left rfl],
      fun {i j} h => by rw [through B P Y b hd, ite_eq_right h], full B P Y b hd⟩
  exact ⟨f, fun i => (tail_arch B P Y b hd i).trans (B.period_coord M b i 1), row_fin B P Y b hd⟩

end

public lemma exists_rim : ∃ f, Rimmed B Y b f := by
  obtain ⟨Q,h⟩ := Pool.exists_disjoint C (s := B.support) (C.model.countable_pool _)
  exact rim B Q Y b h.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Wire
