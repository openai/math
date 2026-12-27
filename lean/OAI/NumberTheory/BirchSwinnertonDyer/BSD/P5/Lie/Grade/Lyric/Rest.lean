module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Lyric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.HdrTangent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.JetPack


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Lyric
open _root_.CategoryTheory CategoryTheory Module Common P4 Log Collar
open scoped _root_.Matrix ComplexConjugate

variable {C : Context} (P Q : Pool C) (A : AV ℚ)
local notation "B" => A.dual
local notation "Y" => A.dual.primary
local notation "X" => A.primary
local notation "T" => Primary.tate
local notation "U" => Raw.unit C.R.A

lemma expand (V : Primary) (p : Nat.Primes) {ι : Type*} [Fintype ι] (b : Basis ι ℚ_[p] (V.fil p)) :
    ((P.incF V).finite p).matrix =
      ∑ i, ((P.jetD V p).col (b i)).matrix * ((P.jetF V p).row (b.coord i)).matrix := by
  conv => lhs; rw [← Category.id_comp ((P.incF V).finite p), ← (P.jetF V p).total b,
    Preadditive.sum_comp, Raw.matrix_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Category.assoc, P.jetF_incF]
  rfl

variable {P Q A} (l : Lyric P Q A)

lemma mute_fin (p) :
    l.e.map (C.R.af p) * mkron ((P.incF Y).finite p).matrix ((Q.incF X).finite p).matrix = 0 := by
  have ff (D : AV ℚ) : Module.Finite ℚ_[p] (D.primary.fil p) :=
    .equiv (harmony D p).symm
  let by' := Module.finBasis ℚ_[p] ((Y).fil p)
  let bx := Module.finBasis ℚ_[p] ((X).fil p)
  rw [expand P Y p by', expand Q X p bx]
  apply mute_of ((C.R.paletteFPlus p).live.crossUnion l.hd) _ _ _ _ _
    (fun _ => (P.jetF_over Y p).row _) (fun _ => (Q.jetD_over X p).col _)
  intro s t
  rw [l.e_fin, ← harmony_chord, (pitch_zero _ p _).mpr (by' s).prop,
    map_zero, zero_smul ℚ_[p] (𝟙 ((U).finite p))]
  rfl

lemma mute :
    l.e * mkron (P.incF Y).rational.matrix (Q.incF X).rational.matrix = 0 := by
  apply Matrix.map_injective (C.R.af_injective default)
  dsimp only
  rw [Matrix.map_mul, map_mkron, Matrix.map_zero]
  exact l.mute_fin default
  exact map_zero _

local notation "R₀" => C.R.W.aAQ

open Proj.Hom

section

variable {R : Type} [Ring R]
variable (φ : C.R.W.AQ →+* R)
local notation "G" => Raw.baseChange φ
local notation "F" => Raw.baseChange R₀ ⋙ Raw.baseChange φ

/-- At finite places and infinity, compute the row using a local lift,
since the difference pairs trivially with Fil. The lift must be supported. -/
lemma row_at
    {L M H : Subring R} (c : Cross L M H)
    (hl : ((F).map (P.projF Y)).over L)
    (hm : ((F).map (Q.incF X)).over M)
    (v : (B).Lie)
    (y : (F).obj (U) ⟶ (F).obj (P.D Y))
    (lift : y ≫ (F).map (P.projJ Y) = (G).map ((P.lie (B).emptyMotive).col v))
    (hy : y.over L) :
    ((G).map (l.row v)).matrix =
      tap (l.e.map φ) y.matrix *
        (show Matrix (Q.D X).shape (Q.F X).shape R from ((F).map (Q.incF X)).matrix) := by
  have decomp : (y ≫ (F).map (P.projF Y)) ≫ (F).map (P.incF Y) =
      y - (show (F).obj (U) ⟶ (F).obj (P.D Y) from (G).map (input P A v)) := by
    rw [input, Functor.map_comp, ← lift]
    change _ = y - (y ≫ (F).map (P.projJ Y)) ≫ (F).map (P.incJ Y)
    rw [eq_sub_iff_add_eq, Category.assoc, Category.assoc, ← Preadditive.comp_add,
      ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, P.total,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have m := congrArg (fun a => a.map φ) l.mute
  rw [Matrix.map_mul, map_mkron, Matrix.map_zero _ (map_zero _)] at m
  change (l.row v).matrix.map φ = _
  rw [row, matrix_hom, Matrix.map_mul, tap_map]
  exact (tap_eq c _ _ _ m hm _ _ _ (hy.comp hl)
    (congrArg Proj.Hom.matrix decomp.symm)).symm

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Lyric
