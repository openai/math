module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Lyric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Lyric.Rest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Lyric.Pluck
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.JetPack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.HdrLaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.AtFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TestF

/-!
# Fil coordinates: fullness and finite reading
-/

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

variable {P Q A} (l : Lyric P Q A)
open Proj.Hom

lemma row_fin (p) (v : (B).Lie) (x : (X).fil p) (y : (Y).dR p)
    (hy : pitch _ p y = (B).lieExtend ℚ_[p] v) :
    (Q.jetF X p).col x ≫ (l.row v).toFinite p = chord A p y x • 𝟙 _ := by
  have h : ((l.row v).toFinite p).matrix =
      tap (l.e.map (C.R.af p)) ((P.jetD Y p).col y).matrix * ((Q.incF X).finite p).matrix := by
    have over s (z : C.R.A) (hz : z ∈ C.R.palette.live s) :
        C.R.af p (C.R.W.aAQ z) ∈ (C.R.paletteFPlus p).live s :=
      C.R.le_paletteFPlus_live p s ((C.R.af_mem_paletteF p _).mpr
        (C.R.aAQ_mem_aqSupport.mpr hz))
    refine l.row_at _ ((C.R.paletteFPlus p).live.crossUnion l.hd)
      (fun _ _ => over _ _ ((Pool.shows_projF C Y).over P _ _))
      (fun _ _ => over _ _ ((Pool.shows_incF C X).over Q _ _)) v _
      ?_ ((P.jetD_over Y p).col y)
    show _ = ((P.lie (B).emptyMotive).col v).toFinite p
    rw [P.lie_col_toFinite, OneMotive.cofLieChart_empty, ← hy, pitch, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact P.jetD_projJ Y p y
  apply ext_matrix
  rw [matrix_comp, h, Matrix.mul_assoc, ← matrix_comp, Q.jetF_incF, tap_mul, l.e_fin]
  rfl

lemma delta (w : Desk A) (v : (B).Lie) :
    l.col w ≫ l.row v = w v • 𝟙 _ := by
  let p : Nat.Primes := default
  obtain ⟨y,h⟩ := pitch_surj (B).toGS p ((B).lieExtend ℚ_[p] v)
  apply toFinite_inj p
  rw [toFinite_comp, l.col_fin, l.row_fin p _ _ y h, ← harmony_chord, h,
    LinearEquiv.apply_symm_apply, GS.lieDualOver_lieExtend, algebraMap_smul]
  unfold toFinite
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]

def low (u : Dual ℚ (Desk A)) := l.row ((Module.evalEquiv ℚ (B).Lie).symm u)

lemma low_eval (v : (B).Lie) :
    l.low (Dual.eval _ _ v) = l.row v :=
  congrArg l.row ((Module.evalEquiv ℚ (B).Lie).symm_apply_apply v)

lemma high (w : Desk A) (u : Dual ℚ (Desk A)) : l.col w ≫ l.low u = u w • 𝟙 _ := by
  obtain ⟨v,rfl⟩ := (Module.evalEquiv ℚ (B).Lie).surjective u
  erw [l.low_eval v]
  exact l.delta w v

lemma fill {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ (B).Lie) :
    ∑ i, l.low (b.dualBasis.coord i) ≫ l.col (b.dualBasis i) = 𝟙 _ := by
  let p : Nat.Primes := default
  apply toFinite_inj p
  let j := ((B).lieBasisOver ℚ_[p] b).dualBasis.map (harmony A p).symm
  refine (Q.jetF X p).col_basis_ext j (fun i => ?_)
  have g : j i = (harmony A p).symm ((B).lieDualOver ℚ_[p] (b.dualBasis i)) := by
    have he (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] (b' : Basis ι K V) :
        b'.dualBasis i = b'.coord i := LinearMap.ext (b'.dualBasis_apply i)
    rw [show j i = _ from Basis.map_apply .., he, he, GS.lieBasisBC_coord]
  rw [g, ← l.col_fin, ← toFinite_comp, ← toFinite_comp, Category.comp_id,
    Preadditive.comp_sum]
  simp only [← Category.assoc, l.high]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun k _ h => by
    simp [h.symm])]
  simp

def song : Song Q A where
  col := l.col
  row := l.low
  col_row := l.high
  span := ⟨_,inferInstance,_,l.fill (Module.finBasis ℚ (B).Lie)⟩

lemma plays
    (e : ∀ v y, (B).per y = (B).lieExtend ℂ v →
      (l.row v).toReal =
        (Q.incF X).real ≫ Q.cRow X (fun i => chime A y (Pi.single i 1))) :
    Reading Q A l.song := by
  constructor
  · intro p v x y h
    change _ ≫ (l.low _).toFinite p = _
    rw [l.low_eval]
    exact l.row_fin p v x y h
  · exact fun p w => l.col_fin w p
  · intro v y h
    change (l.low _).toReal = _
    rw [l.low_eval]
    exact e v y h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Lyric
