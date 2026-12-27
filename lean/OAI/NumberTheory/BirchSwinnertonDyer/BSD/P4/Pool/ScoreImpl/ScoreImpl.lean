module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Treble
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.ShiftJoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ShowsColumns
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Fraction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.JetPack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TestF
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.LieShift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Lyric.Overtone

/-!
# Archimedean reading and support. Stack the two sets of rows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.ScoreImpl
open _root_.CategoryTheory CategoryTheory Module Common P4
open scoped _root_.Matrix ComplexConjugate

open P5.Lie.Grade Log

variable {C : Context} (P Q : Pool C) (A : AV ℚ)

local notation "B" => A.dual
local notation "X" => A.primary
local notation "U" => Raw.unit C.R.A
open Proj.Hom

lemma treble_shiftF (w) :
    (P.treble A).col w ≫ (P.shiftF Q A.primary).hom = (Q.treble A).col w := by
  apply toFinite_inj default
  rw [toFinite_comp, (reading_treble ..).jetCol, (reading_treble ..).jetCol, jetF_shiftF]

private lemma factor (x : A.cof.ι → ℂ) (hx : A.per x = 0) :
    (P.cCol X x ≫ (P.projF X).real) ≫ (P.incF X).real = P.cCol X x := by
  have h := P.cCol_projJ A.emptyMotive 0 x (by rw [map_zero]; exact hx)
  rw [Columns.col_zero] at h
  conv => rhs; rw [← Category.comp_id (P.cCol X x), ← real_id, ← total]
  change _ ≫ real (P.projJ X) = _ at h
  rw [real_add, real_comp, real_comp, Preadditive.comp_add,
    ← Category.assoc, ← Category.assoc, h, Limits.zero_comp, add_zero]

lemma arch_treble (v : A.dual.Lie) (x : A.cof.ι → ℂ) (hx : A.per x = 0)
    (y : A.dual.cof.ι → ℂ) (hy : A.dual.per y = A.dual.lieExtend ℂ v) :
    P.cCol A.primary x ≫ (P.projF A.primary).real ≫
      ((P.treble A).row (Dual.eval _ _ v)).toReal = P.cMass (chime A y x) := by
  rw [(reading_treble ..).betti v y hy, ← Category.assoc, ← Category.assoc,
    factor _ _ _ hx, Lyric.cCol_chime]

variable {ι : Type} [Fintype ι] (b : Basis ι ℚ (Desk A))

def key (i : ι) : (B).Lie :=
  (Module.evalEquiv ℚ (B).Lie).symm (b.coord i)

variable (y : ι → (A.dual.cof.ι → ℂ))
  (hy : ∀ i, A.dual.per (y i) = A.dual.lieExtend ℂ (key A b i))

private def staff :
    (A.cof.ι → ℂ) →ₗ[ℂ] A.LieOver ℂ × (ι → ℂ) :=
  (A.per.prod (.pi fun i => chime A (y i)))

omit [Fintype ι] in
include hy P in
private lemma high (x : A.cof.ι → ℂ) (hx : A.per x = 0) (i : ι) :
    (P.cCol X x ≫ (P.projF X).real) ≫ ((P.treble A).row (b.coord i)).toReal =
      P.cMass (chime A (y i) x) := by
  have e : Dual.eval ℚ (B).Lie (key A b i) = b.coord i :=
    (Module.evalEquiv ..).apply_symm_apply _
  rw [← e, Category.assoc, arch_treble _ _ _ _ hx _ (hy i)]

include hy P in
private lemma surj (ne : 𝟙 (U).real ≠ 0) : Function.Surjective (staff A y) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
  swap
  · rw [finrank_fintype_fun_eq_card, finrank_prod, GS.finrank_lieOver, dimension,
      finrank_fintype_fun_eq_card, ← finrank_eq_card_basis b]
    simp [Desk]
  apply injective_iff_map_eq_zero _ |>.mpr
  intro x hx
  have hx' : A.per x = 0 := congrArg Prod.fst hx
  have k : P.cCol X x ≫ (P.projF X).real = 0 := by
    refine ((P.treble A).push (Raw.baseChange C.R.W.archAQ)).row_basis_ext b (fun i => ?_)
    have hz : chime A (y i) x = 0 := congrFun (congrArg Prod.snd hx) i
    rw [Limits.zero_comp]
    exact (high P A b y hy x hx' i).trans (by rw [hz, cMass_zero])
  funext i
  show x i = 0
  by_contra hn
  apply ne
  rw [← P.cMass_one, ← mul_inv_cancel₀ hn, ← cMass_mul, ← P.cCol_psi X x i,
    ← factor _ _ _ hx', k]
  simp

private lemma sing (w : Desk A) :
    ∃ x, ((P.treble A).col w).toReal =
      P.cCol X x ≫ (P.projF X).real := by
  by_cases z : 𝟙 (U).real = 0
  · refine ⟨0, ?_⟩
    rw [cCol_zero, Limits.zero_comp,
      ← Category.id_comp (toReal _), z, Limits.zero_comp]
  let b := finBasis ℚ (Desk A)
  choose y hy using fun i => (B).per_surjective ((B).lieExtend ℂ (key A b i))
  obtain ⟨x,h⟩ := surj P A b y hy z (0, fun i => b.coord i w)
  refine ⟨x, ((P.treble A).push (Raw.baseChange C.R.W.archAQ)).row_basis_ext b (fun i => ?_)⟩
  have e : chime A (y i) x = b.coord i w := congrFun (congrArg Prod.snd h) i
  symm
  refine (high P A b y hy x (congrArg Prod.fst h) i).trans ?_
  rw [e]
  refine Eq.trans ?_ (((P.treble A).push (Raw.baseChange C.R.W.archAQ)).col_row w _).symm
  rw [← Rat.smul_one_eq_cast, ← P.cMass_one]
  exact map_rat_smul P.cMassLinear _ _

private lemma repin {Y Z : Raw C.R.AQ} {s} {f : Y ⟶ Z} (p : Nat.Primes)
    (a : ∀ i j, RealPin s (f.toReal.matrix i j))
    (h : (f.toFinite p).over ((C.R.paletteFPlus p).live s)) :
    f.over (C.R.paletteAQ.live s) :=
  fun i j => reserve_support s p _ (a i j) (h i j)

private lemma pin {Y Z : Raw (End C.R.W.arch)} {s} {f : Y ⟶ Z}
    (a : f.over (C.R.paletteReal.live s)) : ∀ i j, RealPin s (f.matrix i j) :=
  fun i j => real_pin (a i j)

private lemma over_treble_at (p : Nat.Primes) :
    (P.treble A).Over (C.R.paletteAQ.live P.supp) := by
  constructor
  · intro w
    apply repin p
    · obtain ⟨x,h⟩ := sing P A w
      rw [h]
      exact pin ((P.cCol_over X x).comp ((shows_projF C X).over P))
    · rw [(reading_treble ..).jetCol]
      exact (P.jetF_over X p).col _
  · intro u
    obtain ⟨v,rfl⟩ := (Module.evalEquiv ℚ (B).Lie).surjective u
    change ((P.treble A).row (Dual.eval _ _ v)).over _
    apply repin p
    · obtain ⟨z,h⟩ := (B).per_surjective ((B).lieExtend ℂ v)
      rw [(P.reading_treble A).betti v z h]
      exact pin (over.comp ((shows_incF C X).over P) (P.cRow_over X _))
    · obtain ⟨z,h⟩ := pitch_surj (B).toGS p ((B).lieExtend ℚ_[p] v)
      have g : ((P.treble A).row (Dual.eval _ _ v)).toFinite p =
          (P.jetF X p).row ((chord A p z).comp ((X).fil p).subtype) := by
        apply (P.jetF X p).col_ext
        intro x
        rw [Columns.col_row]
        exact (P.reading_treble A).jet p v x z h
      rw [g]
      exact (P.jetF_over X p).row _

variable (C)
lemma shows_treble :
    C.R.W.plotAQ.ShowsColumns (.basic 0) (fun P => C.R.paletteAQ.live P.supp)
      (fun P : Pool C => P.treble A) := by
  exact ⟨fun w => ⟨fun P => (over_treble_at P A default).col w,
      (exists_treble C A).choose_spec.2.1 w⟩,
    fun u => ⟨fun P => (over_treble_at P A default).row u,
      (exists_treble C A).choose_spec.2.2 u⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.ScoreImpl
