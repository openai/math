module
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Bracket
import OAI.NumberTheory.RankCircuits.Place.Uniformizer
import OAI.NumberTheory.RankCircuits.Place.API

/-!
# Label coordinates and local matching

The column for ∞ has negative second entry, so
`denom * brkt column pencil = form`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.LitMult
open Filter

/-- Pair of coordinates for a pencil label. -/
def column : Option KB → Bool → KB
  | none, false => 0
  | none, true => -1
  | some _, false => 1
  | some x, true => x

@[simp] lemma column_none_false : column none false = 0 := rfl
@[simp] lemma column_none_true : column none true = -1 := rfl
@[simp] lemma column_some_false (x) : column (some x) false = 1 := rfl
@[simp] lemma column_some_true (x) : column (some x) true = x := rfl

theorem Coord.form_column (d : Coord) (E : Curve) (i : ℕ) (a : Option KB) :
    d.form E i a = (denom a : KB) • brkt
      (fun b => algebraMap _ _ (column a b)) (d.pencil E i) := by
  cases a <;> simp [brkt, Algebra.smul_def, Coord.form_none, Coord.form_some]

variable {p : Nat.Primes}

def UnitDen (v : Abs (some p)) (a : Option KB) : Prop :=
  v.abs (denom a) = 1

/-- q-th power matches with another coordinate, modulo p in the integer ring.
Use q = 1 or p. -/
structure Matches (v : Abs (some p)) (q : ℕ) (a b : Option KB) : Prop where
  low : UnitDen v a
  high : UnitDen v b
  match_abs : v.abs (brkt (column a) (column b ^ q)) ≤ v.abs p.val

lemma UnitDen.refl {v : Abs (some p)} {a : Option KB} (ha : UnitDen v a) :
    Matches v 1 a a :=
  ⟨ha,ha,by rw [pow_one,brkt,mul_comm,sub_self,map_zero]; exact v.abs.nonneg _⟩

lemma UnitDen.column {v : Abs (some p)} {a : Option KB} (ha : UnitDen v a) (i : Bool) :
    v.abs (column a i) ≤ 1 := by
  cases a with
  | none => cases i <;> simp
  | some x =>
      have := abs_denom_mul x v
      rw [map_mul, ha, one_mul] at this
      cases i
      · simp
      · exact this

lemma exists_column_unit (v : Abs (some p)) (a : Option KB) :
    ∃ i, v.abs (column a i) = 1 := by
  cases a
  · exact ⟨true, by simp⟩
  · exact ⟨false, by simp⟩

lemma cofinite_unitDen (a : Option KB) :
    ∀ᶠ p in cofinite, ∀ v : Abs (some p), UnitDen v a :=
  Abs.cofinite_eq_one (denom_ne _)

open OAI.NumberTheory.RankCircuits FiniteGaloisIntermediateField in
/-- Weak matching (in the residue field) suffices at sufficiently large
primes, uniformly in the exponent. -/
lemma cofinite_matches (a b : Option KB) :
    ∀ᶠ p in cofinite, ∀ v : Abs (some p), ∀ q : ℕ,
      v.abs (brkt (column a) (column b ^ q)) < 1 → Matches v q a b := by
  let t := Set.range (column a) ∪ Set.range (column b)
  have : Finite t := Set.finite_coe_iff.mpr ((Set.finite_range _).union (Set.finite_range _))
  let K := adjoin ℚ t
  let F : NF := ⟨K.toIntermediateField, by infer_instance⟩
  have : IsGalois ℚ F := K.isGalois
  let : NumberField F := (fun X : NF => (inferInstance : NumberField X)) F
  have ha i : column a i ∈ F := subset_adjoin ℚ t (.inl ⟨_,rfl⟩)
  have hb i : column b i ∈ F := subset_adjoin ℚ t (.inr ⟨_,rfl⟩)
  filter_upwards [cofinite_unitDen a, cofinite_unitDen b, cofinite_unram F]
    with p hua hub hur v q h
  refine ⟨hua v, hub v, ?_⟩
  have hx : brkt (column a) (column b ^ q) ∈ F :=
    sub_mem (mul_mem (ha _) (pow_mem (hb _) _)) (mul_mem (ha _) (pow_mem (hb _) _))
  rw [v.abs_p]
  obtain ⟨w,rfl⟩ := Emb.av_surjective v
  exact hur.le_inv_p (w.comp (algebraMap F KB)) (x := ⟨_,hx⟩) h

end OAI.NumberTheory.BSD.RADCOM.LitMult
