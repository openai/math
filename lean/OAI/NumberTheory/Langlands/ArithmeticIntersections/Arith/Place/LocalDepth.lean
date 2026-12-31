module

public import OAI.NumberTheory.Langlands.AbelSbBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lower
public import OAI.NumberTheory.Langlands.DepthBasic

/-!
# Depth subobjects on the category of local torsion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : Place R)

/-- Shift functor on local torsion. -/
def shiftT (a : ℝ) : AF v.Tors v.Tors :=
  v.torsSub.lift (v.forget.seq (v.shift a)) fun X => (v.forget_local X).shift a

def lowerT (a : ℝ) (X : v.Tors) : Mor (v.shiftT a X) X :=
  v.torsSub.liftMor (v.lower a (v.forget X))

def raiseT (a : ℝ) (X : v.Tors) : Mor X (v.shiftT a X) :=
  v.torsSub.liftMor (v.raise a (v.forget X))

theorem shiftT_exact (a : ℝ) : (v.shiftT a).Exact := by
  intro X Y Z i p h
  have k := v.shift_exact a (v.torsSub.incl_exact h)
  exact ⟨k.monic, k.exact, k.epic⟩

theorem lowerT_nat (a : ℝ) {X Y : v.Tors} (f : Mor X Y) :
    (v.shiftT a).map f ≫ₐ v.lowerT a Y = v.lowerT a X ≫ₐ f :=
  v.lower_nat a (v.forget.map f)

theorem raiseT_nat (a : ℝ) {X Y : v.Tors} (f : Mor X Y) :
    f ≫ₐ v.raiseT a Y = v.raiseT a X ≫ₐ (v.shiftT a).map f :=
  v.raise_nat a (v.forget.map f)

theorem push_lowerT (a : ℝ) {X Y : v.Tors} {f : Mor X Y} (hf : f.Epic) :
    f.push (v.lowerT a X).range = (v.lowerT a Y).range := by
  rw [← Mor.range_seq, ← v.lowerT_nat, ((v.shiftT_exact a).map_epic hf).range_seq]

theorem range_lowerT_eq_bot {a : ℝ} (ha : 0 ≤ a) (X : v.Tors) :
    (v.lowerT (-a) X).range = ⊥ ↔ v.Killed a (v.forget X) := by
  rw [← v.lower_eq_zero ha]
  change _ ↔ v.lowerT (-a) X = 0
  constructor
  · intro h
    exact Mor.ext fun x =>
      (Sb.mem_bot.mp (Mor.range_le_iff.mp h.le x)).trans (Mor.zero_apply _ _).symm
  · intro h
    rw [h, Mor.range_zero]

instance : Depths v.Tors where
  D t X := (v.lowerT (-max t 0) X).range
  K t X := (v.raiseT (max t 0) X).ker
  D_nonpos ht X := by
    rw [max_eq_right ht, neg_zero]
    have h : (v.lowerT 0 X).Epic := by
      change (v.lower 0 (v.forget X)).Epic
      rw [v.lower_zero]
      exact IsoA.hom_epic _
    exact h.range
  push_D_le t {_ _} f := by
    rw [← Mor.range_seq, ← v.lowerT_nat]
    exact Mor.range_seq_le ..
  le_push_D _ {_ _ _} hf := (v.push_lowerT _ hf).ge
  D_add {s t} hs ht X := by
    rw [max_eq_left (add_nonneg hs ht), max_eq_left hs, max_eq_left ht,
      ← v.push_lowerT _ (v.lowerT (-t) X).factor_epic, ← Mor.seq_push, Mor.factor_incl,
      ← Mor.range_seq]
    let e : IsoA (v.shiftT (-s) (v.shiftT (-t) X)) (v.shiftT (-(s+t)) X) :=
      v.torsSub.liftIso (v.shiftMul (neg_add_rev s t).symm (v.forget X))
    have w : v.lowerT (-s) (v.shiftT (-t) X) ≫ₐ v.lowerT (-t) X =
        e.hom ≫ₐ v.lowerT (-(s+t)) X :=
      v.lower_lower (neg_add_rev s t).symm (neg_nonpos.mpr ht) (neg_nonpos.mpr hs) _
    rw [w, e.hom_epic.range_seq]
  le_K_iff t {_} S := by
    have h₀ : 0 ≤ max t 0 := le_max_right ..
    rw [v.range_lowerT_eq_bot h₀, ← v.raise_eq_zero h₀, Mor.le_ker_iff, v.raiseT_nat]
    change _ ↔ v.raiseT _ S.obj = 0
    rw [← ((v.shiftT_exact (max t 0)).map_monic S.incl_monic).cancel (f := v.raiseT _ S.obj),
      Mor.zero_seq]

theorem D_eq_range {t : ℝ} (ht : 0 ≤ t) (X : v.Tors) :
    Depths.D t X = (v.lowerT (-t) X).range := by
  change (v.lowerT (-max t 0) X).range = _
  rw [max_eq_left ht]

theorem K_eq_ker {t : ℝ} (ht : 0 ≤ t) (X : v.Tors) :
    Depths.K t X = (v.raiseT t X).ker := by
  change (v.raiseT (max t 0) X).ker = _
  rw [max_eq_left ht]

theorem killed_forget {t : ℝ} (ht : 0 ≤ t) (X : v.Tors) :
    v.Killed t (v.forget X) ↔ Depths.Killed t X := by
  rw [Depths.Killed, v.D_eq_range ht, v.range_lowerT_eq_bot ht]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
