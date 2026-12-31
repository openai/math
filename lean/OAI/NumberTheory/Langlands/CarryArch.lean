module

public import OAI.NumberTheory.Langlands.BraidPersistence
public import OAI.NumberTheory.Langlands.Moment
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormUnit

/-!
# Compact places persist

Arch proof by comparing anchor paths using the moment law.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands
open ArithmeticIntersections Arith FundamentalCurve _root_.MeasureTheory

namespace ArithmeticIntersections.Arith.Place

theorem same_neg {R : Arith} {v w : R.Place}
    (h : ∀ a : ℝ, 0 ≤ a → v.path (-a) = w.path (-a)) : v = w := by
  have hp : v.path = w.path := by
    funext a
    rcases le_total 0 a with k|k
    · have l : (v.path a : R.UnitForm) + v.path (-a) = 0 :=
        (v.path_add ..).symm.trans (by rw [add_neg_cancel]; exact v.path_zero)
      have r : (w.path (-a) : R.UnitForm) + w.path a = 0 :=
        (w.path_add ..).symm.trans (by rw [neg_add_cancel]; exact w.path_zero)
      rw [h a k] at l
      exact left_neg_eq_right_neg l r
    · simpa using h (-a) (neg_nonneg.mpr k)
  have hw : v.weight = w.weight := by
    have l := v.path_deg 1
    rw [hp,w.path_deg,mul_one,mul_one] at l
    exact l.symm
  cases v
  cases w
  cases hp
  cases hw
  rfl

end ArithmeticIntersections.Arith.Place

namespace Base
variable {B B' : Base}

theorem MomentLaw.infinity_eq (m : B.MomentLaw) {v : B.R.Place}
    (a : B.Anchored v) : v = B.infinity := by
  rcases a with ⟨_,b,_,h,_,i,k,e⟩
  apply Arith.Place.same_neg
  intro s hs
  have hc : InCone _ _ := ⟨Set.indicator_nonneg (fun _ _ => h _), i⟩
  rw [e s hs, m.qi (hc.smul hs)]
  · simp only [Pi.smul_apply]
    rw [integral_smul, k, smul_eq_mul, mul_one]
  · intro z hz
    have hh : z ∉ TimeGroup.archSet _ := fun u => u hz
    rw [Pi.smul_apply, Set.indicator_of_notMem hh, smul_zero]

local instance persistLie (K : Type) [Field K] [NumberField K] : IsCompactLie Gal(K/ℚ) :=
  IsLie.isCompactLie _

open GField in
theorem Anchored.persist [B.Valid] [B'.Valid] [ContactPersistenceAPI]
    (level : (B.artin qi).IsLevel) {f : Map B.R B'.R}
    (hp : B.Preserves B' f) (hs : f.Strong)
    (e : (B.artin qi).extend f B'.P = B'.artin qi) (m : B.MomentLaw) :
    B'.Anchored (f.place B.infinity) := by
  rcases m.anchored with ⟨w,b,c,h,k,i,s,l⟩
  have law := hp.keepContact hs level
  have eqv : (B'.artin qi).intensity = (B.artin qi).intensity := by
    rw [← e]; exact law.intensity
  refine ⟨w,b,c,h,k,?_,?_,fun t ht => ?_⟩
  · rwa [eqv]
  · rwa [eqv]
  · have hc : InCone _ _ := ⟨Set.indicator_nonneg (fun _ _ => h _), i⟩
    rw [f.path_place, l t ht, ← e, ← law.ideal (hc.smul ht)]
    rfl

open GField in
theorem compact_persistence [MomentTheory] [ContactPersistenceAPI]
    (levels : ∀ B : Base, [B.Valid] → (B.artin qi).IsLevel)
    (map : ∀ {B B' : Base} [B.Valid] [B'.Valid] {f : Map B.R B'.R},
      B.Preserves B' f → f.Strong →
      (B.artin qi).extend f B'.P = B'.artin qi) :
    CompactPersistenceAPI where
  keepCompact {B B'} _ _ _ hp hs
    | some _ => hp.place _ _
    | none => B'.momentLaw.infinity_eq
        (Anchored.persist (levels B) hp hs (map hp hs) B.momentLaw)

end Base
end OAI.NumberTheory.Langlands
