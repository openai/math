module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Fit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre
public import OAI.NumberTheory.Langlands.BlochKato.TP.Coef.Peg
import OAI.NumberTheory.Langlands.BlochKato.TP.J.Pair
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length

/-!
# Coefficient-exact rectangles satisfy the purity predicate
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Function Scale

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

open scoped ENNReal

namespace Cadre

variable (D : Cadre K)

variable (d : ℕ →₀ Pole K)

private theorem exact (h : D.Vertical) {U V W : Coef}
    (f : U →+ V) (g : V →+ W) (he : Exact f g) :
    Exact (D.xmap f d) (D.xmap g d) := by
  let X : Coef → Ob D.E.R := fun C => Ob.of _ (D.X C d)
  have s : Spools.PreservesSES X (fun f => D.xmap f d) :=
    fun _ _ _ f g i e r => h f g i e r d
  apply s.exact _ f g he
  intro _ _ _ g f
  ext x
  change D.map (g.comp f) x.val = _
  rw [D.map_comp]
  rfl

private theorem surj (h : D.Vertical) {U V : Coef} (f : U →+ V) (hf : Surjective f) :
    Surjective (D.xmap f d) := by
  let X : Coef → Ob D.E.R := fun C => Ob.of _ (D.X C d)
  have s : Spools.PreservesSES X (fun f => D.xmap f d) :=
    fun _ _ _ f g i e r => h f g i e r d
  exact s.surjective f hf

private theorem times (U : Coef) (n : ℕ) (x : D.X U d) :
    D.xmap (n • AddMonoidHom.id U) d x = n • x := by
  apply Subtype.ext
  change D.map (n • AddMonoidHom.id U) x = n • x.val
  induction n with
  | zero =>
      simp only [zero_smul]
      have h := D.map_add (U := U) (V := U) 0 0
      simp only [add_zero, left_eq_add] at h
      rw [h]
      rfl
  | succ n ih =>
      rw [succ_nsmul,D.map_add,LinearMap.add_apply,D.map_id,ih,succ_nsmul]
      rfl

private theorem cost (h : D.Vertical) {U V : Coef} (a : ℕ)
    (f : U →+ V) (he : Exact (⇑(a • AddMonoidHom.id U)) f) (hf : Surjective f) :
    D.E.h Set.univ {x : D.X U d | ∃ y, a • y = x} = D.E.length (D.X V d) := by
  have k : {x : D.X U d | ∃ y, a • y = x} = (D.xmap f d).ker := by
    ext x
    change (∃ y, a • y = x) ↔ D.xmap f d x = 0
    rw [D.exact d h _ _ he]
    simp only [Set.mem_range, D.times]
  rw [k, ← Point.length_range, LinearMap.range_eq_top.mpr (D.surj d h f hf),Point.length_top]

private theorem clears (h : D.Vertical) {U : Coef} {m : ℕ} (hm : 0 < m)
    (he : ∀ a b : ℕ, a*b = m → 0 < a →
      Exact (⇑(b • AddMonoidHom.id U)) (⇑(a • AddMonoidHom.id U)))
    (a b : ℕ) (hab : a*b ∣ m) (x : D.X U d) (hx : a • x = 0) : ∃ y, b • y = x := by
  have ha : 0 < a := Nat.pos_of_dvd_of_pos ((dvd_mul_right a b).trans hab) hm
  obtain ⟨t,e⟩ := hab
  rw [mul_assoc] at e
  obtain ⟨y,k⟩ := (D.exact d h _ _ (he a (b*t) e.symm ha) x).mp (by rwa [times])
  exact ⟨t • y, by rwa [← mul_smul, ← times]⟩

variable (h : D.Vertical) {m : ℕ} [NeZero m]
include h

theorem fits_pair {u : ℝ} (hu : 0 ≤ u)
    (hz : ∀ (a : ℕ) [NeZero a], D.E.length (D.X (Coef.pair a) d)
      = ENNReal.ofReal (u * Real.log a)) :
    Fits D.E (D.X (Coef.pair m) d) m u where
  nonneg := hu
  clear := D.clears d h (NeZero.pos m) (fun _ _ e => J.exact_nsmul e)
  cost a ha := by
    have : NeZero a := ⟨(Nat.pos_of_dvd_of_pos ha (NeZero.pos _)).ne'⟩
    exact ((D.cost d h (V := Coef.pair a) a (J.red ha) (J.exact_red ha)
      (J.red_surj ha)).trans (hz a)).le

theorem cost_single (a : ℕ) [NeZero a] (ha : a ∣ m) :
    D.E.h Set.univ {x : D.X (.of (ZMod m)) d | ∃ y, a • y = x} =
      D.E.length (D.X (.of (ZMod a)) d) :=
  D.cost d h a (ZMod.castHom ha (ZMod a)).toAddMonoidHom
    (J.single_exact_red ha) (ZMod.castHom_surjective ha)

theorem fits_single {u : ℝ} (hu : 0 ≤ u)
    (hz : ∀ (a : ℕ) [NeZero a], D.E.length (D.X (.of (ZMod a)) d)
      = ENNReal.ofReal (u * Real.log a)) :
    Fits D.E (D.X (.of (ZMod m)) d) m u where
  nonneg := hu
  clear := D.clears d h (NeZero.pos m) (fun _ _ e => J.single_exact_nsmul e)
  cost a ha := by
    have : NeZero a := ⟨(Nat.pos_of_dvd_of_pos ha (NeZero.pos _)).ne'⟩
    exact ((D.cost_single d h a ha).trans (hz a)).le

end Cadre
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
