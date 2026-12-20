module
public import OAI.NumberTheory.BSD.C11.E.Harvest.Walk.Average

/-!
Additive statistics in a walk. For quadratic mark statistics, this is the
martingale second moment identity.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.E.Walk

open Filter Topology
open scoped Matrix

lemma Pack.App.ae {P A B R : Pack} {ok} (h : P.App ok A B R) {f : Mark → Prop}
    (hf : ∀ z, P.live z → ∀ y, (if ok z then A else B).live y → f (z+y)) : R.ae f := by
  classical
  let g x : ℝ := if f x then 0 else 1
  have hg : R.av g = 0 := by
    rw [h.law]
    exact P.ident fun z hz => Pack.ident _ fun y hy => ite_eq_left (hf z hz y hy)
  intro x hx
  have := R.ae_of_zero (by intro; unfold g; split <;> simp) hg x hx
  simpa [g] using this

lemma Pack.App.center {P A B R : Pack} {ok} (h : P.App ok A B R)
    (hp : P.Centered) (ha : A.Centered) (hb : B.Centered) : R.Centered := by
  refine R.centered_iff.mpr fun l => ?_
  rw [h.law, ← P.centered_iff.mp hp l]
  refine P.congr fun z _ => ?_
  have hc : (if ok z then A else B).Centered := by split <;> assumption
  simp only [map_add]
  rw [Pack.av_add, Pack.av_const, Pack.centered_iff _ |>.mp hc l, add_zero]

structure Adds (s : Pack → ℝ) : Prop where
  zero {P : Pack} : P.Blank → s P = 0
  step {P A B R : Pack} {ok} (h : P.App ok A B R)
      (ha : A.Centered) (hb : B.Centered) :
    s R = s P + P.av (fun z => s (if ok z then A else B))

namespace Adds

variable {s t : Pack → ℝ}

lemma inc (hs : Adds s) {P A B R : Pack} {ok} (h : P.App ok A B R)
    (ha : A.Centered) (hb : B.Centered) :
    s R = s P + (P.prob ok * s A + (1 - P.prob ok) * s B) := by
  rw [hs.step h ha hb, P.av_if]

lemma sub (hs : Adds s) (ht : Adds t) : Adds (fun P => s P - t P) where
  zero h := by rw [hs.zero h, ht.zero h, sub_zero]
  step h ha hb := by rw [hs.step h ha hb, ht.step h ha hb, Pack.av_sub]; ring

lemma mul (hs : Adds s) (c : ℝ) : Adds (fun P => c * s P) where
  zero h := by rw [hs.zero h, mul_zero]
  step h ha hb := by rw [hs.step h ha hb, Pack.av_mul, mul_add]

lemma sum {ι : Type*} [Fintype ι] {f : ι → Pack → ℝ} (h : ∀ i, Adds (f i)) :
    Adds (fun P => ∑ i, f i P) where
  zero h0 := Finset.sum_eq_zero fun i _ => (h i).zero h0
  step hadd ha hb := by
    rw [Pack.av_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (h i).step hadd ha hb

lemma cov (l m : Mark →ₗ[ℝ] ℝ) :
    Adds (fun P => P.av (fun z => l z * m z)) where
  zero h := by rw [h.av, map_zero, zero_mul]
  step {P A B R ok} h ha hb := by
    rw [h.law, ← Pack.av_add]
    refine P.congr fun z _ => ?_
    have hc : (if ok z then A else B).Centered := by split <;> assumption
    rw [Pack.centered_iff] at hc
    simp only [map_add, add_mul, mul_add, Pack.av_add]
    rw [Pack.av_const, Pack.av_mul, Pack.av_mul', hc, hc]
    ring

lemma sq (l : Mark →ₗ[ℝ] ℝ) :
    Adds (fun P => P.av (fun z => l z ^ 2)) := by
  simp only [pow_two]; exact cov l l

lemma g_sq (i j : Fin 2) : Adds (fun P => P.av (fun z => z.1 i j ^ 2)) :=
  sq (gSide (entry i j))

lemma pot : Adds Pack.pot := by
  unfold Pack.pot
  simp only [Pack.av_sum]
  exact sum fun i => sq (tSide (coefL i))

lemma test (β : ℝ) : ∀ t, Adds (fun P => P.test β t)
  | .mix x w => cov (gSide (quad x)) (tSide (quad w))
  | .det => by
    simp only [Pack.test, Herm.det_eq, Matrix.det_fin_two, Pack.av_sub]
    exact (cov (tSide (entry 0 0)) (tSide (entry 1 1))).sub
      (cov (tSide (entry 0 1)) (tSide (entry 1 0)))
  | .h i => ⟨fun h => h.h i, fun h _ _ => h.h i⟩
  | .d w => ⟨fun h => h.d w, fun h _ _ => h.d w⟩
  | .fee x y => by
    have e : Adds (fun P => P.e x y) := ⟨fun h => h.e x y, fun h _ _ => h.e x y⟩
    simp only [Pack.test, bill, Pack.av_sub, Pack.av_mul]
    exact e.sub ((cov (gSide (quad x)) (gSide (quad y))).sub ((sq (gSide (cross x y))).mul β))

end Adds
end OAI.NumberTheory.BSD.C11.E.Walk
