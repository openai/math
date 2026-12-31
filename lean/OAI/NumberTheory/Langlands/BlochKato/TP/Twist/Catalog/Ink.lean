module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Catalog
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Actors

/-!
# Multiplier laws of a catalog
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script MPoly

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A μ)} {mass : ℝ}
open Binomial Grid

variable {F : Frame g mass}
namespace Catalog
variable (L : Catalog F) {f k : Poly μ} {r s : ℚ}

open Classical in
def ink : Ink μ L.house.r where
  ok x c w := Shift (x : g.Actor) (fee c w)
  write f r :=
    if h : 0 < r then
      if k : Good f then L.op (.token ⟨f, r, k, h.le⟩) else 0
    else 1

lemma at_zero (f) : L.ink.write f 0 = 1 := by simp [ink]
lemma zero (hr : 0 < r) : L.ink.write 0 r = 0 := by simp [ink, hr, Good]

lemma witness (hf : Good f) (hr : 0 ≤ r) :
    Witness F (dye f r) (L.ink.write f r : g.Actor) := by
  obtain rfl|h := hr.eq_or_lt
  · rw [at_zero, dye_zero hf]
    exact Witness.one F
  · simp only [ink, dite_eq_left h, dite_eq_left hf]
    exact L.token ⟨_, _, hf, hr⟩

lemma twin {m} {x y : L.house.r}
    (hx : Witness F m (x : g.Actor)) (hy : Witness F m (y : g.Actor)) :
    L.ink.Twin x y := by
  obtain ⟨a, e, v⟩ := L.house.div (n := tag (fee 0 0)) (y := x) hy (by simpa)
  obtain ⟨b, d, w⟩ := L.house.inv v
  refine ⟨a, b, v.fit.shift, ?_, d, e.symm⟩
  change Shift _ _
  simpa using w.fit.shift

lemma refl (x) : L.ink.Twin x x := by
  have u : L.ink.ok 1 0 0 := by
    change Shift _ _
    rw [fee_zero]
    exact Shift.one
  exact ⟨1, 1, u, u, mul_one _, (mul_one _).symm⟩

lemma square : L.ink.Square where
  write_at_zero _ _ := L.at_zero _
  write_zero _ := L.zero
  write_one _ hr := L.twin (L.witness ⟨integral_one, one_ne_zero⟩ hr)
    (by rw [dye_one hr]; exact Witness.one F)
  write_mul f k hf hk r hr := by
    obtain e|hr := hr.eq_or_lt
    · rw [← e, L.at_zero, L.at_zero, L.at_zero, mul_one]
      exact L.refl _
    by_cases a : f = 0
    · rw [a, zero_mul, L.zero hr, zero_mul]; exact L.refl _
    by_cases b : k = 0
    · rw [b, mul_zero, L.zero hr, mul_zero]; exact L.refl _
    refine L.twin (L.witness ⟨hf.mul hk, mul_ne_zero a b⟩ hr.le) ?_
    rw [dye_mul ⟨hf, a⟩ ⟨hk, b⟩ hr.le]
    exact (L.witness ⟨hf, a⟩ hr.le).mul (L.witness ⟨hk, b⟩ hr.le)
  write_both f hf r s hr hs := by
    obtain e|hr := hr.eq_or_lt
    · rw [← e, L.at_zero, zero_add, one_mul]; exact L.refl _
    by_cases a : f = 0
    · rw [a, L.zero (add_pos_of_pos_of_nonneg hr hs), L.zero hr, zero_mul]
      exact L.refl _
    refine L.twin (L.witness ⟨hf, a⟩ (add_nonneg hr.le hs)) ?_
    rw [dye_add ⟨hf, a⟩ hr.le hs]
    exact (L.witness ⟨hf, a⟩ hr.le).mul (L.witness ⟨hf, a⟩ hs)

lemma limit (hf : Integral f) (hr : 0 ≤ r) :
    L.ink.ok (L.ink.write f r) (r * h f) ((r : ℝ) • width f) := by
  by_cases a : f = 0
  · rw [a]
    obtain e|hr := hr.eq_or_lt
    · rw [← e, L.at_zero]
      change Shift _ _
      simp only [Rat.cast_zero, zero_mul, zero_smul, fee_zero]
      exact Shift.one
    rw [L.zero hr]
    exact Shift.zero _
  exact ((L.witness ⟨hf, a⟩ hr).fit.mono (dye_drop ⟨hf, a⟩ hr)).shift

lemma unit {x : L.house.r} {p}
    (h : Witness F (tag p) (x : g.Actor)) :
    ShiftUnit L.house.r.subtype x p := by
  obtain ⟨z, d, k⟩ := L.house.inv h
  exact ⟨h.fit.shift, z, d, k.fit.shift⟩

def actors [Finite μ] (a : L.ink.Raw) : Actors g where
  R := L.house.r
  ink := L.ink
  raw := a
  act := L.house.r.subtype
  bounded x := L.house.bound x.property
  ok_shift h := h
  scalar t ht hn _ hr := by
    apply L.unit
    rw [← dye_scalar ht hn hr]
    exact L.witness ⟨integral_C ht, by simp [hn]⟩ hr
  marker i r hr := by
    apply L.unit
    rw [← dye_marker i hr]
    exact L.witness ⟨integral_X i, MvPolynomial.X_ne_zero i⟩ hr
  point_real i r := by
    by_cases h : 0 ≤ r
    · exact ⟨_, L.unit (L.point i r h)⟩
    obtain ⟨z, _, v⟩ := L.house.inv (L.point i (-r) (by simpa using le_of_not_ge h))
    have e : -Twist.point i (-r) = Twist.point i r := by
      refine Prod.ext (neg_zero) (funext fun j => ?_)
      rw [Prod.snd_neg, Pi.neg_apply]
      by_cases d : j = i
      · rw [d, point_same, point_same]; ext <;> simp
      rw [point_ne d, point_ne d, neg_zero]
    rw [e] at v
    exact ⟨z, L.unit v⟩

end Catalog
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
