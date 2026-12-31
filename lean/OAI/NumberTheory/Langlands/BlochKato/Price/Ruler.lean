module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Profile
public import OAI.NumberTheory.Langlands.BlochKato.Price.Mark

/-!
# Ordinary array prices as tests; width
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical
variable {I k : Type} {s : Set I}

/-- Single-array (non-pencil) coefficients. -/
abbrev Plain (k I : Type) [Zero k] := Mark I →₀ k

def Plain.On [Zero k] (x : Plain k I) (s : Set I) : Prop :=
  ∀ m ∈ x.support, m.On s

namespace Plain

variable [Field k]

def pencil (x : Plain k I) : Pencil k I :=
  x.mapRange (Finsupp.single 0) (by simp)

@[simp] lemma pencil_apply (x : Plain k I) (m) : x.pencil m = Finsupp.single 0 (x m) := rfl

@[simp] lemma pencil_support (x : Plain k I) : x.pencil.support = x.support := by
  ext; simp

lemma On.pencil {x : Plain k I} (h : x.On s) : x.pencil.On s := by
  simpa [Pencil.On, Plain.On] using h

lemma space_le (x : Plain k I) {y : Plain k I} (hy : y ≠ 0) :
    x.pencil.space ≤ y.pencil.space := by
  obtain ⟨m,hm⟩ : ∃ m, y m ≠ 0 := by
    by_contra! g
    exact hy (Finsupp.ext g)
  apply Submodule.span_le.mpr
  rintro _ ⟨n,rfl⟩
  have e : x.pencil n = (x n / y m) • y.pencil m := by
    rw [pencil_apply,pencil_apply,Finsupp.smul_single,smul_eq_mul,div_mul_cancel₀ _ hm]
  rw [e]
  exact y.pencil.space.smul_mem _ (Submodule.subset_span (Set.mem_range_self m))

def versus (x y : Plain k I) (hy : y ≠ 0) : Test k I :=
  ⟨x.pencil, y.pencil, x.space_le hy⟩

lemma On.versus {x y : Plain k I} (hx : x.On s) (hy : y.On s) (ne) :
    (x.versus y ne).On s :=
  ⟨hx.pencil, hy.pencil⟩

lemma on_single {m : Mark I} (hm : m.On s) (a : k) :
    Plain.On (Finsupp.single m a) s := by
  intro n hn
  by_cases e : m = n
  · exact e ▸ hm
  · simp [e] at hn

lemma On.add {x y : Plain k I} (hx : x.On s) (hy : y.On s) : (x + y).On s := by
  intro m hm
  rcases Finset.mem_union.mp (Finsupp.support_add hm) with h|h
  · exact hx m h
  · exact hy m h

def spot : Plain k I := Finsupp.single 0 1

lemma on_spot : Plain.On (spot (k := k)) s :=
  on_single Mark.on_zero _

def test (x : Plain k I) : Test k I :=
  x.versus spot (by simp [spot])

lemma On.test {x : Plain k I} (hx : x.On s) : x.test.On s :=
  hx.versus on_spot _

def two (p : Finset I) : Plain k I :=
  spot + Finsupp.single (.tag p 1) 1

lemma on_two {p : Finset I} (h : (↑p : Set I) ⊆ s) : (two (k := k) p).On s :=
  on_spot.add (on_single (Mark.on_tag_of_subset h _) _)

end Plain

namespace Pre

variable {O : Type} [CommRing O]

section
variable [CommRing k] [Algebra O k] (C : Pre O k s)

def draw : Plain k I →ₗ[k] C.V :=
  Finsupp.linearCombination k C.mark

lemma draw_apply (x : Plain k I) : C.draw x = x.sum (fun m a => a • C.mark m) :=
  Finsupp.linearCombination_apply k x

@[simp] lemma draw_single (m a) : C.draw (Finsupp.single m a) = a • C.mark m := by
  simp [draw_apply]

end

variable [Field k] [Algebra O k] (C : Pre O k s)

@[simp] lemma draw_spot : C.draw Plain.spot = C.u := by simp [Plain.spot]

lemma two_pair (p) (x) : C.t (C.draw (Plain.two p)) x = C.pair p x x := by
  simp [Plain.two,pair,tag,label]

lemma eval_plain (x : Plain k I) (z) :
    C.eval x.pencil z = C.t (C.draw x) (z 0) := by
  rw [eval, draw_apply]
  simp only [Finsupp.sum, Plain.pencil_support] -- keeps inner
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [Plain.pencil_apply, Finsupp.support_single _ (Finsupp.mem_support_iff.mp hm)]
  simp [label]

end Pre

def Profile.width [Field k] (φ : Profile k I) (p : Finset I) :=
  Real.log (φ (Plain.test (.two p))) / Real.log 2

namespace Charge

variable {O : Type} [CommRing O] [CommRing k] [Algebra O k]
  {C : Pre O k s} (P : Charge C)

def width (p : Finset I) :=
  Real.log (P.h (C.pair p C.u C.u)) / Real.log 2

lemma width_eq (p : Finset I) (d)
    (h : P.h (C.pair p C.u C.u) = soft d 1 1) : P.width p = d := by
  have e : soft d 1 1 = (2 : ℝ) ^ d := by
    by_cases hd : d = 0
    · simp [soft, hd]
    · simp [soft, hd, one_add_one_eq_two]
  rw [width,h,e,Real.log_rpow (by norm_num)]
  exact mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne'

lemma tag_spec {p} (hp : Active s p) :
    0 ≤ P.width p ∧ ∀ x y, C.Lives p x → C.Lives p y →
    P.h (C.pair p x y) = soft (P.width p) (P.h x) (P.h y) := by
  obtain ⟨d,hd,h⟩ := P.tag hp
  rw [P.width_eq p d (by rw [h _ _ (C.lives_u _) (C.lives_u _), P.unit])]
  exact ⟨hd,h⟩

lemma width_nonneg {p} (hp : Active s p) : 0 ≤ P.width p :=
  (P.tag_spec hp).1

lemma pair {p x y} (hp : Active s p) (hx : C.Lives p x) (hy : C.Lives p y) :
    P.h (C.pair p x y) = soft (P.width p) (P.h x) (P.h y) :=
  (P.tag_spec hp).2 x y hx hy

end Charge

namespace Room

variable [NormedField k] [IsUltrametricDist k] (C : Room k s)

lemma width_nonneg {p} (hp : Active s p) : 0 ≤ C.width p :=
  C.charge.width_nonneg hp

lemma pair_price {p x y} (hp : Active s p) (hx : C.toPre.Lives p x) (hy : C.toPre.Lives p y) :
    C.h (C.toPre.pair p x y) = soft (C.width p) (C.h x) (C.h y) :=
  C.charge.pair hp hx hy

lemma profile_versus {x y : Plain k I} (hx : x.On s) (hy : y.On s) (ne) :
    C.profile (x.versus y ne) = C.h (C.toPre.draw x) / C.h (C.toPre.draw y) := by
  rw [profile, ite_eq_left (hx.versus hy ne)]
  simp only [ratio, Plain.versus, Pre.eval_plain, h, C.charge.prod]
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨fun _ => C.u, by simp [C.charge.unit]⟩
  · rintro _ ⟨z,rfl⟩
    by_cases hz : C.charge.h (z 0) = 0
    · simp only [hz, mul_zero, div_zero]
      exact div_nonneg (C.charge.nn _) (C.charge.nn _)
    exact (mul_div_mul_right _ _ hz).le

lemma profile_plain {x : Plain k I} (hx : x.On s) :
    C.profile x.test = C.h (C.toPre.draw x) := by
  rw [Plain.test, C.profile_versus hx Plain.on_spot, Pre.draw_spot, h, C.charge.unit, div_one]

lemma price_two (p) :
    C.h (C.draw (Plain.two p)) = C.h (C.pair p C.u C.u) := by
  rw [← Pre.two_pair, h, C.charge.prod, C.charge.unit, mul_one]

lemma profile_width {p : Finset I} (hp : (↑p : Set I) ⊆ s) :
    C.profile.width p = C.width p := by
  rw [Profile.width, C.profile_plain (Plain.on_two hp), C.price_two]
  rfl

lemma nn (x) : 0 ≤ C.h x := C.charge.nn _
@[simp] lemma h_zero : C.h 0 = 0 := C.charge.zero
@[simp] lemma h_u : C.h C.u = 1 := C.charge.unit
lemma h_smul (a : k) (x) : C.h (a • x) = ‖a‖ * C.h x := C.ground _ _
lemma h_t (x y) : C.h (C.t x y) = C.h x * C.h y := C.charge.prod _ _
lemma h_act (i a x) : C.h (C.act i a x) ≤ C.h x := C.charge.act _ _ _
lemma h_power (x n) : C.h (C.power x n) = C.h x ^ n := C.charge.power _ _
lemma h_bill_le {x y} (le : C.bill x ≤ C.bill y) : C.h x ≤ C.h y := C.charge.bill_le le
lemma h_bill_eq {x y} (e : C.bill x = C.bill y) : C.h x = C.h y := C.charge.bill_eq e

end Room

end OAI.NumberTheory.Langlands.BlochKato.Price
