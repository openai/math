module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Resolution
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.TestBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Frame.Width
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Resolution: arbitrary widths

The "bit expansion" step (measurements:R:width). We boost the range of permitted input
widths one slot at a time. Split the input into MSB * N plus a remainder of amplitude at most
half. Allocate a small fixed fraction of the budget to the MSB, and recurse on the remainder
with a slightly smaller budget; sum outputs.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Film

namespace Boost

open Filter
open Real (exp)
variable {O : Type} [CommRing O] {P : Params O} {Ω : Type}
    {R : Rig P Ω} {K : Lens}

private lemma msb (b : Frame O) (n : ℕ) :
    ∃ f : O → O, ∀ z, b.Small z n →
      b.Small (f z) 1 ∧ b.Small (z - n • f z) ((n:ℝ)/2) := by
  let g (k : ℤ) : ℤ := if (n:ℝ)/2 < k then 1 else if (k:ℝ) < -(n:ℝ)/2 then -1 else 0
  refine ⟨fun z => b.coord.symm (fun i => g (b.coord z i)), ?_⟩
  intro z hz
  constructor
  · intro i
    rw [AddEquiv.apply_symm_apply]
    dsimp [g]
    split_ifs <;> norm_num
  · intro i
    rw [map_sub, map_nsmul, AddEquiv.apply_symm_apply, Pi.sub_apply, Pi.smul_apply,
      nsmul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast, abs_le]
    have := abs_le.mp (hz i)
    dsimp [g]
    split_ifs <;> push_cast <;> constructor <;> linarith

variable {δ δ₁ δ₂ B B₁ B₂ : ℝ} {x y z : Ω → O}

private lemma mono (h : CanDisplay R K δ₁ B₁ x y z) (hδ : δ₁ ≤ δ) (hB : B₁ ≤ B) :
    CanDisplay R K δ B x y z :=
  Build.map h hδ fun w hw => ⟨w,hw.mono hB,fun _ _ => id⟩

private lemma zero (hδ : 0 ≤ δ) (hB : 0 ≤ B) :
    CanDisplay R K δ B 0 y z := by
  refine Build.ret hδ 0 (.zero hB) ?_
  intro t _ _ _
  refine ⟨.zero, ?_, fun _ _ _ => ⟨.zero, trivial⟩⟩
  intro d
  exact Eventually.of_forall fun n => by
    have e : (K t.tube n) 0 (t.ev y) (t.ev z) = 0 := ((K _ n).reg1 ..).van
    simp [e]

private lemma combine (n : ℕ) (f : O → O)
    (h₁ : CanDisplay R K δ₁ B₁ (f ∘ x) y z)
    (h₂ : CanDisplay R K δ₂ B₂ (x - n • (f ∘ x)) y z)
    (hδ : δ₁ + δ₂ ≤ δ) (hB : n * B₁ + B₂ ≤ B) :
    CanDisplay R K δ B x y z := by
  apply Build.cut h₁
  intro u hu
  refine Build.map h₂ (by linarith) ?_
  intro v hv
  refine ⟨n • u + v, ((hu.smul_nat n).add hv).mono hB, ?_⟩
  intro t _ post₂ _ post₁ hx hy hz
  obtain ⟨gu,du,qu⟩ := post₁ (hx.recode f) hy hz
  obtain ⟨gv,dv,qv⟩ := post₂ (hx.sub ((hx.recode f).smul_nat n)) hy hz

  refine ⟨(gu.smul_nat n).add gv, ?_, ?_⟩
  · intro d
    filter_upwards [du d, dv d] with N U V
    let H : (Ω → O) →+ _ :=
      (d.op.comp ((K t.tube N).reg1 (t.ev y) (t.ev z)).hom).comp t.ev.toAddMonoidHom
    change _ = H x
    change _ = H (f ∘ x) at U
    change _ = H _ at V
    rw [map_add, map_add, map_nsmul, map_nsmul, U, V, map_sub, map_nsmul,
      add_sub_cancel]
  · intro qx qy qz
    obtain ⟨u',a⟩ := qu (qx.recode f) qy qz
    obtain ⟨v',b⟩ := qv (qx.sub ((qx.recode f).smul_nat n)) qy qz
    exact ⟨(u'.smul_nat n).add v',a,b⟩

private structure Rate (C : ℝ) where
  r : ℝ
  q : ℝ
  A : ℝ
  r_ok : 0 < r
  q_ok : 0 < q
  A_ok : 0 < A
  budget : exp (-q) + exp (-r) = 1
  rest : exp (C*r) = 3/2
  head : exp (C*q)*4 = exp A

private lemma rates (C : ℝ) (hc : 0 < C) : Nonempty (Rate C) := by
  let r := Real.log (3/2)/C
  have hr : 0 < r := div_pos (Real.log_pos (by norm_num)) hc
  have hp : 0 < 1 - exp (-r) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let q := -Real.log (1 - exp (-r))
  have hq : 0 < q := neg_pos.mpr (Real.log_neg hp (sub_lt_self _ (Real.exp_pos _)))
  refine ⟨⟨r,q,C*q+Real.log 4,hr,hq,
    add_pos (mul_pos hc hq) (Real.log_pos (by norm_num)), ?_, ?_, ?_⟩⟩
  · dsimp [q]
    rw [neg_neg, Real.exp_log hp, sub_add_cancel]
  · dsimp [r]
    rw [mul_div_cancel₀ _ hc.ne', Real.exp_log (by norm_num)]
  · rw [Real.exp_add, Real.exp_log (by norm_num)]

private lemma width {C} (r : Rate C) (D G n : ℝ) :
    n * exp (D+C*(G+r.q)) + n/2 * exp (D+C*(G+r.r) + r.A)
      = n * exp (D+C*G + r.A) := by
  simp only [mul_add, Real.exp_add]
  rw [r.rest, ← r.head]
  ring

private lemma first {C D g : ℝ} (r : Rate C)
    (base : ∀ ⦃G⦄, g ≤ G → ∀ x, P.box.Bound x 1 →
      CanDisplay R K (exp (-G)) (exp (D+C*G)) x y z)
    {G} (hg : g ≤ G) {a} (hx : P.box.Bound x (exp a)) :
    CanDisplay R K (exp (-G)) (exp ((a+D+r.A)+C*G)) x y z := by
  suffices ∀ n : ℕ, ∀ x, P.box.Bound x n → ∀ G, g ≤ G →
      CanDisplay R K (exp (-G)) (n * exp (D+C*G + r.A)) x y z by
    refine mono (this _ x hx.floor G hg) le_rfl ?_
    rw [show a+D+r.A+C*G = a+(D+C*G+r.A) by ring, Real.exp_add a]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (Real.exp_pos _).le) (Real.exp_pos _).le
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx G hg
    by_cases hn : n = 0
    · subst n
      rw [Nat.cast_zero] at hx ⊢
      rw [hx.eq_zero]
      exact zero (by positivity) (by positivity)
    obtain ⟨f,hf⟩ := msb P.box n
    have h₁ : P.box.Bound (f ∘ x) 1 := fun w => (hf _ (hx w)).1
    have h₂ : P.box.Bound (x - n • (f ∘ x)) (n/2) := fun w => (hf _ (hx w)).2
    have hn' : ⌊(n:ℝ)/2⌋₊ < n := by
      rw [Nat.floor_lt (by positivity)]
      exact half_lt_self (by positivity)

    refine combine n f (base (G := G+r.q) (by linarith [r.q_ok]) _ h₁)
      (ih _ hn' _ h₂.floor (G+r.r) (by linarith [r.r_ok])) ?_ ?_
    · rw [neg_add, neg_add, Real.exp_add, Real.exp_add, ← mul_add, r.budget, mul_one]
    · rw [← width r D G (n:ℝ)]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (Real.exp_pos _).le)

private def rot (K : Lens) : Lens := fun D N => (K D N).rot

private lemma rotated :
    CanDisplay R (rot K) δ B x y z ↔ CanDisplay R K δ B y z x := by
  constructor
  · intro h
    apply Build.map h le_rfl
    refine fun w hw => ⟨w,hw,?_⟩
    intro t Q post hy hz hx
    obtain ⟨g,d,hq⟩ := post hx hy hz
    exact ⟨g,d,fun b c a => hq a b c⟩
  · intro h
    apply Build.map h le_rfl
    refine fun w hw => ⟨w,hw,?_⟩
    intro t Q post hx hy hz
    obtain ⟨g,d,hq⟩ := post hy hz hx
    exact ⟨g,d,fun a b c => hq b c a⟩

private lemma all {C g} (r : Rate C) (hg : 100 ≤ g) (h : BoundedImpl R C g K) :
    Implements R (C+3*r.A) g K := by
  intro G hG a b c x y z hx hy hz
  let D := b+(c+0+r.A)+r.A
  suffices base : ∀ ⦃G⦄, g ≤ G → ∀ x, P.box.Bound x 1 →
      CanDisplay R K (exp (-G)) (exp (D+C*G)) x y z by
    refine mono (first r (@base) hG hx) le_rfl (Real.exp_le_exp.mpr ?_)
    dsimp [D]
    have := mul_le_mul_of_nonneg_left (show 1 ≤ G by linarith) r.A_ok.le
    linarith

  intro G hG x hx
  rw [← rotated, ← rotated]
  refine first (D := c+0+r.A) r ?_ hG hy
  intro G hG y hy
  rw [rotated]
  refine first (D := 0) r ?_ hG hz
  intro G hG z hz
  rw [rotated, zero_add]
  exact h hG hx hy hz

theorem resolution (hr : BoundedResolution) : Resolution := by
  intro O _ P
  obtain ⟨C,hC,h⟩ := hr P
  obtain ⟨r⟩ := rates C (by linarith)
  have hle : C ≤ C+3*r.A := by linarith [r.A_ok]
  refine ⟨_, hC.trans hle, ?_⟩
  intro g hg Ω R
  obtain ⟨⟨K,hK,h'⟩,⟨B,hB,h''⟩⟩ := h hg R
  refine ⟨⟨K,hK,all r hg h'⟩,⟨B,hB.trans (Real.exp_le_exp.mpr ?_),fun i => all r hg (h'' i)⟩⟩
  exact mul_le_mul_of_nonneg_right hle (by linarith)

end Boost

end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
