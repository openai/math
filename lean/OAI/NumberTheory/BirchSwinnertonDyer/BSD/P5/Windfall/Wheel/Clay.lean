module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Walk

/-! # Fee for narrow-span edges -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
open _root_.CategoryTheory CategoryTheory Limits P2 P3 P4 SharedCat Haul Log BSD.Bound
open scoped SharedCat.Cut

open Real
variable {α I : Type} {b : Budget α} (V : Primary)

private def price (q : Nat.Primes) :=
  log 2 + V.edgeC q * log q

private lemma pos (q : Nat.Primes) : 0 ≤ price V q :=
  add_nonneg (log_pos (by norm_num)).le (mul_nonneg
    ((show (0:ℝ) ≤ 2 by norm_num).trans (V.two_le_edgeC q))
    (log_nonneg (by exact_mod_cast q.property.one_le)))

private def bad := Set.Finite.toFinset (show {q | ¬V.obj.GoodAt q}.Finite from V.eventually_goodAt)

/-- A fixed pin, to scale. -/
@[no_expose] def clay : Pole :=
  log 2 • Pole.H + ∑ q ∈ bad V, price V q • Pole.atBase (.finite q)

private lemma summand (q : Nat.Primes) : 0 ≤ price V q • Pole.atBase (.finite q) :=
  smul_nonneg (pos V q) (Pole.atBase_nonneg _)

private lemma inf_nonneg : 0 ≤ log 2 • Pole.H :=
  smul_nonneg (log_pos (by norm_num)).le Pole.H_nonneg

private lemma arch : log 2 • Pole.H ≤ clay V :=
  le_add_of_nonneg_right (Finset.sum_nonneg (fun q _ => summand V q))

lemma clay_nonneg : 0 ≤ clay V :=
  inf_nonneg.trans (arch V)


lemma clay_pays {E} (span : HasSpan E (log 2)) {h : ℝ} (hp : 0 ≤ h)
    (high : ∀ z, E z ≤ h) : Pays V E true (h • clay V) := by
  refine ⟨_,_,smul_nonneg hp (clay_nonneg V), .smul (.add
    (Pole.isPin_H.smul _) (.sum fun q _ => (Pole.isPin_atBase _).smul _)) _,
    (log_pos (by norm_num)).le,hp,span,high,.inr ?_,?_⟩
  · rw [mul_smul]
    exact smul_le_smul_of_nonneg_left (arch V) hp
  · intro q
    by_cases good : V.obj.GoodAt q
    · exact .inl ⟨good,span.singleWinding
        (log_le_log (by norm_num) (by exact_mod_cast q.property.two_le))⟩
    · right
      rw [mul_smul]
      refine smul_le_smul_of_nonneg_left (le_add_of_nonneg_of_le inf_nonneg ?_) hp
      exact Finset.single_le_sum (f := fun q => price V q • Pole.atBase (.finite q))
        (fun q _ => summand V q) (by simpa [bad] using good)


private lemma clay_away {p : Nat.Primes} (g : V.obj.GoodAt p) (x y : ℝ) :
    apart (x • Pole.atBase (.finite p)) (y • clay V) := by
  rw [Pole.apart_def]
  rintro (v | e)
  · by_cases h : v.base = .finite p
    · right
      suffices z : clay V (.inl v) = 0 by simp [z]
      simp only [clay,Pole.add_apply,Pole.sum_apply,Pole.smul_apply,Pole.H,Pole.atBase_inl,h]
      rw [Finset.sum_eq_zero]
      · simp [h]
      intro q hq
      have ne : p ≠ q := fun e => (show ¬V.obj.GoodAt q by simpa [bad] using hq) (e ▸ g)
      simp [h,ne]
    · left
      simp [Pole.atBase_inl,h]
  · left
    simp

variable {v : α → ℝ} {z : α → ℝ}

def vat (l : Lin v z) : Cut (Ctrl v Pole) :=
  ⟨(⟨_,l.exp⟩ : Ctrl v ℝ) • Ctrl.const v (clay V),
    fun _ => smul_nonneg (exp_pos _).le (clay_nonneg V)⟩

lemma vat_apart (l : Lin v z) (p : PinPrime v) (g : ∀ i, V.obj.GoodAt (p.p i)) (s) :
    apart (p.pole s).val (vat V l).val :=
  fun i => clay_away V (g i) _ _

lemma vat_slate (l : Lin v z) : Slate z (mass (vat V l).val) := by
  refine ⟨mass (clay V),fun i => ?_⟩
  change mass (exp (z i) • clay V) ≤ _
  simp [mul_comm]


lemma vat_cheap (l : Lin b.u z) (s : I → α → ℝ) (x : I) (e : s x = z) (i) :
    Slate (s i) (Twist.width (Twist.unary x (vat V l).val : OTb b I) i) := by
  classical
  by_cases h : i = x
  · subst i
    simp [e]
    exact vat_slate ..
  · simp [h]
    exact .zero

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
