module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.LaurentWindow
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Polynomial

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Cost of Laurent operations
-/
open LaurentPolynomial Matrix GrowthBounds
open Polynomial hiding C eval₂
variable {r : ThermalInput} {q s t : GrowthTerm}
variable {R : Type} [CommRing R] [HeightBound R]

lemma sup_fee {I : Type*} {S : Finset I} {f : I → ℕ} (h : ∀ i ∈ S, WithinBound r (f i) t) :
    WithinBound r (S.sup f) t :=
  Finset.sup_le fun i hi => (h i hi).le

lemma amp_fee {I : Type} [Fintype I] {δ : I → ℤ} (h : WithinBound r δ t) :
    WithinBound r (amp δ) t :=
  sup_fee fun i _ => (h.ap i).natAbs

lemma width_fee {p : LP R} (h : WithinBound r p t) : WithinBound r (width p) t :=
  sup_fee fun k hk => (h.amExp k hk).natAbs

lemma radius_fee {I : Type} [Fintype I] {x : Col I R} (h : WithinBound r x t) :
    WithinBound r (radius x) t :=
  sup_fee fun i _ => width_fee (h.ap i)

lemma C_cheap : Cheap (fun x : R => C x) := by
  apply Cheap.intro; start_ticket; intro _ _ h
  exact WithinBound.amSingle (m := (0:ℤ)) .fixed h

lemma T_cheap : Cheap (fun k => (T k : LP R)) := by
  apply Cheap.intro; start_ticket; intro _ _ h
  exact WithinBound.amSingle h (x := (1:R)) .fixed

variable [BoundedArithmetic R]

lemma alter_fee : BoundExists fun u =>
    ∀ {r} {p : LP R} {a : ℤ → R}, WithinBound r p t →
      (∀ k, WithinBound r k t → WithinBound r (a k) s) → WithinBound r (alter a p) u := by
  start_ticket
  intro r p a h ha
  have sub : (alter a p).coeff.support ⊆ p.coeff.support :=
    fun k hk => mem_sup.mpr (right_ne_zero_of_mul ((cf_alter k a p) ▸ mem_sup.mp hk))
  apply WithinBound.amIntro (h.amCard.smaller (Finset.card_le_card sub))
    (fun k hk => h.amExp k (sub hk))
  intro k; change WithinBound r (cf k (alter a p)) _; rw [cf_alter]
  apply WithinBound.split (cf k p = 0)
  · intro hz; rw [hz, mul_zero]; exact WithinBound.fixed
  · intro hz; exact (ha _ (h.amExp k (mem_sup.mpr hz))).mul (h.amCoeff k)

lemma trim_fee : BoundExists fun u =>
    ∀ {r} {p : LP R} (S), WithinBound r p t → WithinBound r (trim S p) u := by
  classical
  start_ticket; intro r p S h
  unfold trim
  apply alter_fee.pay h
  intro k _
  rw [Set.indicator_apply]
  exact WithinBound.ite _ .fixed .fixed

lemma dz_cheap : Cheap (fun p : LP R => dz p) := by
  apply Cheap.intro; start_ticket; intro _ _ h
  rw [dz_eq]
  exact WithinBound.mul .fixed (alter_fee.pay h (fun _ hk => hk.castInt))

lemma invert_cheap : Cheap (fun p : LP R => invert p) := by
  apply Cheap.intro; start_ticket; intro _ p h
  rw [← AddMonoidAlgebra.sum_coeff_single p, Finsupp.sum, map_sum]
  apply WithinBound.sum h.amCard
  intro i hi
  rw [single_eq_C_mul_T, map_mul, invert_C, invert_T]
  exact WithinBound.mul (C_cheap.run (h.amCoeff i)) (T_cheap.run (h.amExp i hi).neg)

lemma toLaurent_cheap : Cheap (fun p : R[X] => p.toLaurent) := by
  apply Cheap.intro; start_ticket; intro _ p h
  rw [← Polynomial.sum_C_mul_X_pow_eq p, Polynomial.sum, map_sum]
  apply WithinBound.sum h.toFinsupp.amCard
  intro i hi
  rw [map_mul, toLaurent_C, toLaurent_X_pow]
  exact WithinBound.mul (C_cheap.run (h.toFinsupp.amCoeff i))
    (T_cheap.run (h.toFinsupp.amExp i hi).intCast)

lemma pack_fee : BoundExists fun u =>
    ∀ {r} {n : Type} [Fintype n] [DecidableEq n] {d : ℕ} {b : ℤ} {v : Idx n d → R},
      WithinBound r (Fintype.card (Idx n d)) q → WithinBound r d t → WithinBound r (b,v) s →
      WithinBound r (pack b v) u := by
  start_ticket
  intro r n _ _ d b v hc hd h
  apply WithinBound.pi; intro i
  rw [pack_eq, Finset.sum_apply]
  apply WithinBound.sumAll hc; intro j
  rw [Pi.smul_apply, LaurentPolynomial.smul_eq_C_mul, peg_apply]
  exact WithinBound.mul (C_cheap.run (h.snd.ap j)) (WithinBound.ite _
    (T_cheap.run (h.fst.add ((hd.smaller j.1.isLt.le).intCast))) .fixed)
