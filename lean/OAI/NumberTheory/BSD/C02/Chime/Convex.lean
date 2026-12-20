module

public import OAI.NumberTheory.BSD.C02.Chime.Core

/-!
## Convexity for Bells

A basic property of mixing: if the two endpoints are afforded,
so is any mixture. Thus an observation at each of two sites
can be made at any intermediate site essentially for free.
-/

public section

namespace OAI.NumberTheory.BSD.C02.Bell

open Filter Transcendence.Tensor RankCircuits ExtendedRiemannHypothesis

variable {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A] {u : ℝ}

lemma Path.bill {x y z : Dev A} (h : Path u x y z) (hu : u ∈ Set.Icc 0 1)
    {t} (P : Rate p t) (r) :
    P.bill r z ≤ ↑(1-u) * P.bill r x + u * P.bill r y :=
  ((Path.refl r).joins h fun f x => f x).price hu P

lemma Mix.bill {x y z : ℕ+ → Dev A}
    (h : Mix u (mk p x) (mk p y) (mk p z)) (hu : u ∈ Set.Icc 0 1)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in divF, ∀ (P : Rate p t) r,
      P.bill r (z t) ≤ ↑(1-u) * P.bill r (x t) + u * P.bill r (y t) + ε := by
  have u0 := EReal.coe_nonneg.mpr hu.1
  have u1 := EReal.coe_nonneg.mpr (sub_nonneg.mpr hu.2)
  obtain ⟨a,b,c,path,ha,hb,hc⟩ := h (ε/3) (by positivity)
  have lt : ε/3 < ε/2 := by linarith
  filter_upwards [path, le_mul_cash_eventually ha lt, le_mul_cash_eventually hb lt,
    le_mul_cash_eventually hc lt] with t d i j k P r

  refine (k P r).trans ((add_le_add ((d.bill hu P r).trans (add_le_add
    (mul_le_mul_of_nonneg_left (i P r) u1)
    (mul_le_mul_of_nonneg_left (j P r) u0))) le_rfl).trans ?_)
  rw [EReal.left_distrib_of_nonneg_of_ne_top u1 (EReal.coe_ne_top _),
      EReal.left_distrib_of_nonneg_of_ne_top u0 (EReal.coe_ne_top _),
      add_add_add_comm,
      ← EReal.right_distrib_of_nonneg u1 u0,
      ← EReal.coe_add, sub_add_cancel, EReal.coe_one, one_mul,
      add_assoc, ← EReal.coe_add, add_halves]

lemma Mix.le {x y z w : Bell p A} (h : Mix u x y z)
    (hu : u ∈ Set.Icc 0 1) (hx : x ≤ w) (hy : y ≤ w) : z ≤ w := by
  have i := h.mono hx hy le_rfl
  clear h hx hy
  induction w using induction with | _ w =>
  induction z using induction with | _ z =>
  rw [mk_le]
  intro ε he
  filter_upwards [i.bill hu he] with t k P r
  refine (k P r).trans ?_
  rw [← EReal.right_distrib_of_nonneg (EReal.coe_nonneg.mpr (sub_nonneg.mpr hu.2))
    (EReal.coe_nonneg.mpr hu.1), ← EReal.coe_add, sub_add_cancel, EReal.coe_one, one_mul]

lemma Mix.absorbs {x y z w : Bell p A} (h : Mix u x y z)
    (hu : u ∈ Set.Icc 0 1) (hx : w.Absorbs x) (hy : w.Absorbs y) : w.Absorbs z :=
  ((Mix.refl w).mul h).le hu hx.le hy.le

lemma record_between (p) {α β : Type} [Finite α] (f : α → β)
    {x y z} (h : Mid u x y z) (hu : u ∈ Set.Icc 0 1) :
    (record p f x * record p f y).Absorbs (record p f z) :=
  (mix_record p f h).absorbs hu ((stock_record p f x).absorbs.mul_right _)
    ((stock_record p f y).absorbs.mul_left _)

end OAI.NumberTheory.BSD.C02.Bell
