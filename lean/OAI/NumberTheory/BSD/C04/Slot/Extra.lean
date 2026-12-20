module

public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.C04.Slot.Sums
public import OAI.NumberTheory.BSD.C03.Place.Prefix

public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj Function Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD
open AC

section Cross

variable (p : Nat.Primes)

/-- Any band in the translation orbit with sufficiently large height
gives a crossing source (thick slot for simultaneous comparisons). -/
theorem Band.eventually_cross (I : Band) (i : ℤ) (t : ℝ)
    {C : Box} (hc : C.band = I.shift (i * logp p)) :
    ∀ᶠ h in atTop, ∃ hp : 0 < h, CrossAt p i t ⟨I,h,hp⟩ C := by
  let k := logp p * min I.lower C.band.lower
  have hk : 0 < k := mul_pos (logp_pos p) (lt_min I.lower_pos C.band.lower_pos)
  filter_upwards [eventually_gt_atTop C.h, eventually_ge_atTop (t / k + C.h)] with h hh ht
  exact ⟨C.pos.trans hh, hc, hh, (div_le_iff₀' hk).mp (le_sub_iff_add_le.mpr ht)⟩

end Cross

namespace BDiag.Pre

variable [SlotAPI] {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
variable {X : RDiag A pr} (hx : X.Pre V)
variable {B C D E : Box} {p : pr} {t : ℝ}

include hx

theorem cross_res_sq (h : D ≤ B) (h' : E ≤ C)
    (h₁ : X.HasCross (V.place p) t B C)
    (h₂ : X.HasCross (V.place p) t D E)
    (w : ℝ) :
    (X.res h' w).red (V.place p) t ∘ₒ X.cross (V.place p) t B C w =
      X.cross (V.place p) t D E w ∘ₒ (X.res h w).red (V.place p) t := by
  rw [← hx.cross_res, hx.cross_comp h₁ (hx.hasCross_res p h' t),
    ← hx.cross_res, hx.cross_comp (hx.hasCross_res p h t) h₂]

/-- Crossings commute with inclusion of earlier segments. -/
theorem earlier_cross (h : X.HasCross (V.place p) t B C)
    {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (e : t = s + r) (w : ℝ) :
    (V.place p).earlier hs hr e _ ∘ₒ
        ((V.place p).SH (-s)).map (X.cross (V.place p) r B C w) =
      X.cross (V.place p) t B C w ∘ₒ (V.place p).earlier hs hr e _ :=
  let hle : r ≤ t := e ▸ le_add_of_nonneg_left hs
  (V.place p).earlier_comm hs hr e (hx.shorter_cross h hle w)

section

variable {ι : Type}

theorem res_pi_red_surjective [Finite ι] {C : ι → Box}
    (h : ∀ i, C i ≤ B) (ha : Pairwise fun i j => (C i).Apart (C j))
    (p : pr) (w t : ℝ) :
    Surjective (Obj.Hom.pi fun i => (X.res (h i) w).red (V.place p) t) :=
  ((V.place p).red_pi_surjective t _).mp
    (hx.jointRes_red_surjective h ha p w t)

theorem res_pi_red_bijective [Fintype ι] {C : ι → Box}
    (h : ∀ i, C i ≤ B) (ha : Pairwise fun i j => (C i).Apart (C j))
    (hm : ∑ i, (C i).m = B.m)
    (p : pr) (w t : ℝ) :
    Bijective (Obj.Hom.pi fun i => (X.res (h i) w).red (V.place p) t) :=
  ((V.place p).red_pi_bijective t _).mp
    (hx.jointRes_red_bijective h ha hm p w t)

end
end BDiag.Pre

namespace SlotPair

private def pair (C D : Box) : Bool → Box
  | true => C
  | false => D

variable {B C D : Box}

private theorem pair_sub (h : C ≤ B) (g : D ≤ B) : ∀ i, pair C D i ≤ B
  | true => h
  | false => g

private theorem pair_apart (h : C.Apart D) : Pairwise fun i j => (pair C D i).Apart (pair C D j)
  | true, true, n => (n rfl).elim
  | false, false, n => (n rfl).elim
  | true, false, _ => h
  | false, true, _ => h.symm

private theorem pair_m (h : C.m + D.m = B.m) : ∑ i, (pair C D i).m = B.m := by
  rw [Fintype.sum_bool]
  exact h

variable {G : Stage} {K : G.Obj} {J : Bool → G.Obj} (f : ∀ i, K ⟶ₒ J i)

private theorem pair_surj (h : Surjective (Obj.Hom.pi f)) :
    Surjective ((f true).prod (f false)) := by
  rintro ⟨x,y⟩
  let z : G.pi J := fun
    | true => x
    | false => y
  obtain ⟨a, ha⟩ := h z
  exact ⟨a, Prod.ext (congrFun ha true) (congrFun ha false)⟩

private theorem pair_bij (h : Bijective (Obj.Hom.pi f)) :
    Bijective ((f true).prod (f false)) := by
  refine ⟨fun x y he => h.injective (funext ?_), pair_surj f h.surjective⟩
  rintro (_|_)
  · exact congrArg Prod.snd he
  · exact congrArg Prod.fst he

end SlotPair

namespace BDiag.Pre
open SlotPair

variable [SlotAPI] {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
variable {X : RDiag A pr} (hx : X.Pre V)
variable {B C D : Box} (h : C ≤ B) (g : D ≤ B) (ha : C.Apart D)

include hx h g ha

theorem res_prod_fiber_surjective (w : ℝ) :
    Surjective ((X.res h w).fiber.prod (X.res g w).fiber) :=
  pair_surj (fun i => (X.res (pair_sub h g i) w).fiber)
    (hx.jointRes_fiber_surjective (pair_sub h g) (pair_apart ha) w)

theorem res_prod_red_surjective (p : pr) (w t : ℝ) :
    Surjective (((X.res h w).red (V.place p) t).prod ((X.res g w).red (V.place p) t)) :=
  pair_surj (fun i => (X.res (pair_sub h g i) w).red (V.place p) t)
    (hx.res_pi_red_surjective (pair_sub h g) (pair_apart ha) p w t)

variable (hm : C.m + D.m = B.m)
include hm

theorem res_prod_fiber_bijective (w : ℝ) :
    Bijective ((X.res h w).fiber.prod (X.res g w).fiber) :=
  pair_bij (fun i => (X.res (pair_sub h g i) w).fiber)
    (hx.jointRes_fiber_bijective (pair_sub h g) (pair_apart ha) (pair_m hm) w)

theorem res_prod_red_bijective (p : pr) (w t : ℝ) :
    Bijective (((X.res h w).red (V.place p) t).prod ((X.res g w).red (V.place p) t)) :=
  pair_bij (fun i => (X.res (pair_sub h g i) w).red (V.place p) t)
    (hx.res_pi_red_bijective (pair_sub h g) (pair_apart ha) (pair_m hm) p w t)

theorem len_pair_le {a : ℝ} (U : (X.slot B a).Cut) :
    len U ≤ len ((X.res h a).fiber.map U) + len ((X.res g a).fiber.map U) := by
  have h' := hx.len_le_sum (pair_sub h g) (pair_apart ha) (pair_m hm) U
  rw [Fintype.sum_bool] at h'
  exact h'

theorem gain_pair_le (p : pr) {a b : ℝ} (hab : a ≤ b)
    {U : (X.slot B a).Cut} (hu : (X.slot B a).Good U) :
    (X.srad B p hab).gain U ≤
      (X.srad C p hab).gain ((X.res h a).fiber.map U) +
      (X.srad D p hab).gain ((X.res g a).fiber.map U) := by
  have h' := hx.gain_le_sum (pair_sub h g) (pair_apart ha) (pair_m hm) p hab hu
  rw [Fintype.sum_bool] at h'
  exact h'

theorem gain_pair_eq (p : pr) {a b : ℝ} (hab : a ≤ b)
    {U : (X.slot B a).Cut} (hu : (X.slot B a).Good U)
    (he : len U = len ((X.res h a).fiber.map U) + len ((X.res g a).fiber.map U)) :
    (X.srad B p hab).gain U =
      (X.srad C p hab).gain ((X.res h a).fiber.map U) +
      (X.srad D p hab).gain ((X.res g a).fiber.map U) := by
  have h' := hx.gain_eq_sum (pair_sub h g) (pair_apart ha) (pair_m hm) p hab hu
  rw [Fintype.sum_bool, Fintype.sum_bool] at h'
  exact h' he

theorem rate_pair {p q : pr} (hpq : p ≠ q)
    {U : ∀ w, (X.slot B w).Cut} (hu : ∀ w, (X.slot B w).Good (U w))
    (hp : (X.slotRad B).Follows p U) (hq : (X.slotRad B).Follows q U)
    (a : ℝ)
    (he : len (U a) = len ((X.res h a).fiber.map (U a)) + len ((X.res g a).fiber.map (U a))) :
    (X.slotRad B).rate U =
      (X.slotRad C).rate (fun w => (X.res h w).fiber.map (U w)) +
      (X.slotRad D).rate (fun w => (X.res g w).fiber.map (U w)) := by
  have h' := hx.rate_eq_sum (pair_sub h g) (pair_apart ha) (pair_m hm) hpq hu hp hq a
  rw [Fintype.sum_bool, Fintype.sum_bool] at h'
  exact h' he

end BDiag.Pre
end OAI.NumberTheory.BSD
