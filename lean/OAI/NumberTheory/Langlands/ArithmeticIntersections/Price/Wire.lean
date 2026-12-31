module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Active
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mask

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Ready
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PricingBounds
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Epochs of active tapes

Either active-tape criterion (even preliminary) supplies a good wire on
the Artin motion, at positive multiplier and width. Palette sectors
grouped over rational primes. This does not need a pre-existing radix rule.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open Packet Filter Set TimeGroup Multiplicative Real

variable {R : Arith} {F : GField} {A : Palette R F} {P : PrimePlaces R}
  {X : R.Bundle} {r w : ℝ} {S : Profile F.G → X.Cut}
  {v : FinPlace F} {H : ℝ}

lemma crossLen_symm (f g : Profile F.G) :
    crossLen A X S v H f g = crossLen A X S v H g f := by
  rw [crossLen,crossLen,inf_comm]

lemma IsSlots.gap_eq_crossLen (h : IsSlots X r w S) (hs : (A.spec v).Good)
    (hH : 0 ≤ H) (f g : Profile F.G) :
    gap (A.sp v 0 H X (S f)) (A.sp v 0 H X (S g)) =
      (A.place v).weight * (H * (r * min w f.mass) - crossLen A X S v H f g) := by
  rw [gap, Palette.sp, (A.spec v).rk_sp, mul_assoc, mul_sub, Arith.width,
    sub_zero,max_eq_left hH,crossLen, Arith.Place.len,mul_div_cancel₀ _ (A.place v).weight_pos.ne',
    ← h.slot_rank]
  rfl


lemma IsSlots.gap_le_of_crossLen (h : IsSlots X r w S) (hs : (A.spec v).Good)
    (hH : 0 ≤ H) {f g g' : Profile F.G} {C : ℝ} (hle : g ≤ g')
    (hb : H * (r * f.mass) - C ≤ crossLen A X S v H f g) :
    gap (A.sp v 0 H X (S f)) (A.sp v 0 H X (S g')) ≤ (A.place v).weight * C := by
  refine (gap_anti_right ((A.spec v).sp_mono 0 H X (h.mono hle)) _).trans ?_
  rw [h.gap_eq_crossLen hs hH]
  apply mul_le_mul_of_nonneg_left _ (A.place v).weight_pos.le
  rw [sub_le_comm]
  apply le_trans _ hb
  have := h.mult_nonneg
  gcongr
  exact min_le_right ..

/-- For epoch readiness, the thin tests are not needed. -/
structure Preliminary (A : Palette R F) (X : R.Bundle) (r w : ℝ) (S : Profile F.G → X.Cut) :
    Prop extends IsSlots X r w S where
  weakCheap : WeakCheap X r w S
  distant (ℓ a b : ℝ) : 0 < ℓ → ℓ ≤ 0.54 → 0 < a → a < b → b * ℓ < w →
    ∃ C : ℝ, ∀ v : FinPlace F, v.ramIdx ℚ = 1 →
      DistantTest r (logPrime v.p) (v.arFrob ℚ) ℓ a b C (crossLen A X S v)

lemma Preprice.preliminary (h : Preprice A X r w S) : Preliminary A X r w S :=
  ⟨h.toIsSlots, h.weakCheap, h.distant⟩

namespace Preliminary

private lemma delta (p : Nat.Primes) :
    deltaPrime p = exp (-logPrime p) * logPrime p := by
  rw [deltaPrime, logPrime, exp_neg, exp_log (by exact_mod_cast p.2.pos), div_eq_inv_mul]

private lemma depth_nonneg {d : ℝ} (hd : 0 < d) (t : ℝ) (p : Nat.Primes) :
    0 ≤ d * (exp t * deltaPrime p) := by
  rw [delta]; have := logPrime_pos p; positivity

private lemma depth_le {d y a b : ℝ} (hd : d < exp y * (b - a))
    (t : ℝ) (p : Nat.Primes) {x} (hx : x = y + t - logPrime p) :
    d * (exp t * deltaPrime p) ≤ (b - a) * (exp x * logPrime p) := by
  rw [hx, sub_eq_add_neg _ (logPrime p), exp_add, exp_add, delta]
  have := logPrime_pos p
  exact (mul_le_mul_of_nonneg_right hd.le (by positivity)).trans_eq (by ring)

variable {s j : Strip F.G} {x ℓ : ℝ} {g : F.G}


/-- Target overlaps the whole shifted leg. -/
private lemma target (hs : IsLeg s.cell x ℓ g)
    (z : TimeGroup F.G) (hm : MapsTo (· * z) (closure s.cell.set) j.cell.set)
    (t : ℝ) {x' : ℝ} {g' : F.G}
    (hx : x' = x + z.1.toAdd + t) (hg : g' = g * z.2) :
    leg x' ℓ g' j.age ≤ j.profile.right (ofAdd t, 1) := by
  rw [hx, hg, ← leg_right_time, Profile.right_le_right_iff, ← leg_right]
  intro u
  by_cases h : leg x ℓ g j.age (u * z⁻¹) = 0
  · rw [Profile.right_apply,h]
    exact Profile.nonneg ..
  have hj := hm (hs.closure_mem_of_ne h)
  beta_reduce at hj
  rw [inv_mul_cancel_right] at hj
  rw [Strip.profile, cell_apply j.pos.le hj, Profile.right_apply,
    leg_of_mem (mem_of_leg_ne_zero h).1 (mem_of_leg_ne_zero h).2 j.pos.le]


variable {B : Cell F.G} {d : ℝ}

private lemma age {a b : ℝ} (hd : 0 < d) (s : Cell F.G)
    (hm : ∀ z ∈ closure s.set, d < scale z * (b - a)) : a < b := by
  obtain ⟨z,hz⟩ := s.nonempty
  exact sub_pos.mp (pos_of_mul_pos_right (hd.trans (hm z (subset_closure hz))) (scale_pos z).le)

variable [R.Grouping] [R.GroupingEval] (h : Preliminary A X r w S) (hp : A.PrimeGrouping P)
include h hp

private lemma budget_early (hs : IsLeg s.cell x ℓ g) (hl : ℓ ≤ 0.54) (hf : j.age * ℓ < w)
    (hd : 0 < d) (hm : MatchEarly s j B d) :
    let Q := EpochWire.mk X S
    Q.Budget (A.artin P) B d (fun n t => Q.shift (t-n) s.profile) (fun _ t => Q.shift t j.profile) := by
  obtain ⟨C,hC⟩ := h.distant ℓ s.age j.age hs.pos hl s.pos (age hd _ hm.2) hf
  refine ⟨|C| * exp x, .of_forall ?_⟩
  intro n p hr t
  rw [mul_assoc, ←exp_add]
  refine hp.gap_mask_le _ _ _ _ _ _ _ (by positivity) ?_
  intro v hv hz
  have hdistant := hC v ((notMem_ramPrimes F p).mp hr v hv)
  subst p
  beta_reduce
  rw [Strip.profile, h.toIsSlots.shift_cell hs s.pos.le]

  let z := (ofAdd (logPrime v.p - n), v.arFrob ℚ)
  have hmap : MapsTo (· * z) (closure s.cell.set) j.cell.set := by
    simpa only [inv_inv] using (hm.1 z⁻¹ (subset_closure hz))
  have dp : d < exp (x + (logPrime v.p - n)) * (j.age - s.age) :=
    hm.2 _ (subset_closure (hmap hs.start))
  refine h.toIsSlots.gap_le_of_crossLen (hp.good.spec v) (depth_nonneg hd t _)
    (target hs z hmap t (x' := x+(t-n)+logPrime v.p)
      (by change _ = x + (logPrime v.p - n) + t; ring) rfl) ?_
  rw [mass_leg _ _ hs.pos.le s.pos.le]
  refine le_trans ?_ (hdistant (x+(t-n)) g _ (depth_nonneg hd t _) (depth_le dp _ _ (by ring))).1
  gcongr
  exact le_abs_self _


private lemma budget_late (hs : IsLeg s.cell x ℓ g) (hl : ℓ ≤ 0.54) (hf : j.age * ℓ < w)
    (hd : 0 < d) (hm : MatchLate s j B d) :
    let Q := EpochWire.mk X S
    Q.Budget (A.artin P) B d (fun _ t => Q.shift t s.profile) (fun n t => Q.shift (t-n) j.profile) := by
  obtain ⟨C,hC⟩ := h.distant ℓ s.age j.age hs.pos hl s.pos (age hd _ hm.2) hf
  obtain ⟨_,b,_,_,_,e⟩ := B.rect
  refine ⟨|C| * exp (x+b), .of_forall ?_⟩
  intro n p hr t
  rw [mul_assoc, ←exp_add]
  refine hp.gap_mask_le _ _ _ _ _ _ _ (by positivity) ?_
  intro v hv hz
  have hdistant := hC v ((notMem_ramPrimes F p).mp hr v hv)
  subst p
  beta_reduce
  rw [Strip.profile, h.toIsSlots.shift_cell hs s.pos.le]
  let z := (ofAdd (logPrime v.p - n), v.arFrob ℚ)⁻¹
  have hmap := hm.1 z (subset_closure hz)
  have dp : d < exp x * (j.age - s.age) := hm.2 _ hs.start
  refine h.toIsSlots.gap_le_of_crossLen (hp.good.spec v) (depth_nonneg hd t _)
    (target hs z hmap (t-n) (x' := x+t-logPrime v.p)
      (by change _ = x + -(logPrime v.p - n) + (t-n); ring) rfl) ?_
  rw [mass_leg _ _ hs.pos.le s.pos.le, crossLen_symm]
  have ht := (hdistant (x+t-logPrime v.p) (g*z.2) _ (depth_nonneg hd t _) (depth_le dp _ _ rfl)).2

  have he : (g*z.2)*(v.arFrob ℚ) = g := inv_mul_cancel_right g (v.arFrob ℚ)
  rw [sub_add_cancel, he] at ht
  apply le_trans _ ht
  rw [e] at hz
  have hy : -(logPrime v.p - n) < b := hz.1.2
  exact sub_le_sub_left (mul_le_mul (le_abs_self C) (exp_le_exp.mpr (by linarith)) (by positivity)
    (by positivity)) _


theorem goodWire_of_grouping (hr : 0 < r) (hw : 0 < w) :
    (EpochWire.mk X S).Good (A.artin P) w where
  toReady := h.toIsSlots.wire_ready h.weakCheap hr hw
  close := by
    intro M
    obtain ⟨d,hd,hs,hfit⟩ := narrow_exists hw M
    refine ⟨_, fine_legs hd, ?_⟩
    rintro x y hx hy ⟨_,_,_,hlx,hdx⟩ ⟨_,_,_,hly,hdy⟩ B k hk
    exact ⟨h.budget_early hp hlx (hdx.le.trans hs) (hfit hy hlx.pos hdx) hk,
      h.budget_late hp hly (hdy.le.trans hs) (hfit hx hly.pos hdy) hk⟩

end Preliminary

variable [R.Grouping] [R.GroupingEval]

theorem Preprice.goodWire (h : Preprice A X r w S) (hr : 0 < r) (hw : 0 < w)
    (hg : A.Good) (hp : P.Valid)
    (hgp : ∀ p, (P.spec p).Groups (fun v : AbovePrime F p => A.spec v)) :
    (EpochWire.mk X S).Good (A.artin P) w :=
  h.preliminary.goodWire_of_grouping ⟨hg, hp, hgp⟩ hr hw

theorem IsActive.goodWire (h : IsActive A X r w S) (hr : 0 < r) (hw : 0 < w)
    (hg : A.Good) (hp : P.Valid)
    (hgp : ∀ p, (P.spec p).Groups (fun v : AbovePrime F p => A.spec v)) :
    (EpochWire.mk X S).Good (A.artin P) w :=
  (h.toIsSlots.preprice h.cheap.weakCheap h.apex).goodWire hr hw hg hp hgp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

