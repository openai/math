module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Freq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# Comparing frequencies

`fgrow` is a thin wrapper of `ugrow` (also re-exported).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

open Ultra

meta section

open Lean Meta Elab Tactic

private def expandFreq (p : Expr) : CoreM Expr := do
  let p ← deltaExpand p fun n => n == ``Tiny || n == ``Tame
  Core.betaReduce p

/-- Like `ugrow`, but also recognizes `Tiny` and `Tame`; beta reduces first. -/
scoped elab &"fgrow" "[" hs:term,* "]" : tactic =>
  closeMainGoalUsing `fgrow fun target _ => do
    let hyps ← hs.getElems.mapM fun stx => elabTerm stx none
    let hyps ← hyps.mapM fun h => do
      let h ← instantiateMVars h
      let t ← instantiateMVars (← inferType h)
      let t' ← expandFreq t
      if t == t' then return h
      else mkExpectedTypeHint h t'
    Grow.prove (← expandFreq (← instantiateMVars target)) hyps

end

public section

variable [Freq]
local notation "N" => Freq.N
variable {A B p q x y : Hy ℝ}

theorem subpow_le_poly : subpow ≤ poly := Budget.subpow_le_poly 0 N

theorem Freq.large : 1 ≺ₛ N := Freq.huge.one_strict

theorem Freq.tame : Tame N := Freq.huge.same_poly

/-! ## Magnitude envelopes -/

namespace Tame

theorem nz (h : Tame A) : Ev (A ≠ 0) := h.2.nz (.of_forall one_ne_zero)

theorem one : Tame 1 := ⟨.refl _, .refl _⟩

theorem mul (h : Tame A) (g : Tame B) : Tame (A * B) := by
  fgrow [h, g]

theorem inv (h : Tame A) : Tame (A⁻¹) := by
  fgrow [h]

theorem div (h : Tame A) (g : Tame B) : Tame (A / B) := by
  simpa only [div_eq_mul_inv] using h.mul g.inv

theorem pow (h : Tame A) (n : ℕ) : Tame (A ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using Tame.one
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem rpow_posBase (h : Tame A) (hA : Ev (0 < A)) (s : ℝ) : Tame (A ^ s) := by
  have hpow : poly.StdPowers 0 := Budget.poly_powers _ _
  simpa only [Real.one_rpow] using
    Budget.SameOrder.rpow h hpow (.const s) hA (.of_forall zero_lt_one)

theorem abs (h : Tame A) : Tame |A| := by
  fgrow [h]

theorem of_same (h : Tame A) (h' : A ≐ₛ B) : Tame B := by
  fgrow [h, h', subpow_le_poly]

theorem of_one (h : A ≐ₛ 1) : Tame A :=
  ⟨h.1.mono subpow_le_poly, h.2.mono subpow_le_poly⟩

theorem exists_exponent (h : Tame A) : ∃ s : ℝ, A ≐ₛ N ^ s := by
  obtain ⟨a, ha, h⟩ := Freq.huge.exists_exponent h
  obtain ⟨s, hs⟩ := std_zero_iff.mp ha
  have he : Ev (N ^ a = N ^ s) := hs.mono fun h => by rw [h]
  change A ≐ₛ N ^ a at h
  exact ⟨s, by fgrow [h, he]⟩

end Tame

/-! ## Tiny -/

namespace Tiny

theorem zero : Tiny 0 := by fgrow []

theorem of_bound (h : Tiny x) (g : y ≲[poly] x) : Tiny y :=
  fun h' => h (h'.trans g)

theorem of_eq (h : Tiny x) (g : Ev (x = y)) : Tiny y := by
  fgrow [h, g]

theorem of_zero (h : Ev (x = 0)) : Tiny x :=
  zero.of_eq (h.mono Eq.symm)

theorem add (h : Tiny x) (g : Tiny y) : Tiny (x + y) := by
  fgrow [h, g]

theorem sub (h : Tiny x) (g : Tiny y) : Tiny (x - y) := by
  fgrow [h, g]

theorem mul_right (h : Tiny x) (g : y ≲[poly] 1) : Tiny (x * y) := by
  fgrow [h, g]

theorem mul_left (h : Tiny y) (g : x ≲[poly] 1) : Tiny (x * y) := by
  exact (h.mul_right g).of_eq (.of_forall (mul_comm _ _))

theorem rel (h : Tiny x) (hA : Tame A) : x ≺[poly] A :=
  fun h' => h (hA.2.trans h')

theorem small (h : Tiny x) (hA : Tame A) : x ≲ₛ A :=
  subpow.of_bound (h.rel hA).strict.bound

end Tiny

theorem tame_or_tiny (h : x ≲[poly] 1) : Tame x ∨ Tiny x :=
  (em (1 ≲[poly] x)).imp (fun h' => ⟨h, h'⟩) id

/-! ## Scales -/

theorem High.scale (h : High p) : Scale p :=
  ⟨h.pos, h.large.bound, h.upper⟩

theorem Freq.high : High N :=
  ⟨Freq.huge.pos, Freq.large, by fgrow [Freq.large]⟩

theorem Freq.scale : Scale N := Freq.high.scale

theorem capFreq_tame : Tame capFreq := Freq.tame.pow 100

theorem capFreq_pos : Ev (0 < capFreq) :=
  Freq.huge.pos.mono fun h => pow_pos h _

namespace Scale

theorem one : Scale 1 :=
  ⟨.of_forall zero_lt_one, .refl _, by fgrow [Freq.large]⟩

theorem tame (h : Scale p) : Tame p :=
  ⟨(h.upper.mono subpow_le_poly).trans (Freq.tame.pow 10).1,
   h.lower.mono subpow_le_poly⟩

theorem cap (h : Scale p) : p ≺ₛ capFreq := by
  unfold capFreq
  fgrow [Freq.large, h.upper]

theorem of_same (h : Scale p) (he : p ≐ₛ q) (hq : Ev (0 < q)) : Scale q :=
  ⟨hq, h.lower.trans he.1, he.2.trans h.upper⟩

theorem dichotomy (h : Scale p) : High p ∨ p ≐ₛ 1 := by
  by_cases h' : 1 ≺ₛ p
  · exact .inl ⟨h.pos, h', h.upper⟩
  exact .inr ⟨not_not.mp h', h.lower⟩

end Scale

namespace High

theorem tame (h : High p) : Tame p := h.scale.tame

theorem cap (h : High p) : p ≺ₛ capFreq := h.scale.cap

theorem lower (h : High p) : 1 ≲ₛ p := h.scale.lower

theorem of_same (h : High p) (he : p ≐ₛ q) (hq : Ev (0 < q)) : High q :=
  ⟨hq, fun g => h.large (he.1.trans g), he.2.trans h.upper⟩

end High

/-! ## Power absorption -/

omit [Freq] in
theorem bound_poly_nat {H : Hy ℝ} (h : Huge 0 H) :
    x ≲[Budget.poly 0 H] y ↔ ∃ m : ℕ, Ev (|x| ≤ H ^ m * |y|) := by
  rw [h.bound_poly_iff]
  constructor
  · rintro ⟨s, hs, e⟩
    obtain ⟨a, ha⟩ := std_zero_iff.mp hs
    obtain ⟨m, hm⟩ := exists_nat_gt a
    refine ⟨m, ?_⟩
    filter_upwards [h.one_lt, ha, e] with i h ha e
    refine e.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    rw [ha, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h.le hm.le
  · rintro ⟨m, e⟩
    exact ⟨m, .const _, by simpa only [Real.rpow_natCast] using e⟩

theorem bound_poly_iff :
    x ≲[poly] y ↔ ∃ m : ℕ, Ev (|x| ≤ N ^ m * |y|) :=
  bound_poly_nat Freq.huge

theorem strict_poly_iff :
    x ≺[poly] y ↔ ∀ m : ℕ, Ev (N ^ m * |x| < |y|) := by
  rw [Budget.StrictBound, bound_poly_iff]
  simp only [not_exists, ← ev_not, not_le]

theorem tiny_iff :
    Tiny x ↔ ∀ m : ℕ, Ev (N ^ m * |x| < 1) := by
  rw [Tiny, strict_poly_iff]
  simp only [abs_one]

theorem bound_subpow_iff :
    x ≲ₛ y ↔ ∀ m : ℕ, Ev (|x| ≤ N ^ ((m : ℝ) + 1)⁻¹ * |y|) := by
  unfold subpow
  rw [Freq.huge.bound_subpow_iff]
  refine ⟨fun h m => h _ (.const _) (.of_forall (inv_pos.mpr
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) zero_lt_one))), ?_⟩
  intro h ε hε pos
  obtain ⟨a, ha⟩ := std_zero_iff.mp hε
  have ha' : 0 < a := ev_const.mp ((ha.and pos).mono fun h => h.1 ▸ h.2)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt ha'
  filter_upwards [ha, Freq.huge.one_lt, h m] with i ha hN h
  rw [ha]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  exact Real.rpow_le_rpow_of_exponent_le hN.le (by simpa only [one_div] using hm.le)

theorem strict_subpow_iff :
    x ≺ₛ y ↔ ∃ m : ℕ, Ev (N ^ ((m : ℝ) + 1)⁻¹ * |x| < |y|) := by
  rw [Budget.StrictBound, bound_subpow_iff]
  simp only [not_forall, ← ev_not, not_le]

theorem huge_abs (h : 1 ≺ₛ x) : Huge 0 |x| := by
  intro y hy
  obtain ⟨a, ha⟩ := std_zero_iff.mp hy
  fgrow [h, ha]

/-- Any polynomial ratio is beaten by powers of a separated large factor. -/
theorem pow_absorb (hx : 1 ≺ₛ x) (h : A ≲[poly] B) (hB : Ev (B ≠ 0)) :
    ∃ k : ℕ, A ≺ₛ x ^ k * B := by
  have smaller : poly ≤ Budget.poly 0 |x| :=
    (Freq.huge.poly_le_iff_lt (huge_abs hx)).mpr (show 1 ≺ₛ |x| by fgrow [hx])
  obtain ⟨k, hk⟩ := (bound_poly_nat (huge_abs hx)).mp (h.mono smaller)
  simp only [← abs_pow] at hk
  refine ⟨k + 1, ?_⟩
  have nz : Ev (x ^ k ≠ 0) := hx.nz.mono fun h => pow_ne_zero _ h
  simp only [pow_succ]
  fgrow [hx, hk, hB, nz]

/-- Conversely for powers of a separated small factor. -/
theorem pow_damp (hx : x ≺ₛ 1) (h : A ≲[poly] B) (hB : Ev (B ≠ 0)) :
    ∃ k : ℕ, x ^ k * A ≺ₛ B := by
  by_cases hz : Ev (x = 0)
  · exact ⟨1, by simp only [pow_one]; fgrow [hz, hB]⟩
  have hi : 1 ≺ₛ x⁻¹ := by fgrow [hx, hz]
  obtain ⟨k, hk⟩ := pow_absorb hi h hB
  simp only [inv_pow] at hk
  exact ⟨k, by fgrow [hk]⟩

theorem tiny_of_growth (hx : 1 ≺ₛ x) (hA : A ≲[poly] 1)
    (h : ∀ k : ℕ, x ^ k * y ≲ₛ A) : Tiny y := by
  intro h'
  obtain ⟨k, hk⟩ := pow_absorb hx (hA.trans h') (h'.nz (.of_forall one_ne_zero))
  exact hk (h k)

theorem tiny_of_decay (hx : x ≺ₛ 1) (hA : A ≲[poly] 1)
    (h : ∀ k : ℕ, y ≲ₛ x ^ k * A) : Tiny y := by
  intro h'
  obtain ⟨k, hk⟩ := pow_damp hx (hA.trans h') (h'.nz (.of_forall one_ne_zero))
  exact hk (h k)

/-! ## Uniform pointwise negligible differences -/

namespace Fuzz

section

variable {X Y E : Type*} [PseudoMetricSpace E] {f g h : Hy (X → E)}

theorem of_eq (h : Ev (f = g)) : f ≋ g := by
  intro x
  exact .of_zero (h.mono fun h => by change dist (f x) (g x) = 0; rw [h, dist_self])

theorem refl (f : Hy (X → E)) : f ≋ f :=
  of_eq (.of_forall rfl)

theorem symm (h : f ≋ g) : g ≋ f := by
  intro x
  exact (h x).of_eq (.of_forall (dist_comm _ _))

theorem trans (h₁ : f ≋ g) (h₂ : g ≋ h) : f ≋ h := by
  intro x
  have le : Ev (dist (f x) (h x) ≤ dist (f x) (g x) + dist (g x) (h x)) :=
    .of_forall (dist_triangle _ _ _)
  have nn : Ev (0 ≤ dist (f x) (h x)) := .of_forall dist_nonneg
  fgrow [h₁ x, h₂ x, le, nn]

instance : Trans (@Fuzz _ X E _) (@Fuzz _ X E _) (@Fuzz _ X E _) := ⟨trans⟩

theorem comp (h : f ≋ g) (φ : Hy (Y → X)) : f ∘ φ ≋ g ∘ φ :=
  fun x => h (φ x)

end

variable {X E : Type*} [SeminormedAddCommGroup E] {f g h k : Hy (X → E)}

theorem zero_iff : f ≋ 0 ↔ ∀ x : Hy X, Tiny ‖f x‖ := by
  simp only [Fuzz, Pi.zero_apply, dist_zero_right]

theorem norm (h : f ≋ 0) (x : Hy X) : Tiny ‖f x‖ := zero_iff.mp h x

theorem sub_zero_iff : f - g ≋ 0 ↔ f ≋ g := by
  rw [zero_iff]
  simp only [Fuzz, Pi.sub_apply, dist_eq_norm]

theorem norm_sub (h : f ≋ g) (x : Hy X) : Tiny ‖f x - g x‖ :=
  (sub_zero_iff.mpr h).norm x

theorem neg (h : f ≋ g) : -f ≋ -g := by
  intro x
  simpa only [Pi.neg_apply, dist_neg_neg] using h x

theorem add (hf : f ≋ g) (hh : h ≋ k) : f + h ≋ g + k := by
  refine trans (g := g + h) ?_ ?_
  · simpa only [Fuzz, Pi.add_apply, dist_add_right] using hf
  · simpa only [Fuzz, Pi.add_apply, dist_add_left] using hh

theorem sub (hf : f ≋ g) (hh : h ≋ k) : f - h ≋ g - k := by
  simpa only [sub_eq_add_neg] using hf.add hh.neg

end Fuzz

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
