module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Scalars
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Preadditive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Part
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

variable {X Y : P.RAb} {U : P.C}

/-- Not necessarily complete. We extend the balls to nonpositive radii by zero. -/
structure Balls (X : P.RAb) where
  ball : ℝ → X.Part
  ball_nonpos {r : ℝ} : r ≤ 0 → ball r = ⊥
  neg_ball (r) : -ball r = ball r
  add_ball {r s : ℝ} : 0 ≤ r → 0 ≤ s → ball r + ball s ≤ ball (r + s)
  sep : (⨅ r, ⨅ _ : 0 < r, ball r) = ⊥
  exhaust : (⨆ r, ball r) = ⊤

attribute [simp] Balls.neg_ball

def Balls.Complete (B : Balls X) : Prop :=
  ∀ ⦃U⦄ (x : ℕ → X U) (r : ℕ → ℝ), (∀ n, 0 ≤ r n) → Summable r →
    (∀ n, B.ball (r n) (x (n+1) - x n)) →
    ∃ y : X U, ∀ (n : ℕ) (t : ℝ), (∑' k, r (n+k)) < t → B.ball t (y - x n)

/-- Complete gauge. -/
structure Gauge (X : P.RAb) extends Balls X where
  complete : toBalls.Complete

def Balls.RightCont (B : Balls X) : Prop :=
  ∀ r, (⨅ s, ⨅ _ : r < s, B.ball s) = B.ball r

/-- Banach structure. -/
structure Banach (𝕜 : Type) [RCLike 𝕜] (X : P.RAb) extends Gauge X where
  rightCont : toBalls.RightCont
  scalar : Scalars 𝕜 X
  scalar_ball (a : 𝕜) (r : ℝ) : ball r ≤ (ball (‖a‖ * r)).preimage (scalar a)

/-- Growth condition. -/
def Gauge.IsLC (B : Gauge X) : Prop :=
  ∀ s > 0, ∀ ε > 0, ∀ᶠ t in atTop, h (B.ball t) (B.ball s) ≤ ENNReal.ofReal (ε*t)

/-- Closure of a part. -/
def Balls.cl (B : Balls X) (s : X.Part) : X.Part := ⨅ r, ⨅ _ : 0 < r, s + B.ball r

def Balls.Cont (B : Balls X) (C : Balls Y) (f : X ⟶ Y) : Prop :=
  ∀ t > 0, Tendsto (fun r => h ((B.ball r).image f) (C.ball t)) (𝓝[>] 0) (𝓝 0)

/-- Real dimension (rank). -/
def Banach.rank (B : Banach 𝕜 X) : ℝ≥0∞ :=
  ⨅ b, ⨅ _ : 0 < b, h (B.ball 1) (B.ball (Real.exp (-b))) / ENNReal.ofReal b

/-- Locally compact groups. -/
def LC : ObjectProperty P.RAb := fun X => ∃ B : Gauge X, B.IsLC

/-- Finite entropy. -/
def LCFinite : ObjectProperty P.RAb := fun X => X.entropy ≠ ⊤

/-- Discrete groups (using positivity criterion). -/
def LCDiscrete : ObjectProperty P.RAb := fun X =>
  LC X ∧ ∀ ⦃U⦄ (x : X U), (⊥ : X.Part).cost x ≠ ⊤

/-- Compact groups (using padding criterion for finite total log volume). -/
def LCCompact : ObjectProperty P.RAb := fun X =>
  ∃ B : Gauge X, B.IsLC ∧ h ⊤ (B.ball 1) ≠ ⊤

def FiniteBan : ObjectProperty P.RAb := fun X => LC X ∧ Nonempty (Banach ℝ X)

def LC.gauge (hX : LC X) : Gauge X := Exists.choose hX
theorem LC.isLC (hX : LC X) : hX.gauge.IsLC := Exists.choose_spec hX
theorem Gauge.IsLC.lc {B : Gauge X} (hB : B.IsLC) : LC X := ⟨_, hB⟩

theorem LCDiscrete.lc (hX : LCDiscrete X) : LC X := hX.1
theorem LCCompact.lc (hX : LCCompact X) : LC X := by
  obtain ⟨_, h, _⟩ := hX; exact h.lc
theorem FiniteBan.lc (hX : FiniteBan X) : LC X := hX.1

def FiniteBan.banach (hX : FiniteBan X) : Banach ℝ X := hX.2.some

open Classical in
/-- Real dimension if finite Banach. -/
def dim (X : P.RAb) : ℝ :=
  if hX : FiniteBan X then hX.banach.rank.toReal else 0

/-- Integral form. The compact quotient requirement implies closed image,
since it expresses the image as kernel of a morphism of LC groups. -/
structure IsForm (f : X ⟶ Y) : Prop where
  src : LCDiscrete X
  tgt : FiniteBan Y
  kernel' (s : KernelFork f) : IsLimit s → LCFinite s.pt
  cokernel' (s : CokernelCofork f) : IsColimit s → LCCompact s.pt

def IsLatticeMap (f : X ⟶ Y) : Prop := IsForm f ∧ Mono f

theorem IsLatticeMap.isForm {f : X ⟶ Y} (hf : IsLatticeMap f) : IsForm f := hf.1
theorem IsLatticeMap.mono {f : X ⟶ Y} (hf : IsLatticeMap f) : Mono f := hf.2

namespace Balls

variable {s t : ℝ} {x y : X U}

theorem ext {B C : Balls X} (h : ∀ r, B.ball r = C.ball r) : B = C := by
  cases B; cases C; congr; exact funext h

variable (B : Balls X)

@[simp] theorem ball_zero : B.ball 0 = ⊥ := B.ball_nonpos le_rfl

theorem ball_mono : Monotone B.ball := by
  intro s t h
  rcases le_total s 0 with hs | hs
  · rw [B.ball_nonpos hs]; exact bot_le
  refine le_trans ?_ (show B.ball s + B.ball (t-s) ≤ B.ball t by
    simpa using B.add_ball hs (sub_nonneg.mpr h))
  simpa using (add_le_add le_rfl (show (0 : X.Part) ≤ B.ball (t-s) from bot_le) :
    B.ball s + 0 ≤ _)

theorem mono_mem (h : s ≤ t) (hx : B.ball s x) : B.ball t x := B.ball_mono h hx

@[simp] theorem neg_mem_iff : B.ball s (-x) ↔ B.ball s x := by
  change (-B.ball s) x ↔ _
  rw [B.neg_ball]

theorem neg_mem (h : B.ball s x) : B.ball s (-x) := B.neg_mem_iff.mpr h

theorem add_mem (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : B.ball s x) (hy : B.ball t y) :
    B.ball (s+t) (x+y) := B.add_ball hs ht (Part.mem_add hx hy)

theorem sub_mem (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : B.ball s x) (hy : B.ball t y) :
    B.ball (s+t) (x-y) :=
  sub_eq_add_neg x y ▸ B.add_mem hs ht hx (B.neg_mem hy)

theorem eq_zero (h : ∀ t > 0, B.ball t x) : x = 0 := by
  rw [← Part.bot_apply, ← B.sep]; simpa using h

theorem loc (x : X U) : Loc (fun f => ∃ t > 0, B.ball t (X.res f x)) := by
  have : (⨆ t, B.ball t) x := by rw [B.exhaust]; trivial
  refine ((Part.iSup_apply ..).mp this).mono ?_
  rintro V f ⟨t, ht⟩
  exact ⟨max t 1, lt_of_lt_of_le zero_lt_one (le_max_right ..),
    B.mono_mem (le_max_left ..) ht⟩

theorem RightCont.mem {B : Balls X} (hb : B.RightCont)
    (h : ∀ t > s, B.ball t x) : B.ball s x := by
  rw [← hb]; simpa using h

end Balls

theorem Gauge.ext {B C : Gauge X} (h : ∀ r, B.ball r = C.ball r) : B = C := by
  cases B; cases C; congr; exact Balls.ext h

theorem Banach.ext {B C : Banach 𝕜 X} (h : ∀ r, B.ball r = C.ball r)
    (e : ∀ a, B.scalar a = C.scalar a) : B = C := by
  cases B; cases C; congr
  · exact Gauge.ext h
  · exact Scalars.ext e

namespace Banach

variable (B : Banach 𝕜 X) {s : ℝ} {x : X U}

theorem scalar_mem (a : 𝕜) (hx : B.ball s x) : B.ball (‖a‖ * s) (B.scalar a x) :=
  B.scalar_ball a s hx

theorem image_ball_scalar (a : 𝕜) (s : ℝ) :
    (B.ball s).image (B.scalar a) = B.ball (‖a‖ * s) := by
  apply le_antisymm
  · exact Part.image_le_iff_le_preimage.mpr (B.scalar_ball ..)
  by_cases ha : a = 0
  · simp [ha]
  intro U x hx
  have e : B.scalar a (B.scalar a⁻¹ x) = x := by
    rw [← RAb.comp_apply, ← B.scalar.mul, mul_inv_cancel₀ ha]; simp
  rw [← e]
  apply Part.mem_image
  simpa [inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr ha)] using B.scalar_mem a⁻¹ hx

def real : Banach ℝ X where
  toGauge := B.toGauge
  rightCont := B.rightCont
  scalar := B.scalar.restrict (algebraMap ℝ 𝕜)
  scalar_ball a r := by simpa using B.scalar_ball (a : 𝕜) r

@[simp] theorem real_ball (r : ℝ) : B.real.ball r = B.ball r := rfl
@[simp] theorem real_scalar (a : ℝ) : B.real.scalar a = B.scalar a := rfl
@[simp] theorem real_rank : B.real.rank = B.rank := rfl

@[simp] theorem real_self (B : Banach ℝ X) : B.real = B := rfl

end Banach
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
