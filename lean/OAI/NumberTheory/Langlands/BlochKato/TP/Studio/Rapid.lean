module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Smooth one-dimensional functions with decay
The weight argument is **logarithmic**: `rapidSize w j f` measures jets through order
`j` inclusive against weight `exp (w x)`. Use `cone a` for the two-sided weight at rate
`a`, and `fun x => a*x` for one-sided weights.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

def cone (a x : ℝ) : ℝ := a * |x|

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure JetBound (w : ℝ → ℝ) (j : ℕ) (f : ℝ → E) (C : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  est : ∀ {k}, k ≤ j → ∀ x, exp (w x) * ‖iteratedDeriv k f x‖ ≤ C

/-- Smooth with decay against weight exp(w). -/
def Rapid (w : ℝ → ℝ) (f : ℝ → E) : Prop := ∀ j, ∃ C, JetBound w j f C

def rapidSize (w : ℝ → ℝ) (j : ℕ) (f : ℝ → E) : ℝ := sInf { C | JetBound w j f C }

variable {w v : ℝ → ℝ} {j k : ℕ} {f g : ℝ → E} {C D : ℝ}

theorem nat_le_inf (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ ⊤ from le_top)

namespace JetBound

theorem atom (hf : JetBound w j f C) (x : ℝ) : exp (w x) * ‖f x‖ ≤ C := by
  simpa using hf.est (Nat.zero_le _) x

theorem nonneg (hf : JetBound w j f C) : 0 ≤ C :=
  le_trans (by positivity) (hf.atom 0)

theorem deriv_le (hf : JetBound w j f C) (h : k ≤ j) (x : ℝ) :
    ‖iteratedDeriv k f x‖ ≤ exp (-w x) * C := by
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hf.est h x

theorem le (hf : JetBound w j f C) (x : ℝ) : ‖f x‖ ≤ exp (-w x) * C := by
  simpa using hf.deriv_le (Nat.zero_le _) x

theorem size_le (hf : JetBound w j f C) : rapidSize w j f ≤ C :=
  csInf_le (show BddBelow {C | JetBound w j f C} from ⟨_, fun _ hb => JetBound.nonneg hb⟩) hf

theorem weaken (hf : JetBound w j f C) (h : C ≤ D) : JetBound w j f D :=
  ⟨hf.smooth, fun hj x => (hf.est hj x).trans h⟩

theorem lower (hf : JetBound w j f C) (h : k ≤ j) : JetBound w k f C :=
  ⟨hf.smooth, fun hj => hf.est (hj.trans h)⟩

theorem relax (hf : JetBound w j f C) (h : v ≤ w) : JetBound v j f C := by
  refine ⟨hf.smooth, fun hj x => le_trans ?_ (hf.est hj x)⟩
  gcongr
  exact h x

theorem zero : JetBound w j (0 : ℝ → E) 0 :=
  ⟨contDiff_const, by simp⟩

theorem neg (hf : JetBound w j f C) : JetBound w j (-f) C :=
  ⟨hf.smooth.neg, fun hj x => by rw [iteratedDeriv_neg, norm_neg]; exact hf.est hj x⟩

theorem finiteAt (hf : JetBound w j f C) {x : ℝ} : ContDiffAt ℝ (k : WithTop ℕ∞) f x :=
  (hf.smooth.of_le (nat_le_inf k)).contDiffAt

theorem add (hf : JetBound w j f C) (hg : JetBound w j g D) :
    JetBound w j (f + g) (C + D) := by
  refine ⟨hf.smooth.add hg.smooth, fun hj x => ?_⟩
  rw [iteratedDeriv_add hf.finiteAt hg.finiteAt]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le ..) (Real.exp_pos _).le)
  rw [mul_add]
  exact add_le_add (hf.est hj x) (hg.est hj x)

theorem sub (hf : JetBound w j f C) (hg : JetBound w j g D) :
    JetBound w j (f - g) (C + D) := by rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem smul (hf : JetBound w j f C) (r : ℝ) : JetBound w j (r • f) (|r| * C) := by
  refine ⟨hf.smooth.const_smul r, fun hj x => ?_⟩
  rw [iteratedDeriv_const_smul_field, norm_smul, Real.norm_eq_abs, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf.est hj x) (abs_nonneg _)

theorem reflect (hf : JetBound w j f C) (h : ∀ x, v x = w (-x)) :
    JetBound v j (fun x => f (-x)) C := by
  refine ⟨hf.smooth.comp contDiff_id.neg, fun hj x => ?_⟩
  rw [iteratedDeriv_comp_neg, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul, h]
  exact hf.est hj (-x)

/-- Change weight where jet is nonzero. -/
theorem reweight (hf : JetBound w j f C) (b : ℝ)
    (h : ∀ {k}, k ≤ j → ∀ x, iteratedDeriv k f x ≠ 0 → v x ≤ b + w x) :
    JetBound v j f (exp b * C) := by
  refine ⟨hf.smooth, fun {k} hk x => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (hf.est hk x) (Real.exp_pos b).le)
  by_cases hx : iteratedDeriv k f x = 0
  · simp [hx]
  rw [← mul_assoc, ← Real.exp_add]
  gcongr
  exact h hk x hx

theorem translateExact (hf : JetBound w j f C) (t : ℝ) :
    JetBound (fun x => w (x - t)) j (fun x => f (x - t)) C := by
  refine ⟨hf.smooth.comp (contDiff_id.sub contDiff_const), fun hk x => ?_⟩
  rw [iteratedDeriv_comp_sub_const]
  exact hf.est hk _

theorem translate {a : ℝ} (hf : JetBound (cone a) j f C) (ha : 0 ≤ a) (t : ℝ) :
    JetBound (cone a) j (fun x => f (x - t)) (exp (cone a t) * C) := by
  refine (hf.translateExact t).reweight _ fun _ x _ => ?_
  unfold cone
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by simpa using abs_add_le t (x-t)) ha

end JetBound

namespace Rapid

theorem smooth (hf : Rapid w f) : ContDiff ℝ ∞ f := (hf 0).choose_spec.smooth

theorem bound (hf : Rapid w f) (j : ℕ) : JetBound w j f (rapidSize w j f) :=
  ⟨hf.smooth, fun hk x =>
    le_csInf (show Set.Nonempty {C | JetBound w j f C} from hf j)
      (fun _ hb => JetBound.est hb hk x)⟩

theorem nonneg (hf : Rapid w f) (j : ℕ) : 0 ≤ rapidSize w j f :=
  (hf.bound j).nonneg

theorem size_mono (hf : Rapid w f) (h : j ≤ k) : rapidSize w j f ≤ rapidSize w k f :=
  ((hf.bound k).lower h).size_le

theorem zero : Rapid w (0 : ℝ → E) := fun _ => ⟨_, JetBound.zero⟩

theorem neg (hf : Rapid w f) : Rapid w (-f) :=
  fun j => ⟨_, (hf.bound j).neg⟩

theorem smul (hf : Rapid w f) (r : ℝ) : Rapid w (r • f) :=
  fun j => ⟨_, (hf.bound j).smul r⟩

theorem add (hf : Rapid w f) (hg : Rapid w g) : Rapid w (f + g) :=
  fun j => ⟨_, (hf.bound j).add (hg.bound j)⟩

theorem sub (hf : Rapid w f) (hg : Rapid w g) : Rapid w (f - g) :=
  fun j => ⟨_, (hf.bound j).sub (hg.bound j)⟩

theorem relax (hf : Rapid w f) (h : v ≤ w) : Rapid v f :=
  fun j => ⟨_, (hf.bound j).relax h⟩

end Rapid

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
