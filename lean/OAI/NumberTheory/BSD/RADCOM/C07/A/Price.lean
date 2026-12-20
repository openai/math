module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Cell

/-!
# Price: numerical cone thresholds and slopes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones

def harm (A c : ℝ) : ℝ := A * c / (A + c)

/-- Harmonic cap, physical units (vertical width input `a` unscaled). -/
def cap (a c t : ℝ) : ℝ := harm (Real.exp t * a) c

theorem harm_pos {A c : ℝ} (hA : 0 < A) (hc : 0 < c) : 0 < harm A c := by
  unfold harm
  positivity

theorem harm_comm (A c : ℝ) : harm A c = harm c A := by
  rw [harm, add_comm, mul_comm, harm]

theorem harm_lt_left {A c : ℝ} (hA : 0 < A) (hc : 0 < c) : harm A c < A :=
  (div_lt_iff₀ (add_pos hA hc)).mpr
    (mul_lt_mul_of_pos_left (lt_add_of_pos_left _ hA) hA)

theorem harm_lt_right {A c : ℝ} (hA : 0 < A) (hc : 0 < c) : harm A c < c := by
  rw [harm_comm]
  exact harm_lt_left hc hA

theorem cap_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (t : ℝ) : 0 < cap a c t :=
  harm_pos (mul_pos (Real.exp_pos t) ha) hc

theorem continuous_cap {a c : ℝ} (ha : 0 < a) (hc : 0 < c) : Continuous (cap a c) := by
  unfold cap harm
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro t; dsimp; positivity

@[ext] structure Price where
  level : ℝ → ℝ
  slope : ℝ → ℝ

namespace Price

def surplus (P : Price) (x : ℝ × ℝ) : ℝ :=
  P.level x.1 - P.slope x.1 * x.2

def q (P : Price) (x : ℝ × ℝ) : ℝ :=
  max (P.surplus x) 0

/-- Single-pair density fraction. -/
def frac (P : Price) (a c : ℝ) (x : ℝ × ℝ) : ℝ :=
  min 1 (P.q x / cap a c x.1)

def sub (P : Price) (f : ℝ → ℝ) : Price :=
  { P with level := fun t => P.level t - f t }

structure Valid (P : Price) (I : Band) : Prop where
  level : Continuous P.level
  slope : Continuous P.slope
  le : ∀ t ∈ I.cc, Real.exp t ≤ P.slope t

variable {P : Price} {f : ℝ → ℝ} {x : ℝ × ℝ} {I J : Band} {a c : ℝ}

theorem q_nonneg : 0 ≤ P.q x := le_max_right _ _

@[simp] theorem level_sub (t : ℝ) : (P.sub f).level t = P.level t - f t := rfl
@[simp] theorem slope_sub : (P.sub f).slope = P.slope := rfl
@[simp] theorem surplus_sub : (P.sub f).surplus x = P.surplus x - f x.1 := by
  rw [surplus, level_sub, slope_sub, surplus]; ring

theorem frac_nonneg (ha : 0 < a) (hc : 0 < c) : 0 ≤ P.frac a c x :=
  le_min zero_le_one (div_nonneg q_nonneg (cap_pos ha hc _).le)

theorem frac_le_one : P.frac a c x ≤ 1 := min_le_left _ _

namespace Valid

variable (h : P.Valid I)
include h

theorem mono (hj : J ≤ I) : P.Valid J :=
  ⟨h.level, h.slope, fun t ht => h.le t (Band.cc_mono hj ht)⟩

theorem sub (hf : Continuous f) : (P.sub f).Valid I :=
  ⟨h.level.sub hf, h.slope, h.le⟩

theorem surplus : Continuous P.surplus :=
  (h.level.comp continuous_fst).sub ((h.slope.comp continuous_fst).mul continuous_snd)

theorem q : Continuous P.q :=
  h.surplus.max continuous_const

theorem frac (ha : 0 < a) (hc : 0 < c) : Continuous (P.frac a c) :=
  continuous_const.min <| h.q.div ((continuous_cap ha hc).comp continuous_fst)
    (fun _ => (cap_pos ha hc _).ne')

theorem anti {t : ℝ} (ht : t ∈ I.cc) : Antitone fun u => P.surplus (t,u) :=
  fun _ _ le => sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_left le ((Real.exp_pos t).le.trans (h.le t ht)))

end Valid
end Price

end OAI.NumberTheory.BSD.RADCOM.Cones
