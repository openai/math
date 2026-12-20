module
public import OAI.NumberTheory.EllipticRank.Bisq.Fife.Sound
public import OAI.NumberTheory.RankCircuits.Tunnel.DeckMass
public import OAI.NumberTheory.RankCircuits.Flags.Hinge
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}
open Igneous.Radio Ramp
open scoped Rack

theorem size (z : Archive) : z.Z.unit = z.rawDeck.dim :=
  z.main.volumeUnit_X_eq_dim z.main_slots

theorem live (z : Archive) : 0 < z.rawDeck.dim := by
  rw [← size]
  exact z.Z.pos

abbrev Signal (z : Archive) := Ear z.E → z.rawDeck.Flag

namespace Signal

variable (x y u v : Signal z)

def rate := (ravg fun i => (x i).d (y i) ^ 2) / z.rawDeck.dim

def profile (a) := (ravg fun i => (x i).tail (y i) a ^ 2) / z.rawDeck.dim

def silent (z : Archive) : Signal z := fun _ => 0

@[legal] theorem legal_silent : Legal (silent z) := by unfold silent; legal

theorem rr (lx : Legal x := by legal) (ly : Legal y := by legal) :
    0 ≤ rate x y := by
  apply div_nonneg _ (live _).le
  focus_sum; exact fun _ => sq_nonneg _

private theorem young {x y a b : z.main.G.R} (p) (h : |x - y| ≤ a + b) :
    0 ≤ (x^2+y^2) * (p*p) + (x^2-y^2)*p + (a^2+b^2) := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  linarith only [hh,sq_nonneg (p*(x+y)+(x-y)),sq_nonneg (p*(x-y)), sq_nonneg (a-b)]

theorem change (a) (lx : Legal x := by legal) (ly : Legal y := by legal)
    (lu : Legal u := by legal) (lv : Legal v := by legal) :
    (profile x y a - profile u v a)^2 ≤
      4 * (profile x y a + profile u v a) * (rate x u + rate y v) := by
  apply sub_nonpos.mp
  apply discrim_le_zero
  intro p
  have d := live z
  unfold profile rate
  simp only [← add_div, ← sub_div, div_mul_eq_mul_div]
  apply div_nonneg _ d.le
  focus_sum
  exact fun i => young (z := z) p (Arena.Pt.abs_tail_sub ..)

def amp : Signal z := fun i => (x i).scale alpha

@[legal] theorem legal_amp : Legal (@amp z) := by unfold amp; legal

theorem rate_amp (lx : Legal x := by legal) (ly : Legal y := by legal) :
    rate (amp x) (amp y) = z.main.G.res' alpha (by trop) ^ 2 * rate x y := by
  rw [rate,rate,← mul_div_assoc]
  congr 1
  focus_sum; intro i
  unfold amp
  stage (x i) (y i)
  intros; rw [max_eq_left tone.le]; ring

theorem profile_amp (a : ℝˢ) (m : z.main.G.Mod a)
    (lx : Legal x := by legal) (ly : Legal y := by legal) :
    profile (amp x) (amp y) (z.main.G.res' (alpha*a) (by trop)) =
      z.main.G.res' alpha (by trop) ^ 2 * profile x y (z.main.G.res' a m) := by
  rw [profile,profile,← mul_div_assoc]
  congr 1
  focus_sum; intro i
  unfold amp
  stage (x i) (y i)
  intros
  rw [max_eq_left tone.le,← mul_pow,mul_max_of_nonneg _ _ tone.le,mul_zero,mul_sub,mul_add]

variable (b : Tooth)

def chopped : Signal z := fun i => (b.chop (x i)).toRaw

@[legal] theorem legal_chopped : Legal (fun x : Signal z => chopped x b) := by
  unfold chopped; legal

theorem rate_chop (lx : Legal x := by legal) (ly : Legal y := by legal) :
    rate (chopped x b) (chopped y b) ≤
      16 * (rate x y + z.main.G.res' δ (by trop) ^ 2) := by
  rw [rate,rate,div_le_iff₀ (live z),mul_assoc,add_mul,div_mul_cancel₀ _ (live z).ne']
  focus_sum +prob
  exact fun i => b.change ..

theorem rate_error (lx : Legal x := by legal) :
    let t := z.main.G.res' (-b.radius) (b.mod' z).neg
    rate (chopped x b) x ≤
      3 * (profile x (silent z) t + profile (silent z) x t + z.main.G.res' δ (by trop) ^ 2) := by
  intro t
  rw [rate, profile,profile,← add_div,div_le_iff₀ (live z),mul_assoc,add_mul,
    div_mul_cancel₀ _ (live z).ne']
  focus_sum +prob
  exact fun i => b.error ..

theorem amp_chop (t : XTR.precision.Tiny (rate x y).val)
    (lx : Legal x := by legal) (ly : Legal y := by legal) :
    topS.Tiny (rate (chopped (amp x) b) (chopped (amp y) b)).val := by
  have h := rate_chop (amp x) (amp y) b
  rw [rate_amp x y] at h
  rtrop [rr (chopped (amp x) b) (chopped (amp y) b)]
