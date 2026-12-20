module
public import OAI.NumberTheory.EllipticRank.Oscillator.Track.Peal
public import OAI.NumberTheory.EllipticRank.Oscillator.Wind.Music

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Track

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

open Drift

private theorem stamped {t} (a : t ≤ endTime) (x : Notes) :
    bar (buy t x.val) = t ∧ freq (buy t x.val) = x.val :=
  buy_val a x.prop.1 (by trop [x.prop.2])

variable (j : Marker)

theorem aligned (c : Console E V) {t} (a : t ≤ endTime) (x : Notes) :
    wind (c.stringAt (note E j)) t x.val = c.rise (voice (lead j) (buy t x.val)) := by
  rw [c.wind_bow,voice,loop_lead,(stamped a x).1,(stamped a x).2]

open Classical in
@[internal] private def pinch (p : Pass) : Line :=
  ★[z := buy endTime 0](fun i => if i=j then p else z)

private theorem pinch_local (p) : pinch j p j = p := by standardize; simp
private theorem pinch_away (p q) (i) (ne : i ≠ j) :
    pinch j p i = pinch j q i := by standardize with ne; simp [ne]

private theorem here (x : ℝˢ) : hsingle j x j = x := by standardize; simp
private theorem away (x : ℝˢ) (i) (ne : i ≠ j) : hsingle j x i = 0 := by
  standardize with ne; simp [ne]

private theorem pinch_shift {t} (a : t ≤ endTime) (x z : Notes) (n) :
    timing (pinch j (buy t x.val)) n * dil (-(hsingle j z.val)) =
    timing (pinch j (buy t (x+z).val)) n := by
  rw [timing_val,timing_val,← dil_add, ← neg_add]
  apply congrArg (fun y : MVec => dil (-y))
  apply arr_ext; intro i
  rw [Arr.add_apply,shift_val,shift_val]
  by_cases e : i = j
  · subst i
    rw [pinch_local,pinch_local,here,beat,beat,(stamped a x).1,(stamped a (x+z)).1,
      (stamped a x).2,(stamped a (x+z)).2,(show (x+z).val = x.val+z.val from rfl)]
    ring
  · rw [away _ _ _ e,pinch_away _ _ (buy t (x+z).val) i e]
    ring

namespace Book
variable [Oven V] {c : Console E V} (b : Book c)
include b

private theorem socket (p q) {H : Shape} (h : Briefly H) :
    Echo snipS (c.rise (voice (lead j) p)) (c.rise (voice (lead j) q))
      (c.rise (peal (pinch j p) H)) (c.rise (peal (pinch j q) H)) := by
  simpa only [pinch_local] using (b.peal_echo j h (pinch_away j p q)).symm

local notation "W₁" => wind (c.stringAt (note E j))

/-- Echoing under scalar shift. Slide the dilation through a doubled system,
with `peal_echo` at both ends. -/
theorem stationary {t u} (m : t ≤ endTime) (n : u ≤ endTime) (x y z : Notes) :
    Echo snipS (W₁ t x.val) (W₁ u y.val) (W₁ t (x+z).val) (W₁ u (y+z).val) := by
  rw [aligned _ _ m,aligned _ _ n,aligned _ _ m,aligned _ _ n]
  have a : Terse z.val := z.prop.1.terse (by trop [z.prop.2])
  have h : Briefly (dil (-hsingle j z.val)) := by brief
  have g := mild (x:=hsingle j z.val) (fun i => by
    by_cases e : i = j
    · subst i; rw [here]; trop [z.prop.2]
    · rw [away _ _ _ e]; trop)
  exact (b.socket j _ _ h).trans <|
    (slide (by brief) (by brief) h (mild_timing _) (mild_timing _) g (by brief) (by brief)
      (pinch_shift j m x z) (pinch_shift j n y z)).trans <|
    (b.socket j _ _ (H:=1) (by brief)).symm

theorem spinning : Spinning (c.stringAt (note E j)) where
  legal := by legal
  finite {t u} m n x y := by
    rw [aligned _ _ m,aligned _ _ n]
    trop [(voice_ok (lead j) (buy t x.val)).mod c (voice_ok (lead j) (buy u y.val))]
  spin m n x y z := by
    have d := (b.stationary j m n x y z).dsq
    rw [AlmostEq,sq_sub_sq] at d
    rtrop
