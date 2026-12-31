module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Ferry.Weir
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BrLaw

/-!
# Local slab estimate
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple
open ArithmeticIntersections Arith ArithmeticIntersections.Toric
open scoped Ac

variable {B : Base} [Venue B]
variable {X Y Z : B.R.Bundle}

open FundamentalCurve.Toric
variable {H : Axes B.R} {D : BrPkt H} {w : ℝ}


/-- Horizontal canal (untwisted). -/
def lag (H : Axes B.R) (w : ℝ) : Canal (H w).E :=
  ⟨fun P d => (H w).pkt P (d*w)⟩

def sounding (B : Base) (p : Nat.Primes) (T : ℝ) : Span B :=
  ⟨p,-T,0⟩

lemma sounding_time {B : Base} (p : Nat.Primes) {T} (h : 0 ≤ T) :
    (sounding B p T).time = T := by
  simp [Span.time,sounding,width,h]

def θ : ℝ := 0.001
def pocket : ℝ := 1 / 10^8
def buoy : ℝ := 0.00100005

lemma θ_one : θ ≤ 1 := by norm_num [θ]
lemma θ_pos : 0 < θ := by norm_num [θ]

def crest : ℝ := θ+3*τ
lemma crest_pos : 0 < crest := add_pos θ_pos (mul_pos (by norm_num) t_pos)

variable {s : Span B} {a : Canal X}

namespace Ferry
variable {A : s.cuts (X.tensor (H w).E)}
    (h : Ferry s a (lag H w) A) (g : BrLaw (B:=B) H D) (pos : 0 < w)
local notation "Y" => HB.E (H w)
local notation "b" => lag H w

include h g pos

lemma square :
    h.To (bank s a b θ) (s.sp ((Y).tensor Y) (D w w 1 (crest*w))) := by
  apply h.fleet _ h.right.toLaw θ_one

  intro r
  apply s.mono
  apply g.rectangle _ _ _ (mul_nonneg (show 0 ≤ r.d+3*τ by linarith [r.nd,t_pos]) pos.le)
    (mul_nonneg r.nh pos.le)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by unfold crest; linarith [r.sum]) pos.le

lemma slab (endpt : s.b = 0) (start : s.a ≤ 0) :
    gap (bank s a b θ ⊓ s.sp (X.tensor Y) (.tensor ⊤ ((b).row 1 pocket)))
      (s.sp (X.tensor Y) (.tensor (a.row 1 buoy) ⊤))
      ≤ 72*τ*(s.time*(X.rank*(Y).rank)) := by
  have n : 0 ≤ pocket := by norm_num [pocket]
  have ub : crest+pocket < 1 := by norm_num [crest,pocket,θ,τ]
  have low : 0 ≤ crest+pocket := add_nonneg crest_pos.le n
  have raise : crest+pocket+3*τ ≤ buoy := by norm_num [crest,pocket,θ,τ,buoy]
  apply h.test (h.square g pos) (h.toRest (h.right.rat ..))
    ((h.frTile 1 low ub.le (Y).rational_top).weaken le_rfl
      (s.mono _ (Sb.tensor_mono (h.left.mono _ raise) le_rfl)))
  have i := g.slab w w s.r (-s.a) (neg_nonneg.mpr start) (mul_pos crest_pos pos).le
    (mul_nonneg n pos.le)
    (by rw [← add_mul]; exact mul_lt_of_lt_one_left pos ub)
  dsimp only [Toric.sp] at i
  rw [neg_neg,←add_mul] at i
  rcases s with ⟨_,_,b0⟩
  change b0 = 0 at endpt
  subst b0
  exact i

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Ferry
