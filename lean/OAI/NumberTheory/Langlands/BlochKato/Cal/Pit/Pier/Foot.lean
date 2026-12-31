module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.Axis
import OAI.NumberTheory.Langlands.BlochKato.Surface.FootAPI

/-!
# Caught on a ray

Footprint formulas, locator and catch.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier

open Analysis.Langlands
open _root_.MeasureTheory TimeGroup Set Pump Surface

variable {μ : Mission} {k : ℕ}

abbrev Ray (μ : Mission) (k) := Sky (μ.C.G k)
abbrev Match (μ : Mission) (k) := Matches (μ.B k)

abbrev leg (i : Ray μ k) (n) := μ.C.leg k n i.z

def pole (j : Bool) (i : Ray μ k) := if j then i.z.2 else i.z.1

def ratio (j : Bool) (s : ℝ) := if j then s else 1

lemma ratio_pos (j) {s} (h : 0 < s) : 0 < ratio j s := by
  unfold ratio; split; exact h; norm_num

lemma ratio_product (j s) : ratio j s * ratio (!j) s = s := by
  cases j <;> simp [ratio]

abbrev route (s : ℝ) (x : Step μ k) := rayFactor s x

lemma route_pos {s} (h : 0 < s) (x : Step μ k) : 0 < route s x :=
  lt_min one_pos (mul_pos h (Age.u_pos x))

abbrev pull (s : ℝ) (f : Step μ k → ℝ) (i : Ray μ k) :=
  (μ.B k).rayPull i.z s 0 0 f

namespace Arc
open scoped Classical

variable (b : Arc μ k)

def Lights (i : Ray μ k) := ∃ n, leg i n ∈ b.zone

def line (i : Ray μ k) := if h : b.Lights i then h.choose else 0
abbrev ray (i : Ray μ k) := leg i (b.line i)

abbrev find (i : Ray μ k) := shoot μ (b.ray i)

def foot (s) (x : Step μ k) := route s x * b.depth (pitch μ x)

lemma short_prime (p) : b.high - b.low < logPrime p := by
  apply b.short.trans_le
  linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num), log_two_le_logPrime p]

def Caught (w : Match μ k) := ∀ ⦃i⦄, w.Live i → b.Lights i

variable {b} {w : Match μ k} {i : Ray μ k}

lemma Lights.in_zone (l : b.Lights i) : b.ray i ∈ b.zone := by
  rw [ray,line,dite_eq_left l]
  exact l.choose_spec

lemma line_eq {n} (m : leg i n ∈ b.zone) : b.line i = n :=
  have l : b.Lights i := ⟨_,m⟩
  phaseLeg_unique _ _ i.z (b.short_prime _) ⟨l.in_zone.1.1.le,l.in_zone.1.2⟩
    ⟨m.1.1.le,m.1.2⟩

lemma ray_eq {n} (m : leg i n ∈ b.zone) : b.ray i = leg i n :=
  congrArg _ (line_eq m)

lemma pull_eq {f : Step μ k → ℝ} (g : ∀ x, x ∉ b.zone → f x = 0)
    (s) : pull s f i = route s (b.ray i) * f (b.ray i) := by
  rw [pull,rayPull,finsum_eq_single _ (b.line i)]
  · simp only [Pi.zero_apply,mul_zero,add_zero,zero_add]; rfl
  · intro m n
    change _ * f (leg i m) = _
    rw [g _ (fun h => n (line_eq h).symm),mul_zero]

namespace Framed
variable (h : b.Framed)
include h


lemma foot_age (l : b.Lights i) (s) :
    w.foot ((μ.B k).rel (b.age s)) i = route w.s (b.ray i) * b.age s (b.ray i) :=
  (μ.B k).foot_rel_leg i.z _ (b.short_prime _) (h.inPitch s)
    ⟨l.in_zone.1.1.le,l.in_zone.1.2⟩

lemma footprint (l : b.Lights i) :
    w.foot b.band.D i = b.foot w.s (b.ray i) := by
  rw [h.D,h.foot_age l,h.full l.in_zone]; rfl

lemma hits (c : b.Caught w) (p : 0 < w.s) : w.Hits b.band b.find where
  pos {i} l := by
    refine LT.lt.trans_eq ?_ (h.foot_age (c l) _).symm
    rw [h.hit (s := {b.find i}) ⟨(c l).in_zone,rfl⟩]
    exact mul_pos (route_pos p _) (b.depth_pos _)
  miss {i} l t n := by
    refine (h.foot_age (c l) _).trans ?_
    rw [h.zero (fun g => n (Eq.symm g.2)), mul_zero]

lemma compact : ((μ.B k).age b.band.D).Compact := by
  rw [h.D, age_rel]
  exact ⟨max (-b.low) b.high, fun z g => h.miss (fun e => g
    ⟨(neg_le.mpr (le_max_left ..)).trans e.1.1.le,e.1.2.trans (le_max_right ..)⟩) _⟩

end Framed
end Arc

namespace Pole

variable (a : Pole μ k)

abbrev find (i : Ray μ k) : a.Cell :=
  (if h : i.p ∈ a.u.s then ⟨i.p,h⟩ else Classical.ofNonempty,
   sector μ (pole a.i i))

abbrev foot (s) := ratio a.i s * a.b

abbrev Shares (w : Match μ k) := w.primes = a.u.s

variable {i : Ray μ k} {w : Match μ k}

lemma foot_axis (v) :
    w.foot ((μ.B k).axis a.i v) i = ratio a.i w.s * (μ.B k).depth i.p v (pole a.i i) := by
  rw [Matches.foot]
  cases a.i <;> simp [foot_horizontal,foot_vertical,pole,ratio]

lemma footprint (p : i.p ∈ a.u.s) : w.foot a.band.D i = a.foot w.s := by
  rw [a.D,a.foot_axis,show (μ.B k).depth i.p a.all = _ from a.depth_all ⟨i.p,p⟩]; rfl

lemma hits (e : a.Shares w) (p : 0 < w.s) : w.Hits a.band a.find where
  pos {i} l := by
    have m : i.p ∈ a.u.s := e ▸ l.1
    refine LT.lt.trans_eq ?_ (a.foot_axis _).symm
    rw [a.depth_single,ite_eq_left (And.intro (by simp [m]) rfl)]
    exact mul_pos (ratio_pos _ p) a.pos
  miss {i} l t n := by
    have m : i.p ∈ a.u.s := e ▸ l.1
    refine (a.foot_axis _).trans ?_
    erw [a.depth_single,ite_eq_right,mul_zero]
    rintro ⟨q,d⟩
    exact n (Prod.ext (Subtype.ext (q.symm.trans (by simp [m]))) d.symm)

lemma compact : ((μ.B k).age a.band.D).Compact := by
  rw [a.D,age_axis]; exact ⟨0,fun _ _ => rfl⟩

end Pole

abbrev Compact (b : Band (μ.B k)) := ((μ.B k).age b.D).Compact

lemma sum_foot {b a : Band (μ.B k)} (h : Compact b) (g : Compact a)
    (w : Match μ k) (i) :
    w.foot (b.D + a.D) i = w.foot b.D i + w.foot a.D i :=
  (μ.B k).foot_add i.z w.s h g


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
