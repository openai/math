module
public import OAI.NumberTheory.EllipticRank.Low.FilmSize
public import OAI.NumberTheory.RankCircuits.HX.BarDepth

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

attribute [local instance] topSmall

variable {r : Reel} {h : Hall r} {a b c : r.sig.Wire}
open Obj Cable

variable {t : Tune r.G r.L}

section
variable {G L : Scale}

namespace Tune

variable (t : Tune G L)

/-- Time lift to High. Not required jointly legal. -/
def climb (_t : Tune G L) (x : L.R) : G.R := G.res x

theorem climb_add (x y) : t.climb (x+y) = t.climb x + t.climb y :=
  Scale.res_add (x := x.val) (y := y.val) (by rtrop [t.le]) (by rtrop [t.le])

theorem climb_pos {x} (h : 0 ≤ x) : 0 ≤ t.climb x := by unfold climb; rtrop [t.le]
theorem climb_nonpos {x} (h : x ≤ 0) : t.climb x ≤ 0 := by unfold climb; rtrop [t.le]

theorem climb_fix (x) : t.Fix (t.climb x) x := by unfold climb Fix; rtrop [t.le]

theorem legal_lift_fix {P : Probe} {x : P → L.R} (hx : Legal x) :
    ∃ X : P → G.R, Legal X ∧ ∀ i, t.Fix (X i) (x i) := by
  obtain ⟨f,h,rfl⟩ := hx.liftRes
  exact ⟨fun i => G.res (f i),Scale.legal_res_of_mod (by legal) (fun i => by rtrop [h i,t.le]),fun i => t.fix_res (h i)⟩

variable {t}

theorem Span.pinch {A B} (h : t.Span A 0) (p : 0 ≤ B) (q : B ≤ A) : t.Span B 0 := by
  have b := (h.fits.of_le p q).span
  rwa [le_antisymm (b.le h q) (t.zero.le b p)] at b

end Tune
end

variable [h.B.Rolls]

class Steady (h : Hall r) (t : Tune r.G r.L) [h.B.Rolls] : Prop where
  free (a : r.sig.Wire) : ∃ D M, (h.box a).Free D M ∧ t.Fits M ∧ 0 ≤ M

variable [Steady h t]

/-- Roll inclusions at nearby times. -/
theorem roll_near (U : (h.box a).Sub) {X Y x} (e : t.Fix X x) (k : t.Fix Y x) :
    U.roll X ⊆[t.zoom ⊤] U.roll Y := by
  let d := max (max Y 0 - max X 0) 0
  have dp : 0 ≤ d := le_max_right _ _
  have d0 : t.Fix d 0 := by simpa using
    ((k.max t.fix0).sub (e.max t.fix0)).max t.fix0
  have step : (U.roll X).roll d ≤ U.roll Y := by
    have w : U.roll X = U.roll (max X 0) := by
      rcases le_total X 0 with g|g
      · simp [max_eq_right g,U.roll_nonpos g]
      · rw [max_eq_left g]
    rw [w,Sub.roll_roll _ (le_max_right ..) dp]
    have : max Y 0 - max X 0 ≤ d := le_max_left _ _
    exact U.roll_anti (by linarith [le_max_left Y 0])

  obtain ⟨D,M,u,m,p⟩ := Steady.free (h := h) (t := t) a
  refine LeAt.trans ?_ (LeAt.of_le step)
  rw [Sub.leAt_iff_vanish, Sub.leak, inf_eq_right.mpr (Sub.roll_le_self ..)]
  have e0 : t.Span (d * M) 0 := by simpa using d0.times m.span
  have b : t.Span ((U.roll X).depth d) 0 := by
    apply e0.pinch (Sub.depth_nonneg ..)
    refine (Sub.depth_mono le_top _).trans ?_
    rw [Sub.depth_top,u.depth, max_eq_left dp]
    exact mul_le_mul_of_nonneg_right (min_le_left ..) p
  exact (b.vanish ⊤).mpr (vanish_top.mpr rfl)

theorem back_near (U : (h.box a).Sub) {X Y x} (e : t.Fix X x) (k : t.Fix Y x) :
    U.back X ⊆[t.zoom ⊤] U.back Y :=
  Sub.roll_leAt.mp ((roll_near (U.back X) k e).trans (Sub.roll_leAt.mpr (LeAt.refl _)))
