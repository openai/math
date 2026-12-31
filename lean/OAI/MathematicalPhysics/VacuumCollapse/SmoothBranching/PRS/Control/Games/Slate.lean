module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.GlobalK.Game

/-!
# Finite histories along a laser path

PRS WKB iteration and synchronization seam. See also
`Stab.Laser.GlobalK.Game`, in particular `Sheet.Laws`.

`Slate` is the nonlinear history interface, indexed by the two gains
of the sibling sites. `Law` specifies how to mix histories as the gains
vary. `Productive` specifies sequences of histories, the input to
saturation. An important feature is synchronization of a family of such
sequences at its two tips, which may themselves be *prescribed* sequences
(e.g. coming from other designs on one sibling).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Games

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra Stab.Laser Stab.Laser.GlobalK
open scoped FastInstances

/-- Diamond size range; `L` is fixed throughout the iteration. -/
def Range (L T : ℝ) : Prop := 8 * L ≤ T ∧ T < 15 * L

/-- Strict shrinking. -/
structure Tighten (L T U : ℝ) : Prop where
  large : Range L T
  small : Range L U
  lt : U < T

theorem Tighten.trans {L T U V : ℝ} (h : Tighten L T U) (i : Tighten L U V) :
    Tighten L T V :=
  ⟨h.large, i.small, i.lt.trans h.lt⟩

theorem Tighten.left {L T U : ℝ} (h : Tighten L T U) : Tighten L T ((T+U)/2) :=
  ⟨h.large, ⟨by linarith only [h.lt, h.small.1], by linarith only [h.lt, h.large.2]⟩,
    by linarith only [h.lt]⟩

theorem Tighten.right {L T U : ℝ} (h : Tighten L T U) : Tighten L ((T+U)/2) U :=
  ⟨h.left.small, h.small, by linarith only [h.lt]⟩

abbrev Gain := Bool → ℝ

def Gain.tip (b : Bool) : Gain := Pi.single b 1

theorem Gain.tip_ne_zero (b : Bool) : tip b ≠ 0 := by
  intro h
  simpa [tip] using congrFun h b

theorem Gain.tip_injective : Function.Injective tip := by
  intro b c h
  by_contra e
  simpa [tip, Pi.single_apply, e] using congrFun h b

def axes : Bool ≃ Grid.CI Gain :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card])

/-- We use the `Grid` interpolation theory unmodified by composing with
a fixed change-of-basis. -/
def frame : Gain ≃L[ℝ] Gain :=
  (Grid.coords Gain).trans
    (LinearEquiv.funCongrLeft ℝ ℝ axes).toContinuousLinearEquiv

theorem frame_has_tip (g : Grid Gain) (b : Bool) :
    ∃ i, frame (g.node i) = Gain.tip b := by
  refine ⟨⟨{axes b}, Taylor.mem_through.mpr (by simpa using (Nat.succ_le_of_lt g.pos))⟩, ?_⟩
  funext c
  change Grid.coords Gain ((Grid.coords Gain).symm (Taylor.node {axes b})) (axes c) =
    (Pi.single b 1 : Gain) c
  rw [ContinuousLinearEquiv.apply_symm_apply, Pi.single_apply]
  simp [Taylor.node, Multiset.count_singleton, eq_comm]

theorem limited_const (d : Gain) : Limited (d : Hy Gain) := Bound.const _

theorem limited_map (L : Gain →L[ℝ] Gain) {p : Hy Gain} (hp : Limited p) :
    Limited (L p : Hy Gain) :=
  (Bound.of_le (Ev.of_forall (norm_nonneg _)) (Ev.of_forall (L.le_opNorm p))).trans
    (Bound.const_mul _ hp)

theorem limited_frame {p : Hy Gain} (hp : Limited p) : Limited (frame p : Hy Gain) :=
  limited_map frame.toContinuousLinearMap hp

theorem limited_frame_symm {p : Hy Gain} (hp : Limited p) :
    Limited (frame.symm p : Hy Gain) :=
  limited_map frame.symm.toContinuousLinearMap hp

structure Slate (R : Type) where
  /-- Nonlinear quality at diamond size, row (≥ 2), stage, gains and raw
  history, at the entrance to the stage. -/
  Good : ℝ → ℕ → Stage → Hy Gain → Hist R → Prop
  /-- Increment estimate, also for row one. -/
  Shift : ℝ → ℕ → Hist R → Prop

structure Trial (R A : Type) where
  /-- Linear quality at size, row (≥ 4), stage, nonlinear history and
  active history. -/
  Good : ℝ → ℕ → Stage → Hist R → Hist A → Prop

/-- Internal sequence-maker. -/
abbrev Maker (R : Type) := ℝ → ℕ → Gain → ℝ → R

namespace Slate

variable {R : Type} [AddCommGroup R] [Module ℝ R] (S : Slate R)

structure Law (L : ℝ) : Prop where
  origin {T n} : Range L T → 2 ≤ n → S.Good T n .a 0 0
  restrict {T U n s} {d : Hy Gain} {x : Hist R} :
    Tighten L T U → 2 ≤ n → Limited d → S.Good T n s d x → S.Good U n s d x
  zero {T n} : Range L T → 1 ≤ n → S.Shift T n 0
  add {T n} {x y : Hist R} :
    Range L T → 1 ≤ n → S.Shift T n x → S.Shift T n y → S.Shift T n (x+y)
  shrink {T U n} {x : Hist R} :
    Tighten L T U → 1 ≤ n → S.Shift T n x → S.Shift U n x
  /-- If x is an interpolated family at row n (at n = 1 take zero), y is
  represented on a finer grid, and y behaves correctly at the nodes of
  that grid, then y behaves correctly everywhere. Gains are read via
  `frame` so as to have nodes at the tips. -/
  mix {T n} {g G : Grid Gain} {x y : HistFam Gain R} :
    Range L T → 1 ≤ n → g.Next (n+1) G →
    Ev (g.Reps x) →
    (n = 1 → Ev (x = 0)) →
    (2 ≤ n → ∀ p : Hy Gain, Limited p → S.Good T n .a (frame p) (x p)) →
    Ev (G.Reps y) →
    (∀ j, S.Good T (n+1) .a (frame (G.node j)) (y (G.node j))) →
    (∀ j, S.Shift T n (y (G.node j) - x (G.node j))) →
    ∀ p : Hy Gain, Limited p →
      S.Good T (n+1) .a (frame p) (y p) ∧ S.Shift T n (y p - x p)

/-- Sequence at a fixed size. At row n we have quality to enter that row;
consecutive differences are controlled at the lower order. -/
structure Track (T : ℝ) (d : Hy Gain) (x : ℕ → Hist R) : Prop where
  one : ∀ [UIdx], x 1 = 0
  good (n) : 2 ≤ n → S.Good T n .a d (x n)
  shift (n) : 1 ≤ n → S.Shift T n (x (n+1) - x n)

/-- Family of tracks with the two prescribed tips. -/
structure Span (U : ℝ) (tips : Bool → ℕ → Hist R) (z : ℕ → HistFam Gain R) : Prop where
  track (d : Hy Gain) : Limited d → S.Track U d (fun n => z n d)
  tip (n) : 1 ≤ n → ∀ b [UIdx], z n (Gain.tip b) = tips b n
  origin (n) : 1 ≤ n → ∀ [UIdx], z n 0 = 0
  reps (n) : 1 ≤ n → ∃ g : Grid Gain, Ev (g.Reps fun p => z n (frame p))

structure Productive (L : ℝ) (M : Hy (Maker R)) : Prop where
  restrict {T U} {d : Hy Gain} {x : ℕ → Hist R} :
    Tighten L T U → Limited d → S.Track T d x → S.Track U d x
  track (T) (d : Hy Gain) : Range L T → Limited d → S.Track T d (fun n => M T n d)
  span {T U} {tips : Bool → ℕ → Hist R} :
    Tighten L T U → (∀ b, S.Track T (Gain.tip b) (tips b)) →
    ∃ z : ℕ → HistFam Gain R, S.Span U tips z

theorem Law.track_restrict {L T U : ℝ} {S : Slate R} {d : Hy Gain} {x : ℕ → Hist R}
    (l : S.Law L) (tu : Tighten L T U) (hd : Limited d) (h : S.Track T d x) :
    S.Track U d x where
  one := h.one
  good n hn := l.restrict tu hn hd (h.good n hn)
  shift n hn := l.shrink tu hn (h.shift n hn)

end Slate

/-- A finite-order linear response provided the background has enough
nonlinear accuracy (we allow ourselves one extra order). -/
def Trial.Achievable {R A : Type} (r : Trial R A) (L : ℝ) (S : Slate R) (d : Hy Gain) : Prop :=
  ∀ {n T U} {bg : Hist R}, 4 ≤ n → Tighten L T U → S.Good T (n+1) .a d bg →
    ∃ x : Hist A, r.Good U n .a bg x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Games
