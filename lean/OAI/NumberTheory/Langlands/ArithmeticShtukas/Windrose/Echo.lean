module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Hoop
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Contact
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Sounding at the principal coordinate

The numeric payoff for one pair of calipers. The conclusions endure
further appointments of the Era data (the proof doesn't require a
chosen principal station).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open LatticeModifications Pair Aero Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

/-- Contact volume near each pair of stops (x first). -/
def Droit.board (s : Droit) (b : Spark g) (n : ℕ) (i j : s.blade.Point) : ℝ :=
  s.vol * g.clock.ctRR 0 (speed b)
    ((s.blade.stopco n i : ℝ) • light b + (s.blade.stopco n j : ℝ) • light b) 1

lemma light_twin (b : Spark g) : light b.twin = light b :=
  (Swatch.total b.twin).trans (Swatch.total b).symm

lemma light_turn (b : Spark g) (r) (i) :
    light (b.atTurn r) i = light b i * Real.exp (g.clock.extend r i.1) := by
  unfold light
  simp_rw [Spark.atTurn_colors]
  exact g.clock.polar_shift r (fun j : b.face => b.colors j) 1 i

lemma contact_turn (b : Spark g) (r) (x y : ℝ) :
    g.clock.ctRR r (speed (b.atTurn r))
      (x • light (b.atTurn r) + y • light (b.atTurn r).twin) 1 =
    g.clock.ctRR 0 (speed b) (x • light b + y • light b) 1 := by
  rw [light_twin]
  nth_rw 1 [← zero_add r]
  refine g.clock.ctRR_add_shift 0 r 1 (fun i => g.clock.speed_shift b.center r i) (fun j => ?_)
  simp [light_turn]
  ring

universe t
variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
    {M : Type} [GeneralizedBooleanAlgebra M]
    {Y X : Galaxy g K} {q p : Pole g K}


variable (bank : Bank S) (Ω : M) (s : Droit)
    (wy : Aero.Budget Y) (wx : Aero.Budget X) (b : Spark g) (a : Pilot q p)

abbrev ymain (n) := Shot.main (a.box b).twin n
abbrev xmain (n) := Shot.main (a.box b) n

namespace Meeting

variable (m : Meeting.{t} S M Y X q p)

/-- Payload used for transmission (sensor x first).
Note we don't ask for any budget oracle input on x. -/
structure Echo (n : ℕ) (mx : Caliper s.blade m.front.hall)
    (my : Caliper s.blade m.back.hall) : Prop where
  plays : m.deal.swap.Plays bank
  mass (i j) : m.deal.swap.mass (mx.tile i) (my.tile j) Ω = s.board b n i j
  front : m.front.Honor bank s mx
  back : m.back.Paid bank s wy a.v (a.box b).twin n my
  detected {u z} (signal : Signal wy wx b s.dial a u z) :
    s.threshold b ≤ ‖m.deal.swap.color bank Ω (m.front.pay z) (m.back.pay u)‖

namespace Hoops

variable {s b a m}

def Principal (r : m.Hoops (base b a) s) (n : ℕ)
    (mx : Caliper s.blade m.front.hall) (my : Caliper s.blade m.back.hall) : Prop :=
  r.front.offers (xmain b a n) mx ∧ r.back.offers (ymain b a n) my

namespace Good

variable {bank Ω wy wx} {cx cy : ℚ} {r : m.Hoops (base b a) s}
    (h : r.Good bank Ω wy wx b a cx cy)
    (v : a.Valid b) {n : ℕ} (xn : s.blade.Wishes cx n) (yn : s.blade.Wishes cy n)
include h v xn yn

lemma principal : ∃ mx my, r.Principal n mx my :=
  let ⟨mx,hx⟩ := h.front.issues (Shot.main_ready (porch_box v) xn)
  let ⟨my,hy⟩ := h.back.issues (Shot.main_ready (u := (a.box b).twin) (porch_box v) yn)
  ⟨mx,my,hx,hy⟩

lemma sizes {mx my} (e : r.Principal n mx my) (i j) :
    r.front.tag (s.blade.size (a.box b).face n i) (mx.tile i) ∧
    r.back.tag (s.blade.size (a.box b).twin.face n j) (my.tile j) := by
  rw [← Swatch.Beam.size,← Swatch.Beam.size]
  exact ⟨h.front.tagged (Shot.main_ready (porch_box v) xn) e.1 i,
    h.back.tagged (Shot.main_ready (u := (a.box b).twin) (porch_box v) yn) e.2 j⟩

variable [TensorMeasured S] [ValueAPI.{max t 1,max t 1}] [PlotAPI.{max t 1,max t 1,max t 1}]

lemma echo (bal : Balance g)
    (qual : m.Qualified bank Ω s wy wx b a)
    {mx my} (e : r.Principal n mx my) :
    m.Echo bank Ω s wy wx b a n mx my := by
  have x := Shot.main_ready (s := s) (porch_box v) xn
  have y := Shot.main_ready (s := s) (u := (a.box b).twin) (porch_box v) yn
  have stamp := h.stamp rfl y x e.2 e.1
  refine ⟨h.plays.swap, fun i j => ?_, (h.front.cleared x e.1).1, stamp.paidY,
    fun {u z} signal => ?_⟩
  · refine (stamp.loaded j i).trans ?_
    rw [Swatch.Beam.full, Swatch.Beam.full]
    exact congrArg (s.vol * ·) (contact_turn b a.v.r _ _)
  · have k := h.bright v (lot_base b a v)
    rw [Deal.color_swap h.plays (k.back u) (k.front z)]
    exact qual.heard bal v signal

end Good
end Hoops

end Meeting
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
