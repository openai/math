module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.YardHoist
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Offer
import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Consequence
import OAI.NumberTheory.Langlands.BlochKato.TP.RadTransfer
import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Excellent.Shimmer

/-!
# Ray-wise structure for comparing replies

Put the three cases (blank, unary and joint slots) on a common footing
for reduction of the modulus. The spot is the submodule in which
representatives will be sought, the plug is their ambiguity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad ED Slot Filter
open scoped NNReal

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [AddCommGroup V]
variable [Division] [TorsionData] [Code.Phases]
variable {h : V → ℝ} {w : Widths} {W : World (Chart.little K) w h}
variable {S : Type} [SMul ℝ≥0 S] {c : Catalog S (Pole K)} {μ : Mix S V}

variable (W) in
structure Trestle where
  prism : Prism W.B
  base : Costs K
  ray : Costs K
  box : Costs K
  plug (m : ℕ) : Submodule W.E.R (Pulse W.B (J m))

variable (V) in
structure Cue (r M : ℕ) where
  g : Turn V
  f : Fiber r M

abbrev TurnCue (M : ℕ) (g : Turn V) : Cue V M M := ⟨g, .full M⟩

variable {m r M : ℕ}

namespace Trestle

variable (T : Trestle W) (C : Cue V r M)

def wide (t : ℝ) := T.base + t • T.ray

abbrev spot (m) := W.B.slot W.E (J m) T.box

abbrev core (m) (D : Costs K) :=
  T.prism.first.slot W.E (J m) D 1 ⊔ T.prism.second.slot W.E (J m) D 1

structure Firm : Prop where
  halves : Halves W T.prism
  nn : 0 ≤ T.ray
  split (m : ℕ) [NeZero m] : ∀ᶠ t in atTop,
    W.B.slot W.E (J m) (T.wide t) ≤ T.spot m ⊔ T.core m (T.wide t) ∧
    T.spot m ⊓ T.core m (T.wide t) = T.plug m

structure Primed [NeZero r] : Prop where
  hit : Paint h r C.g.w
  hoist : ∃ v vol, Hoist W T.prism C.g C.f T.base T.ray v vol

abbrev port := stall W T.prism C.g C.f

abbrev row (m) := (T.port C).row W.E (J m) T.base T.ray 1

theorem row_k (m t i) : (T.row C m t).K i =
    T.core m (T.wide t) ⊔ (flute W C.g C.f i).slot W.E (J m) (T.wide t) 1 :=
  rfl

namespace Firm

variable {T C} [RadAPI] [NeZero r] [NeZero m]
variable (o : T.Firm) (yard : Yard W c μ) (pr : T.Primed C)
include o yard pr

theorem ripe : Ripe (T.row C m) := by
  have p := yard.stall_sound (f := C.f) o.halves pr.hit
  obtain ⟨_, _, ho⟩ := pr.hoist
  refine (ho.yield_at m zero_lt_one).ripe W.excellent.radial.closed
    (W.excellent.radial.pulse_tidy W.excellent.shimmers (J m)) p o.nn ?_
  filter_upwards [o.split m] with t sp
  filter_upwards [o.split m, eventually_ge_atTop t] with u sp' le

  have nn := o.nn
  have sub : (T.row C m t).L ≤ (T.row C m u).L :=
    p.base_mono (by gcongr) le_rfl
  change W.B.slot W.E (J m) (T.wide t) ⊓ T.core m (T.wide u) ≤ T.core m (T.wide t)
  rintro x ⟨xb, xu⟩
  obtain ⟨y,ys,z,zs,rfl⟩ := Submodule.mem_sup.mp (sp.1 xb)
  have yu := sub_mem xu (sub zs)
  rw [add_sub_cancel_right] at yu
  have : y ∈ T.spot m ⊓ T.core m (T.wide t) := by
    rw [sp.2, ← sp'.2]
    exact ⟨ys, yu⟩
  exact add_mem this.2 zs

theorem get {v : J r → Pulse W.B (J m)}
    (hv : ∀ᶠ t in atTop, ∀ i, v i ∈ (T.row C m t).W) :
    ∃ x ∈ T.spot m, Answers (T.row C m) v x := by
  have ripe := o.ripe (m := m) yard pr
  obtain ⟨t,⟨f,v'⟩,s,_⟩ := ((ripe.full.and hv).and (o.split m)).exists
  obtain ⟨x,xm,a⟩ := f.reaches _ v'
  obtain ⟨y,my,z,mz,rfl⟩ := Submodule.mem_sup.mp (s xm)
  refine ⟨y,my,(eventually_ge_atTop t).mono fun _ hu i => ripe.mono hu i ?_⟩
  simpa only [← sub_sub, sub_add_cancel, neg_sub] using neg_mem (add_mem (a i) (f.ok.le i mz))

theorem unique {v : J r → Pulse W.B (J m)} {x y}
    (xmem : x ∈ T.spot m) (a : Answers (T.row C m) v x)
    (ymem : y ∈ T.spot m) (b : Answers (T.row C m) v y) :
    x - y ∈ T.plug m := by
  obtain ⟨_,xy,_,eq⟩ := ((a.agree b (o.ripe yard pr).detect).and (o.split m)).exists
  rw [← eq]
  exact ⟨sub_mem xmem ymem, xy⟩

end Firm
end Trestle

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
