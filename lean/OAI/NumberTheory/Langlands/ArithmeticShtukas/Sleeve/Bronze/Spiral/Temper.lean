module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.North
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Bronze.Spiral.Tighten

/-!
# Temper

Narrowness at the mark post, moon clearance, and gap safety.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

open UpperHalfPlane (I)
open Sweep Cache Mountain
variable [MintLaw] [DG.RoofLaw] [Probe.PricingAPI]
variable {M : Type} [GeneralizedBooleanAlgebra M]
variable {b : Bronze K S A U M}

namespace Bronze.Spiral

open Supply PIT DG Filter

variable (a : b.Spiral)

abbrev guard := b.jaw a.τ

abbrev Openness :=
  ∀ z : ℚ, 1 ≤ z → Open (b.o.strait a.τ.a).left (b.o.X.width z)

structure Temper : Prop extends a.Small where
  left : b.X.North a.s
  right : b.Y.North a.t
  openLeft : a.Openness

variable {a}

section
omit [RoofLaw] [Probe.PricingAPI]
lemma Temper.clear (t : a.Temper) : a.guard.Clearance where
  slim w l g e := (t.right.slim w (⟨l, g⟩, 0) e).widen (by norm_num) (by norm_num)
  bounded := t.right.bounded

lemma Temper.mark (t : a.Temper) :
    Open (b.o.strait a.τ.a).left (b.o.X.width (-a.s) + b.o.X.width a.t) := by
  rw [← b.o.X.width_add]
  exact t.openLeft _ (show 1 ≤ -a.s + a.τ.label by linarith [a.gap])

end

variable (p : b.Socket)
include p

lemma openness : ∀ᶠ a in field b, a.Openness := by
  by_cases h : b.o.Ready b.s
  · have pos := h.x b.o.X.hub
    let q := b.o.X.ray b.o.X.hub
    have qpos : 0 < q := pos
    have cut : (0:ℝ) < ((q / 2 / b.o.card.g : ℚ) : ℝ) :=
      Rat.cast_pos.mpr (div_pos (half_pos qpos) h.g)
    filter_upwards [cheapConst (b := b) _ cut] with a ha
    intro z low
    have lev := zero_lt_one.trans_le low
    refine ⟨⟨h.x.white lev, ?_⟩, fun c hc => h.x.val lev ⟨c, hc⟩⟩
    rw [h.hub_left]
    change (b.o.strait _).bound < _
    rw [b.o.strait_bound]
    apply Rat.cast_lt.mpr
    have lo : b.o.threshold a.τ.a ≤ q/2 :=
      (le_div_iff₀' h.g).mp (Rat.cast_le.mp (a.gas.aperture.trans ha))
    rw [b.o.X.width_val]
    exact (lo.trans_lt (half_lt_self qpos)).trans_le (le_mul_of_one_le_left qpos.le low)
  · exact Eventually.of_forall fun a => (h (a.ready p)).elim

lemma temper [U.CI] (n : NorthLaw) : ∀ᶠ a in field b, a.Temper := by
  have early : Tendsto (fun a => a.s) (field b) atBot :=
    tendsto_atBot_mono (fun a => a.gap.trans (sub_le_self _ zero_le_one)) late
  filter_upwards [small p, early.eventually (n p.X.toBright), late.eventually (n p.Y.toBright),
    openness p] with a i x y z using ⟨i, x, y, z⟩
