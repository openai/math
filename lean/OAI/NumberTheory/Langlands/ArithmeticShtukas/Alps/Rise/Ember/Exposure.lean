module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Ember.Solvent.Auction
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Cell.Repeat

/-!
Arrivals apply throughout an entire dust cell after normalization
by the era's base width, even working at an epoch-frozen taller
height. This is the absolute, not a short-window, comparison.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise

noncomputable section

namespace Ember

open Timbral DayRights

open Filter
open scoped _root_.Topology Ac
open LatticeModifications Place Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {m : Actual B p} {t : Timbral m} {x : Rise l y I}
variable {f : Face} {d : Deck U} {r : x.Forms t} {e : Bool} {n : x.Pages m}


structure Covers (x : Rise l y I) (d : Deck U) (w : I → ℝ) : Prop where
  span : ∀ᶠ i in U.f, 1 ≤ x.W i
  ge (i) : x.W i ≤ w i
  mode : w = x.W ∨ d.epoch.Frozen w

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] [VelocityKit] in
lemma Covers.wide {w : I → ℝ} (W : Covers x d w) : ∀ᶠ i in U.f, 1 ≤ w i :=
  W.span.mono fun i hi => hi.trans (W.ge i)

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] [VelocityKit] in
lemma Covers.pos {w : I → ℝ} (W : Covers x d w) (i) : 0 < w i :=
  (x.base.width_pos i).trans_le (W.ge i)

def Tagged (f : Face) (r : x.Forms t) (Y : I → Tokens) (μ : I → Marker) (i : I) : Prop :=
  ∃ r₀, TestWord f (r.tray i).kit r₀ (Y i) (μ i)

open Lander Dust
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop} {H : Fleet B.rates p}
variable (R : t.DayRights s l y H)
variable {w : I → ℝ} (W : Covers x d w)
variable {Y : I → Tokens} {μ : I → Marker}


include W in
omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] [VelocityKit] in
lemma Covers.limit :
    ∀ᶠ i in U.f, ∃ K, ∀ᶠ j in (atmo d i).f, w j / x.W j ≤ K := by

  rcases W.mode with rfl | fr
  · exact .of_forall fun _ => ⟨1,.of_forall fun _ => (div_self (W.pos _).ne').le⟩
  filter_upwards [fr,d.epoch.eventually_iff.mp W.span] with i hi sp
  exact ⟨w i,(hi.and sp).mono fun j h =>
    (div_le_self (W.pos j).le h.2).trans_eq h.1⟩

/-- Unnormalized error on base array terms. -/
def cost (r : x.Forms t) (e : Bool) (n : x.Pages m) (o : x.Orbit) (j : I) (a : Badges) : ℝ :=
  dist
    ((t.routes R.amber.valid x.host (turns e o) j).wash.s.sp
      (t.coins x.host g (liveZoom d.tray) a w W.pos
        (t.submit x.host a _ (fun k => (r k).plan _)) j))
    (t.hub x.host (wages x.host g (liveZoom d.tray) a w W.pos
      (fun k => (n k).plan _)) j)

lemma cost_nonneg (o : x.Orbit) (j : I) (a : Badges) :
    0 ≤ cost R W r e n o j a := dist_nonneg

namespace Solvent
variable {i : I} {b : Terrain l y} (z : Solvent f d r e n i b) (o : x.Orbit)
include z

variable [SprintKit]

theorem rate_card (wide : ∀ᶠ j in (atmo d i).f, 1 ≤ w j)
    (good : ∀ᶠ j in (atmo d i).f, Tagged f r Y μ j) :
    Tendsto (fun j => ((r.tray j).cell (Y j)).bill (cost R W r e n o j) /
        (w j * (r.scale j).unit (μ j)))
      (atmo d i).f (𝓝 0) := by
  have step : Tendsto (fun j => ((r.tray j).cell (Y j)).bill
        (fun a => cost R W r e n o j a / (w j * dues x.host (liveZoom d.tray) a B j)))
      (atmo d i).f (𝓝 0) := by
    refine Cell.series_tendsto (d.tray i).badges (fun a sa ne =>
      z.stamps R o sa ne w W.pos wide) ?_
    filter_upwards [z.bill.badges,good] with j eq gj
    obtain ⟨_,gj⟩ := gj
    rw [z.status.tray] at gj
    rw [z.status.tray, eq]
    obtain ⟨u,h⟩ := z.status.unary
    have hu : u ∈ (μ j).slots := by rw [gj.slots,h]; exact Finset.mem_singleton_self _
    exact ⟨(z.status.valid.tray_names j).fits gj.valid,
      _, (Label.base _).mark gj.marked hu⟩
  refine step.congr' ?_
  filter_upwards [good,z.auction R.pos] with j gj a
  obtain ⟨_,gj⟩ := gj
  rw [z.status.tray] at gj
  rw [z.status.tray]
  exact (Cell.bill_div _ (fun _ L => by rw [a _ _ _ gj _ L])).symm

end Solvent

abbrev denom (r : x.Forms t) (μ : I → Marker) (j : I) :=
  x.W j * (r.scale j).unit (μ j)

omit [VelocityKit] [QLinear B.N] in
lemma denom_pos (r : x.Forms t) (μ : I → Marker) (j : I) : 0 < denom r μ j :=
  mul_pos (x.base.width_pos j) ((r.scale j).unit_pos ..)

theorem term_errors [SprintKit] (h : x.Status t f d r) (k : x.PageOK m e d n)
    (good : ∀ᶠ j in U.f, Tagged f r Y μ j) (o : x.Orbit) :
    Tendsto (fun j => ((r.tray j).cell (Y j)).bill (cost R W r e n o j) /
        denom r μ j) U.f (𝓝 0) := by
  apply d.epoch.tendsto
  filter_upwards [solvent h k,W.limit,d.epoch.eventually_iff.mp good,d.epoch.eventually_iff.mp W.wide]
    with i z lim g wi
  obtain ⟨_,z⟩ := z
  obtain ⟨K,lim⟩ := lim
  have p := (z.rate_card R W o wi g).mul_const K
  rw [zero_mul] at p
  refine squeeze_zero' (.of_forall fun j =>
    div_nonneg (Cell.bill_nonneg _ (cost_nonneg R W o j)) (denom_pos r μ j).le) ?_ p
  filter_upwards [lim] with j b
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (div_nonneg (Cell.bill_nonneg _ (cost_nonneg R W o j))
    (mul_nonneg (W.pos j).le ((r.scale j).unit_pos _).le)))
  rw [denom, mul_comm (x.W j), mul_comm (w j), ← div_div _ _ (w j), ← mul_div_assoc,
    div_mul_cancel₀ _ (W.pos j).ne', div_div]



end Ember
end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise
