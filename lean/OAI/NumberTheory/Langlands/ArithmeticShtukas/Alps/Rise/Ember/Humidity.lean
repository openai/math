module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Ember.Drizzle
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Issuer.Vapor
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Status.Marks
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Charter

/-! Temperateness from positive unary checks and literal kernel estimates. -/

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



open Flares Yard
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop} {H : Fleet B.rates p}
variable (R : t.DayRights s l y H)

open Dust

def Joint (U : UFrame I) (f : Face) (r : x.Forms t) (n : x.Pages m) : Prop :=
  ∀ (c : ℝ) {ε : ℝ}, 0 < ε →
    ∀ᶠ (v : x.Rows) in (x.burst U).f, ∃ g d : (Col → ℝ) → ℝ,
      (t.issuer (x.host v.1)).Vapors s (r v.1) (baseFee x v.1) f g c ε ∧
      (localA R).Vapors s (n v) (baseFee x v.1) f d c ε ∧
      ∀ Y μ, TestWord f (r.tray v.1).kit c Y μ → |d Y.widthR - g Y.widthR| ≤ ε

def Literal (U : UFrame I) (f : Face) (n : x.Pages m) : Prop :=
  ∀ (c : ℝ) {ε : ℝ}, 0 < ε →
    ∀ᶠ v in (x.burst U).f, ∀ Y μ, TestWord f (n.tray v).kit c Y μ →
      |(localA R).ash s (n v) (baseFee x v.1) ((n.tray v).cell Y)
         / (n.scale v).unit μ| ≤ ε

structure Humid (U : UFrame I) (f : Face) (r : x.Forms t) (n : x.Pages m) : Prop where
  common : Joint R U f r n
  literal : Literal R U f n

def Saturated (U : UFrame I) (f : Face) (r : x.Forms t) (n : x.Pages m) : Prop :=
  ∀ {c ε : ℝ}, 0 ≤ c → 0 < ε →
    ∀ᶠ v in (x.burst U).f, ∀ Y μ, TestWord f (r.tray v.1).kit c Y μ →
      ∀ δ, anomaly R r n v Y δ → |δ / (r.scale v.1).unit μ| ≤ ε

variable {R}

lemma Humid.saturated [ChartKit] (q : Humid R U f r n)
    (h : x.Status t f d r) (k : x.PageOK m e d n) :
    Saturated R U f r n := by
  intro c ε hi pos
  have pp : 0 < ε / 4 := by positivity
  have le : 4 * (ε / 4) ≤ ε := by linarith
  filter_upwards [h.charge k,q.common c pp,q.literal c pos] with v hv joint lit
  obtain ⟨_,_,dd,aa,near⟩ := joint
  have nd : (r.tray v.1).Names := h.tray v.1 ▸ h.valid.tray_names _
  have na : (n.tray v).Names := h.tray_ep k v ▸ nd
  intro Y μ test δ flaw
  have test' : TestWord f (n.tray v).kit c Y μ := h.tray_ep k v ▸ test
  have fee : (n v).scale.unit μ = (r v.1).scale.unit μ :=
    hv μ (test.marked.subset.trans test.valid)
  change |δ / (r v.1).scale.unit μ| ≤ ε
  cases flaw with
  | rank =>
    have cd := dd.rank (t.charter _ R.mood.charter) (h.sound _) nd test
    have ca := aa.rank R.mood.charter (k.sound _) na test'
    rw [fee] at ca
    rw [sub_div]
    refine (abs_sub_le _ _ _).trans ((add_le_add ca
      ((abs_sub_le _ _ _).trans (add_le_add (near Y μ test)
        (le_trans (abs_sub_comm ..).le cd)))).trans ?_)
    linarith
  | ash => rw [← fee]; exact lit Y μ test'
  | steamD _ ok => exact (dd.steam hi pp test ok).trans le
  | steamA _ ok => rw [← fee]; exact (aa.steam hi pp test' ok).trans le

lemma Saturated.splashes (q : Saturated R U f r n)
    {c : ℝ} (pos : 0 < c) {w : I → ℝ} (bound : ∀ᶠ i in U.f, w i ≤ c * x.W i) :
    Gentle U (x.mist (drizzle R) f r e n) w := by
  intro k
  let ε : ℝ := 1 / ((k:ℝ) + 1)
  have gt : 0 < ε := by unfold ε; positivity
  filter_upwards [U.eventually_bind.mp (q (Nat.cast_nonneg k) (div_pos gt pos)),bound] with i sat bound
  refine sat.mono ?_
  intro j d Y μ test δ flaw u pu le
  have p : 0 < x.W i := x.base.width_pos i
  have less : u / x.W i ≤ c := (div_le_iff₀ p).mpr (le.trans bound)
  change |δ * u / (x.W i * (r.scale i).unit μ)| ≤ ε
  rw [mul_comm (x.W i),← div_mul_div_comm,abs_mul,
    abs_of_pos (div_pos pu p)]
  exact le_trans (mul_le_mul (d Y μ test δ flaw) less (div_pos pu p).le
    (div_pos gt pos).le) (div_mul_cancel₀ ε pos.ne').le

lemma Saturated.base (q : Saturated R U f r n) :
    Gentle U (x.mist (drizzle R) f r e n) x.W :=
  q.splashes one_pos (.of_forall fun _ => (one_mul _).ge)

lemma Saturated.temperate (q : Saturated R U f r n) (span : ∀ᶠ i in U.f, 1 ≤ x.W i) :
    Temperate U (x.mist (drizzle R) f r e n) := by
  intro h
  have pos : 0 < max h 1 := one_pos.trans_le (le_max_right ..)
  exact q.splashes pos (span.mono fun _ hi =>
    le_trans (le_max_left ..) (le_mul_of_one_le_right pos.le hi))

end Ember
end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise
