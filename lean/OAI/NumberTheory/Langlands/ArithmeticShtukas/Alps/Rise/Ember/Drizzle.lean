module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Ember.Condense
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Loan

/-! Consequences of the gentle window. -/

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


abbrev anomaly (r : x.Forms t) (n : x.Pages m) (v : x.Rows) :=
  Flaw R (x.isle v.1) x.cabin (r v.1) (n v)

/-- A marked test in bounded boxes. -/
def Visit (U : UFrame I) (f : Face) (r : x.Forms t) (Y : I → Tokens) (μ : I → Marker) :=
  ∃ c : ℝ, ∀ᶠ i in U.f, TestWord f (r.tray i).kit c (Y i) (μ i)

variable {Y : I → Tokens} {μ : I → Marker} {w : I → ℝ} (W : Covers x d w)

omit [VelocityKit] [QLinear B.N] in
lemma Visit.tagged (g : Visit U f r Y μ) : ∀ᶠ i in U.f, Tagged f r Y μ i := by
  obtain ⟨c,h⟩ := g
  exact h.mono fun _ t => ⟨c,t⟩

include W in
lemma wetRows {Y : x.Rows → Tokens} {μ : x.Rows → Marker}
    (g : ∃ c : ℝ, ∀ᶠ v in (x.burst U).f, TestWord f (r.tray v.1).kit c (Y v) (μ v))
    (a : Gentle U (x.mist (drizzle R) f r e n) w)
    (δ : x.Rows → ℝ)
    (p : ∀ᶠ v in (x.burst U).f, anomaly R r n v (Y v) (δ v)) :
    Tendsto (fun v => δ v * w v.1 / denom r (fun _ => μ v) v.1) (x.burst U).f (𝓝 0) := by
  obtain ⟨c,h⟩ := g
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨k,hk,he⟩ : ∃ k : ℕ, c ≤ k ∧ 1 / (↑k + 1) < ε :=
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c)).and
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
        (gt_mem_nhds pos))).exists
  apply U.eventually_bind.mpr
  filter_upwards [a k,U.eventually_bind.mp h,U.eventually_bind.mp p] with i ai test pi
  filter_upwards [ai,pi,test] with j aj pj test
  rw [Real.dist_eq,sub_zero]
  exact lt_of_le_of_lt (aj _ _ (test.mono hk) _ pj _ (W.pos i) le_rfl) he

include W in
lemma wet (g : Visit U f r Y μ)
    (a : Gentle U (x.mist (drizzle R) f r e n) w)
    (δ : x.Rows → ℝ)
    (p : ∀ᶠ v in (x.burst U).f, anomaly R r n v (Y v.1) (δ v)) :
    Tendsto (fun v => δ v * w v.1 / denom r μ v.1) (x.burst U).f (𝓝 0) := by
  obtain ⟨c,h⟩ := g
  exact wetRows R W (Y := fun v => Y v.1) (μ := fun v => μ v.1)
    ⟨c,(x.cabin.fstBurst U).tendsto.eventually h⟩ a _ p

include W in
lemma drips (g : Visit U f r Y μ)
    (a : Gentle U (x.mist (drizzle R) f r e n) w) :
    Heat R U r n w Y μ where
  rank := wet R W g a _ (.of_forall fun _ => Flaw.rank)
  ash := wet R W g a _ (.of_forall fun _ => Flaw.ash)

lemma steamA {Y : x.Rows → Tokens} {μ : x.Rows → Marker}
    (g : ∃ c : ℝ, ∀ᶠ v in (x.burst U).f, TestWord f (r.tray v.1).kit c (Y v) (μ v))
    (a : Gentle U (x.mist (drizzle R) f r e n) w)
    (s₀ : ∀ v, (localA R).Voucher s (n v))
    (ok : ∀ᶠ v in (x.burst U).f, (s₀ v).Valid (Y v)) :
    Tendsto (fun v => (localA R).steam s (n v) (s₀ v) (Y v) (W.height v.1)
        * w v.1 / denom r (fun _ => μ v) v.1) (x.burst U).f (𝓝 0) := by
  refine squeeze_zero
    (fun v => div_nonneg (mul_nonneg (Bench.Eye.scald_nonneg ..) (W.pos _).le) (denom_pos ..).le)
    ?_ (wetRows R W g a
      (fun v => (localA R).steam s (n v) (s₀ v) (Y v) (baseFee x v.1))
      (ok.mono fun v h => Flaw.steamA (s₀ v) h))
  exact fun v => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((localA R).steam_anti _ _ _ _
      (show baseFee x v.1 ≤ W.height v.1 from W.ge _)) (W.pos _).le) (denom_pos ..).le

lemma steamD (g : Visit U f r Y μ)
    (a : Gentle U (x.mist (drizzle R) f r e n) w)
    (s₀ : ∀ i, (t.issuer (x.host i)).Voucher s (r i))
    (ok : ∀ᶠ i in U.f, (s₀ i).Valid (Y i)) :
    Tendsto (fun i => (t.issuer (x.host i)).steam s (r i) (s₀ i) (Y i) (W.height i)
        * w i / denom r μ i) U.f (𝓝 0) := by
  let δ i := (t.issuer (x.host i)).steam s (r i) (s₀ i) (Y i) (baseFee x i)
  have damp := wet R W g a (fun v => δ v.1) (U.eventually_bind.mpr (ok.mono fun i h =>
    .of_forall fun _ => Flaw.steamD (s₀ i) h))
  have h : Tendsto (fun i => δ i * w i / denom r μ i) U.f (𝓝 0) :=
    tendsto_def.2 fun _ k => (U.eventually_bind.mp (damp.eventually k)).mono fun _ hi => hi.exists.choose_spec
  refine squeeze_zero
    (fun v => div_nonneg (mul_nonneg (Bench.Eye.scald_nonneg ..) (W.pos _).le) (denom_pos ..).le)
    ?_ h
  exact fun i => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((t.issuer _).steam_anti _ _ _ _
      (show baseFee x i ≤ W.height i from W.ge _)) (W.pos _).le) (denom_pos ..).le

end Ember
end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise
