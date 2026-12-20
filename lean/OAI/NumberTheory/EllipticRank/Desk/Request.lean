module
public import OAI.NumberTheory.EllipticRank.Desk.Order
public import OAI.NumberTheory.EllipticRank.Rebase.Gain

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] Knobs.prod Knobs.pi

namespace Roost
open FQ
variable (z : Roost) {x y : ℝˢ} {s : Slot}
attribute [local implicit_reducible] Params.ports Params.loft Params.basic Params.bigger Params.cuff
open Flux

@[legal] theorem legal_quote : Legal z.quote := by unfold quote; legal

/-- Request with one flux test per quote. Tube from a saturated cart; rate and target chosen
so price gain controls rebasing price. -/
abbrev ask : Request z.high where
  V := z.H.V 1
  guards := z.Guards
  guardMap := z.guard
  K := z.K
  small := z.highK
  tests := z.Tests
  src j := z.H.Load (z.quote j)
  tube j := z.duct (z.quote j) (z.order j)
  rate j := z.H.G.res (z.quote j).floor
  target j := z.H.G.res (z.M.target (z.quote j))

lemma bareV (x) : Bare (m := z.high) (z.H.V x) :=
  ⟨z.H.ht_v x, z.H.ht_den⟩

lemma bareLoad (c) : Bare (m := z.high) (z.H.Load c) :=
  (((z.bareV _).pow _).prod (z.bareV _)).prod (z.bareV _)

lemma dimV : (z.H.V 1).dim = 1 := by
  rw [z.H.dim_V_mass z.one, Scale.res_one, show z.H.unit = 1 from rfl, mul_one]

lemma dimTotal : z.total.dim = z.H.G.res (Ej 12) := by
  rw [Obj.dim_pi (fun _ : Chorus => z.H.V 1), Scale.sum_const, z.dimV, mul_one, card_chorus]

lemma price (j : z.Tests) (Y : z.total.Sub) :
    z.ask.price j Y =
      z.toll (z.quote j) (z.order j) ⊥ - z.toll (z.quote j) (z.order j) Y - z.ask.rate j * Y.dim :=
  rfl

private theorem numerics (G : Scale) (ge : compileScale ≤ G) (f a b : ℝˢ)
    (h : b ≤ f + a / 10000)
    (fl : 0 ≤ f ∧ f ≤ Slack 580000000)
    (target : (Slack 580000000)⁻¹ ≤ a ∧ a ≤ Slack 580000000)
    (cb : |b| ≤ 2 * Slack 580000000) :
    0 < G.res a ∧ compileScale.Mod (G.res a).val ∧ ¬compileScale.Tiny (G.res a).val ∧
    payScale.Mod (G.res f).val ∧ G.res b ≤ G.res f + G.res a / 1000 := by
  rtrop

lemma target_ok (j : z.Tests) :
    0 < z.ask.target j ∧ compileScale.Mod (z.ask.target j).val ∧
    ¬compileScale.Tiny (z.ask.target j).val ∧ payScale.Mod (z.ask.rate j).val ∧
    z.H.G.res (z.M.cashBound (z.quote j)) ≤ z.ask.rate j + z.ask.target j / 1000 :=
  numerics z.H.G (by trop) _ _ _ (z.mesh.slack (z.client j))
    (z.mesh.floor (z.client j)) (z.mesh.target (z.client j)) (z.cash_abs (z.client j))

/-- Fee affordable on average over the whole mass, using raw sale. -/
lemma top_bound (j : z.Tests) :
    z.ask.price j (⊤ : z.total.Sub) ≤ (z.ask.target j / 1000) * z.total.dim := by
  rw [price, z.toll_floor (z.client j),Obj.Sub.dim_top,z.dimTotal]
  have s := z.upper_sale (z.client j) (z.filled j)
  have b := (z.target_ok j).2.2.2.2
  have nn : 0 ≤ z.toll (z.quote j) (z.order j) ⊤ := charge_nonneg _
  linarith [mul_le_mul_of_nonneg_left (s.trans b) (show 0 ≤ z.H.G.res (Ej 12) by rtrop)]

end Roost
end OAI.NumberTheory.EllipticRank.Desk
