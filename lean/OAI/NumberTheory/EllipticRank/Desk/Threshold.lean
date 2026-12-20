module
public import OAI.NumberTheory.EllipticRank.Desk.Carry
public import OAI.NumberTheory.EllipticRank.Desk.Request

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

lemma dim_enter (Y : z.total.Sub) : Carry Y.dim (z.enter Y).dim := z.line.dim_send Y

lemma leak_enter (Y Y' : z.total.Sub) : Carry (Y.leak Y') ((z.enter Y).leak (z.enter Y')) := by
  rw [Obj.Sub.leak,Obj.Sub.leak]
  simp only [enter,←Relay.send_inf]
  exact (z.dim_enter _).sub (z.dim_enter _)

lemma enter_attuned {Y : z.total.Sub} (h : z.ask.Sync Y) : z.lit.Attuned (z.enter Y) := by
  apply z.play
  · exact Carry.tiny (z.line.ht_send Y) h.1
  · intro i; apply Obj.Sub.leak_eq_zero.mp
    have r := z.runs_guard i
    unfold Relay.Runs at r
    rw [←r,enter,←Relay.send_image]
    exact (z.leak_enter _ _).tiny (h.2 i)

/-- Extension to the cold tape nuts-and-bolts. -/
abbrev extend (Y : z.total.Sub) : z.M.C.Zone z.M.w := (z.lit.spread (z.enter Y)).zone

@[legal] theorem legal_extend : Legal z.extend := by unfold extend enter; legal

lemma extend_mono : Monotone z.extend := fun _ _ h =>
  Obj.Sub.zone_le.mpr (z.lit.spread_mono (z.line.send_mono h))

/-- Security gives synchronization of transferred-and-extended cut. -/
lemma extend_radix {Y} (h : z.ask.Sync (Y : z.total.Sub)) :
    RadixSync z.lit.grid z.lit.W (z.extend Y) :=
  (z.enter_attuned h).radix

lemma dim_extend (Y : z.total.Sub) : Carry Y.dim (z.M.mass (z.extend Y)) := by
  rw [extend,z.lit.spread_mass]
  exact z.dim_enter Y

/-- On secure cuts, high toll agrees with middle bill on extension. -/
lemma toll_carry {Y : z.total.Sub} (h : z.ask.Sync Y) (j : z.Tests) :
    Carry (z.toll (z.quote j) (z.order j) Y)
      (z.M.costCart (z.quote j) (z.order j) (z.extend Y)) := by
  have a := z.enter_attuned h
  rw [extend, ← Marquee.probe_eq (z.client j) a.full a.level]
  exact z.toll_corr (z.client j) (z.filled j) Y

lemma target_carry (j : z.Tests) :
    Carry (z.ask.target j) (z.M.G.res (z.M.target (z.quote j))) :=
  Carry.res z.zoom.le (by trop [z.mesh.target (z.client j)])

variable {Y Y' : z.total.Sub}
variable (h : z.ask.Sync Y) (h' : z.ask.Sync Y') (le : Y ≤ Y')

/-- Rebase endpoints from two ordered secure cuts. -/
def span : Span z.M where
  L := z.extend Y
  U := z.extend Y'
  le := z.extend_mono le
  syncL := (z.extend_radix h).toSync
  syncU := (z.extend_radix h').toSync

lemma amount_carry : Carry (Y'.dim - Y.dim) (z.span h h' le).amount :=
  (z.dim_extend _).sub (z.dim_extend _)

private lemma fees {R : Type*} [CommRing R] (F a b r x y : R) :
    (F - b - r * y) - (F - a - r * x) = (a - b) - r * (y-x) := by ring

/-- Price gain agrees with rebasing gain. -/
lemma gain_carry (j : z.Tests) :
    Carry (z.ask.price j Y' - z.ask.price j Y) ((z.span h h' le).gain (z.quote j) (z.order j)) := by
  have rate : Carry (z.ask.rate j) (z.M.G.res (z.quote j).floor) :=
    Carry.res z.zoom.le (by trop [z.mesh.floor (z.client j)])
  rw [z.price,z.price,fees]
  exact ((z.toll_carry h j).sub (z.toll_carry h' j)).sub (rate.mul (z.amount_carry h h' le))

private lemma compare_fee {x y : View.high.level.R} {g : View.mid.level.R}
    (a : Carry (y-x) g) (b : 0 ≤ₐ[Ej 12] g.val) :
    x.val ≤ₐ[feeScale.v] y.val := by
  unfold Carry at a; rtrop

include h h' le in
/-- Approximate price monotonicity by middle gain law. -/
lemma price_mono (j : z.Tests) :
    (z.ask.price j Y).val ≤ₐ[feeScale.v] (z.ask.price j Y').val :=
  compare_fee (z.gain_carry h h' le j)
    (z.ready.watered.gainLaw _ _ _ (z.client j) (z.filled j))

lemma grid_span : (z.span h h' le).Grid z.lit.grid :=
  fun _ => ⟨(z.extend_radix h).strut _,(z.extend_radix h').strut _⟩

private lemma loose {g a : View.mid.level.R} {t : ℝˢ} (ta : 0 ≤ t)
    (_tb : t ≤ Slack 580000000) (ha : 1 ≤ a)
    (b : g ≤ 10 * (View.mid.level.res t) * a) :
    (g/a).val ≤ₐ[Slack 600000000] 50 * t := by
  have : g/a ≤ 10 * (View.mid.level.res t) := (div_le_iff₀ (by linarith)).mpr b
  rtrop

/-- With sufficiently large interval and sufficiently low prices on it, rebasing can be
priced. -/
lemma mint (pos : 1 ≤ Y'.dim - Y.dim)
    (pay : ∀ j : z.Tests, z.ask.price j Y' - z.ask.price j Y ≤
      10 * z.ask.target j * (Y'.dim - Y.dim)) : (z.span h h' le).Mint z.sheet := by
  have a := z.amount_carry h h' le
  have ha := Carry.one.mono a pos
  refine ⟨z.net.1, lt_of_lt_of_le zero_lt_one ha, ?_, fun j => ?_⟩
  · rtrop
  · refine ⟨_,z.saturated j, ?_⟩
    have t := z.mesh.target (z.client j)
    exact loose (t := z.M.target (z.quote j)) (by trop) t.2 ha ((z.gain_carry h h' le j).mono
      (((Carry.ofNat 10).mul (z.target_carry j)).mul a) (pay j))

/-- Remaining PP obligations of validity. -/
structure Dressed : Prop where
  plain_V : Plain z.pool z.ask.V
  plain_den : ∃ d : ∀ j, z.pool.Paint (z.ask.src j).wire,
    Legal d ∧ ∀ j, (d j).read z.high = (z.ask.src j).den
  plain_guard : ∃ d : z.Guards → z.pool.Paint (z.ask.V ×ₕ z.ask.V).wire,
    Legal d ∧ ∀ i, (d i).read z.high = (z.guard i).graph.zone
  plain_tube : ∃ d : ∀ j, z.pool.Paint (z.ask.src j ×ₕ z.ask.V.pow z.K).wire,
    Legal d ∧ ∀ j, (d j).read z.high = (z.ask.tube j).graph.zone

lemma tests_small : menuScale.Small z.Tests :=
  ⟨inferInstance, by trop [z.sheet.small]⟩

lemma columns_small : payScale.Small z.K :=
  Scale.small_hFin z.ports_mod

lemma legal_src : Legal (fun j => z.H.Load (z.quote j)) := by legal

lemma legal_duct :
    Legal (z.duct) := by unfold duct; legal

lemma legal_tube : Legal z.ask.tube :=
  (show Legal (fun j => z.duct (z.quote j) (z.order j)) from by
    unfold duct; legal)

lemma legal_rate : Legal (fun j => z.H.G.res (z.quote j).floor) := by
  change Legal (fun j => z.H.G.res' (z.quote j).floor (by trop [z.mesh.floor (z.client j)]))
  legal

lemma legal_target : Legal (fun j => z.H.G.res (z.M.target (z.quote j))) := by
  change Legal (fun j => z.H.G.res' (z.M.target (z.quote j)) (by trop [z.mesh.target (z.client j)]))
  legal

lemma valid (p : z.Dressed) : z.ask.Valid z.pool where
  bareV := z.bareV _
  dim_mod := by change compileScale.Mod (z.H.V 1).dim.val; rw [dimV]; rtrop
  dim_visible := by change ¬ compileScale.Tiny (z.H.V 1).dim.val; rw [dimV]; rtrop
  guards_small := z.guards_small
  columns_small := z.columns_small
  tests_small := z.tests_small
  exists_test := z.sheet.nonempty
  legal_guard := z.legal_guard
  legal_src := z.legal_src
  legal_tube := z.legal_tube
  legal_rate := z.legal_rate
  legal_target := z.legal_target
  target_pos j := (z.target_ok j).1
  target_mod j := (z.target_ok j).2.1
  target_visible j := (z.target_ok j).2.2.1
  rate_mod j := (z.target_ok j).2.2.2.1
  epi j := z.upper.tube_surj (z.upstairs (z.client j)) _
  bare_src j := z.bareLoad _
  price_top := z.top_bound
  price_mono j _ _ a b g := z.price_mono a b g j
  plain_V := p.plain_V
  plain_den := p.plain_den
  plain_guard := p.plain_guard
  plain_tube := p.plain_tube

end Roost
end OAI.NumberTheory.EllipticRank.Desk
