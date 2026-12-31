module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Learner
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Parallax
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Waters
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Power.Steward
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.HeroLaw.Hero
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.RainIntegralCore
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Banner

/-!
# Solving via an annual collimated exchange

Two learners setting sail in a single broker system.

We take `Aero.SeaRoute` as the target.
Given payrolls, power, accreditation and duo of learners:
reduce the target to one type of paired-value
computation, at collimated mixers.

* A **correlation** fixes a patch, nonzero cusp correlation
  coefficient, and price/contact unit setting.
* **Print**: the short exchange at a mixer, on some issued ration;
  see Parallax. Even enough to verify at auxiliary bays
  (but same outfit).
* **Press**: annual printing power, together with broker
  accreditation. Not to be confused with `../Press`
(coefficient cells) or `Camera.Press`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Pair Illum DG Supply Emission Aero Anchor

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F}

set_option backward.isDefEq.lazyProjDelta false

lemma balanced (g : Config F) : Balance g := by
  have even : Even (∑ i, g.clock.dim (.inl i)) := by
    change Even (∑ _i : g.d.Leg, (g.n - 1))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin, Lists.length_low, smul_eq_mul]
    rw [add_mul]
    exact ⟨_, rfl⟩
  refine ⟨even, ?_⟩
  rw [ClockData.totalDim, Fintype.sum_sum_type,
    Fintype.sum_empty (fun i => g.clock.dim (.inr i)), add_zero]
  obtain ⟨_, _⟩ := even; omega

/-! Correlation on the claimant seed datum. -/

variable (B : Basic F g.n g.b)

structure Correlation (s : Droit) (Ω : Plaque g.setup) : Prop where
  patch : B.SymmetricPatch Ω
  cost : s.C = g.crc B Ω
  vol : Anchor.area Ω = s.vol
  dim : s.d = g.clock.totalDim

lemma correlation [GridAPI] : ∃ s Ω, Correlation B s Ω := by
  obtain ⟨Ω, h, _⟩ := B.exists_symmetricPatch Filter.univ_mem
  let s := Droit.pick g.clock.totalDim h.area_pos (g.crc_ne h.toGoodPatch)
  exact ⟨s, Ω, h, rfl, rfl, rfl⟩

open Air
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]

variable [Serre.Available.{0}] [HaveLocale]
open scoped Flume Shuttles
variable [Flume] [Shuttles] [Brew] [Blend] [Reamp.{0}]
variable [∀ R : Wall.Roster, Wall.WTProgram R]

variable {c : Census}
variable [Db.Law] {W : Hanger g} {u : Townhall W.toAgora c} {B}

abbrev Learner.feed (X : Learner W u B) (d : Multiplier) :=
  outpost (A := W.windrose) (X.wage d)

variable (W u) (brokers : ∀ b, Brokers W.windrose b)

structure Press : Prop where
  power : W.Power
  tip ⦃B : _⦄ (X : Learner W u B) : W.Tip X.estate
  acc ⦃b q p a⦄ : Pilot.Valid a b → (brokers b q p a).Accredits
  area ⦃b q p a⦄ : (brokers b q p a).area = Anchor.area
  prints ⦃B : _⦄ (Y : Learner W u B.mate) (X : Learner W u B) (d)
    (m : Mixer g W.T.K) ⦃s Ω⦄ :
    Correlation B s Ω →
    (brokers m.b _ _ m.a).Boarding (Y.feed d) (X.feed d) s Ω →
    ∀ e, m.Rigged (brokers m.b _ _ m.a) (Y.feed d) (X.feed d) s Ω e

variable {W u brokers} [GridAPI] [ValueAPI.{1, 1}] [PlotAPI.{1, 1, 1}] [Theme.GrowLaw] [HeroLaw]
    (h : Press W u brokers)

include h

lemma Press.sails (Y : Learner W u B.mate) (X : Learner W u B)
    (b : Spark g) (d : Multiplier) :
    SeaRoute b (brokers b) (Y.wage d) (X.wage d) := by
  obtain ⟨s, Ω, k⟩ := correlation B
  refine ⟨s, Ω, ?_⟩
  intro q p a v f
  let br := brokers b q p a
  have pass : br.Boarding (Y.feed d) (X.feed d) s Ω :=
    ⟨v, f, balanced _, h.power.drift X.sunny,
      h.power.loaded Y.sunny (h.tip Y) Y.comfort Y.near d,
      h.power.loaded X.sunny (h.tip X) X.comfort X.near d, k.dim,
      (congrFun (h.area (b := b) (a := a)) Ω).trans k.vol⟩
  obtain ⟨⟨e⟩, ls⟩ := HeroLaw.launch pass (h.acc v)
  have l := ls e
  refine ⟨e, br.book e, Broker.ready l (fun w t => h.prints Y X d ⟨_, _, _, _, w, t⟩ k pass e), ?_⟩
  intro P r issued
  obtain ⟨o, rack⟩ := l.outfit issued.toReady
  exact ⟨_, _, _, _, _, _, _, issued, rack, rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
