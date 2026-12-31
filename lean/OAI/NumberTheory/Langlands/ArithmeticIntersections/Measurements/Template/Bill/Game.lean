module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Stamp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Preview
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TokenFuse
import OAI.NumberTheory.Langlands.BLine.HarmBasic

/-!
# Bill game at a center

With posterior coverage and parametric testing on a lot, bound every
center bill token price from collar stage estimates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template

open OC Filter _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal Oscillator
open scoped Ac

variable {p : ℕ} [Fact p.Prime] {s : Scale} {C : Ac.{0}} [Tensor C]
  {good : C → Prop} {N : Type} {q : Scene C (RayStar N) good}
  {I : Incarnation s C (QpBar p)}
  {f : Frame s} {r : Reader s (QpBar p) N q.data} {R : Reserve f r}

open ArithmeticIntersections.Literal (Sheet SheetDom stageImage SheetTheory)
open scoped Topology

variable {S : Reel.StudyOf p} {A : S.Star} {l : Lot A}
open Reel BLine
variable {U : Region p}

namespace Bill

variable (b : Bill q I)

def stake (z : Ground p) (m : b.Mix) (y : Probe q.data b.L) :=
  q.arrow (.leaf (I.obj b.W) 0) (.leaf b.Z b.height)
    (fun l => m (b.color (b.ctrl l)) ≫ₐ b.arrow l) *
      (y * q.score (0, 0) b.ctrl (b.score z))

variable {b} {z : Ground p} {m : b.Mix} {y x : Probe q.data b.L}

lemma stake_mono (h : x ≤ y) : b.stake z m x ≤ b.stake z m y :=
  mul_le_mul' le_rfl (mul_le_mul' h le_rfl)

lemma stake_shift (c) :
    (b.stake z m (y.shift c)).price = (b.stake z m y).price + c := by
  rw [stake, Probe.shift_mul, Probe.mul_shift, Probe.price_shift]
  rfl

lemma stake_price (hm : ∀ c, m c ∈ b.prints c z) {ε : ℝ} (h : y ≤ (b.Y z).shift ε) :
    (b.stake z m y).price ≤ b.price z + ε := by
  apply (Probe.price_mono (stake_mono h)).trans
  rw [stake_shift]
  exact add_le_add (le_iSup₂_of_le m hm le_rfl) le_rfl

variable (R b)

def Test (l : Lot A) (ε : ℝ) : Prop :=
  ∃ (H : Type) (_ : Finite H) (δ : ℝ) (g : H → SheetDom A → Cp p),
    0 < δ ∧ (∀ x, Analytic l (g x)) ∧
    R.Covers (fun x z v => dist (algebraMap _ _ v) (g x z) ≤ δ)
      (fun z => (b.Y z).shift (-↑ε)) (fun z => (b.Y z).shift ε)

abbrev GameStock := Stock p b.W b.Color

abbrev gameMix (M : b.GameStock) : b.Mix := fun c => I.map b.W b.W (M c)

abbrev game (M : b.GameStock) (z : Ground p) (cap : Cap s p N b.L)
    (signal : cap.Signal) (g : cap.Pack) (cash : Trial (RayStar N) good b.L) : Round I R where
  L := b.L
  cap := cap
  z := signal
  g := g
  cash := cash
  T := b.Tag
  ctrl := b.ctrl
  score := b.score z
  Y := ⟨b.W, fun _ => 0⟩
  stock t := M (b.color t)
  V := .leaf b.Z b.height
  post := b.arrow

variable {R b}

lemma game_pay (tune : Tuned I R) {cap signal g cash} {M : b.GameStock}
    (h : (game R b M z cap signal g cash).Valid)
    (N : b.GameStock) (w : Ground p) (y) :
    (game R b M z cap signal g cash).pay (N ∘ b.color) (b.score w) y =
      b.stake w (b.gameMix N) y := by
  let a := game R b M z cap signal g cash
  have atZero : (a.Y.ports I.atom).At 0 0 :=
    fun i => ⟨rfl, congrFun (Ports.vectors_eq _ (fun _ => 0)) i⟩
  exact congrArg₂ (· * ·) (q.arrow_fuse_input (h.runnable tune _) atZero).symm rfl

theorem lot_price [Amplifier] (tune : Tuned I R) (hb : b.Valid R S U)
    {ε : ℝ} (he : 0 < ε) (test : Test R b l ε)
    (poster : ∀ c, ∃ d, (b.prints c).Poster l d (m c))
    {h : SheetDom A → ℝ}
    (tension : ∀ t, Tension l f (fun z => b.score z t - (h z + ε)))
    (bed : ∀ z ∈ l.collar, b.price z ≤ h z) :
    (b.token l.atPt m).price ≤ ((h l.atPt + ε + ε + ε + ε : ℝ) : EReal) := by
  obtain ⟨H, _, δ, g, hd, analytic, covers⟩ := test
  choose u hu using fun x => cp_near (x := g x l.atPt) hd
  choose d poster using poster
  obtain ⟨D, k⟩ := (Set.finite_range d).bddAbove
  choose M small image posters using fun c => (poster c).mono (k (Set.mem_range_self c))
  rw [EReal.coe_add]
  suffices (b.stake l.atPt m ((b.Y l.atPt).shift (-↑ε))).price ≤
      ((h l.atPt + ε + ε + ε : ℝ) : EReal) by
    rw [stake_shift] at this
    have zero : -(ε : EReal) + ε = 0 := by
      rw [← EReal.coe_neg, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero]
    have k := add_le_add this (le_rfl (a := (ε : EReal)))
    rw [add_assoc, zero, add_zero] at k
    exact k
  apply (Probe.price_mono (stake_mono (covers l.atPt u hu))).trans
  simp only [stake, Probe.iSup_mul, Probe.mul_iSup, Probe.price_iSup, iSup_le_iff]
  rintro _ ⟨cap, P, credit, deck, lic, legal, rfl⟩
  rw [← q.iSup_trials credit, Probe.iSup_mul, Probe.iSup_mul, Probe.mul_iSup, Probe.price_iSup]
  refine iSup_le ?_
  rintro ⟨cash, paid⟩
  let a := game R b M l.atPt cap (cap.run P u) deck cash
  obtain ⟨fund, _, ok⟩ := lic l.atPt u hu
  have ha : a.Licensed :=
    ⟨⟨(tune.law.license ok legal).1, legal, fun t => small _, fun _ => rfl,
      fun _ => hb.height, fun _ => hb.target⟩, credit, fund, ok⟩
  have target : a.probe =
      b.stake l.atPt m (q.ofTrial cash * cap.read r (cap.run P u) deck) := by
    rw [← show b.gameMix M = m from funext image]
    exact game_pay tune ha.toValid M _ _
  apply le_trans (congrArg Probe.price target.symm).le
  refine Amplifier.bound tune ha ?_
  refine Round.stamps ha (P := P) rfl analytic hd hu tension (fun _ => rfl)
    (d := D) ?_ he
  filter_upwards [eventually_all.mpr posters] with w pp v hv
  choose N present π pads using pp
  let edge j := w.anchor j
  let stock (j) : b.GameStock := fun c => N c j
  choose remote le accept using fun j => lic (edge j) (v j) (hv j)
  let offer j : a.Offer := {
    z := cap.run P (v j)
    stock := stock j ∘ b.color
    score := b.score (edge j)
    credit := credit
    fund := remote j
    rate := h (edge j) + ε }
  refine ⟨offer, ⟨?_, fun _ => rfl, fun _ _ => rfl⟩, fun t => ⟨_, pads (b.color t)⟩⟩
  intro j
  refine ⟨fun t => (present _ j).1, paid, accept j, ?_⟩
  dsimp only [offer, a]
  rw [game_pay tune ha.toValid, EReal.coe_add]
  exact (stake_price (fun c => (present c j).2) (le j)).trans
    (add_le_add (bed _ (w.anchor_mem j)) le_rfl)

open ArithmeticIntersections.Literal (PacketTheory)

variable [SheetTheory]

lemma tests (hb : b.Valid R S U) :
    ∀ᶠ A in previews S U, ∀ ε > 0, ∀ᶠ l in fine A, Test R b l ε := by
  obtain ⟨G, fin, reg, test⟩ := hb.informed
  filter_upwards [preview fin reg] with A k ε he
  obtain ⟨H, fin, rel, obs, covers⟩ := test ε he
  have hp : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
  let restrict (z : SheetDom A) : PointsOf U := ⟨_, k.1 z.property⟩
  have h (x) : ∀ᶠ l in fine A, ∃ h, Analytic l h ∧
      ∀ z v, dist (algebraMap _ _ v) (h z) ≤ (p : ℝ)⁻¹ → rel x (restrict z) v := by
    obtain ⟨g, mem, n, eq⟩ := obs x
    rw [eq]
    filter_upwards [sharp (k.2.2 g mem) n hp] with l a
    obtain ⟨h, m, e⟩ := a
    refine ⟨h, m, fun z v le => ?_⟩
    rw [Function.comp_apply, observe, ← dist_eq_norm]
    exact cp_two le (e z)
  filter_upwards [eventually_all.mpr h] with l m
  choose g reg le using m
  exact ⟨H, fin, _, g, hp, reg, covers.change restrict id le⟩

variable [PacketTheory]

lemma exists_lot {P : Lot A → Prop} (k : ∀ᶠ l in fine A, P l)
    (z : SheetDom A) {V : Region p} (hv : IsOpen V) (bd : ↑A.dom.bd ⊆ V) :
    ∃ l, P l ∧ l.atPt = z ∧ ∀ x ∈ l.collar, pt x.val ∈ V := by
  obtain ⟨s, hs, h⟩ := k
  obtain ⟨n, hn, L, rfl⟩ := ((show ∀ᶠ n in atTop, n ∈ s from hs).and
    (SheetTheory.exists_sheet A)).exists
  obtain ⟨core, g⟩ := PacketTheory.exists_core L z V hv bd
  exact ⟨⟨L, core, z, _, g⟩, h hn, rfl, fun _ => id⟩

/-- Exact price comparison on sufficiently prepared stars. -/
lemma price_comparison [Amplifier] (tune : Tuned I R) (hb : b.Valid R S U) :
    ∀ᶠ A in previews S U, ∀ V : Region p, IsOpen V → ↑A.dom.bd ⊆ V →
      ∀ h : Ground p → ℝ, HarmOn A.dom.set h →
      (∀ z : SheetDom A, pt z.val ∈ V → b.price z ≤ h z) →
      ∀ z : SheetDom A, b.price z ≤ h z := by
  have good : ∀ᶠ A in previews S U, A.dom.set ⊆ U ∧ A.Gauged := by
    filter_upwards [preview (S := S) (U := U) Set.finite_empty (by simp)] with A k
    exact ⟨k.1, k.2.1⟩
  filter_upwards [tests hb, good, eventually_all.mpr fun c =>
    (hb.shows c).printsOn tune.inc] with A k ready prints V o bd h harm bed z
  refine iSup₂_le fun m hm => ?_
  have lim : Tendsto (fun ε : ℝ => ((h z + ε + ε + ε + ε : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 (h z : EReal)) := by
    have id : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    apply EReal.tendsto_coe.mpr
    simpa using ((((id.const_add (h z)).add id).add id).add id)
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  have tens (t) := Tension.harmonic f ready.2
    (((hb.score t).mono ready.1).sub (harm.add (harmOn_const ε)))
  obtain ⟨l, ⟨test, tension, poster⟩, eq, col⟩ := exists_lot ((k ε he).and
    ((eventually_all.mpr tens).and (eventually_all.mpr fun c => prints c z _ (hm c)))) z o bd
  subst z
  exact lot_price tune hb he test (fun c => poster c rfl)
    (h := fun x => h x) tension (fun x hx => bed x (col x hx))

end Bill

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template
