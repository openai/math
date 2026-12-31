module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Isle
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.AnalyticPadding
import OAI.Analysis.AsymptoticField.AnalyticBall.Constructions
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Paid
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.StabilityOfSingleAngleFormulas
import OAI.Analysis.AsymptoticField.ConormalBounds.Extras


open OAI.Analysis AsymptoticField.AnalyticBall
open AsymptoticField.AnalyticDisc AsymptoticField.ConormalBounds
open AsymptoticField.GaugeSpace
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace PressureFeedback.NonlinearStack

open AsymptoticField SymbolAlgebra DifferentialLayer Matrix
open scoped FastCol Matrix.Norms.Elementwise

/-!
## Dial estimates

An earlier-angle multiplier (a ratchet) may modulate a launch
voice: in particular this preserves its mean constraint.
For legal settings the rotation multiplier is such a multiplier,
analytic on pointwise discs, and has unit valuation.

Also: the raw wallet is complete for these gauge balls. There is
no charge and no constraint outside the workspace-angles product.
-/

namespace Banner

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}
variable {b : Banner I J} {i : Fin (J + 1)} {x y : Knurl I}

namespace Legal

variable (hx : b.Legal i x)
include hx

lemma lt {z} (hz : z ∈ b.S) : ‖x z‖ < 1 :=
  hx.small.elim fun _ hr => (hr.2 z hz).trans_lt hr.1

lemma unit {z} (hz : z ∈ b.S) : ‖1 + x z‖ = 1 :=
  um_eq_one (by simpa using hx.lt hz)

lemma pos {z} (hz : z ∈ b.S) : 0 < 1 + x z := by
  rw [← neg_lt_iff_pos_add]
  exact col_lt zero_le_one (by rw [norm_neg, norm_one]; exact hx.lt hz)

lemma sq_rotate {z} (hz : z ∈ b.S) : x.rotate z ^ 2 = 1 + x z :=
  sq_csqrt (hx.pos hz).le

lemma norm_rotate {z} (hz : z ∈ b.S) : ‖x.rotate z‖ = 1 := by
  rw [Knurl.rotate, norm_csqrt (hx.pos hz).le, hx.unit hz, Real.sqrt_one]

lemma rotate (hb : b.OK) : b.Ratchet i x.rotate where
  reg := ((RegularOn.const 1).add hx.reg).csqrt (fun _ hz => hx.pos hz)
  loops k p hp := congrArg (fun t => csqrt (1 + t)) (hx.loops k p hp)
  jet := by
    refine ⟨1, fun z hz => ?_⟩
    have h := (JetBound.const 1).add (hx.toNice.cjet hb (fun z hz => (hx.lt hz).le) hz)
    rw [norm_one, max_self] at h
    exact (h.csqrt (hx.pos hz) (hx.unit hz).ge).mono (hx.norm_rotate hz).le
  gated p hp j a ha := congrArg (fun t => csqrt (1 + t)) (hx.gated p hp j a ha)
  early p hp θ θ' h := congrArg (fun t => csqrt (1 + t)) (hx.early p hp θ θ' h)

omit hx in
lemma rotate_disc {X : 𝓡 → Knurl I} (h : ∀ t, ‖t‖ < 1 → b.Legal i (X t))
    {z} (hz : z ∈ b.S) (g : Disc (fun t => X t z)) : Disc (fun t => (X t).rotate z) :=
  let h0 := h 0 (by simp)
  (Disc.csqrt ((Disc.const 1).add g)) (h0.pos hz) fun t ht => by
    rw [(h t ht).unit hz, h0.unit hz]

end Legal

lemma Fits.printZ_mul {w : World I} (h : b.Fits w)
    (hx : b.Nice x) (hy : b.Nice y) :
    w.printZ (x * y) = w.printZ x * w.printZ y :=
  h.world.ext fun _ hp => by
    have u : b.Nice (x * y) := hx.mul hy
    rw [h.printZ u hp, A.mul_apply, h.printZ hx hp, h.printZ hy hp, Pi.mul_apply]

lemma Fits.ratchet {w : World I} (h : b.Fits w) (d) (hx : b.Ratchet i x) :
    (b.score w d).stack.pref i.castSucc (w.printZ x) :=
  ⟨(h.early d hx.toNice).mpr hx.early, (h.gated d hx.toNice).mpr hx.gated⟩

lemma Ratchet.voice_mul (hb : b.OK) (hx : b.Ratchet i x) (hy : b.Voice i y) :
    b.Voice i (x * y) where
  toNice := hx.toNice.mul hy.toNice
  compact p hp h := by rw [Pi.mul_apply, hy.compact p hp h, mul_zero]
  gated p hp j a ha := congrArg₂ (· * ·) (hx.gated p hp j a ha) (hy.gated p hp j a ha)
  early p hp θ θ' h := congrArg₂ (· * ·)
    (hx.early p hp θ θ' (fun k hk => h k (lt_trans hk Fin.castSucc_lt_succ)))
    (hy.early p hp θ θ' h)
  mean := by
    have h := hb.fits
    have u : b.Nice (x * y) := hx.toNice.mul hy.toNice
    apply (h.mean 1 u).mp
    rw [h.printZ_mul hx.toNice hy.toNice,
      Score.avg_mul ((h.ratchet 1 hx).1.slow),
      (h.voice 1 hy).2.2, mul_zero]

lemma Fits.disc_printZ {w : World I} (h : b.Fits w)
    {X : 𝓡 → Knurl I} (hx : ∀ t, ‖t‖ < 1 → b.Nice (X t))
    (hp : ∀ z ∈ b.S, Disc (fun t => X t z)) :
    Disc (fun t => w.printZ (X t)) :=
  h.world.disc_iff.mpr fun _ he => (hp _ (h.mem he)).congr fun t ht => (h.printZ (hx t ht) he).symm

open Filter Topology

/-! ## Completeness

Nice functions are closed under uniform limits here: we can take the
limit of their printed symbols in the complete algebra.
-/

lemma Nice.of_lim (hb : b.OK) {u : ℕ → Knurl I}
    (hu : ∀ n, b.Nice (u n)) (hl : TendstoUniformlyOn u x atTop b.S) : b.Nice x := by
  let g n := b.player.printZ (u n)
  have hf := hb.fits
  have c : CauchySeq g := by
    refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hl.uniformCauchySeqOn _ (half_pos he)
    refine ⟨N, fun m hm n hn => (dist_eq_norm ..).trans_lt (lt_of_le_of_lt
      (hf.world.norm_le.mpr ?_) (half_lt_self he))⟩
    intro p hp
    rw [A.sub_apply, hf.printZ (hu m) hp, hf.printZ (hu n) hp, ← dist_eq_norm]
    exact (hN m hm n hn _ (hf.mem hp)).le
  obtain ⟨f, hf'⟩ := cauchySeq_tendsto_of_complete c
  refine hf.nice_of_eq (fun _ => le_rfl) f fun p hp => ?_
  have ev := (evaluate (w := b.player) (b.player.here p)).continuous
  exact tendsto_nhds_unique_of_eventuallyEq ((ev.tendsto f).comp hf') (hl.tendsto_at (hf.mem hp))
    (Eventually.of_forall fun n => hf.printZ (hu n) hp)

lemma Ratchet.of_lim (hb : b.OK) {u : ℕ → Knurl I}
    (hu : ∀ n, b.Ratchet i (u n)) (hl : TendstoUniformlyOn u x atTop b.S) : b.Ratchet i x :=
  ⟨Nice.of_lim hb (fun n => (hu n).toNice) hl,
    fun p hp j a ha => tendsto_nhds_unique_of_eventuallyEq
      (hl.tendsto_at ⟨hp.1, trivial⟩) (hl.tendsto_at hp)
      (Eventually.of_forall fun n => (hu n).gated p hp j a ha),
    fun p hp θ θ' he => tendsto_nhds_unique_of_eventuallyEq
      (hl.tendsto_at ⟨hp, trivial⟩) (hl.tendsto_at ⟨hp, trivial⟩)
      (Eventually.of_forall fun n => (hu n).early p hp θ θ' he)⟩

/-- Single-slot wallet. -/
@[expose] def purse (b : Banner I J) (i : Fin (J + 1)) (speed : ℝ) :
    AnalyticGauge (Knurl I) where
  B x r := b.Ratchet i x ∧ ∀ z ∈ b.S, ‖x z‖ ≤ speed * r
  Plot := b.DiscKnurl

lemma OK.purse_good (hb : b.OK) (i) {speed} (hs : 0 ≤ speed) :
    (b.purse i speed).Good :=
  AnalyticGauge.Sealed.upgrade (AnalyticGauge.good_fields 𝓡 b.S)
    (.pred (P := b.Ratchet i) Ratchet.zero
      (fun _ _ => Ratchet.add) (fun _ => Ratchet.smul)
      (fun _ _ _ _ hl hu => Ratchet.of_lim hb hu (AnalyticGauge.uniform_of_lim hl)))
    hs (fun _ _ => and_comm)

lemma OK.wallet_good (hb : b.OK) {speed} (hs : ∀ i, 0 ≤ speed i) :
    (b.wallet speed).Good :=
  AnalyticGauge.good_pi fun i => hb.purse_good i (hs i)

end Banner

/-! ## The launch symbol for a voice

Given the world-bundle compatibility, a scalar voice of the static
choir gives appropriate launch data for a slot of the dynamic solver:
the symbol of a vertical covector, normalized at working depth.
See Badge for its role in trajectory restoration.
-/

section

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]
variable {J : ℕ} {w : World I} {b : Banner I J} {g : Banner.Z I → 𝓡}

lemma World.vertical_all {P : w.Sym → Prop}
    (v : P (w.printZ g)) (z : P 0) (j) : P (w.vertical g j) := by
  unfold vertical
  rw [Pi.single_apply]
  split <;> assumption

namespace Banner.Fits

variable (h : b.Fits w)
include h

lemma vertical_eval (v : b.Nice g) {a} (ha : a ∈ w.S) :
    A.vec (w.here a) (w.vertical g) = g a.2 • asymptoticUnitVec 2 := by
  funext j
  by_cases e : j = 2 <;> simp [A.vec_apply, World.vertical, asymptoticUnitVec, e, h.printZ v ha]

lemma vertical_static (v : b.Nice g) (j) : A.Static (w.vertical g j) :=
  World.vertical_all (h.static v) (map_zero A.start) j

/-- The launch symbol meets the prefix, support, time-independence
and angular mean-zero requirements at depth d. -/
lemma launch {i : Slot J} (d : 𝓡) (v : b.Voice i g) :
    let s := (b.score w d).stack
    let a := Pi.single 2 (d⁻¹ • w.printZ g)
    DifferentialLayer.VPred (s.compactAt i.succ) a ∧ s.LaunchCov i a := by
  let s := b.score w d
  obtain ⟨p, k, r⟩ := h.voice d v
  have pref : DifferentialLayer.VPred (s.stack.pref i.succ) (w.vertical g) :=
    World.vertical_all p (s.pref_const _ 0)
  have core : DifferentialLayer.VPred s.Seal (w.vertical g) := World.vertical_all k s.seal_zero
  have mean : ∀ j, (s.cell i).avg (w.vertical g j) = 0 :=
    World.vertical_all (P := fun x => (s.cell i).avg x = 0) r (map_zero _)
  rw [Pi.single_smul', ← World.vertical]
  refine ⟨fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩
  · exact ⟨Score.pref_mul (s.pref_const _ d⁻¹) (pref j), Score.Seal.mul _ (core j)⟩
  · exact (s.smul_init (i := i) d⁻¹ _).trans (congrArg _ (h.vertical_static v.toNice j))
  · change (s.cell i).avg (d⁻¹ • w.vertical g j) = 0
    rw [s.smul_avg, mean, smul_zero]

lemma launch_one {i} (v : b.Voice i g) :
    let s := (b.staff w).stack
    DifferentialLayer.VPred (s.compactAt i.succ) (w.vertical g) ∧ s.LaunchCov i (w.vertical g) := by
  simpa only [World.vertical, inv_one, one_smul] using h.launch 1 v

lemma vertical_launch {i} (v : b.Voice i g) :
    SingleAngleGeometry.Launch (b.staff w) i (w.vertical g) :=
  ⟨(h.launch_one v).1, (h.launch_one v).2.2⟩

end Banner.Fits
end

/-! ## Jar effects -/

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {w : World I}
variable {b : Banner I J} {l : Pantry w} {i : Slot J} {a : ℝ}

namespace Jar
section

variable (j : Jar w) (b : Banner I J) (l : Pantry w) (t : Terms J) (i : Slot J)
local notation "s" => b.staff w

/-- Particular use: supplied with a leading parent deformation. -/
structure Fit (x : Knurl I) (F : DifferentialLayer.Defo w.Sym) : Prop
    extends j.cup.Fits s i (j.m x) F where
  ready :
    (j.seat x F).Ready l.stock ((s).cell i) ((s).stack.compactAt i.succ) (t.p i) t.q
  rep {B} : B.F i.castSucc = F → B.seat i = j.seat x F → j.cup.Rep s B i

/-- Jar used with one dial. -/
structure Play (a : ℝ) (x : Knurl I) : Prop where
  voice : b.Voice i (j.reed.voice x)
  volume : ∀ z ∈ b.S, ‖j.reed.voice x z‖ = ‖j.reed.v z‖
  loud : ∀ z ∈ b.S, ‖j.reed.voice x z‖ ≤ Real.exp a
  launch : SingleAngleGeometry.Launch s i (j.m x)
  slot : j.cup.SlotFacts s i (j.m x)
  stroke {z} :
    z.1 ∈ w.W → (s).Active i z → j.cup.StrokeFacts (j.m x) z
  quiet {z} :
    z.1 ∈ w.W → ¬ (s).Active i z → j.cup.Quiet (j.m x) z
  F_bound : l.stock.F.B (j.offset x) a
  v_bound : l.stock.v.B (j.cup.v (j.m x)) a
  load_bound : l.stock.S.B (j.load x) t.q
  via : l.stock.S.Cost l.stock.S (j.cup.via (j.m x)) t.q
  fit {F} :
    j.cup.Suits s i F → l.stock.F.B F (t.p i) → j.Fit b l t i x F

structure Marked (M : Mark w.Sym) (x : 𝓡 → Knurl I) : Prop where
  voice : b.DiscKnurl (fun z => j.reed.voice (x z))
  knob : M.knob.ok (fun z => j.knob (x z))
  back : M.Back l.stock ((s).cell i) ((s).stack.compactAt i.succ) (fun z => j.back (x z))
  offset : M.defo.ok (fun z => j.offset (x z))

end
end Jar

/-- Quiet on an inactive aperture. -/
lemma SingleAngleGeometry.SlotFacts.quiet {u : SingleAngleGeometry w} {s : Score w J} {m z} (h : u.SlotFacts s i m)
    (hw : w.OK) (hz : z.1 ∈ w.W) (ha : ¬s.Active i z) : u.Quiet m z :=
  u.quiet m hw hz (fun _ ht => (h.dormant hz ha ht).2.1)

/-- Scaling of a cup by a static multiplier not seen by its tick. -/
theorem SingleAngleGeometry.scale (u : SingleAngleGeometry w) (m : DifferentialLayer.Vec w.Sym)
    {r : w.Sym} (hr : A.Static r) (hd : u.d r = 0) :
    u.d ∘ (r • m) = r • (u.d ∘ m) ∧
    u.offset (r • m) = r • u.offset m ∧
    u.load (r • m) = r ^ 2 • u.load m := by
  have D : u.d ∘ (r • m) = r • (u.d ∘ m) := by
    funext j
    change u.d (r * _) = _
    rw [Derivation.leibniz, hd, smul_zero, add_zero]
    rfl
  have P (f : DifferentialLayer.Vec w.Sym) : A.prim ∘ (r • f) = r • (A.prim ∘ f) :=
    funext fun _ => hr.prim_mul _
  have T (f : DifferentialLayer.Vec w.Sym) : u.tangent (r • f) = r • u.tangent f := by
    simp only [tangent, mulVec_smul, P, smul_sub]
  refine ⟨D, ?_, ?_⟩
  · apply Prod.ext
    all_goals
      simp only [offset, N, n, Prod.smul_fst, Prod.smul_snd, D, T, P,
        mulVec_smul, smul_vecMulVec, mul_smul_comm, smul_add]
  · unfold load v
    rw [T, mulVec_smul, smul_vecMulVec, vecMulVec_smul, sq, mul_smul]

theorem Stock.OK.test_smul {s : LayerSplice.Stock w.Sym} (h : (Stock.OK s))
    {r y a b p q} (hr : (s.test 0 0).B r p) (hy : (s.test a b).B y q) :
    (s.test a b).B (r * y) (p + q) := by
  simpa only [zero_add] using h.mul hr hy

namespace Jar.Issue

variable {j : Jar w} {t : Terms J}
  (h : j.Issue b l t i a) {x : Knurl I} (hx : b.Legal i x)
local notation "s" => b.staff w
local notation "r" => w.printZ (j.reed.turn x)

include h

theorem scoreOK : (s).OK := h.fits.score one_pos

theorem settles : j.cup.Settles := by
  obtain ⟨_, _, _, _, _, hp, _⟩ := h.bill
  exact hp.mild.settles

section
include hx

theorem turn : b.Ratchet i (j.reed.turn x) := by
  unfold Reed.turn
  split
  · exact hx.rotate h.ok
  · exact .one

theorem voice_turn : b.Voice i (j.reed.voice x) := (h.turn hx).voice_mul h.ok h.voice

omit h in
theorem unit_turn (z) (hz : z ∈ b.S) : ‖j.reed.turn x z‖ = 1 := by
  unfold Reed.turn
  split
  · exact hx.norm_rotate hz
  · exact norm_one

theorem m_turn : j.m x = r • j.m 0 := by
  unfold m World.vertical
  rw [Reed.voice_zero, Reed.voice,
    h.fits.printZ_mul (h.turn hx).toNice h.voice.toNice]
  rw [← Pi.single_smul']; rfl

theorem scale :
    j.cup.d ∘ j.m x = r • (j.cup.d ∘ j.m 0) ∧
    j.offset x = r • j.offset 0 ∧ j.load x = r ^ 2 • j.load 0 := by
  unfold offset load
  rw [h.m_turn hx]
  apply SingleAngleGeometry.scale _ _ (h.fits.static (h.turn hx).toNice)
  apply daAngle_indep
  apply (h.fits.ratchet 1 (h.turn hx)).1 j.cup.tick
  rw [h.good.tick]

omit hx in
theorem mark {X : 𝓡 → Knurl I} (hl : ∀ z, ‖z‖ < 1 → b.Legal i (X z))
    (hd : b.DiscKnurl X) : j.Marked b l i (Mark.analytic w.Sym) X := by
  have dv : b.DiscKnurl (fun z => j.reed.voice (X z)) := by
    intro y hy
    apply Disc.mul _ (Disc.const _)
    unfold Reed.turn
    by_cases hw : j.reed.weak
    · simp only [ite_eq_left hw]
      exact Banner.Legal.rotate_disc hl hy (hd y hy)
    · simp only [ite_eq_right hw]
      exact Disc.const _
  have dm : (Mark.analytic w.Sym).vec.ok (fun z => j.m (X z)) := by
    intro k
    change Disc (fun z => j.m (X z) k)
    by_cases e : k = 2
    · simp only [m, World.vertical, e, Pi.single_eq_same]
      exact h.fits.disc_printZ (fun z hz => (h.voice_turn (hl z hz)).toNice) dv
    · simp only [m, World.vertical, Pi.single_eq_of_ne e]
      exact Disc.const _
  have g := SingleAngleGeometry.Station.analytic ⟨h.good, h.scoreOK, h.settles⟩
  exact ⟨dv, ⟨dm, g.X dm⟩,
    fun _ _ hu _ => ⟨fun _ => Disc.const _, g.undo dm hu⟩, g.offset dm⟩

end

/-! ### Prices -/

variable [PantryAPI]

theorem test {p} (hv : b.Ratchet i x) (hp : ∀ z ∈ b.S, ‖x z‖ ≤ Real.exp p) :
    (l.stock.test 0 0).B (w.printZ x) p := by
  apply h.toHeading.test hv.toNice
  · exact h.tame fun _ hi => (h.fits.ratchet 1 hv).1 _ (Fin.castSucc_lt_succ.le.trans hi)
  · simpa [Pantry.price, Pantry.weight] using fun _ _ => hp

include hx

theorem cheap {c} (hc : j.cup.Cheap l.stock c (j.m 0)) :
    j.cup.Cheap l.stock c (j.m x) := by
  have hr : (l.stock.test 0 0).B r 0 :=
    h.test (h.turn hx) fun z hz => (unit_turn (j := j) hx z hz).trans_le Real.exp_zero.ge
  have aux {y} (hy : l.stock.m.B y c) : l.stock.m.B (r • y) c := by
    intro k
    simpa only [zero_add, Pi.smul_apply, smul_eq_mul] using h.pantry.kit.stockOK.test_smul hr (hy k)
  constructor
  · rw [h.m_turn hx]; exact aux hc.base
  · intro k
    rw [(h.scale hx).1, smul_comm]
    exact aux (hc.fast k)

theorem play : j.Play b l t i a x := by
  obtain ⟨p, c, tp, tq, ta, hp, hc⟩ := h.bill
  have paid : j.cup.Paid s i l.stock p c := ⟨hp, h.scoreOK, h.good⟩
  have vt := h.voice_turn hx
  have m := h.fits.vertical_launch vt
  have g := h.cheap hx hc
  have bill := paid.bill m g
  have slot := paid.station.slot m
  have dF := bill.offset.mono ta
  refine ⟨vt, ?_, ?_, m, slot, fun hz ha => paid.station.strokeFacts hz ha _,
    slot.quiet h.world, ?_, bill.v.mono ta, bill.load.mono tq, bill.via.mono tq, ?_⟩
  · intro z hz
    rw [Reed.voice, Pi.mul_apply, norm_mul, unit_turn (j := j) hx z hz, one_mul]
  · apply (h.fits.norm_printZ (h.voice_turn hx).toNice).mp
    have v := g.base 2
    rw [Jar.m, World.vertical, Pi.single_eq_same] at v
    apply hp.stock.bound
    have le : c ≤ tax c := le_mul_of_one_le_left hp.pos.le (by norm_num)
    exact hp.stock.weaken (v.mono (le.trans ta)) (by decide) (by decide)
  · exact ⟨fun k d => hp.stock.weaken (dF.1 k d) (by decide) (by omega),
      fun k d => hp.stock.weaken (dF.2 k d) (by decide) (by omega)⟩
  · intro F hs hf
    refine ⟨slot.fits hs, bill.ready hs hf tp tq, ?_⟩
    intro B hF he
    have hm : B.m i = j.m x := congrArg Seat.m he
    exact ⟨h.good, h.settles, hm.symm ▸ m, hF.symm ▸ hs, by rw [he, hm, hF]; rfl⟩

theorem lip {y p} (hy : b.Legal i y) (hp : ∀ z ∈ b.S, ‖x z - y z‖ ≤ Real.exp p) :
    l.stock.F.B (j.offset x - j.offset y) (p + a) := by
  have cost : (l.stock.test 0 0).B (r - w.printZ (j.reed.turn y)) p := by
    have hd : b.Ratchet i (j.reed.turn x - j.reed.turn y) := by
      rw [sub_eq_add_neg, ← neg_one_smul 𝓡 (j.reed.turn y)]
      exact (h.turn hx).add ((h.turn hy).smul _)
    have eq : r - w.printZ (j.reed.turn y) = w.printZ (j.reed.turn x - j.reed.turn y) :=
      h.world.ext fun _ hz => by
        rw [A.sub_apply, h.fits.printZ (h.turn hx).toNice hz, h.fits.printZ (h.turn hy).toNice hz,
          h.fits.printZ hd.toNice hz, Pi.sub_apply]
    rw [eq]
    apply h.test hd
    intro z hz
    rw [Pi.sub_apply]
    unfold Reed.turn
    split
    · have le : 1 ≤ ‖x.rotate z + y.rotate z‖ := by
        rw [← hx.norm_rotate hz]
        exact AsymptoticField.norm_mono (csqrt_nonneg _) (le_add_of_nonneg_right (csqrt_nonneg _))
      apply (le_mul_of_one_le_left (norm_nonneg _) le).trans
      rw [← norm_mul, ← sq_sub_sq, hx.sq_rotate hz, hy.sq_rotate hz, add_sub_add_left_eq_sub]
      exact hp z hz
    · rw [sub_self, norm_zero]
      exact (Real.exp_pos p).le
  rw [(h.scale hx).2.1, (h.scale hy).2.1, ← sub_smul]
  have v := (h.play .zero).F_bound
  exact ⟨fun k d => h.pantry.kit.stockOK.test_smul cost (v.1 k d),
    fun k d => h.pantry.kit.stockOK.test_smul cost (v.2 k d)⟩

end Jar.Issue

end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
