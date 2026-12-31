module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Charter
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Datebook
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Statement
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Counter
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.StockForRecognitionAtConstantDepth
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Paid

/-!
# P: issuing, selling and playing the two-island program

From the concerts (using depth-weighted prices)
to the full service (flat prices), peeling inputs and reed
identification at replay. Both P islands sell; zero seam.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.RP

open PressureFeedback NonlinearStack Analysis.AsymptoticField Set Cadence Formation
open scoped FastCol
open Real (log exp)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhase (pr)
open HarmonicTransfer (FarApart)
open Material (Farm)

theorem concert [Chamber.Theory] :
    WStep (FarApart Datebook Anchored Shape CastTicket OnStage) (: Concert) := by
  filter_upwards with p
  intros
  have tu (i) : p.B 362.5 ≤ discountTerms.p i := le_rfl
  have tv : p.B 362.5 ≤ discountTerms.q := le_rfl
  have tax : 1000000 ^ (5 + 1) * p.B 362.4 ≤ p.B 362.5 := by separate
  have price : basement.stock.F.B A (p.B 362.4) := Anchored.price.mono (by separate)
  exact ⟨
    Chamber.playP Shape.basement Datebook.q0 Datebook.tame tax tu tv
      CastTicket.f_ticket OnStage.focus le_rfl
      CastTicket.f_base Anchored.follows price Shape.pref (Fin.zero_le _),
    Chamber.playP Shape.basement Datebook.q0 Datebook.tame tax tu tv
      CastTicket.h_ticket OnStage.halo le_rfl
      CastTicket.h_base Anchored.follows price Shape.pref (Fin.zero_le _)⟩

/-!
## Using P jars with flat stock

We assembled slots using prices with depth
weights continuing all the way through the P era, at
cheap cost well within the budget of a P slot. Now
give up the depth weights to use flat prices. Loss:
fixed powers of the comparison depth (ceiling of order 451).

The condition for solving the retarded tangent correction
is mildness (`SingleAngleGeometry.Mild`). **Keep** the auxiliary
stock for this test: we don't need to be able to price
a contraction directly in flat pantry.

Also keep voice volume directly from the cheap
prices: it does not have to be paid for by
comparison depth.
-/

section
variable [Scale] [p : Params] [Calendar] [BannerID]

/-- Discounted jar price within the solver pricing.
In particular enough room to run the peeling test. -/
structure Light (j : Jar world) : Prop where
  priced : j.cup.Priced pantry.stock (p.B 458) (p.B 458)
  cheap : j.cup.Cheap pantry.stock (p.B 458) (j.m 0)
  loud : ∀ z ∈ banner.S, ‖j.reed.v z‖ ≤ PolarPhase.pr 363

variable [Material.Farm]

abbrev coast (u : Isle world 5) (i : Slot 5) := u.shore ⊆ yard 6.28 ∧ Light (u.jar i)

/-- Through the final tray, including peeling prices. -/
abbrev Duet [Harp] :=
  arrangement.Launchpad banner pantry terms (p.B 459) coast (arrangement.cut .O)

end

section

variable [Scale] [p : Params]
wvariable Datebook Shape

private theorem dry : pantry.Dry :=
  ⟨Shape.heading.pantry, fun _ _ => congrFun Datebook.r _, Datebook.q0,
    Datebook.stars, Datebook.tame⟩

variable [PantryAPI]

-- Compare day prices (basement → flat, then the converse).
private theorem compare {a b i j : ℤ} {f x y}
    (h : ∀ t ∈ world.U, basement.price a b x t ≤ exp y)
    (hf : (basement.stock.test a b).B f x) :
    (pantry.stock.test i j).B f y := by
  obtain ⟨⟨h₁, h₂, h₃⟩, day⟩ := Shape.basement.pantry.kit.test.mp hf
  refine Shape.heading.pantry.kit.test.mpr ⟨⟨h₁, h₂, h₃⟩, fun t ht => ?_⟩
  rw [dry.price ht]
  exact (day t ht).mono (h t ht)

private theorem compare_rev {a b i j : ℤ} {f x y}
    (h : ∀ t ∈ world.U, exp x ≤ basement.price a b y t)
    (hf : (pantry.stock.test i j).B f x) :
    (basement.stock.test a b).B f y := by
  obtain ⟨⟨h₁, h₂, h₃⟩, day⟩ := Shape.heading.pantry.kit.test.mp hf
  refine Shape.basement.pantry.kit.test.mpr ⟨⟨h₁, h₂, h₃⟩, fun t ht => ?_⟩
  have ht' := day t ht
  rw [dry.price ht] at ht'
  exact ht'.mono (h t ht)

/-- Operators priced at *zero weight* in the basement:
we can use this same bound in every flat test. -/
private theorem op {F c d} (a b)
    (h : (basement.stock.test 0 0).Cost (basement.stock.test 0 0) F c)
    (le : c ≤ d) :
    (pantry.stock.test a b).Cost (pantry.stock.test a b) F d :=
  fun _ r hf => compare (fun _ _ => by simp [Pantry.price, Pantry.weight])
    (h.mono le (compare_rev (y := r) (fun _ _ => by simp [Pantry.price, Pantry.weight]) hf))

end

section
variable [Scale] [p : Params]
wvariable FarApart GridOK Depth₁ Datebook

private theorem weight {a b : ℤ} (t) (h : |a + b| ≤ 5) :
    |basement.weight a b t| ≤ p.B 452 := by
  have q : basement.q t = basement.r t := by
    rw [Pantry.q, show basement.q0 = 0 from Datebook.q0, add_zero]
  have r : basement.r t = log (d₁ nodeStar t) := congrFun Datebook.depth t
  have lo := one_d t
  have hi := d_price t
  rw [Pantry.weight, q, ← add_mul, abs_mul, r, abs_of_nonneg (Real.log_nonneg lo)]
  have hs : |(a : ℝ) + b| ≤ 5 := by exact_mod_cast h
  refine (mul_le_mul hs
    ((Real.log_le_log (zero_lt_one.trans_le lo) hi).trans_eq (Real.log_exp _))
    (Real.log_nonneg lo) (by norm_num)).trans ?_
  tfast

wvariable Shape
variable [PantryAPI]

-- For bounded total degree in the depth, go between the two stocks at cost 452.
private theorem up {a b f x y} (hf : (basement.stock.test a b).B f x)
    (le : x + p.B 452 ≤ y) (small : |a + b| ≤ 5) :
    (pantry.stock.test a b).B f y := by
  refine compare (fun t _ => Real.exp_le_exp.mpr ?_) hf
  linarith [(abs_le.mp (weight t small)).1]

private theorem down {a b f x} (hf : (pantry.stock.test a b).B f x)
    (small : |a + b| ≤ 5) :
    (basement.stock.test a b).B f (x + p.B 452) := by
  refine compare_rev (fun t _ => Real.exp_le_exp.mpr ?_) hf
  linarith [(abs_le.mp (weight t small)).2]

/-- Basement mildness could itself use auxiliary stock. Maintain
it; just reprice entry and exit. -/
private theorem mild {u : SingleAngleGeometry world} {c d}
    (h : u.Mild basement.stock c) (le : c + p.B 452 ≤ d) : u.Mild pantry.stock d := by
  rcases h with small | ⟨g, t, ht, w, enter, exit⟩
  · exact Or.inl small
  refine Or.inr ⟨g, t, by linarith [p.B_pos 452], w, ?_, ?_⟩
  · intro x r hx
    have b : basement.stock.m.B x (r + p.B 452) :=
      fun j => down (hx j) (by fin_cases j <;> decide)
    exact (enter b).mono (by linarith)
  · intro x r hx j
    exact up (exit hx j) (by linarith) (by fin_cases j <;> decide)

private theorem reprice {u : SingleAngleGeometry world} {x c d m}
    (h : u.Priced basement.stock x c) (le : x + p.B 452 ≤ d)
    (cheap : u.Cheap basement.stock c m) :
    u.Priced pantry.stock d d ∧ u.Cheap pantry.stock d m := by
  have cheap_le : c + p.B 452 ≤ d := by linarith [h.le]
  have hx : x ≤ d := by linarith [p.B_pos 452]
  have hc : c ≤ d := h.le.trans hx
  refine ⟨{ stock := Shape.setup.stock
            pos := h.pos.trans_le hc
            le := le_rfl
            k := fun j => up (h.k j) le (by decide)
            r := fun j => up (h.r j) le (by fin_cases j <;> decide)
            F := ⟨fun i j => up (h.F.1 i j) cheap_le (by fin_cases j <;> decide),
                  fun i j => up (h.F.2 i j) cheap_le (by fin_cases j <;> decide)⟩
            P := fun i j => up (h.P i j) cheap_le (by decide)
            mild := mild h.mild cheap_le
            avg := fun a b => op a b (h.avg 0 0) hc
            prim := fun a b _ => op a b (h.prim 0 0 (by decide)) hc
            anti := fun a b => op a b (h.anti 0 0) hx
            d := fun a b => op a b (h.d 0 0) hx }, ?_⟩
  exact ⟨fun j => up (cheap.base j) cheap_le (by fin_cases j <;> decide),
    fun k j => up (cheap.fast k j) cheap_le (by fin_cases j <;> decide)⟩

private theorem reissue {j : Jar world} {i}
    (h : j.Issue banner basement discountTerms i (p.B 362.5)) :
    j.Issue banner pantry terms i (p.B 459) ∧ Light j := by
  obtain ⟨x, c, hx, _, _, priced, cheap⟩ := h.bill
  have le : x + p.B 452 ≤ p.B 458 := by
    change tax x ≤ p.B 362.5 at hx
    have h₁ : p.B 362.5 + p.B 452 ≤ p.B 458 := by tfast
    unfold tax at hx
    linarith [p.B_pos 362.5]
  have pay := reprice priced le cheap
  refine ⟨⟨Shape.heading, h.voice, h.good, h.tame,
    p.B 458, p.B 458, ?_, ?_, ?_, pay⟩, pay.1, pay.2, ?_⟩
  · change _ ≤ p.B 462; tfast
  · tfast
  · tfast
  · intro z hz
    rw [← j.reed.voice_zero]
    exact ((h.play .zero).loud z hz).trans (by tfast)

private theorem lane {u : Isle world 5} {lo hi}
    (h : u.Ready banner basement discountTerms (p.B 362.5) hi)
    (start : u.start = lo) (shore : u.shore ⊆ yard 6.28) :
    Lane banner pantry terms (p.B 459) coast u lo hi where
  start := start
  ready i h₁ h₂ :=
    let k := h i h₁ h₂
    ⟨(reissue k.issue).1, k.ref, k.shore, k.apart⟩
  also i h₁ h₂ := ⟨shore, (reissue (h i (start.le.trans h₁) h₂).issue).2⟩

end

/-! ## Two island splice, over A and with zero seam -/

section

variable [Scale] [Calendar] [BannerID] [Harp]

abbrev planned : Tree := ⟨arrangement.program banner⟩

lemma reserve_base x : arrangement.reserve.ref x 0 = A :=
  Isle.ref_start arrangement.reserve x

variable [p : Params]
wvariable CastTicket

lemma inner_shore : isleI.shore = yard 6.23 \ yard 6.21 := CastTicket.f_shore
lemma outer_shore : isleO.shore = yard 6.16 := CastTicket.h_shore
lemma inner_base : isleI.base = A := CastTicket.f_base
lemma outer_base : isleO.base = A := CastTicket.h_base

lemma apart : Disjoint isleO.shore isleI.shore := by
  rw [inner_shore, outer_shore]
  exact disjoint_right.mpr fun _ hi ho => hi.2 (yard_mono (by norm_num) ho)

lemma no_seam x : arrangement.seam x = 0 := by
  change arrangement.reserve.ref x 0 - isleO.base = 0
  rw [reserve_base, outer_base, sub_self]

wvariable FarApart Datebook Shape Anchored Ink Concert GridOK Depth₁
variable [PantryAPI]

theorem duet : Duet := by
  have none (i : Slot 5) : ¬ i.succ ≤ arrangement.m := (Fin.succ_pos i).not_ge
  refine {
    setup := Shape.setup
    pan := Shape.heading
    ell := Ink.surface.ell
    budget i := by change _ ≤ p.B 462; tfast
    plays h := h
    sales := ?_
    order := by change (0 : Node 5) < 2; decide
    first := ⟨rfl, fun i _ e => ((none i) e).elim, fun i _ e => ((none i) e).elim⟩
    pref := Shape.pref
    cost := Anchored.flat
    middle := ?_
    last := ?_
    drift := ?_
  }
  · intro t i hi
    cases t
    · exact (Finset.notMem_empty i hi).elim
    · obtain rfl := Finset.mem_singleton.mp hi
      exact ⟨rfl, by change (2 : Node 5) ≤ 5; decide, fun _ => rfl⟩
    · obtain rfl := Finset.mem_singleton.mp hi
      exact ⟨rfl, le_rfl, fun _ => rfl⟩
  · intro _
    have shore : isleI.shore ⊆ yard 6.28 := by
      rw [inner_shore]
      exact fun _ hz => yard_mono (by norm_num) hz.1
    exact ⟨lane Concert.focus.ready CastTicket.f_start shore, inner_base, disjoint_bot_right⟩
  · intro _
    have shore : isleO.shore ⊆ yard 6.28 := by
      rw [outer_shore]
      exact yard_mono (by norm_num)
    have pref := DifferentialLayer.DPred.mono Shape.pref
      (fun _ => DifferentialLayer.Stack.Structure.pref_mono Shape.setup.toStructure (Fin.zero_le 2))
    exact ⟨lane Concert.halo.ready CastTicket.h_start shore,
      outer_base.symm ▸ pref, outer_base.symm ▸ Anchored.flat, apart⟩
  · intro _ _ _ _ _
    rw [no_seam]
    exact pantry.stock.F.zero

end

/-!
## P service and recognition inputs

Sell through both probes. Share by tray for `Service`,
whole leader for the broker deals. The broker works around any
playable dial, hence in particular the one recovered after
the E phases are evaluated.

The P replay will also need, for that dial setting, the
**same** single-angle pivots as inputs for peeling. The
price slack in `Light` buys these checks too.
-/

attribute [local instance] planned

open DifferentialLayer

namespace Duet

variable [Scale] [p : Params] [Calendar] [BannerID] [Harp]
    [Material.Farm] [Isle.Theory] [PantryAPI] (h : Duet)
include h

wvariable FarApart
section
wvariable Datebook Shape

theorem pivot : PivotSheet := by
  let u := pantry.raw
  have flat : pantry.stock = LayerSplice.Stock.flat u := dry.flat
  have ok : score.OK := h.pan.fits.score zero_lt_one
  have card i := h.pass i (Fin.le_last _)
  have low (i) : (arrangement.jar i).cup.Paid score i
    (LayerSplice.Stock.flat u) (p.B 458) (p.B 458) :=
    ⟨flat ▸ (card i).also.2.priced, ok, (card i).step.issue.good⟩
  have cheap (i x) (hx : banner.Plays 6 x) :
      (arrangement.jar i).cup.Cheap (LayerSplice.Stock.flat u)
        (p.B 458) ((arrangement.jar i).m (x i)) :=
    flat ▸ (card i).step.issue.cheap (hx i (Fin.le_last _)) (card i).also.2.cheap
  refine ⟨flat, ?_, ?_, ?_⟩
  · intro i
    have cell := h.setup.cell i
    rw [flat] at cell
    refine (low i).curlLift cell ?_ (by tfast)
    exact lt_trans (show _ < tax (p.B 462) by tfast) (h.setup.terms.tax_lt_a i)
  · intro x hx F i X hX
    have f := (h.fit hx i (Fin.le_last _)).toFits
    have latch := congrArg (Prod.mk (0 : DifferentialLayer.Vec world.Sym)) (f.left (SPred.pref hX))
    exact latch
  · intro x hx F i
    have play := h.play hx i (Fin.le_last _)
    have d := (low i).detects (h.suits hx i (Fin.le_last _)) play.launch (cheap i x hx)
      (show _ ≤ p.B 462 by tfast)
    exact d

end

wvariable Hosted StressInverse.Law ApertureScript.Badged ApertureScript.CounterRP

theorem purpose [SolverTheory] : Purpose := by
  have good : wallet.Good := h.pan.ok.wallet_good speed_nonneg
  have phase (t) := h.mono (j := arrangement.cut t) (Fin.le_last _)
  have card i := h.pass i (Fin.le_last _)
  have service t := (phase t).service (tariff t) speed (Real.exp_pos _).le
    (fun i _ => (card i).also.2.loud)
  refine ⟨good, fun e hx => Banner.Plays.mono hx (cut_mono e),
    fun hx b => Banner.Plays.step hx b (speed_room _), service, ?_, ?_⟩
  · intro x hx
    obtain ⟨m, mask, armor⟩ := Hosted.loaded _ ApertureScript.Badged.stationP
    have fund (t) : ∀ i ∈ wares t, ApertureScript.speedRP i ≤ speed i := by
      intro i hi
      have enabled : ∀ t, ∀ i ∈ wares t, i = 1 ∨ i = 5 := by decide
      exact (ite_eq_left (enabled t i hi)).ge
    exact ⟨m, mask, fun S w slow fast => Motor.Deal.add Hosted.desk_world.office good
      (h.deal separated cut_mono le_rfl hx speed_nonneg (ApertureScript.CounterRP.halo S slow)
        (fund .O) _)
      (h.deal (t := Tray.B) separated cut_mono (by decide) hx speed_nonneg
        (ApertureScript.CounterRP.focus m mask armor w fast) (fund .B) _)⟩
  · intro t x hx i e z hz off
    have p := (phase t).play hx i e
    have start := h.pan.fits.start_mem hz
    have ev := h.pan.fits.vertical_eval p.voice.toNice start
    have inactive : ¬ banner.Active i z := fun a =>
      off ((card i).also.1 ((card i).step.shore start.2.1 a))
    have zero := (p.slot.dormant start.2.1 inactive start.1).1
    have g := congrFun (ev.symm.trans zero) 2
    simp [asymptoticUnitVec] at g
    exact g

end Duet

/-!
## Recovering the dial after projection to P

Exactly the same voices: reed replay plus dial rotation transported.
The yaw uses this as the launch identification in the reference replay.
-/

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhase (embP projectZ)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill (Playback)

wvariable CoupledStages.TreePlan CoupledStages.Blossomed ApertureScript.HarpReplay Playbill.Playback

theorem fruit : Fruit := by
  constructor
  obtain ⟨x, hx, e⟩ := CoupledStages.Blossomed.issued
  rw [CoupledStages.TreePlan.recipe] at hx e
  refine ⟨fun i => x (PolarPhase.embP i) ∘ PolarPhase.projectZ,
    fun i _ => Playback.legal (hx.1 _ (Fin.le_last _)), ?_⟩
  funext i z
  rw [Playbill.Show.mP, e]
  change (CoupledStages.castParts.arrangement.jar (PolarPhase.embP i)).reed.voice
    (x (PolarPhase.embP i)) (PolarPhase.projectZ z) =
    (arrangement.jar i).reed.voice (x (PolarPhase.embP i) ∘ PolarPhase.projectZ) z
  have h : ApertureScript.replay (CoupledStages.castParts.arrangement.jar (embP i)).reed
    (arrangement.jar i).reed := by
    have lo : ¬ (embP i).succ ≤ CoupledStages.Reserve.cut := by revert i; decide
    have hi : (embP i).succ ≤ 13 ↔ i.succ ≤ 2 := by revert i; decide
    have short : i.succ ≤ 2 ↔ i < 2 := by revert i; decide
    simp only [jar, vendor, CoupledStages.Parts.arrangement, arrangement,
      ite_eq_right lo, ite_eq_right (Fin.succ_pos i).not_ge, hi, short]
    split
    · exact ApertureScript.HarpReplay.focus i (by assumption)
    · exact ApertureScript.HarpReplay.halo i (not_lt.mp (by assumption))
  simp only [Reed.voice, Pi.mul_apply, Reed.turn, h.1, h.2]
  split <;> rfl

end PressureFeedback.RP

end

end OAI.MathematicalPhysics.NavierStokes
