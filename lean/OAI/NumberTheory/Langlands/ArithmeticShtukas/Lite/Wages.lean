module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Ledger
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.ROvation.LagShelf
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.ClaimSample
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Fast
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Berths
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Receipt
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabWide
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Topology

/-!
# Securing the second-appointment wage

The landing at each station. At flash, necessarily only eventually;
but the voucher application is quantitatively uniform in donor
(on a fixed short palette at zero relative lag).

The stop, cup and lab samples connect by literal tolls.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite
noncomputable section

open _root_.CategoryTheory LatticeModifications Filter Topology Telemetry Supply

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {s : Stage g.d.N} {q p : Donor K} {b : Spark g} {S : Finset Nat.Primes}
variable {I J : Type} {U : UFrame I} {V : UFrame J} {w : Wave g s q p I}

lemma berthPair (hw : w.OK U) (hb : b.Short) :
    (County.long w.pair).LitBerth U (w.sked.pal b) w.y.visit 0 :=
  .of_long (hw.pair_eligible hb) w.y_mem hw.lag

lemma berthOne (hw : w.OK U) (hb : b.Short) :
    (County.long w.one).LitBerth U (w.sked.pal b) w.y.visit 0 :=
  .of_long (hw.one_eligible hb) (List.mem_cons_self) hw.lag

lemma spotPair (w : Wave g s q p I) (b : Spark g) (U : UFrame I) :
    SpotLit U b.face (w.sked.pal b) :=
  (SpotLit.full (x := (b.spin U w.x.lag).toRamp) (b.spin_stars U w.x.lag) b.slots).mono
    (b.le_bothSpin ..)

def shadow (w : Wave g s q p I) (b : Spark g) (i : I) :=
  (b.atTurn (tint w i)).colors

lemma spotFlash (w : Wave g s q p I) (b : Spark g) (i : I) (V : UFrame J) :
    SpotLit V b.face (glare w b i J) := by
  let x := b.atTurn (w.x.lag i)
  exact (SpotLit.full (x := x.ramp J) (x.stars V) x.slots).mono x.le_both

lemma shadow_fold (w : Wave g s q p I) (b : Spark g) (i : I) (j : J) :
    ((glimpse w i).foldRamp (glare w b i J)).colors j = shadow w b i :=
  congrArg (fun l => l.colors i) (w.fold_y b)

lemma shadow_tendsto (hw : w.OK U) (b : Spark g) :
    Tendsto (shadow w b) U.f (𝓝 b.colors) := by
  rw [tendsto_pi_nhds]
  intro a
  simp only [shadow, b.atTurn_colors]
  simpa using! (g.clock.continuous_shift.tendsto (0, b.colors a)).comp
    (hw.lag.prodMk_nhds tendsto_const_nhds)

lemma range_shadow (hw : w.OK U) (hb : b.Short) :
    ∀ᶠ i in U.f, ∀ a ∈ b.union, g.d.Range g.clock p.P (shadow w b i a) := by
  rw [eventually_all_finset]
  intro a ha
  exact ((tendsto_pi_nhds.mp (shadow_tendsto hw b) a).eventually
    ((hb.short a).range.mono (Lists.half_le_log p.p.property.one_lt)).eventually)

lemma berthFlash (hw : w.OK U) (hb : b.Short) (hf : w.Fits b) (V : UFrame J) :
    ∀ᶠ i in U.f, (County.absolute (w.r i)).LitBerth V (glare w b i J)
      (glimpse w i) (tint w i) := by
  have hp := berthPair hw hb
  filter_upwards [hp.nonneg, hp.restores, range_shadow hw hb] with i hi hj hr
  refine .of_abs (hw.abs_eligible hf i V) (w.stop_y i) hi hj ?_
  intro a ha
  exact ⟨_, hr a ha, tendsto_const_nhds.congr fun j =>
    (congrFun (shadow_fold w b i j) a).symm⟩

open Emission Lab
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {D : Street g K L} {E : Estate D}

section
variable (h : Summer E)

abbrev Claim (h : Summer E) (hp : p.p ∉ g.S₀) (b : Spark g)
    (x : Ramp g.clock I) (v : LongVisit g K I) (μ : I → Multiplier)
    (i : D.R.Pad U) (r : ℝ) :=
  (D.Q p hp).RSlip (h.sunny.rOvation p hp).guide (E.a p hp) μ
    b.face x.shape ((D.Q p hp).landing v x) i r

lemma claim (hp : p.p ∉ g.S₀)
    {x : Ramp g.clock I} {c : County g K I} {v : LongVisit g K I}
    {δ} (hv : c.LitBerth U x v δ) (vd : v.d = p) (hx : SpotLit U b.face x)
    (μ : I → Multiplier) {i : D.R.Pad U}
    (hi : (D.R.rPatch c x).Apt b.face x.shape i) :
    Claim h hp b x v μ i (g.clock.vol δ) := by
  have := (h.sunny.rOvation p hp).lagShelf (h.sunny.theta ..) (h.comfort p hp) hv vd hx μ
  have := this.ticket hi
  rwa [slotScale_single _ b.slots] at this

abbrev JointPad (R : RGov g K L) (w : Wave g s q p I) (b : Spark g) (i : R.Pad U) :=
  (R.rPatch (.long w.pair) (w.sked.pal b)).Apt b.face b.union i

abbrev FlashPad (R : RGov g K L) (w : Wave g s q p I) (b : Spark g)
    (k : I) (i : R.Pad V) :=
  (R.rPatch (.absolute (w.r k)) (glare w b k J)).Apt b.face b.union i

lemma claimPair (hp : p.p ∉ g.S₀) (hw : w.OK U) (hb : b.Short)
    (μ : I → Multiplier) {i : D.R.Pad U} (hi : JointPad D.R w b i) :
    Claim h hp b (w.sked.pal b) w.y.visit μ i 1 := by
  simpa using claim h hp (berthPair hw hb) rfl (spotPair ..) μ hi

lemma claimFlash (hp : p.p ∉ g.S₀) (hw : w.OK U) (hb : b.Short)
    (hf : w.Fits b) (V : UFrame J) :
    ∀ᶠ k in U.f, ∀ (μ : J → Multiplier) {i : D.R.Pad V}, FlashPad D.R w b k i →
      Claim h hp b (glare w b k J) (glimpse w k) μ i (g.clock.vol (tint w k)) := by
  filter_upwards [berthFlash hw hb hf V] with k hk
  exact claim h hp hk rfl (spotFlash ..)

variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw]

include h in
lemma flash_funds {hp : p.p ∉ g.S₀} (hw : w.OK U) (hb : b.Short)
    (hf : w.Fits b) {M} (f : Fare E b p hp M) (V : UFrame J) :
    ∀ᶠ k in U.f, ∀ (μ : J → Multiplier) {i : D.R.Pad V}, FlashPad D.R w b k i →
      ∃ m ≤ |M| * 2, (D.R.hub D.D b.face i).Funds (orth b.face).base m
        (flashPay E hp w b k μ i) := by
  have t : Tendsto (fun k => g.clock.vol (tint w k)) U.f (𝓝 1) := by
    simpa using! (g.clock.continuous_vol.tendsto 0).comp hw.lag
  filter_upwards [claimFlash h hp hw hb hf V, (shadow_tendsto hw b).eventually f,
    (berthPair hw hb).nonneg, t.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))]
    with k slips voucher hk h2
  intro μ i hi
  have hw' : (Draw.after V).Far (Draw.width μ) :=
    Eventually.of_forall (Draw.tendsto V μ)
  have vt : M * g.clock.vol (tint w k) ≤ |M| * 2 :=
    mul_le_mul (le_abs_self _) h2.le (g.clock.vol_pos _).le (abs_nonneg _)
  refine ⟨_, vt, ?_⟩
  refine (slips μ hi).receipt.funds h.sunny.law
    ((orth b.face).tube_subset_ctube (orth b.face).base_mem) ?_
  filter_upwards [hw'.lim.eventually (eventually_ge_atTop 1)] with j hj
  have v := (voucher (w.y.visit.k k) _ hk hj).funds
  rw [← shadow_fold w b k j.1] at v
  exact v
end

variable (E) (hp : p.p ∉ g.S₀) (w : Wave g s q p I) (b : Spark g) (c : Multiplier)
variable {E w b} (h : Summer E) (hw : w.OK U) (hb : b.Short) (hf : w.Fits b)
variable [StandardLaw]

include h hw hf

lemma stopLit (k : I) :
    FlashPad D.R w b k (w.stopPad D.R b k) :=
  partial_pad (hw.stopPad hf h.sunny.rUp k)

include hb

lemma cupClaim :
    Claim h hp b (w.cup.sked.pal b) w.cup.y.visit (fun _ => c) (w.cupPad D.R U b) 1 :=
  claimPair h hp hw.cup hb _ (partial_pad (hw.cupPad hf h.sunny.rUp))

lemma labClaim :
    Claim h hp b (w.lab.sked.pal b) w.lab.y.visit (fun _ => c) (w.labFast D.R U b) 1 :=
  claimPair h hp hw.lab.ok hb _ (partial_pad (hw.labFast hf h.sunny.rUp))

variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw] [SplitLaw]

lemma cup_reads (ci : U.CI) :
    D.D.ScanSleeve (D.R.years _) (X := U) (U' := fun _ => mainU)
      (.id (cupF U)) b.face (w.cupPad D.R U b).data
      (cupPay E hp w b c U) (stopPay E hp w b c) := by
  refine Service.RSlip.sample_rClaim (t := fun _ => mainTempo)
    (v' := fun k => g.clock.vol (tint w k))
    (cupClaim hp c h hw hb hf) h.sunny.law ci Function.bijective_id ?_
    (.of_forall (cupTempo_reads U)) ?_
  · refine ⟨1, one_pos, ?_⟩
    simpa using! (g.clock.continuous_vol.tendsto 0).comp hw.lag
  · filter_upwards [claimFlash h hp hw hb hf mainU] with k hk
    exact hk (fun _ => c) (stopLit h hw hf k)

lemma lab_reads :
    D.D.ScanSleeve (D.R.years _) (X := mainU) (U' := fun _ => cupF U)
      (.id (labF U)) b.face (w.labFast D.R U b).data
      (labPay E hp w b c U) (fun _ => cupPay E hp w b c U) :=
  Service.RSlip.sample_rClaim (t := fun _ => cupTempo U) (v' := fun _ => 1)
    (labClaim hp c h hw hb hf) h.sunny.law main_ci Function.bijective_id
    ⟨1, one_pos, tendsto_const_nhds⟩ (.of_forall (labTempo_reads U))
    (.of_forall fun _ => cupClaim hp c h hw hb hf)

omit [SplitLaw]

lemma lab_through :
    (D.R.hub D.D b.face (w.labFast D.R U b)).Through (orth b.face).base (labPay E hp w b c U) :=
  (labClaim hp c h hw hb hf).receipt.through h.sunny.law

lemma stop_funds {M} (f : Fare E b p hp M) :
    ∀ᶠ k in U.f,
      let A := D.R.hub D.D b.face (w.stopPad D.R b k)
      let v := stopPay E hp w b c k
      IsCharge (C := A.C.triCat) v ∧ ∃ m ≤ |M| * 2, A.Funds (orth b.face).base m v := by
  filter_upwards [flash_funds h hw hb hf f mainU, claimFlash h hp hw hb hf mainU] with k bound slip
  have i := stopLit h hw hf k
  exact ⟨((slip (fun _ => c) i).receipt.through h.sunny.law).isCharge, bound _ i⟩
