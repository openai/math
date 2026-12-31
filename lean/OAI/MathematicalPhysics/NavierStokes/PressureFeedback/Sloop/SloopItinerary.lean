module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Sloop.Base
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Play.Regular
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VerificationOfFullPathDepthClocks
import OAI.Analysis.AsymptoticField.Thicken
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Itinerary of a launch

Paper III RX.e. Individual legs take us across the one pricing
step for an ordinary piece, or step by step across the neck on the
last piece. Collars of every leg are important: they let us put
the solver receipts together very simply later.

* `part i k`: leg k of the launch at i. First (k=0), start in
  `harbor` with the regular winding, continue to sea if this is
  the last piece. k=j+1 is then band j of the neck; its end
  (`reel.cut k`) is the handoff to the next leg.
* `pick i t`: for gluing. When not in the open dip interval, this
  picks only flat legs. So on a collar into that interval we have
  both the dip receipts and the sharper flat ones.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Sloop
open Analysis.AsymptoticField MovingDomain Asymptotic.Wind Cadence WindingPlacement BufferedCylinder
open VorticityClearance NonlinearStack Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

variable [p : Params]

section
wvariable Day Act Encore Hall LaunchLabels.Address LaunchDepth.Cabinet Interlude

/-- On the regular winding. -/
def harbor (i : ℕ) : Voyage where
  leg := ⟨if i < t2.m then (LaunchDepth.Track.pairBand t2)
    i else (LaunchDepth.Track.shortBand t2) i, t2.start i⟩
  S := Function.uncurry (S₂ i)
  c := (LaunchDepth.Track.play t2 i).cmd
  R := if i < t2.m then R₂ (i + 1) else R₂ i
  Z := if i < t2.m then secZ i else exitRate

/-- Leg k of the launch at i. -/
def part (i : ℕ) : ℕ → Voyage
  | 0 => harbor i
  | j+1 => atSea j

def dates (i k : ℕ) := (part i k).leg.J

def last (i : ℕ) := if i = t2.m then reel.m else 0

/-- Leg k belongs to the itinerary for the launch at i. -/
structure Index (i k : ℕ) : Prop where
  row : i ≤ t2.m
  col : k ≤ last i

/-- This is a dip leg (may use the thread). -/
def Diving : ℕ → Prop
  | 0 => False
  | j+1 => j ∈ reel.dipSteps

/-- Leg k is suitable to account at time t, even for dip prices. -/
def Fit (k : ℕ) (t : 𝓡) : Prop :=
  Diving k → t ∈ Ioo dipStart dipEnd

variable {i j k : ℕ} {t : 𝓡}

section
omit [LaunchLabels.Address] [LaunchDepth.Cabinet]

lemma first (hi : i ≤ t2.m) : Index i 0 :=
  ⟨hi, Nat.zero_le _⟩

lemma Index.prev (h : Index i (k + 1)) : Index i k :=
  ⟨h.row, (Nat.le_succ k).trans h.col⟩

lemma Index.sea (h : Index i (j + 1)) : i = t2.m ∧ j < reel.m := by
  have e := h.col
  by_cases hi : i = t2.m
  · rw [last, ite_eq_left hi] at e
    exact ⟨hi, e⟩
  rw [last, ite_eq_right hi] at e
  exact (Nat.not_lt_zero j e).elim

lemma seaIndex (hj : j < reel.m) : Index t2.m (j + 1) :=
  ⟨le_rfl, by rw [last, ite_eq_left rfl]; exact hj⟩

end

lemma pair_dates (hi : i < t2.m) : dates i 0 = (LaunchDepth.Track.pairBand t2) i := ite_eq_left hi
lemma park_dates : dates t2.m 0 = (LaunchDepth.Track.shortBand t2) t2.m := ite_eq_right (lt_irrefl _)

lemma parkR : (part t2.m 0).R = R₂ t2.m := ite_eq_right (lt_irrefl _)
lemma bridgeZ (k) : (part t2.m k).Z = exitRate := by
  cases k with
  | zero => exact ite_eq_right (lt_irrefl _)
  | succ k => rfl

/-! ## The finite cover -/

lemma from_early [Routes] [Almanac] (hi : i ≤ t2.m)
    (ht : t ∈ piece i) (e : t ∈ (LaunchDepth.Track.early t2)) : t ∈ dates i 0 := by
  rcases hi.eq_or_lt with rfl | hi
  · rw [park_dates, Routes.routes₂.short le_rfl]
    exact ⟨(Almanac.path le_rfl ht).2, e⟩
  rwa [pair_dates hi, ← piece_pair hi]

wvariable Recorded

lemma sea_right (hj : j < reel.m) : reel.cut (j + 1) ∈ reel.band j :=
  subset_thicken (Real.exp_pos _) (right_mem_Icc.mpr
    (Recorded.timing.cut_le (Nat.le_succ _) hj))

lemma cutZero [GridOK] : reel.cut 0 = t2.gate t2.m :=
  Recorded.timing.first.trans GridOK.finish₂.symm

lemma stop_mem [GridOK] (hk : k ≤ reel.m) :
    reel.cut k ∈ dates t2.m k := by
  cases k with
  | zero =>
    rw [park_dates, cutZero]
    exact subset_thicken (Real.exp_pos _) (right_mem_Icc.mpr
      (GridOK.timed₂.laws.start_lt le_rfl).le)
  | succ _ => exact sea_right hk

lemma Index.overlap [HarmonicTransfer.FarApart] [GridOK] (h : Index i k) (lt : j < k)
    (a : t ∈ dates i j) (b : t ∈ dates i k) : j + 1 = k := by
  cases k with
  | zero => exact (Nat.not_lt_zero _ lt).elim
  | succ m =>
    obtain ⟨rfl, hm⟩ := h.sea
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl | gap
    · rfl
    obtain ⟨u, c⟩ : ∃ u, t ∈ thicken neckT (Icc u (reel.cut j)) := by
      cases j with
      | succ n => exact ⟨_, a⟩
      | zero =>
        rw [park_dates] at a
        rw [cutZero]
        exact ⟨_, thicken_radius_mono wind_le a⟩
    have sep := thicken_gap c (show t ∈ reel.band m from b) (Recorded.timing.cut_le gap.le hm.le)
    rw [Recorded.timing.cut_norm gap hm.le] at sep
    exact (sep.asymm Reel.Timing.small).elim

private lemma sea_cover (ht : t ∈ neckBand) :
    ∃ j, j < reel.m ∧ t ∈ reel.band j ∧ Fit (j + 1) t := by
  have p := Recorded.timing
  obtain ⟨j, hj, mem⟩ := p.cover ht
  by_cases bad : j ∈ reel.dipSteps ∧ t ∉ Ioo dipStart dipEnd
  · have band : t ∈ thicken neckT (Icc dipStart dipEnd) :=
      thicken_mono le_rfl (Icc_subset_Icc
        (p.cut_le bad.1.1 hj.le) (p.cut_le bad.1.2 p.exit_lt.le)) mem
    rcases le_or_gt t dipStart with e | e
    · let j := reel.enter - 1
      have succ : j + 1 = reel.enter := Nat.sub_add_cancel p.enter_pos
      have l : j < reel.enter := succ.le
      have lt := l.trans p.enter
      refine ⟨j, lt, mem_thicken_of_close ?_ (thicken_close_left band e),
        fun h => (l.not_ge h.1).elim⟩
      rw [dipStart, ← succ]
      exact sea_right lt
    · have k : dipEnd ≤ t := not_lt.mp fun l => bad.2 ⟨e, l⟩
      refine ⟨_, p.exit_lt, mem_thicken_of_close ?_ (thicken_close_right band k),
        fun h => (lt_irrefl _ h.2).elim⟩
      exact subset_thicken (Real.exp_pos _) (left_mem_Icc.mpr
        (p.cut_le (Nat.le_succ _) p.exit_lt))
  · exact ⟨j, hj, mem, fun d => of_not_not fun k => bad ⟨d, k⟩⟩

/-- Select a fit leg through t. -/
def pick (i : ℕ) (t : 𝓡) :=
  Classical.epsilon fun k => Index i k ∧ t ∈ dates i k ∧ Fit k t

lemma picked (hi : i ≤ t2.m) (ht : t ∈ piece i) :
    Index i (pick i t) ∧ t ∈ dates i (pick i t) ∧ Fit (pick i t) t := by
  apply Classical.epsilon_spec (p := fun k => Index i k ∧ t ∈ dates i k ∧ Fit k t)
  rcases hi.eq_or_lt with rfl | l
  · rw [piece_last, ← park_dates] at ht
    rcases ht with a | b
    · exact ⟨_, first hi, a, False.elim⟩
    · obtain ⟨j, l, u⟩ := sea_cover b
      exact ⟨_, seaIndex l, u⟩
  · rw [piece_pair l, ← pair_dates l] at ht
    exact ⟨_, first hi, ht, False.elim⟩

lemma Index.cost (h : Index i (k + 1)) :
    (part i (k + 1)).R ≤ (part i k).R := by
  obtain ⟨rfl, u⟩ := h.sea
  cases k with
  | zero =>
    rw [parkR]
    exact Recorded.timing.base_first.le
  | succ j =>
    exact Recorded.timing.base ((Nat.le_succ _).trans u.le) u.le (Nat.le_succ j)

/-! ## Verifying the voyages -/

/-- Certificates to run aboard voyage v during leg k. -/
structure Charted (v : Voyage) (i k : ℕ) : Prop where
  afloat : Afloat v
  dates : v.leg.J ⊆ piece i
  reg : RegularOn v.c v.leg.J
  cmd : EqOn (cmd i) v.c v.leg.J
  calm : ¬ Diving k → ∀ t ∈ v.leg.J, Calm v i t

end

section Prices

variable [HarmonicTransfer.FarApart]

wvariable Day Act Encore Hall

private lemma tall : exitRate ≤ secZ t2.m := by
  rw [secZ, ite_eq_right (lt_irrefl _)]
  tfast

wvariable GridOK

private lemma beta : ‖t2.β‖ ≤ 1 := by rw [GridOK.timed₂.speed]; tfast

wvariable Depth₂

variable {i : ℕ}

private lemma pairPrices (hi : i < t2.m) :
    Prices (R₂ (i + 1)) (secZ i) := by
  rw [secZ, ite_eq_left hi]
  have lo : Real.exp rNeck ≤ R₂ (i + 1) := Depth₂.endR.symm.trans_le (Depth₂.gear.anti hi)
  have a : R₂ (i + 1) ≤ R₂ i := Depth₂.gear.anti (Nat.le_succ i)
  have step := Depth₂.gear.priceStep GridOK.timed₂ hi
  exact ⟨le_trans (by tfast) lo, by trop [lo, a], by trop [lo, a], by trop [lo, a, step]⟩

private lemma seaPrices {R} (bounds : R ∈ Icc (R₁ 0) (R₂ t2.m)) :
    Prices R exitRate := by
  rw [GridOK.top₁, Depth₂.endR] at bounds
  exact ⟨bounds.1, by tfast, by trop [bounds.1, bounds.2], by trop [bounds.1]⟩

end Prices

wvariable Day Act Encore Hall LaunchLabels.Address LaunchDepth.Cabinet Interlude

variable {i j k : ℕ} {t : 𝓡}

wvariable Recorded
section
wvariable GridOK Depth₂ HarmonicTransfer.FarApart

private lemma seaClock (hj : j < reel.m) (dry : j ∉ reel.dipSteps) (ht : t ∈ reel.band j) (c) :
    d₂ c t2.m t ≤ buckle * reel.base j ∧ reel.base j ≤ buckle * d₂ c t2.m t := by
  have p := Recorded.timing
  have eq : reel.base j = knot c j := by
    cases c
    · exact (p.depth_eq_base fun x => dry ⟨x.1.le, x.2⟩).symm
    · exact rfl
  rw [eq]
  rcases Depth₂.band c le_rfl hj ht with a | b
  · have h := le_buckle_mul (p.knot_bounds c hj.le).1
    rw [a]
    exact ⟨h, h⟩
  · rw [b]
    exact (p.knotStep c hj).symm

variable [Almanac]

private lemma chartedSea (hj : j < reel.m) :
    Charted (atSea j) t2.m (j + 1) := by
  have p := Recorded.timing
  have pane := Recorded.pane hj
  exact {
    afloat := {
      toPrices := seaPrices (p.base_bounds hj.le)
      time := timely (by tfast) Reel.Timing.small.le (p.cut_le (Nat.le_succ _) hj)
        (p.cut_norm (Nat.lt_succ_self _) hj).le
      pane := ⟨pane.reg.mono (prod_mono (subset_univ _) Subset.rfl),
        fun _ => pane.at' trivial, fun _ => pane.ode trivial⟩
    }
    dates := by rw [piece_last]; exact (p.band hj).trans subset_union_right
    reg := (Recorded.play hj).regular_cmd.mono (subset_univ _)
    cmd := (Almanac.cmd_neck.mono (p.band hj)).trans (Recorded.cmd hj)
    calm := fun dry _ ht => ⟨ht, (p.base_bounds hj.le).2, tall, seaClock hj dry ht⟩
  }

variable [Routes] [Ready₂]

private lemma chartedPark : Charted (harbor t2.m) t2.m 0 := by
  rw [harbor]
  simp only [ite_eq_right (lt_irrefl _)]
  have r := Routes.routes₂
  have a := GridOK.timed₂.laws
  have e : (LaunchDepth.Track.shortBand t2) t2.m ⊆
    (LaunchDepth.Track.early t2) := by rw [r.short le_rfl]; exact inter_subset_right
  refine {
    afloat := {
      toPrices := seaPrices ⟨Recorded.timing.launch_le, le_rfl⟩
      time := timely (by tfast) (by tfast)
        (a.start_lt le_rfl).le ((a.norm_start le_rfl).trans_le beta)
      pane := Ready₂.route.shortPane le_rfl
    }
    dates := Almanac.short le_rfl
    reg := ((a.short le_rfl).regular_cmd.mono (subset_univ _)).congr
      (fun _ ht => (r.play_initial le_rfl (e ht)).2.2)
    cmd := (Almanac.cmd_short t2.m).mono e
    calm := fun _ t ht => ⟨ht, le_rfl, tall, ?_⟩
  }
  intro c
  have d := Depth₂.line c
  have eq := (d.ceiling le_rfl t).antisymm (d.toGate le_rfl le_rfl (e ht))
  rw [eq]
  have h := le_buckle_mul (Depth₂.gear.one_le t2.m)
  exact ⟨h, h⟩

omit [Recorded] in
private lemma chartedPair (hi : i < t2.m) : Charted (harbor i) i 0 := by
  rw [harbor]
  simp only [ite_eq_left hi]
  have r := Routes.routes₂
  have a := GridOK.timed₂.laws
  have j := Nat.lt_succ_self i
  refine {
    afloat := {
      toPrices := pairPrices hi
      time := timely (by tfast) (by tfast)
        ((a.start_lt hi.le).trans (a.gate_lt j hi)).le ?_
      pane := Ready₂.route.pairPane hi
    }
    dates := (piece_pair hi).superset
    reg := ((r.pair_good hi).regular_cmd.mono (subset_univ _)).congr
      (fun _ ht => (r.pair_play hi ht).2.2)
    cmd := (Almanac.cmd_short i).mono
      (fun _ ht => r.to_mono hi le_rfl ((r.pair hi).subset ht).2)
    calm := fun _ t ht => ⟨ht, Depth₂.gear.anti j.le, le_rfl, ?_⟩
  }
  · exact um_trans ((a.norm_gate j hi).trans_le beta) ((a.norm_start hi.le).trans_le beta)
  · intro c
    have v := (Depth₂.line c).pair r hi ht
    exact ⟨v.2.trans (Depth₂.gear.priceStep GridOK.timed₂ hi),
      v.1.trans (le_buckle_mul ((Depth₂.line c).one_le hi.le t))⟩

lemma Index.chart (h : Index i k) : Charted (part i k) i k := by
  cases k with
  | zero =>
    rcases h.row.eq_or_lt with rfl | l
    · exact chartedPark
    · exact chartedPair l
  | succ j =>
    obtain ⟨rfl, l⟩ := h.sea
    exact chartedSea l

end

/-! ## Reference positions at seams -/

open LaunchLabels.Address (disk)

private lemma exactBase (g : j ∉ Ioo reel.enter reel.exit) :
    reel.anchor j = reel.chart j := by
  rw [Reel.anchor, Recorded.thread_trivial g]
  rfl

omit [Recorded] in
lemma park [Ready₂] (hi : i ≤ t2.m) :
    EqOn (slice (part i 0).S (t2.start i)) (gate₂ i) disk :=
  Ready₂.route.before hi (t := t2.start i) collar_self

lemma tookOff [GridOK] [Ready₂] :
    EqOn (slice (part t2.m 0).S (reel.cut 0)) (reel.anchor 0) disk := by
  rw [exactBase (fun h => Nat.not_lt_zero _ h.1), cutZero]
  exact (Ready₂.route.at_gate le_rfl le_rfl (t := t2.gate t2.m)
    collar_self).trans Recorded.chart_first.symm

lemma anchored : EqOn (reel.anchor reel.m) (gate₁ 0) disk := by
  rw [exactBase (fun h => Recorded.timing.exit_lt.asymm h.2)]
  exact Recorded.chart_last

lemma dryRef (dry : j ∉ reel.dipSteps) :
    (part t2.m (j + 1)).S = Function.uncurry (reel.run j) := by
  funext ⟨t, x⟩
  change _ = reel.run j t x
  rw [Reel.run, exactBase (fun k => dry ⟨k.1.le, k.2⟩)]
  rfl

end PressureFeedback.Sloop

end

end OAI.MathematicalPhysics.NavierStokes
