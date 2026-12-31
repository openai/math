module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FuseFeed
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Climate
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Mesh.Fare
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.Analysis.AsymptoticField.Tropical.LargeParameterEstimates

/-!
# Playback of the minus chamber

The chamber server processes requests for every session (before any
wall solve), pins contributions and delivers through-cargo determined
by the past. The model comparison is paid using a lighting witness at
the *actual input representatives* to the firmware.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.VectorCalculus
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.Fuse

open Packet Set Metric Analysis.AsymptoticField
open scoped FastVector ContDiff

open MemoryGeometry PhysicalCascade Mesh

namespace Playback

open RegularStages CapsuleExposure AmbientField CascadeTransport Calendar
open scoped FastCol

theorem rapid_salt [Scale] [p : Params] : Rapid salt := by
  convert rapid_exp_neg (mul_pos (p.S_pos 265) (by norm_num : (0 : ℝ) < 0.45)) using 1
  ext i
  rw [scalePower, Real.rpow_mul (Scale.pos i).le]
  rfl

variable [Scale] [p : Params]

wvariable ClimateLine Arrival Command Calendar
variable {i : ℕ}

@[expose] public def req (s : Session i) : Request i where
  b := (ClimateLine.fog s).1
  x := Arrival.cargo s
  add := donate s

wvariable Server

public abbrev receipt (s : Session i) := reply (req s)

section
wvariable Departure Tanks Rental Roster MemoryGeometry.Fleet Halves Markers

/-- Pin to request playback, with activation witnesses. -/
public class Scheduled : Prop where
  proxy {i : ℕ} (s : SlotSession.Session i) : Departure.proxy s = (receipt s).proxy
  side {i : ℕ} (s : SlotSession.Session i) : Departure.side s = (depart i (receipt s).y).1
  direct {i : ℕ} (s : SlotSession.Session i) : Departure.direct s = (depart i (receipt s).y).2
  tank {i : ℕ} (s : SlotSession.Session i) : Tanks.matchTake s = (receipt s).tank
  lit : Ev i, ∀ s : SlotSession.Session i, ∃ a, (req s).Lit a

end

local instance : Departure where
  proxy s := (receipt s).proxy
  side {i} s := (depart i (receipt s).y).1
  direct {i} s := (depart i (receipt s).y).2

local instance : Tanks where
  matchTake s := (receipt s).tank

local instance : MinusFeed where
  minusQ s k := (matchTake s k).q

section
wvariable Climate.Forecast Departure.Fuel Acts Online

set_option synthInstance.maxSize 4000 in
open scoped Arrow.RawVS in
/-- All sessions have actual bills: use the sequence test.
In fact the lit witness lets us charge even the physical output
(at NSA representative level) to the model heat allowance;
here we state it with some slack as in `Departure.Fare`. -/
lemma compare [Separated p] (s : Mesh.Test) :
    (Ev i, ∃ a, (req (s i)).Lit a) ∧
    Approximates ControllerOperation.Minus.Out (pay .minus s * Budget.fee 944)
      (fun i => (receipt (s i)).data) (model s).minusOut := by
  obtain ⟨x, y, hb, hx, charge, hy⟩ := Departure.Fuel.heats s
  have e : (fun i => inlet (req (s i)).b ((arrive i).symm (req (s i)).x)) =
      (fun i => (ClimateLine.fog (s i), Arrival.cargo (s i))) := by
    funext i
    rw [inlet, ← Climate.Forecast.visibility (s i)]
    exact Prod.ext rfl ((arrive i).apply_symm_apply _)
  obtain ⟨z, J, K, hr, ha⟩ := Acts.light hb (e.symm ▸ hx)
  let a (i) : Anchor i := ⟨z i, J i, K i⟩
  have h : Ev i, (req (s i)).Lit (a i) :=
    ha.mono fun _ active => ⟨fun _ => admits_edit .., active⟩
  refine ⟨h.mono fun _ t => ⟨_, t⟩, ?_⟩
  have g : Approximates ControllerOperation.Minus.Out (pay .minus s * Budget.fee 942)
      (fun i => (a i).data) (model s).minusOut := ⟨y, hr, hy⟩
  have pos : 0 ≤ pay .minus s := (norm_nonneg _).trans charge
  have fee : Budget.fee 942 ≤ Budget.fee 944 :=
    Real.exp_le_exp.mpr (by separate)
  apply (g.mono (mul_le_mul_of_nonneg_left fee pos)).congr_rapid
  apply rapid_salt.mono
  filter_upwards [Online.good, h] with i ready lit
  exact (ready.lit lit).2.trans (le_abs_self _)

lemma activation [Separated p] : Ev i, ∀ s : SlotSession.Session i, ∃ a, (req s).Lit a :=
  holds_all_dep.mpr fun s => (compare s).1

lemma bills [Separated p] : Ev i, ∀ s : Session i, Bill (req s) (receipt s) := by
  filter_upwards [Online.good, activation] with i ready all
  intro s
  obtain ⟨_, h⟩ := all s
  exact (ready.lit h).1

lemma scheduled [Separated p] : Scheduled :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, activation⟩

lemma fare [Separated p] : Departure.Fare where
  side s := (compare s).2.snd.fst
  direct s := (compare s).2.snd.snd
  proxy s := (compare s).2.fst

end

wvariable Markers Overture Roster

lemma licensed {s : Session i} (h : Bill (req s) (receipt s)) (k : Take) : Licensed i s k := by
  cases k
  · exact h.pre
  · exact h.post

/-- Clipped proxy and its one-slice oscillation. Slice calendar cuts at
both ends of this leg and also at the inner donation seam. -/
lemma window [Separated p] [Tropical.Funded i] {s : Session i}
    (h : Bill (req s) (receipt s)) :
    Windowed i (Ico 0.02 0.055) (Departure.proxy s) := by
  have off : ∀ t ∉ Ico (0.02 : ℝ) 0.055, Departure.proxy s t = 0 :=
    h.clipped
  refine ⟨off, ?_⟩
  intro a j t _ ht x
  have hu : time i a j ∈ slice i a j := slice_left (slice_positive ht)
  have qua : (t ∈ Ico 0.02 0.055) ↔ time i a j ∈ Ico 0.02 0.055 := by
    rw [mem_Ico, mem_Ico]
    rw [← not_le (a := 0.055), ← not_le (a := 0.055)]
    rw [slice_after_arr ht, slice_after_leave ht,
      slice_after_arr hu, slice_after_leave hu]
  by_cases hm : t ∈ Ico 0.02 0.055
  · obtain hu' := qua.mp hm
    apply le_trans (b := price i * |t - time i a j|)
    · have since := (slice_after_dona ht).trans (slice_after_dona hu).symm
      by_cases isNew : 0.027 ≤ t
      · exact h.post.lip _ ⟨isNew, hm.2⟩ _ ⟨since.mp isNew, hu'.2⟩ x
      · exact h.pre.lip _ ⟨hm.1, lt_of_not_ge isNew⟩
          _ ⟨hu'.1, lt_of_not_ge (since.not.mp isNew)⟩ x
    · have len : |t - time i a j| ≤ chilly 4 i := slice_dist ht
      bank [len]
  · rw [off t hm, off _ (qua.not.mp hm)]
    rw [sub_self, norm_zero]
    positivity

wvariable AmbientField.Climate

lemma stoked {s : Session i} (h : Bill (req s) (receipt s)) (w : Climate.Weather i)
    (blank : Blank s) (j) :
    bcNorm (m + 11) ((Boarding.ship .late .send i).symm (Departure.side s) j) ≤ high 930 i := by
  change bcNorm _ ((Boarding.ship ..).symm (depart i (receipt s).y).1 j) ≤ _
  rw [depart_apply]
  dsimp only
  rw [(Boarding.ship ..).symm_apply_apply]
  exact h.hot (w.hot s blank).1 _

wvariable Cabled

omit [Markers] [Overture] [Roster] in
/-- Departure is input-determined. For unedited snapshots we need no
edit knowledge; for edited snapshots the strict past must include
the edit slot. -/
lemma pins {s u : Session i} (w : Climate.Weather i) (g : Arrival.Given i)
    (h : Prefix (req s) (req u) (receipt s) (receipt u))
    {a j} (past : Past s u a j)
    {k : Take} {t} (ht : t ∈ k.minus) (now : t ≤ time i a j)
    (gate : k = .post → Before 0 (dona i) a j) :
    minusQ s k t = minusQ u k t ∧
      (k = .post → t = 0.055 → (receipt s).y = (receipt u).y) := by
  have start : 0.02 ≤ k.minusStart := by cases k <;> norm_num [Take.minusStart]
  refine h ht (g.cargo past (start.trans (ht.1.trans now))) ?_ ?_
  · exact fun _ h => (w.early past _ (lt_of_lt_of_le h now)).1
  · exact fun e => congrArg (edit i) (Cabled.control past (gate e))

omit [Markers] [Overture] [Roster] in
lemma end_pins {s u : Session i} (w : Climate.Weather i) (g : Arrival.Given i)
    (h : Prefix (req s) (req u) (receipt s) (receipt u))
    {a j} (past : Past s u a j) (ht : 0.055 ≤ time i a j) :
    Departure.side s = Departure.side u ∧ Departure.direct s = Departure.direct u := by
  have bef : Before 0 (dona i) a j := by
    rcases a.eq_zero_or_pos with rfl | p
    · refine .inr ⟨rfl, ?_⟩
      refine (time_mono i 0).reflect_lt ?_
      rw [time_dona]
      exact lt_of_lt_of_le (by norm_num) ht
    · exact .inl p
  have last : 0.055 ∈ Take.post.minus := ⟨by norm_num [Take.minusStart], le_rfl⟩
  have eq := (pins w g h past last ht (fun _ => bef)).2 rfl rfl
  exact ⟨congrArg (Prod.fst ∘ depart i) eq, congrArg (Prod.snd ∘ depart i) eq⟩

wvariable Climate.Forecast Departure.Fuel Arrival.Charged Online Acts

lemma clear [Separated p] [Swept] : MinusFeed.Clear := by
  refine ⟨?_⟩
  filter_upwards [eventually_funded, Climate.Forecast.good, Arrival.Charged.good,
    Online.good, bills] with i hi w g r fuel
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_⟩⟩
  · exact fun {s} _ k => (licensed (fuel s) k).billed
  · exact fun {s} _ _ => (fuel s).marker
  · exact fun _ _ past time after =>
      (pins w g r.past past time le_rfl (fun e => .inr ⟨rfl, after e⟩)).1
  · exact fun {s} _ => (fuel s).begin
  · exact fun {s} _ => (fuel s).jump
  · exact fun {s} _ => (fuel s).exit
  · exact fun {s} _ => window (fuel s)
  · exact fun {s} _ k => (licensed (fuel s) k).peep
  · exact fun {s} _ k => (licensed (fuel s) k).fresh

theorem assemble [Separated p] :
    ∃ (_ : Departure) (_ : Tanks) (_ : Scheduled) (_ : MinusFeed)
      (_ : Departure.Fare) (_ : Departure.Stoked) (_ : Departure.Charged) (_ : Shown),
      ShowFee := by
  let d := (inferInstance : Departure)
  let t := (inferInstance : Tanks)
  let feed := (inferInstance : MinusFeed)
  refine ⟨d, t, scheduled, feed, fare, ⟨?_⟩, ⟨?_⟩, ⟨fun _ _ => rfl⟩, ⟨?_, clear⟩⟩
  · filter_upwards [Climate.Forecast.good, bills] with i w f
    exact fun s => stoked (f s) w
  · filter_upwards [Climate.Forecast.good, Arrival.Charged.good, Online.good] with i w g r
    exact ⟨fun past ht => (end_pins w g r.past past ht).1,
      fun past ht => (end_pins w g r.past past ht).2⟩
  · filter_upwards [bills] with i f using fun s => licensed (f s)

end Playback

public theorem playback :
    WStep (Online Acts Cabled AmbientField.Climate.Forecast
      Arrival.Charged Departure.Fuel)
      (Departure Tanks Playback.Scheduled MinusFeed Departure.Fare Departure.Stoked
        Departure.Charged Shown : ShowFee) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  exact Playback.assemble

end StableCascade.Fuse

end

end OAI.MathematicalPhysics.NavierStokes
