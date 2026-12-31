module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Cost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Bridge
public import OAI.NumberTheory.Langlands.Digit.PeriodAPI
public import OAI.NumberTheory.Langlands.PNT.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Playback
import OAI.NumberTheory.Langlands.EN.DirDistance
import OAI.NumberTheory.Langlands.PNT.Operations
import OAI.NumberTheory.Langlands.PNT.HasPrimeLaw.Windows
import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight

/-!
# Assembly of query
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors

open Langlands Langlands.LatticeModifications
open Langlands.EN Langlands.Lab SensorSample _root_.NumberField Real

open Langlands.PNT Meters _root_.Filter

variable (F : GField)

def Supplies : Prop :=
  (degreeOne F).NeBot ∧ ∃ S : Size (FinPlace F), S.q = FinPlace.q ∧
    HasPNT S (fun w => if w.q = w.p.val then (1:ℝ) else 0) 1

lemma routinely : ∀ᶠ v in degreeOne F, v.Split := by
  filter_upwards [eventually_degreeOne, (FinPlace.eventually_absRamIdx F).degreeOne]
    with v h h' using FinPlace.split_iff.mpr ⟨h,h'⟩

lemma large (ps : Supplies F) : LargePrimes F := by
  have := ps.1
  intro n
  obtain ⟨v,h,hn⟩ := ((routinely F).and <| (FinPlace.tendsto_q_cofinite.eventually
    (eventually_gt_atTop n)).degreeOne).exists
  obtain ⟨σ,-⟩ := h.exists_padic rfl
  have hp : CompletelySplit F v.p := completelySplit_iff_embeds.mpr ⟨σ⟩
  refine ⟨v.p.val, FinPlace.placesOver F v.p, h.q_eq_p ▸ hn, v.p.prop, ?_, ?_⟩
  · have e := FinPlace.weight_eq_inv_card v
    rw [Place.weight, FinPlace.split_iff_absDegree.mp h, Nat.cast_one, one_div,
      inv_inj] at e
    exact_mod_cast e.symm
  · intro w hw
    have ew := (FinPlace.mem_placesOver ..).mp hw
    exact ⟨hp.split ew, (hp.split ew).q_eq_p.trans (congrArg _ ew)⟩

lemma small (ps : Supplies F) : ∃ M, 0 ≤ M ∧ SmallPrimes F M := by
  classical
  obtain ⟨-,S,he,pnt⟩ := ps
  have good : HasPNT S (fun w => if w.Split then (1:ℝ) else 0) 1 := by
    apply HasPrimeLaw.congr_cofinite pnt
    filter_upwards [FinPlace.eventually_absRamIdx F] with w h
    simp [FinPlace.split_iff, h]
  obtain ⟨M, hm⟩ := HasPrimeLaw.mertens good
  refine ⟨|M|, abs_nonneg _, fun t ht => ⟨(S.through (exp t)).filter FinPlace.Split, ?_, ?_⟩⟩
  · intro w hw
    rw [Finset.mem_filter, Size.mem_through, he] at hw
    have hq : 0 < (w.q : ℝ) := by
      rw [hw.2.q_eq_p]; exact_mod_cast w.p.property.pos
    exact ⟨hw.2, (log_le_iff_le_exp hq).mpr hw.1⟩
  · specialize hm (exp t) (one_le_exp_iff.mpr ht)
    have aux (x y : ℝ) (h : ‖x-y‖ ≤ M) : y - |M| ≤ x := by
      rw [norm_eq_abs, abs_le] at h
      linarith [le_abs_self M]
    simpa [Size.L, he, fee, Finset.sum_filter] using aux _ _ hm

private lemma close_iso {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {s : Set X} (a : Dense s) {f : X → Y} (c : Continuous f)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) = dist x y) : Isometry f :=
  isometry_iff_dist_eq.mpr fun x y =>
    closure_minimal (fun _ hz => h _ hz.1 _ hz.2)
      (isClosed_eq ((c.comp continuous_fst).dist (c.comp continuous_snd)) continuous_dist)
      (a.prod a (x,y))

lemma recognizes (W : WorldF F) [Standard W] : Recognizable W where
  isom w A := close_iso (Standard.dense (W := W) A) ((W.sun w).atLab A).continuous_dir
    (fun _ hx _ hy => W.sun_dir_dist_eq (Standard.wt_pos W w) (ne_of_lt hx) (ne_of_lt hy))

theorem readyQuery [Arith.HaveGroupingKit] [Compression.LightAPI]
    [Digit.PeriodAPI] [EchoKit] [PredictionResults] [Narrow] (ps : ∀ F, Supplies F) :
    QueryTheorem := by
  intro F
  obtain ⟨M,hM,p⟩ := small F (ps F)
  obtain ⟨K,k⟩ := economic hM p (large F (ps F))
  refine ⟨K, fun B _ N _ _ T m hm => ?_⟩
  have : Standard (sectorWorld F B N) := standard F hm.rate_eq
  have := recognizes F (sectorWorld F B N)
  obtain ⟨d,hd⟩ := haveSeed hm F
  have := d.localized
  exact k _ d

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
