module
public import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Gala
import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Close
import OAI.NumberTheory.HeckeWeil.G.Testable

/-!
# Soundcheck to gala

Bounded excess implies pairings at infinity all coincide, so we get
a synchronized ensemble. Excess fee bounds then give the height.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Sync

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology


variable {P : Type} {ν : P → ℝ}

private lemma testable {S : Bare ν} {A : S.F} {x : S.X A} (h : S.Testable x) :
    ∃ m : Cue A, m.run S.X 1 = x := by
  induction h with
  | anchor A t => exact ⟨.anchor A t, by simp [Cue.run]⟩
  | act g _ h =>
    obtain ⟨m, rfl⟩ := h
    exact ⟨.act g m, rfl⟩
  | mix I g _ h =>
    obtain ⟨m, rfl⟩ := h
    exact ⟨.mix I g m, rfl⟩
  | ten _ _ h k =>
    obtain ⟨m, rfl⟩ := h
    obtain ⟨n, rfl⟩ := k
    exact ⟨.ten m n, rfl⟩
  | stack I _ h =>
    choose m hm using h
    exact ⟨.stack I m, congrArg (stack I) (funext hm)⟩

variable [Fintype P] {F : Frame} [Copies F] {S : Signals F} {A : F}
variable {r : P → Room S} {aux : Room S}

private abbrev plus (r : P → Room S) (aux : Room S) : Option P → Room S
  | some v => r v
  | none => aux

private lemma Soundcheck.slope (hc : Soundcheck ν r aux) (hp : ∀ v, 0 < ν v)
    (z : Broadcast S A) (m : Cue A) :
    ∃ c : ℝ, (∀ j, Tendsto (fun t => (plus r aux j).pairing z m t / t)
      atTop (𝓝 c)) ∧
      ∀ s : Finset P, (∑ v ∈ s, ν v * ((r v).pairing z m 1 - c)) ≤ z.cost := by
  obtain ⟨c, h⟩ := hc z m
  have nn {t} (ht : 0 < t) (v) : 0 ≤ ν v * ((r v).pairing z m t - t*c) :=
    mul_nonneg (hp v).le (sub_nonneg.mpr ((h t ht).2.1 v))
  refine ⟨c, ?_, fun s => ?_⟩
  · rintro (_|v)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      change c = aux.pairing z m t / t
      rw [(h t ht).1]; field_simp
    · have up : Tendsto (fun t => z.cost / ν v / t + c) atTop (𝓝 c) := by
        simpa using ((tendsto_const_nhds (x:=z.cost/ν v)).div_atTop tendsto_id).add_const c
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
        exact (le_div_iff₀' ht).mpr ((h t ht).2.1 v)
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
        rw [div_le_iff₀' ht, mul_add, mul_div_cancel₀ _ ht.ne', ← sub_le_iff_le_add, le_div_iff₀' (hp v)]
        exact (Finset.single_le_sum (fun w _ => nn ht w) (Finset.mem_univ v)).trans (h t ht).2.2
  · rw [← one_mul c]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun v _ _ => nn zero_lt_one v)).trans (h _ zero_lt_one).2.2

private lemma Soundcheck.ensemble (hc : Soundcheck ν r aux) (hp : ∀ v, 0 < ν v)
    (hr : ∀ j, Vocal (plus r aux j)) (ha : TrivialCenter aux.W) :
    Nonempty (Ensemble ν r) := by
  have h : Harmony (fun j => singer (plus r aux j)) := by
    refine ⟨fun j => (hr j).tight_lead, fun j => (hr j).center_lead, ?_⟩
    intro j k A m z
    obtain ⟨c, hh, _⟩ := hc.slope hp z m
    rw [pair_comm]
    refine (tendsto_nhds_unique ((hr j).pair z m) (hh j)).trans ?_
    exact (tendsto_nhds_unique (hh k) ((hr k).pair z m)).trans (pair_comm ..)
  obtain ⟨s⟩ := h.song
  exact ⟨{
    toSinger := s.toSinger
    pos := hp
    triv := (s.law none).trivial (sky_trivial ha)
    d := fun v => ⟨hr (some v), s.play (some v), s.law (some v), s.var (some v)⟩
  }⟩

private abbrev quotes (e : Ensemble ν r) : Quotes e.bare :=
  fun {A} x c => ∃ z : Broadcast S A, note e.v z = x ∧ z.cost = c


private lemma Soundcheck.feasible (hc : Soundcheck ν r aux) (e : Ensemble ν r) :
    Feasible e.bare.tests (quotes e) where
  zero A := ⟨.cue (.anchor A 0), by simp [note, Cue.run], rfl⟩
  ticks A I f := ⟨.cue (.stack I (fun i => .anchor A (f i))), by simp [note, Cue.run], rfl⟩
  ten := by
    rintro _ _ _ _ _ _ ⟨z, rfl, rfl⟩ ⟨y, rfl, rfl⟩
    exact ⟨.ten z y, rfl, rfl⟩
  fee_le := by
    rintro _ _ _ ⟨z, rfl, rfl⟩ s - _ _ ⟨hm, rfl⟩
    obtain ⟨m, rfl⟩ := testable hm
    obtain ⟨c, h, cost⟩ := hc.slope e.pos z m
    refine le_trans (Finset.sum_le_sum ?_) (cost s)
    intro v _
    change ν v * (charge (e.d v).R (note e.v z) ((e.d v).R (m.run e.W 1)) -
      pair (note e.v z) (m.run e.W 1)) ≤ _
    rw [(e.d v).charge, tendsto_nhds_unique ((e.d v).pair z m) (h (some v))]

public theorem Soundcheck.gala [ResetAPI] (hc : Soundcheck ν r aux)
    (hp : ∀ v, 0 < ν v) (hr : ∀ v, Vocal (r v)) (hv : Vocal aux)
    (ha : TrivialCenter aux.W) :
    Nonempty (Gala ν r) := by
  obtain ⟨e⟩ := hc.ensemble hp (fun | none => hv | some v => hr v) ha
  obtain ⟨h, good, _, bound⟩ := ResetAPI.exists_height (hc.feasible e)
  refine ⟨⟨e, h, good, fun x => bound ⟨.var x 1 zero_lt_one, ?_, one_mul _⟩⟩⟩
  exact dil_one _

end OAI.NumberTheory.BSD.RADCOM.C02.Sync
