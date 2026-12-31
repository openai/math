module

public import OAI.NumberTheory.Langlands.BlochKato.S7.Desk
import OAI.NumberTheory.Langlands.BlochKato.S7.Wage
import OAI.NumberTheory.Langlands.Surplus
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.RankedSamples

/-!
# Simultaneous approximation and convergence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.S7

open Set _root_.Filter Topology
open scoped ENNReal NNReal

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

namespace Desk.Ready

variable {S : Desk L} (h : S.Ready)
variable [Degree.GridAPI.{0}]
include h

theorem carry (b : ℝ) (i : Option Bool) :
    ∃ r : ℝ, ∀ X, S.φ.SlopeLe X b → (S.val i).SlopeLe X r := by
  obtain ⟨χ,hc⟩ := h.reserve
  have go (X) (hx : S.φ.SlopeLe X b) :=
    hc.error.slopeLe (a := S.a) (b := S.b) h.apos h.bpos (h.mix.symm.slopeLe hx)
  match i with
  | none => exact ⟨b, fun _ hx => hx⟩
  | some false => exact ⟨_,fun X hx => (go X hx).1⟩
  | some true => exact ⟨_,fun X hx => (go X hx).2⟩

theorem limit {u : ℕ → Score2 L} {X} (hu : Tendsto u atTop (𝓝 X))
    {b} (hb : ∀ n, S.φ.SlopeLe (u n) b) :
    S.φ.SlopeLe X b ∧ ∀ i, Tendsto (fun n => S.val i (u n)) atTop (𝓝 (S.val i X)) := by
  have hx := Concave.slopeLe_of_tendsto hu tendsto_const_nhds (Eventually.of_forall hb)
  refine ⟨hx,fun i => ?_⟩
  obtain ⟨r,g⟩ := h.carry b i
  exact Concave.tendsto_of_slope_band (g _ hx) hu (fun n => g _ (hb n))

theorem small (X) : Tendsto (fun t => S.P t X) (𝓝[>] 0) (𝓝 X) :=
  S.φ.tendsto_prox_zero_of_closure (h.dense X)

private theorem small_val (X) (i) (hx : X ∈ (S.val i).dom) :
    Tendsto (fun t => S.val i (S.P t X)) (𝓝[>] 0) (𝓝 (S.val i X)) := by
  obtain ⟨χ,hc⟩ := h.reserve
  have core : X ∈ closure S.pair.dom := by rw [← h.dom]; exact h.dense X
  match i with
  | none => exact S.φ.tendsto_val_prox_zero hx
  | some false =>
      simp only [P, ← h.mix.prox]
      exact hc.error.tendsto_h h.apos h.bpos core hx
  | some true =>
      simp only [P, ← h.mix.prox]
      exact hc.error.tendsto_v h.apos h.bpos core hx

variable [Degree.EnergyAPI.{0}]

omit [Degree.GridAPI.{0}] in
theorem neat_grid {n} (C : FlagChain L n) :
    (S.D none).gridEnergy C < ⊤ ↔ ∀ k, S.neat (C.cut k) := by
  simp [(S.D none).ef.grid_finite,h.neat_mix]

omit [Degree.EnergyAPI.{0}] in
theorem grid_bound {X b} (hx : S.φ.SlopeLe X b)
    {n} (C : FlagChain L n) (hc : C.Samples X) :
    (S.D none).gridEnergy C ≤ ENNReal.ofReal (b^2) :=
  (((S.D none).sf (h.l2 _)).grid_iff X hx.nonneg).mp hx C hc

private theorem approx {X b} (hx : S.φ.SlopeLe X b) {ε : ℝ} (he : 0 < ε) :
    ∃ Y, Test S.neat Y ∧ S.φ.SlopeLe Y b ∧ dist Y X < ε := by
  obtain ⟨n,C,s,hs,hc,hd⟩ := Degree.GridAPI.samples_point X he
  have g := h.grid_bound hx C hc
  refine ⟨_, test_point C ((h.neat_grid C).mp (g.trans_lt ENNReal.ofReal_lt_top)) s,
    ?_, hd⟩
  exact ((S.D none).sf (h.l2 _)).point_le C hs.antitone hx.nonneg g

private theorem round {X b} (hx : S.φ.SlopeLe X b) {ε : ℝ} (he : 0 < ε) :
    ∃ Y, Test S.neat Y ∧ dist Y X < ε ∧ ∀ i, S.val i X < S.val i Y + ε := by
  let s := {Y | Test S.neat Y ∧ S.φ.SlopeLe Y b}
  have hc : X ∈ closure s := by
    rw [Metric.mem_closure_iff]
    intro δ hd
    obtain ⟨Y,hy,sl,lt⟩ := h.approx hx hd
    exact ⟨Y,⟨hy,sl⟩,dist_comm X Y ▸ lt⟩
  obtain ⟨u,hu,t⟩ := mem_closure_iff_seq_limit.mp hc
  have p := (h.limit t (fun n => (hu n).2)).2
  have e : ∀ᶠ n in atTop, ∀ i, S.val i X < S.val i (u n) + ε := by
    refine eventually_all.mpr fun i => ?_
    exact ((p i).add_const ε).eventually (eventually_gt_nhds (by linarith))
  obtain ⟨n,hd,p⟩ := ((Metric.tendsto_nhds.mp t ε he).and e).exists
  exact ⟨_,(hu n).1,hd,p⟩

theorem close (X : Score2 L) (ε : ℝ) (he : 0 < ε) :
    ∃ Y, Test S.neat Y ∧ dist Y X < ε ∧
      ∀ i, X ∈ (S.val i).dom → S.val i X ≤ wage (S.d i) Y + ε := by
  have half := half_pos he
  have e : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, X ∈ (S.val i).dom →
      S.val i X < S.val i (S.P t X) + ε/2 := by
    refine eventually_all.mpr fun i => ?_
    by_cases hx : X ∈ (S.val i).dom
    · filter_upwards [((h.small_val X i hx).add_const (ε/2)).eventually
        (eventually_gt_nhds (lt_add_of_pos_right _ half))] with t ht _
      exact ht
    · exact Eventually.of_forall fun _ h => (hx h).elim
  obtain ⟨t,p,hd,g⟩ := (eventually_mem_nhdsWithin.and
    ((Metric.tendsto_nhds.mp (h.small X) _ half).and e)).exists
  obtain ⟨Y,hy,dy,f⟩ := h.round (S.φ.slopeLe_prox p X) half
  change dist Y (S.P t X) < _ at dy
  refine ⟨Y,hy,(dist_triangle _ _ _).trans_lt
    ((add_lt_add dy hd).trans_eq (add_halves ε)), fun i hx => ?_⟩
  rw [h.pixel _ hy]
  exact ((g i hx).trans (by linarith [f i])).le

end Desk.Ready

end OAI.NumberTheory.Langlands.BlochKato.S7
