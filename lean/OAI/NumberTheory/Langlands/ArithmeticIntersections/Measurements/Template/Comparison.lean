module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Tape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Packet
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Bill.Game
import OAI.NumberTheory.Langlands.BLine.AvgBasis
import OAI.NumberTheory.Langlands.BLine.HarmMax

/-!
# Weak subharmonicity for bill prices

Use the basis-of-stars criterion with boundary averages. The game
comparison applies to the harmonic interpolant plus arbitrarily
small slack (admitting a collar comparison). Upper semicontinuity
at classical points follows already by the testing condition, using
local constancy up to arbitrary price-slack shifts.
-/

noncomputable section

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

lemma observation_at {z : Ground p} (hz : pt z ∈ S.region)
    {g} (h : g ∈ S.germ (pt z)) (n : ℕ) :
    ∃ u, ∀ᶠ x in 𝓝 z, observe g n x u := by
  obtain ⟨c, k⟩ := S.germ_tendsto_norm hz
    (show (fun x => g x - g z) ∈ S.germ (pt z) from
      (S.germ _).sub_mem h ((S.germ _).algebraMap_mem (g z)))
  rw [cn_pt] at k
  have eq := tendsto_nhds_unique (k.mono_left (pure_le_nhds z))
    (tendsto_pure_pure _ _ |>.mono_right (pure_le_nhds _))
  simp only [sub_self, norm_zero] at eq
  have km : Tendsto g (𝓝 z) (𝓝 (g z)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [eq, dist_eq_norm] using k
  have hp : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
  obtain ⟨u, close⟩ := cp_near (x := (g z).val n) hp
  have kg := ((Tilt.continuous_val n).tendsto _).comp km
  refine ⟨u, ?_⟩
  filter_upwards [kg.eventually (Metric.ball_mem_nhds _ hp)] with x hx
  rw [observe, ← dist_eq_norm]
  exact cp_two close (cp_flip (Metric.mem_ball.mp hx).le)

namespace Bill

variable {b : Bill q I} (tune : Tuned I R) (hb : b.Valid R S U)
  (openU : IsOpen U) (sub : U ⊆ S.region)
include tune hb openU sub

lemma background {ε : ℝ} (he : 0 < ε) {z} (hz : pt z ∈ U) :
    ∀ᶠ x in 𝓝 z, (b.Y x).shift (-↑ε) ≤ (b.Y z).shift ε := by
  obtain ⟨G, _, reg, test⟩ := hb.informed
  obtain ⟨H, fin, rel, obs, k⟩ := test _ he
  have atRel (i) : ∃ u, ∀ᶠ x in 𝓝 z, ∀ hx, rel i ⟨x, hx⟩ u := by
    obtain ⟨g, hg, n, eq⟩ := obs i
    obtain ⟨u, v⟩ := observation_at (sub hz) (reg g hg _ hz) n
    rw [eq]
    exact ⟨u, v.mono fun _ h _ => h⟩
  choose u m using atRel
  filter_upwards [continuous_pt.continuousAt.eventually (openU.mem_nhds hz),
    eventually_all.mpr m] with x hx v
  exact k.compare tune.law (a := ⟨x, hx⟩) (b := ⟨z, hz⟩) (u := u)
    (fun i => v i hx) (fun i => (m i).self_of_nhds hz)

variable {d : EReal} {g : Ground p → ℝ}
  (price : ∀ z, pt z ∈ U → (g z : EReal) = max d (b.price z))
include price

lemma upper {z} (hz : pt z ∈ U) : UpperSemicontinuousAt g z := by
  intro r hr
  let ε := (r - g z) / 3
  have he : 0 < ε := by dsimp [ε]; linarith
  filter_upwards [background tune hb openU sub he hz,
    eventually_all.mpr fun t => (hb.score t _ hz).constant_pt,
    eventually_all.mpr fun c => (hb.shows c).eventually_eq hz,
    continuous_pt.continuousAt.eventually (openU.mem_nhds hz)]
    with x le sc prints hx
  suffices g x ≤ g z + ε + ε from this.trans_lt (by dsimp [ε]; linarith)
  have dz : d ≤ g z := (le_max_left ..).trans_eq (price z hz).symm
  have pz : b.price z ≤ g z := (le_max_right ..).trans_eq (price z hz).symm
  rw [← EReal.coe_le_coe_iff, price x hx]
  refine max_le (dz.trans (EReal.coe_le_coe_iff.mpr (by linarith))) ?_
  refine iSup₂_le (fun m hm => ?_)
  have st : (b.stake x m ((b.Y x).shift (-↑ε))).price ≤ (g z : EReal) + ε := by
    have eq : b.stake x = b.stake z := by unfold stake; rw [show b.score x = b.score z from funext sc]
    rw [eq]
    exact (stake_price (fun c => prints c ▸ hm c) le).trans (add_le_add pz le_rfl)
  rw [stake_shift] at st
  have k := add_le_add st (le_rfl (a := (ε : EReal)))
  rw [add_assoc, ← EReal.coe_neg, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero,
    add_zero] at k
  rw [EReal.coe_add, EReal.coe_add]
  exact k

open ArithmeticIntersections.Literal (PacketTheory)

variable [SheetTheory] [PacketTheory] [Amplifier] [IsAlgClosed (Ground p)]

public theorem comparison_rule (study : S.Admissible)
    (bounded : ∀ x ∈ U, ∃ c, ∀ᶠ z in x.cn, |g z| ≤ c) :
    WPSHOn U g := by
  change ∀ x ∈ U, BoundedAt x g at bounded
  refine wpshOn_of_basis_classical openU bounded (fun _ => upper tune hb openU sub price) ?_
  intro x hx V hv
  obtain ⟨A, compare, mem, hA⟩ := exists_preview study sub (price_comparison tune hb)
    Set.inter_subset_right (inter_mem hv (openU.mem_nhds hx))
  refine ⟨A.dom, mem_interior_iff_mem_nhds.mpr mem, fun _ hz => (hA hz).1, ?_⟩
  have inc : A.dom.set ⊆ U := fun _ hz => (hA hz).2
  intro z hz
  refine le_of_forall_gt_imp_ge_of_dense (fun r hr => ?_)
  rw [← EReal.coe_le_coe_iff, price z (inc hz)]
  refine max_le ?_ ?_
  · by_contra! h
    refine hr.not_ge (A.dom.const_le_avg hz fun y hy => ?_)
    have yu := inc (A.dom.bd_subset hy)
    refine (bounded y yu).le_extend (Eventually.frequently ?_)
    filter_upwards [tendsto_pt_cn y (openU.mem_nhds yu)] with w hw
    rw [← EReal.coe_le_coe_iff, price w hw]
    exact h.le.trans (le_max_left ..)
  let h := A.dom.interp (extend g)
  have harm : HarmOn A.dom.set h := A.dom.harmOn_interp _
  have eq : h z = A.dom.avg (extend g) (pt z) :=
    (harm _ hz).extend_pt.symm.trans (A.dom.extend_interp _ hz)
  let δ := r - h z
  have positive : 0 < δ := sub_pos.mpr (eq.trans_lt hr)
  let G := {y | ∀ w, pt w = y → g w ≤ h w + δ}
  have collar : ↑A.dom.bd ⊆ interior G := by
    intro y hy
    have ys := A.dom.bd_subset hy
    have bd : extend h y = extend g y := A.dom.extend_interp_of_mem_bd _ hy
    have near : ∀ᶠ w in y.cn, g w ≤ h w + δ := by
      obtain ⟨c, hc, lt⟩ := exists_between (show extend g y < extend h y + δ by linarith)
      filter_upwards [(bounded _ (inc ys)).eventually_lt hc,
        ((harm y ys).tendsto.add_const δ).eventually (lt_mem_nhds lt)] with w h k
      exact h.le.trans (le_of_lt k)
    exact mem_interior_iff_mem_nhds.mpr (eventually_comap.mp near)
  have low : b.price z ≤ ((h z + δ : ℝ) : EReal) := by
    refine compare (interior G) isOpen_interior collar _
      (harm.add (harmOn_const δ)) ?_ ⟨z, hz⟩
    intro w hw
    apply le_trans _ (EReal.coe_le_coe_iff.mpr (interior_subset hw w rfl))
    exact (le_max_right ..).trans_eq (price _ (inc w.property)).symm
  rwa [show h z + δ = r from add_sub_cancel ..] at low

end Bill

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template
