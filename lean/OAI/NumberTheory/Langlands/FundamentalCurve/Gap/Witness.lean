module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.Anomaly
import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.SectorPay
import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.TiltMesh
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Models.ModelFuel
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.SplitFuel
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Tangent
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Interior
public import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Degree.CompatBounds
import OAI.NumberTheory.Langlands.FlagReadout

/-!
# Witness from a tilted mesh
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Gap

open scoped BigOperators


open Entangle
open scoped Matrix.Norms.Elementwise ENNReal

variable {S : Type} [Fintype S] {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
    {X : S → C} {ι : Type} [Fintype ι]
    {c : Chart (Sb (bipro X)) ι} {slope : S → Test ι →ₗ[ℝ] ℝ}
    {κ : Fin 2 → ℝ} {e : Form (Test ι)}
    {D : Degree (Sb (bipro X))} {x : Test ι}

open Score

private theorem readout (hd : Models c.reg (c.d x) D) {d} (J : FlagChain (Sb (bipro X)) d)
    {s : Fin d → ℝ} (ha : Antitone s) (hj : ∀ i, c.reg (J.cut i)) :
    D.lovasz (J.point s) = ↑(J.readout (c.d x) s) := by
  rw [D.lovasz_point J (fun i => hd.ne_bot.mpr (hj i)) ha]
  simp only [FlagChain.readout, FlagChain.hi, FlagChain.lo, hd.rawD_eq_on (hj _)]

variable (hs : c.Sectors slope) (hx : 0 < len C (bipro X))
include hs hx

private theorem prox_width_le (hd : Models c.reg (c.d x) D) (hl : D.hn.L2)
    (Y : Score2 (Sb (bipro X))) (a : S → ℝ) :
    (D.prox Y).width a ≤ Y.width a := by
  have le (b : S → ℝ) :
      (∑ s, b s * (slope s x * len C (X s))) + Y.pair (charge X b) ≤
        (D.prox Y).pair (charge X b) := by
    obtain ⟨_,J,u,hu,hc,hj,hp,_⟩ := exists_pay hs b
    have h := D.prox_ineq hl Y (J.point u)
    rw [readout hd J hu hj, ← EReal.coe_add, EReal.coe_le_coe_iff,
      Score2.pairing_eq, Score2.pairing_eq, hc, hp] at h
    exact h
  simp only [width,npair,Sb.rk_top]
  field_simp
  have l := le (-a)
  simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib] at l
  linarith only [l,le a]

omit hs hx

variable (hc : c.Closed) (hb : AX c κ e)
    {d : ℕ} (J : FlagChain (Sb (bipro X)) d) {s : Fin d → ℝ}
    (ha : Antitone s) (hj : ∀ i, c.reg (J.cut i))
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t)

def price (c : Chart (Sb (bipro X)) ι)
    {d : ℕ} (J : FlagChain (Sb (bipro X)) d) (s : Fin d → ℝ)
    (t : ℝ) (x : Test ι) : ℝ :=
  t * dist (J.point s) 0 ^ 2 + (1 + t⁻¹) * (c.w x).toReal - 2 * J.readout (c.d x) s

include hs hx hc hb ha hj hn ht

private theorem witness_int (hi : x ∈ interior (tests ι)) {r : ℝ} (hr : price c J s t x < r) :
    ∃ k, ∃ G : FlagChain (Sb (bipro X)) k, c.Good G ∧
      (c.gW G x).toReal ≤ price c J s t x ∧
      ∃ b, Witness (J.point s) b G n ∧ dist b (J.point s) ^ 2 ≤ r := by
  obtain ⟨D,hd⟩ := hc x hi
  have hl := hd.warm_iff.mp (hb.toBaseAX.warm (interior_subset hi))
  let F := J.point s
  have ld : dist (D.prox F) F ^ 2 ≤ price c J s t x := by
    have e := prox_dist_bound F hl (readout hd J ha hj) ht
    rw [hd.energy_eq] at e
    exact e
  have dlt : dist (D.prox F) F < √r := (Real.lt_sqrt dist_nonneg).mpr (ld.trans_lt hr)
  let ε := min (1 / √n * √(len C (bipro X))) (√r - dist (D.prox F) F)
  have hε : 0 < ε := lt_min (by positivity) (sub_pos.mpr dlt)
  obtain ⟨b,db,k,G,hb',hg,e⟩ := tilt_mesh F hl hε
  have reg : c.IsGrade G := fun i => hd.ne_bot.mp (hg i)
  rw [← hd.chain_eq reg] at e
  have good := hb.good_of_finite reg hi (ne_top_of_le_ne_top ENNReal.ofReal_ne_top e)
  refine ⟨k,G,good, (ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) e).trans ld, b,
    ⟨hb',fun Y => ⟨D.prox Y, ?_, prox_width_le hs hx hd hl Y⟩⟩, ?_⟩
  · rw [nd2, nd2, ← Score2.dist_eq, ← Score2.dist_eq, Sb.rk_top,
      div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    exact (dist_triangle _ (D.prox F) _).trans
      (add_le_add (D.dist_prox_le hl Y F)
        ((dist_comm ..).le.trans (db.trans (min_le_left ..))))
  · have le := (dist_triangle b (D.prox F) F).trans
      (le_sub_iff_add_le.mp (db.trans (min_le_right ..)))
    exact (pow_le_pow_left₀ dist_nonneg le _).trans_eq
      (Real.sq_sqrt ((sq_nonneg _).trans (ld.trans hr.le)))

omit hs hx hc hb ha hj hn ht

def payMap (c : Chart (Sb (bipro X)) ι)
    {d : ℕ} (J : FlagChain (Sb (bipro X)) d) (s : Fin d → ℝ) : Test ι →ₗ[ℝ] ℝ :=
  ∑ i, s i • (c.deg (J.hi i) - c.deg (J.lo i))

theorem readout_eq_payMap (c : Chart (Sb (bipro X)) ι)
    {d : ℕ} (J : FlagChain (Sb (bipro X)) d) (s : Fin d → ℝ) (x : Test ι) :
    J.readout (c.d x) s = payMap c J s x := by
  simp [FlagChain.readout, Chart.d, payMap]

open _root_.Filter _root_.Topology

include hb

private theorem price_ray (s : Fin d → ℝ) (t) (h : x ∈ tests ι) {z} (hz : z ∈ tests ι) :
    Tendsto (fun a : ℝ => price c J s t (x + a • z)) (𝓝[>] 0)
      (𝓝 (price c J s t x)) := by
  simp only [price, readout_eq_payMap]
  simp only [Chart.w, Chart.d_add, Chart.d_smul, map_add,
    map_smul, smul_eq_mul]
  refine (tendsto_const_nhds.add (((hb.toBaseAX.warm h).ray (hb.toBaseAX.warm hz)).const_mul _)).sub
    (Tendsto.const_mul _ ?_)
  apply tendsto_nhdsWithin_of_tendsto_nhds
  simpa using ((tendsto_id (x:=𝓝 (0:ℝ))).mul_const (payMap c J s z)).const_add (payMap c J s x)

include hs hx hc ha hj hn ht

theorem exists_witness (h : x ∈ tests ι) {r} (hr : price c J s t x < r) :
    ∃ k, ∃ G : FlagChain (Sb (bipro X)) k, ∃ b,
      c.Good G ∧ Witness (J.point s) b G n ∧ dist b (J.point s) ^ 2 ≤ r ∧
      (c.state κ e G).w x ≤ r := by
  classical
  let z : Test ι := 1
  have hz : z ∈ interior (tests ι) := one_interior
  have hlim := price_ray hb J s t h (interior_subset hz)
  have clim : Tendsto (fun a : ℝ => price c J s t (x + a • z) - 2 * e x (a • z))
      (𝓝[>] 0) (𝓝 (price c J s t x)) := by
    have t0 : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa [Form.smul2] using hlim.sub ((t0.mul_const (e x z)).const_mul 2)
  obtain ⟨a,ha0,hp,hq⟩ := ((eventually_mem_nhdsWithin.and
    ((hlim.eventually (gt_mem_nhds hr)).and (clim.eventually (gt_mem_nhds hr))))).exists
  have haz := (tests_cone ι).smul_int (Set.mem_Ioi.mp ha0) hz
  have hi := (tests_cone ι).add_int h haz
  obtain ⟨k,G,hg,hw,b,hb',hd⟩ := witness_int hs hx hc hb J ha hj hn ht hi hp
  refine ⟨k,G,b,hg,hb',hd,?_⟩
  have eu := (hb.grade hg).euler h (interior_subset haz)
  rw [Chart.grade_w hg.reg h, Chart.grade_w hg.reg (interior_subset hi)] at eu
  rw [Chart.state_w _ _ _ _ h]
  exact (le_sub_iff_add_le.mpr (eu.trans hw)).trans (Set.mem_Iio.mp hq).le

end OAI.NumberTheory.Langlands.FundamentalCurve.Gap
