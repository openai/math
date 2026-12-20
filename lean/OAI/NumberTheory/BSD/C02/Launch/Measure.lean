module

public import OAI.NumberTheory.HeckeWeil.AR.Angle
public import OAI.NumberTheory.HeckeWeil.G.Trim
public import OAI.NumberTheory.BSD.C03.Charge
public import OAI.NumberTheory.BSD.AR
import OAI.NumberTheory.HeckeWeil.AR.Calibrate

/-!
# Two facts for metric realization

* Charge on indicators matches the charge defined via specialization.
* Cuts of finite height are dense if the finite-height scores are dense.
-/

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.AR.OrderedSolar

public theorem specCharge_eq_charge {X Y : Type*} [Flags X] [WBT Y] {R : X → Y} (h : OrderedSolar R)
    (x : Obj X) {z : Y} (hz : Capped z) :
    specCharge (specialize R) x z = charge R (ind x) z := by
  obtain ⟨b, hb, hcap, _⟩ := hz.common hz
  have he : 0 ≤ b+b := add_nonneg hb.le hb.le
  have hshift : InCap 0 (b+b) (shift z b) := by simpa using hcap.shift b
  have q := h.charge_ind x he hshift
  rw [inf_comm, ← h.isSpec.specCharge_eq_zero_based _ he hshift,
    h.isSpec.specCharge_shift x hz, h.charge_shift_right, ind_len] at q
  exact (add_right_cancel q).symm

end OAI.NumberTheory.HeckeWeil.AR.OrderedSolar

namespace OAI.NumberTheory.HeckeWeil.G.Stage

open HeckeWeil.AR Set Filter Topology

variable {P : Type} {ν : P → ℝ} (S : Stage ν)

/-- Scores whose cuts all have finite height are dense. -/
public theorem dense_all_cuts (ht : S.Trimmed) (A : S.F) :
    Dense {x : S.X A | ∀ t, S.h (ind (cut x t)) ≠ ⊤} := by
  refine fun x => closure_minimal ?_ isClosed_closure (ht A x)
  intro z hz
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp (show S.h z ≠ ⊤ from hz)
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨c, hc, hc'⟩ : ∃ c, 0 < c ∧ c*b < ε^2 := by
    have t : Tendsto (· * b) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (show Tendsto id (𝓝 (0 : ℝ)) _ from tendsto_id) (s := Ioi 0)).mul_const b
    exact ((show ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c from self_mem_nhdsWithin).and
      (t.eventually (gt_mem_nhds (pow_pos hε 2)))).exists
  -- Proximal regularization at z.
  let f (y : S.X A) := ↑c * S.h y + ↑(-pair y z : ℝ)
  have hf : BTCost f := (S.arith.btCost.mul hc.le).add (btCost_neg_pair z)
  let y := hn f
  refine ⟨y, fun t h => ?_, ?_⟩
  · have e := hf.cut_value t
    change S.h (ind (cut (hn f) t)) = ⊤ at h
    dsimp only [f] at e h
    rw [h, WithTop.mul_top (WithTop.coe_pos.mpr hc).ne', WithTop.top_add] at e
    exact WithTop.coe_ne_top e.symm
  · have l : -pair z y ≤ c*b + - (size z ^ 2) := by
      apply WithTop.coe_le_coe.mp
      refine (hf.support z).trans_eq ?_
      dsimp only [f]; rw [pair_self, WithTop.coe_add, WithTop.coe_mul, hb]
    have u : -pair y z ≤ -(size y ^ 2) :=
      WithTop.coe_le_coe.mp
        ((le_add_of_nonneg_left (WT.mul_nonneg hc.le (S.h_nonneg y))).trans_eq hf.value)
    rw [AR.pair_comm] at u
    refine (sq_lt_sq₀ dist_nonneg hε.le).mp ?_
    rw [dist_sq_eq]
    linarith only [l, u, hc']

/-- Finite-height cuts are dense. -/
public theorem dense_ind (ht : S.Trimmed) (A : S.F) :
    Dense {x : Obj (S.X A) | S.h (ind x) ≠ ⊤} := by
  intro x
  have e {t : ℝ} (h : t ∈ Ioo 0 1) : cut (ind x) t = x :=
    cut_ind_of_mem x h.1 h.2.le
  have hm : (1/2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have c : ContinuousAt (cut (ind x)) (1/2) :=
    continuousAt_const.congr (eventually_of_mem (isOpen_Ioo.mem_nhds hm) fun _ h => (e h).symm)
  rw [← e hm]
  refine mem_closure_iff_nhds.mpr fun s hs => ?_
  have v : ContinuousAt (fun y => cut y (1/2)) (ind x) :=
    (continuousAt_cut c).comp (f := fun y => (y, 1/2))
      (continuousAt_id.prodMk_nhds continuousAt_const)
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.mp (S.dense_all_cuts ht A (ind x)) _ (v hs)
  exact ⟨_, hy, hy' _⟩

end OAI.NumberTheory.HeckeWeil.G.Stage
