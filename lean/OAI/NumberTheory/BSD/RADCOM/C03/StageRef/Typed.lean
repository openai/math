module
public import OAI.NumberTheory.BSD.RADCOM.C03.StageRef.Basic
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.DegDefs
public import OAI.NumberTheory.HeckeWeil.AR.Calibrate
public import OAI.NumberTheory.HeckeWeil.G.Trim

/-!
# Stage reference degrees on indicators

Use with RecognitionAPI, CutAPI. Also prove indicator density
in a trimmed stage. For this, approximate any finite-height flag
by HN optimizers all of whose levels have finite height.
No coarea formula required.

Also the interface for the grid theorem (service `GridTheory`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.G.Stage
open AR Filter Set Topology

variable {P : Type} {ν : P → ℝ} (S : Stage ν) {A : S.F}
variable [RecognitionAPI.{1}]

/-- Reference degree on register cuts (probability units). -/
def D (z : S.Ref A) : OAI.NumberTheory.BSD.RADCOM.Deg (Obj (S.X A)) ℝ where
  Reg x := S.h (ind x) ≠ ⊤
  deg x := S.val z (ind x)

theorem D_reg {z : S.Ref A} {x} : (S.D z).Reg x ↔ S.h (ind x) ≠ ⊤ := Iff.rfl

theorem D_deg (z : S.Ref A) (x) : (S.D z).deg x = S.val z (ind x) := rfl

variable [CutAPI.{1}]

theorem full_D {z : S.Ref A} (hz : S.Valid z) : (S.D z).Full where
  inf hx hy := by
    rw [D_reg, ind_inf]
    exact (S.h_inf_sup_finite hx hy).1
  sup hx hy := by
    rw [D_reg, ind_sup]
    exact (S.h_inf_sup_finite hx hy).2
  bot := by rw [D_reg, ind_bot, show S.h (0 : S.X A) = 0 from S.h_zero]; simp
  deg_bot := by rw [D_deg, ind_bot, val_at_zero]
  supermod hx hy := by
    simp only [D_deg, ind_inf, ind_sup]
    exact S.val_supermod hz hx hy
  top := by rw [D_reg, ind_top, h_anchor]; simp
  closed := by
    simp_rw [D_reg, D_deg, ← S.expense_le]
    exact (S.expense_cost hz).lsc.isClosed_epigraph.preimage
      ((continuous_ind.comp continuous_fst).prodMk (WithTop.continuous_coe.comp continuous_snd.neg))
  bdd := by
    obtain ⟨C, hC, hc⟩ := S.prize_sub_le hz
    refine ⟨C, fun {x} _ => (S.val_le_prize ..).trans ?_⟩
    specialize hc (ind x) 0
    rw [prize_at_zero, sub_zero] at hc
    refine hc.trans (mul_le_of_le_one_right hC ?_)
    have : size (ind x) ^ 2 ≤ 1 := by
      rw [size_sq_ind]
      simpa [total_obj, Lat.rate_one] using len_le_total x
    change size (ind x) ≤ 1
    nlinarith

private theorem approx {x : S.X A} (hx : S.h x ≠ ⊤) (ε : ℝ) (hε : 0 < ε) :
    ∃ y : S.X A, dist x y < ε ∧ ∀ t, S.h (ind (cut y t)) ≠ ⊤ := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hx
  obtain ⟨a, ha, ha'⟩ : ∃ a : ℝ, 0 < a ∧ a * r < ε ^ 2 := by
    have h : Tendsto (fun t => t * r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const r).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have ev : ∀ᶠ t in (𝓝[>] (0 : ℝ)), 0 < t := self_mem_nhdsWithin
    exact (ev.and (h.eventually (gt_mem_nhds (pow_pos hε 2)))).exists
  let f (p : S.X A) : WithTop ℝ := ↑a * S.h p + ↑(-pair p x : ℝ)
  have hf : BTCost f := (S.arith.btCost.mul ha.le).add (btCost_neg_pair x)
  let y := hn f
  refine ⟨y, ?_, fun t => ?_⟩
  · have h₁ : -pair x y ≤ a * r + -size x ^ 2 := by
      have h : (↑(-pair x y : ℝ) : WithTop ℝ) ≤ f x := hf.support x
      dsimp only [f] at h
      rwa [← hr, pair_self, ← WithTop.coe_mul, ← WithTop.coe_add, WithTop.coe_le_coe] at h
    have h₂ : -pair x y ≤ -size y ^ 2 := by
      rw [AR.pair_comm]
      apply WithTop.coe_le_coe.mp
      calc
        _ ≤ f y := le_add_of_nonneg_left (by simpa using WT.mul_le ha.le (S.h_nonneg y))
        _ = _ := hf.value
    have : dist x y ^ 2 ≤ a * r := by linarith only [dist_sq_eq x y, h₁, h₂]
    nlinarith
  · intro e
    have h : f (ind (cut y t)) ≠ ⊤ := (hf.cut_value t).trans_ne WithTop.coe_ne_top
    apply h
    dsimp only [f]
    rw [e, WithTop.mul_top (by simpa using ha.ne'), WithTop.top_add]

theorem dense_finite_levels (hs : S.Trimmed) :
    Dense {y : S.X A | ∀ t, S.h (ind (cut y t)) ≠ ⊤} := by
  intro x
  refine closure_minimal ?_ isClosed_closure (hs A x)
  intro y hy
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨z, hz, hg⟩ := S.approx hy ε he
  exact ⟨z, hg, hz⟩

theorem dense_D (hs : S.Trimmed) (z : S.Ref A) :
    Dense {x | (S.D z).Reg x} := by
  intro x
  let t : ℝ := 1/2
  have ct : ContinuousAt (cut (ind x)) t := by
    refine (continuousAt_const (y := x)).congr ?_
    filter_upwards [Ioo_mem_nhds (show 0 < t by norm_num [t])
      (show t < 1 by norm_num [t])] with r hr
    exact (cut_ind_of_mem x hr.1 hr.2.le).symm
  have ht : Tendsto (fun y => cut y t) (𝓝 (ind x)) (𝓝 x) := by
    have h := (continuousAt_cut ct).tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
    simpa [Function.comp_def, cut_ind_of_mem x (show 0 < t by norm_num [t])
      (show t ≤ 1 by norm_num [t])] using h
  rw [mem_closure_iff_nhds]
  intro s h
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.mp (S.dense_finite_levels hs (ind x)) _ (ht h)
  exact ⟨cut y t, hy, hy' t⟩


omit [RecognitionAPI.{1}] [CutAPI.{1}] in
theorem val_lip {z w : S.Ref A} (hz : S.Valid z) (hw : S.Valid w)
    {t : P → ℝ} (ht : Set.Finite {v | t v ≠ 0})
    (h : ∀ v, z v ≤ shift (w v) (t v)) (h' : ∀ v, w v ≤ shift (z v) (t v))
    (x y : S.X A) :
    |(S.val w x - S.val z x) - (S.val w y - S.val z y)| ≤
      (∑ᶠ v, ν v * t v) * d1 x y := by
  have hx : x ⊓ y ≤ x := inf_le_left
  have hy : x ⊓ y ≤ y := inf_le_right
  rw [d1_eq, gap_eq, gap_eq, inf_comm y]
  rw [abs_le]
  constructor
  · linarith only [S.val_inc_le hw hz ht h hx, S.val_inc_le hz hw ht h' hy]
  · linarith only [S.val_inc_le hz hw ht h' hx, S.val_inc_le hw hz ht h hy]

theorem D_lip {z w : S.Ref A} (hz : S.Valid z) (hw : S.Valid w)
    {t : P → ℝ} (ht : Set.Finite {v | t v ≠ 0})
    (h : ∀ v, z v ≤ shift (w v) (t v)) (h' : ∀ v, w v ≤ shift (z v) (t v))
    (x y) :
    |((S.D w).deg x - (S.D z).deg x) - ((S.D w).deg y - (S.D z).deg y)| ≤
      (∑ᶠ v, ν v * t v) * dist x y := by
  simpa only [D_deg, dist_eq_d1, d1_eq, gap_ind] using S.val_lip hz hw ht h h' (ind x) (ind y)

end OAI.NumberTheory.HeckeWeil.G.Stage

namespace OAI.NumberTheory.HeckeWeil.G.Stage
open AR
variable {P : Type} {ν : P → ℝ} (S : Stage ν) {A B : S.F}

theorem h_grid_finite {x : S.X A} {y : S.X B}
    (hx : S.h x ≠ ⊤) (hy : S.h y ≠ ⊤) :
    let X := x ⊗ᵍ (0 : S.X B)
    let Y := (0 : S.X A) ⊗ᵍ y
    S.h (X ⊓ Y) ≠ ⊤ ∧ S.h (X ⊔ Y) ≠ ⊤ :=
  S.h_inf_sup_finite
    (by rw [h_ten, show S.h (0 : S.X B) = 0 from S.h_zero, add_zero]; exact hx)
    (by rw [h_ten, show S.h (0 : S.X A) = 0 from S.h_zero, zero_add]; exact hy)

/-- Rectangle and join-of-cylinders degree formula. -/
class GridTheory : Prop where
  val_grid {P : Type} {ν : P → ℝ} (S : Stage ν) {A B : S.F}
    (hr : Robust S)
    {z : S.Ref A} {w : S.Ref B} (hz : S.Valid z) (hw : S.Valid w)
    {x : S.X A} {y : S.X B} (ix : IsInd x) (iy : IsInd y)
    (hx : S.h x ≠ ⊤) (hy : S.h y ≠ ⊤) :
    let d := S.val (fun v => z v ⊗ᵍ w v)
    let X := x ⊗ᵍ (0 : S.X B)
    let Y := (0 : S.X A) ⊗ᵍ y
    d (X ⊓ Y) = S.val z x * len y + len x * S.val w y ∧
      d (X ⊔ Y) = d X + d Y - d (X ⊓ Y)

alias val_grid := GridTheory.val_grid

end OAI.NumberTheory.HeckeWeil.G.Stage
