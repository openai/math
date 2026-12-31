module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Cut.CartanInitialRecover
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart

/-!
# Recovering ADM data; lifting via a Gaussian collar

Compute the selector on a spacetime solution by lowering Christoffel symbols
and using metric-compatibility of the spin plus the scale equation.

To show the pure ADM lift solves spatial CEFE (with the corresponding
Einstein current), manufacture spacetime fields with the given initial
geometry. Use recovery uniqueness, and identify the charge by contracted
Gauss-Codazzi.

Finally analyze normalizations of the lifted data, including the one-component
boost convention and through-zero residual gauge fixing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Cut

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Matrix
open Cartan

open SmoothBranching.Extensions
open Coord

variable {d : Data} {t : ℝ} {x : V 3}

/-! ## Regularity of the charge -/

/-- No symmetry hypothesis. -/
lemma cd_charge {k : ℕ∞ω} (hd : ContDiffAt ℝ (k+2) d x) (hp : (d.h x).PosDef) (κ : ℝ) :
    ContDiffAt ℝ k (charge κ d) x := by
  have hh : ContDiffAt ℝ (k+1+1) d.h x := by rw [add_assoc]; exact hd.fst
  have hk : ContDiffAt ℝ (k+1) d.k x :=
    hd.snd.of_le (by rw [show k+2 = k+1+1 by rw [add_assoc]; rfl]; exact le_self_add)
  have H := hh.of_le le_self_add
  have K := hk.of_le le_self_add
  have hi := H.matrix_inv (unit_det hp).ne_zero
  have hc : ContDiffAt ℝ (k+1) (christ d.h) x := by
    have p i j l := (hh.pd i le_rfl).matrix_elem j l
    simp only [contDiffAt_pi]
    exact fun i j k => contDiffAt_const.mul (.sum fun l _ =>
      (hi.matrix_elem i l).mul (((p j k l).add (p k j l)).sub (p l j k)))
  have I := hi.of_le le_self_add
  have D := hc.of_le le_self_add
  have cp p := hc.pd p le_rfl
  simp only [contDiffAt_pi] at D cp
  have hr i j k' l : ContDiffAt ℝ k (fun z => riemannUp d.h z i j k' l) x :=
      ((cp k' i l j).sub (cp l i k' j)).add (.sum fun a _ =>
        ((D i k' a).mul (D a l j)).sub ((D i l a).mul (D a k' j)))
  have hs : ContDiffAt ℝ k (scalar d.h) x :=
    .sum fun i _ => .sum fun j _ => (I.matrix_elem i j).mul (.sum (s := Finset.univ) fun a _ => hr a i a j)
  have hn : ContDiffAt ℝ k (nabla d.h d.k) x := by
    simp only [contDiffAt_pi]
    exact fun i j k => ((hk.pd i le_rfl).matrix_elem j k).sub (.sum fun l _ =>
      ((D l i j).mul (K.matrix_elem l k)).add ((D l i k).mul (K.matrix_elem j l)))
  simp only [contDiffAt_pi] at hn
  have hm : ContDiffAt ℝ k d.mom x := contDiffAt_pi.mpr fun i =>
    .sum fun a _ => .sum fun b _ => (I.matrix_elem a b).mul ((hn a b i).sub (hn i a b))
  have A := I.matrix_mul K
  have tr {a : V 3 → Mat 3 3} (ha : ContDiffAt ℝ k a x) :
      ContDiffAt ℝ k (fun z => (a z).trace) x := .sum fun i _ => ha.matrix_elem i i
  have ham : ContDiffAt ℝ k d.ham x :=
    (hs.add ((tr A).pow 2)).sub (tr (A.matrix_mul A))
  have C := (contDiffAt_cholesky hp).comp x (H.of_le le_self_add)
  exact C.matrix_det.smul (((ham.div_const 2).add contDiffAt_const).tx
    (((C.matrix_inv (isUnit_det_cholesky hp).ne_zero).matrix_transpose.matrix_mulVec hm).neg))

/-! ## Lowering Christoffel symbols on a slice -/

variable {g : V 4 → Mat 4 4}

def low (g : V 4 → Mat 4 4) (z : V 4) (i j : Fin 4) : V 4 := fun a =>
  2⁻¹ * (pd i g z j a + pd j g z i a - pd a g z i j)

lemma raised (g : V 4 → Mat 4 4) (z : V 4) (i j : Fin 4) :
    (fun a => christ g z a i j) = (g z)⁻¹ *ᵥ low g z i j := by
  funext a
  simp only [christ, low, mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

lemma data_k [SecondAPI] (hs : Sliced (g (tx t x))) (i j : Fin 3) :
    (sliceData g t).k x i j = -(sliceNormal (g (tx t x)) ⬝ᵥ low g (tx t x) i.succ j.succ) := by
  change -bil (g (tx t x)) (sliceNormal (g (tx t x))) (acc g (tx t) x i j) = _
  rw [acc_tx, raised, bil, mulVec_inv_mulVec₀ hs.det_ne]

lemma low_sym {z : V 4} (hg : DifferentiableAt ℝ g z)
    (hs : ∀ᶠ p in 𝓝 z, (g p).IsSymm) (i j : Fin 4) :
    low g z i j = low g z j i := by
  have h : (fun p => (g p)ᵀ) =ᶠ[𝓝 z] g := hs
  funext a
  have e : (pd a g z).IsSymm := by rw [Matrix.IsSymm, ← pd_matrix_transpose hg, h.pd_eq]
  rw [low, low, add_comm, e.apply j i]

lemma low_scale {z : V 4} (hg : DifferentiableAt ℝ g z) {f : V 4 → ℝ}
    (hf : DifferentiableAt ℝ f z) (i j : Fin 4) :
    low (fun p => f p • g p) z i j =
      f z • low g z i j + (pd i f z / 2) • g z j + (pd j f z / 2) • g z i -
        (g z i j / 2) • parts f z := by
  funext a
  simp only [low, pd_fun_smul hf hg, Matrix.add_apply, Matrix.smul_apply,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, parts]
  ring

lemma parts_factor {z : V 4} {w : V 4 → ℝ}
    (hw : DifferentiableAt ℝ w z) (hn : w z ≠ 0) :
    parts (fun p => (w p)⁻¹ ^ 2) z = (-2 * (w z)⁻¹ ^ 3) • parts w z := by
  funext i
  have h : (fun p => w p * (w p)⁻¹) =ᶠ[𝓝 z] fun _ => 1 :=
    (hw.continuousAt.eventually_ne hn).mono fun _ => mul_inv_cancel₀
  have hi : DifferentiableAt ℝ (fun p => (w p)⁻¹) z := hw.inv hn
  have e : pd i (fun p => (w p)⁻¹) z = -(w z)⁻¹ * ((w z)⁻¹ * pd i w z) := by
    apply mul_left_cancel₀ hn
    rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hn, neg_one_mul, mul_comm _ (pd i w z),
      eq_neg_iff_add_eq_zero, add_comm, ← pd_fun_mul hw hi, h.pd_eq, pd_const]
  simp only [Pi.smul_apply, smul_eq_mul, parts, pow_two, pd_fun_mul hi hi, e]
  ring

lemma bil_scale (g : Mat 4 4) (r : ℝ) (v w : V 4) :
    bil (r • g) v w = r * bil g v w := by rw [bil, smul_mulVec, dotProduct_smul]; rfl

lemma normal_scale {g : Mat 4 4} (hs : Sliced g) {w : ℝ} (hn : w ≠ 0) :
    sliceNormal (w⁻¹ ^ 2 • g) = |w| • sliceNormal g := by
  have e : bil (w⁻¹ ^ 2 • g) (|w| • sliceNormal g) (|w| • sliceNormal g) = -1 := by
    rw [bil_scale, bil_smul_left, bil_smul_right, hs.sliceNormal_unit, ← mul_assoc |w|,
      ← sq, sq_abs, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hn, one_pow, one_mul]
  refine ((hs.smul (sq_pos_of_ne_zero (inv_ne_zero hn))).sliceNormal_unique
    ⟨by rw [e]; norm_num, mul_pos (abs_pos.mpr hn) hs.sliceNormal_time.2⟩ e ?_).symm
  intro v hv
  rw [bil_scale, bil_smul_left, hs.bil_sliceNormal, hv, mul_zero, mul_zero, mul_zero]

lemma normal_dot_row {g : Mat 4 4} (hs : Sliced g) (i : Fin 3) :
    sliceNormal g ⬝ᵥ g i.succ = 0 := by
  rw [dotProduct_comm]
  change (g *ᵥ _) i.succ = 0
  rw [hs.lower_sliceNormal]; simp

lemma data_scaled [SecondAPI] {w : V 4 → ℝ} (hg : DifferentiableAt ℝ g (tx t x))
    (hs : Sliced (g (tx t x))) (hw : DifferentiableAt ℝ w (tx t x)) (hn : w (tx t x) ≠ 0)
    (i j : Fin 3) :
    let z := tx t x
    let n := sliceNormal (g z)
    (sliceData (fun p => (w p)⁻¹ ^ 2 • g p) t).k x i j =
      |w z|⁻¹ * (-(n ⬝ᵥ low g z i.succ j.succ) - (n ⬝ᵥ parts w z) / w z * g z i.succ j.succ) := by
  let z := tx t x
  have hf : DifferentiableAt ℝ (fun p => (w p)⁻¹ ^ 2) z := (hw.inv hn).pow 2
  dsimp only
  rw [data_k (g := fun p => (w p)⁻¹ ^ 2 • g p) (hs.smul (sq_pos_of_ne_zero (inv_ne_zero hn))),
    normal_scale hs hn, low_scale hg hf, parts_factor hw hn]
  simp only [smul_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_smul,
    normal_dot_row hs, smul_eq_mul, mul_zero, add_zero]
  rw [show |w (tx t x)|⁻¹ = |w (tx t x)| * (w (tx t x))⁻¹ ^ 2 by
    rw [inv_pow, ← sq_abs, pow_two, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (abs_ne_zero.mpr hn), one_mul]]
  ring

lemma m_lower {a : Raw} (ht : TimeFrame a.cof) (v : V 4) :
    mdot a.spatial.N (a.cof *ᵥ a.metric⁻¹ *ᵥ v) = sliceNormal a.metric ⬝ᵥ v := by
  rw [spatial_N ht, mdot_eq_bil, ← bil_pull, ← Raw.metric, bil,
    mulVec_inv_mulVec₀ (Raw.det_metric ht.det)]

lemma get_zero' {α : Type} [AddCommGroup α] (i j : Fin 4) : Two.get (0 : Two α) i j = 0 := by
  simp [Two.get, join, row4]

section
variable {u : V 4 → Raw} {κ : ℝ} {Y : Current}

local notation "z₀" => tx t x
local notation "u₀" => cutSp u t
local notation "g₀" => Cap.g (cap u)
local notation "w₀" => Cap.Ω (cap u)
local notation "n₀" => sliceNormal (g₀ z₀)

def scaleForm (a : Raw) : V 4 := fun i => (a.A i).lam

lemma cut_diff (hu : DifferentiableAt ℝ u z₀) : DifferentiableAt ℝ u₀ x :=
  rawSpCL.differentiableAt.comp x (hu.comp (f := tx t) x
    ((differentiableAt_const t).tx differentiableAt_id))

lemma cut_legD [BridgeAPI]
    (hu : DifferentiableAt ℝ u z₀) (he : Exact u κ z₀ Y) (i j : Fin 3) :
    legD u₀ x i j =
      (u z₀).cof *ᵥ (u z₀).metric⁻¹ *ᵥ low g₀ z₀ i.succ j.succ +
      scaleForm (u z₀) j.succ • (u z₀).spatial.leg i -
      g₀ z₀ i.succ j.succ • ((u z₀).cof *ᵥ (u z₀).metric⁻¹ *ᵥ scaleForm (u z₀)) := by
  have dl : DifferentiableAt ℝ (fun z => (u z).spatial.leg j) z₀ :=
    ((legCL j).comp rawSpCL).differentiableAt.comp _ hu
  have dp : pd i (fun y => (u₀ y).leg j) x =
      pd i.succ (fun z => (u z).spatial.leg j) z₀ :=
    congrFun (parts3_slice dl) i
  have hf : (unsplitAt u z₀ 0).F = 0 :=
    show (unsplitAt u z₀ Y).F = 0 by rw [he.eqn]; rfl
  have e := spin_torsion hu he.det (fun i j => by rw [hf,get_zero']; rfl) i.succ j.succ
  simp only [raised] at e
  rw [legD, dp]
  exact e

lemma cut_bent [BridgeAPI]
    (hu : DifferentiableAt ℝ u z₀) (he : Exact u κ z₀ Y)
    (ht : TimeFrame (u z₀).cof) (i j : Fin 3) :
    bent u₀ x i j =
      -(n₀ ⬝ᵥ low g₀ z₀ i.succ j.succ) +
        g₀ z₀ i.succ j.succ * (n₀ ⬝ᵥ scaleForm (u z₀)) := by
  rw [bent_apply (cut_diff hu), cut_legD hu he]
  rw [show u₀ x = (u z₀).spatial from rfl]
  rw [m_sub, m_add, m_smul, m_smul, m_lower ht, m_lower ht,
    (legs_raw ht.spacelike).perp, mul_zero, add_zero, neg_sub, sub_eq_add_neg, add_comm]
  rfl

lemma cut_n (hu : DifferentiableAt ℝ u z₀) (he : Exact u κ z₀ Y)
    (ht : TimeFrame (u z₀).cof) :
    mdot (u₀ x).N (u₀ x).I.n =
      (n₀ ⬝ᵥ parts w₀ z₀) + (w₀ z₀) * (n₀ ⬝ᵥ scaleForm (u z₀)) := by
  change mdot (u z₀).spatial.N (u z₀).I.n = _
  rw [← normal_from_scale (Y := Y) hu he.det (by rw [he.eqn]; exact fun _ => rfl),
    m_lower ht, dotProduct_add, dotProduct_smul]
  rfl

lemma cut_read [BridgeAPI]
    (hu : DifferentiableAt ℝ u z₀) (he : Exact u κ z₀ Y)
    (ht : TimeFrame (u z₀).cof) (hn : w₀ z₀ ≠ 0) (i j : Fin 3) :
    readB (u₀ x) (parts3 u₀ x) i j =
      -(n₀ ⬝ᵥ low g₀ z₀ i.succ j.succ) -
        (n₀ ⬝ᵥ parts w₀ z₀) / w₀ z₀ * g₀ z₀ i.succ j.succ := by
  rw [readB, cut_n hu he ht, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    ← bent, cut_bent hu he ht, show (u₀ x).gram i j = g₀ z₀ i.succ j.succ from rfl,
    show (u₀ x).I.Ω = w₀ z₀ from rfl,
    add_div, mul_div_cancel_left₀ _ hn]
  ring

lemma selector_cut [BridgeAPI] [SecondAPI]
    (hu : DifferentiableAt ℝ u z₀)
    (he : Exact u κ z₀ Y)
    (ht : TimeFrame (u z₀).cof) (hn : (u z₀).I.Ω ≠ 0) :
    selector u₀ x = sliceData (cap u).physical t x := by
  have hg : DifferentiableAt ℝ g₀ z₀ :=
    ((cd_rawmetric (k := 1) contDiffAt_id).differentiableAt (by decide)).comp z₀ hu
  have hw : DifferentiableAt ℝ w₀ z₀ := hu.fst.fst
  have hs z : (g₀ z).IsSymm := (isSymm_eta 4).pull (u z).cof
  refine Prod.ext rfl ?_
  change (selector u₀).k x = (sliceData (fun z => (w₀ z)⁻¹ ^ 2 • g₀ z) t).k x
  have symm : (readB (u₀ x) (parts3 u₀ x)).IsSymm := by
    ext i j
    rw [transpose_apply, cut_read hu he ht hn, cut_read hu he ht hn,
      low_sym hg (Eventually.of_forall hs), (hs z₀).apply _ _]
  ext i j
  rw [selector_k, sym_self symm, Matrix.smul_apply, cut_read hu he ht hn]
  exact (data_scaled hg ht.sliced hw hn i j).symm

end

/-! ## Charges -/

lemma unit_col (m : Mat 4 4) (i : Fin 4) :
    m *ᵥ Pi.single i 1 = m.col i := by funext j; simp [mulVec]

lemma current_time {m g : Mat 4 4} (hm : pull (eta 4) m = g) (hg : Sliced g) (s : Mat 4 4) :
    current m s 0 =
      (m.det / (-sliceLapse g)) • (m *ᵥ g⁻¹ *ᵥ s *ᵥ sliceNormal g) := by
  conv_rhs => rw [← inv_mulVec_mulVec₀ hg.det_ne (sliceNormal g), hg.lower_sliceNormal]
  simp only [current, hm, mulVec_smul, smul_smul, mulVec_mulVec]
  rw [unit_col, div_mul_cancel₀ _ (neg_ne_zero.mpr hg.lapse_pos.ne')]
  simp only [Matrix.mul_assoc]

lemma current_zero_iff {m : Mat 4 4} (ht : TimeFrame m) (s : Mat 4 4) :
    current m s 0 = 0 ↔ s *ᵥ sliceNormal (pull (eta 4) m) = 0 := by
  rw [current_time rfl ht.sliced, smul_eq_zero,
    or_iff_right (div_ne_zero ht.det (neg_ne_zero.mpr ht.sliced.lapse_pos.ne'))]
  constructor
  · intro h
    rw [← mulVec_inv_mulVec₀ ht.sliced.det_ne (s *ᵥ _),
      ← inv_mulVec_mulVec₀ ht.det (_⁻¹ *ᵥ _), h, mulVec_zero, mulVec_zero]
  · intro h; rw [h, mulVec_zero, mulVec_zero]

lemma current_axis {g : Mat 4 4} (hg : Sliced g) {s : Mat 4 4} {E : ℝ} {p : V 3}
    (he : bil s (sliceNormal g) (sliceNormal g) = E)
    (hp : ∀ i, bil s (Pi.single i.succ 1) (sliceNormal g) = p i) :
    current (sliceCoframe g) s 0 =
      (cholesky (sliceMetric g)).det • tx E (-((cholesky (sliceMetric g))⁻¹ᵀ *ᵥ p)) := by
  let v := sliceCoframe g *ᵥ g⁻¹ *ᵥ s *ᵥ sliceNormal g
  have test y : mdot (sliceCoframe g *ᵥ y) v = bil s y (sliceNormal g) := by
    unfold v
    rw [mdot_eq_bil, ← bil_pull, hg.sliceCoframe_pull, bil, mulVec_inv_mulVec₀ hg.det_ne]
    rfl
  have em := test (sliceNormal g)
  rw [hg.sliceCoframe_normal, ← T_axis, m_T, he] at em
  have ec : (cholesky (sliceMetric g))ᵀ *ᵥ sp v = p := by
    funext i
    rw [← hp, ← test, unit_col, sliceCoframe_spatial, m_tx_leg]
    rfl
  rw [current_time hg.sliceCoframe_pull hg, det_sliceCoframe, div_neg,
    mul_div_cancel_left₀ _ hg.lapse_pos.ne', neg_smul, ← smul_neg, ← ec,
    mulVec_mulVec (sp v), ← transpose_mul,
    mul_nonsing_inv _ (isUnit_det_cholesky hg.sliceMetric_posDef),
    transpose_one, one_mulVec, ← em]
  congr 1
  exact (tx_sp (-v)).symm

lemma bil_sub' (m g : Mat 4 4) (a b : V 4) :
    bil (m - g) a b = bil m a b - bil g a b := by
  simp only [bil, sub_mulVec, dotProduct_sub]

lemma charge_sliceData [CurvatureAPI] [SecondAPI]
    (hg : IsMetricAt 2 g (tx t x)) (hs : Sliced (g (tx t x))) (κ : ℝ) :
    charge κ (sliceData g t) x =
      current (sliceCoframe (g (tx t x)))
        (einstein g (tx t x) - (3*κ) • g (tx t x)) 0 := by
  have symm : (einstein g (tx t x)).IsSymm :=
    (CurvatureAPI.isSymm_ricci hg).sub (hs.isSymm.smul _)
  have gc := slice_gc (h := (sliceData g t).h) (k := (sliceData g t).k) hg hs
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  refine (current_axis (E := (sliceData g t).ham x / 2 + 3*κ)
    (p := (sliceData g t).mom x) hs ?_ ?_).symm
  · rw [bil_sub', bil_scale, hs.sliceNormal_unit, Data.ham, gc.1]; ring
  · intro i
    rw [bil_sub', bil_scale, bil_comm symm, bil_comm hs.isSymm, hs.bil_sliceNormal,
      Data.mom, gc.2]
    simp

/-! ## Arbitrary spacetime metric -/

structure Space (g : V 4 → Mat 4 4) (z : V 4) : Prop where
  cd : ContDiffAt ℝ 4 g z
  sliced : ∀ᶠ y in 𝓝 z, Sliced (g y)

namespace Space
section
variable (κ : ℝ) (g : V 4 → Mat 4 4)

def c : Cap := ⟨g, fun _ => 1, defect κ g⟩
def m (z : V 4) := sliceCoframe (g z)
def s (z : V 4) := einstein g z - (3*κ) • g z
def v := make (c κ g) (m g) (s κ g)

lemma phys (z : V 4) : z ∈ physEqClosure (c κ g) κ (s κ g) := by
  have e : (c κ g).physical = g := by funext y; simp [c, Cap.physical]
  refine subset_closure (mem_interior_iff_mem_nhds.mpr (Eventually.of_forall fun y => ?_))
  refine ⟨one_ne_zero, ?_, ?_⟩ <;> rw [e] <;> simp [c,s]

lemma omega (z : V 4) : (v κ g z).I.Ω = 1 :=
  make_Ω (c κ g) (m g) (s κ g) z
end

lemma near_slice (h : Space g (tx t x)) : ∀ᶠ y in 𝓝 x, Space g (tx t y) := by
  apply (continuousAt_const.tx continuousAt_id).eventually
  filter_upwards [h.cd.eventually (by decide), h.sliced.eventually_nhds]
  exact fun _ => Space.mk

section
variable {z : V 4} (h : Space g z)
include h

lemma hs : Sliced (g z) := h.sliced.self_of_nhds

lemma near : ∀ᶠ y in 𝓝 z, Space g y := by
  filter_upwards [h.cd.eventually (by decide), h.sliced.eventually_nhds]
  exact fun _ => Space.mk

lemma frame : Framed g (m g) 4 z := Framed.slice h.cd h.sliced

lemma met : IsMetricAt 4 g z := h.frame.isMetricAt

variable (κ : ℝ)

lemma cof : (v κ g z).cof = m g z := make_cof (c := c κ g) h.frame.det _

lemma time : TimeFrame (v κ g z).cof := by
  rw [h.cof]
  exact timeFrame_sliceCoframe h.hs

lemma cd_s : ContDiffAt ℝ 2 (s κ g) z :=
  (h.met.einstein_contDiffAt (by decide)).sub (contDiffAt_const.fun_smul (h.cd.of_le (by decide)))

lemma cd_d : ContDiffAt ℝ 2 (c κ g).d z := by
  have hr := h.met.riemann_contDiffAt (s := 2) (by decide)
  have a := h.cd.of_le (show 2 ≤ (4 : ℕ∞ω) by decide)
  simp only [contDiffAt_pi] at hr ⊢
  exact fun l k i j => (hr l k i j).add (contDiffAt_const.mul
    (((a.matrix_elem l i).mul (a.matrix_elem k j)).sub
     ((a.matrix_elem l j).mul (a.matrix_elem k i))))

lemma physical : (cap (v κ g)).physical =ᶠ[𝓝 z] g := by
  filter_upwards [h.near] with y hy
  change ((v κ g y).I.Ω⁻¹ ^ 2) • (v κ g y).metric = g y
  rw [omega, inv_one, one_pow, one_smul, Raw.metric, hy.cof]
  exact hy.hs.sliceCoframe_pull

variable [BridgeAPI]

lemma cd_v : ContDiffAt ℝ 2 (v κ g) z :=
  cd_make (c := c κ g) h.frame contDiffAt_const (h.cd_d κ) (h.cd_s κ)

lemma diff : DifferentiableAt ℝ (v κ g) z :=
  (h.cd_v κ).differentiableAt (by decide)

lemma ex : Exact (v κ g) κ z (current (m g z) (s κ g z)) :=
  (make_exact (c := c κ g) h.frame contDiffAt_const (h.cd_d κ) (h.cd_s κ) (phys κ g z)).2

lemma lam (i : Fin 4) : ((v κ g z).A i).lam = 0 :=
  make_lam (c := c κ g) (h.frame.of_le (by decide)) _ _

lemma canonical : CanonicalSp (v κ g z).spatial :=
  canonical_of_cof h.hs (h.cof κ) (fun _ => h.lam κ _)

lemma zero : (v κ g z).I.n = 0 := by
  have w : (cap (v κ g)).Ω = fun _ => 1 := funext (omega κ g)
  have d : parts (cap (v κ g)).Ω z = 0 := by rw [w]; funext i; exact pd_const _
  rw [← normal_from_scale (h.diff κ) (h.ex κ).det (by rw [(h.ex κ).eqn]; exact fun _ => rfl),
    d, show (fun i => ((v κ g z).A i).lam) = 0 from funext (h.lam κ),
    smul_zero, add_zero, mulVec_zero, mulVec_zero]
end

variable (h : Space g (tx t x)) (κ : ℝ) [BridgeAPI]
include h

lemma cut_ex : ExactSp (cutSp (v κ g) t) κ x (current (m g (tx t x)) (s κ g (tx t x)) 0) :=
  (h.ex κ).cut (h.diff κ)

lemma sol : SolSp (cutSp (v κ g) t) κ x :=
  ⟨cd_cutSp (h.cd_v κ), ⟨(h.time κ).spacelike, (omega κ g _).trans_ne one_ne_zero⟩,
    h.near_slice.mono fun _ hy => ⟨_,hy.cut_ex κ⟩⟩

variable [SecondAPI]

lemma data : selector (cutSp (v κ g) t) x = sliceData g t x :=
  (selector_cut (h.diff κ) (h.ex κ) (h.time κ) (h.sol κ).inside.2).trans
    (sliceData_congr (h.physical κ))

lemma eq : cutSp (v κ g) t x = adm κ (sliceData g t) x :=
  (eq_adm (h.sol κ) (h.near_slice.mono fun _ hy => hy.canonical κ)
    (h.near_slice.mono fun _ hy => ⟨omega κ g _,hy.zero κ⟩)).trans
    (adm_congr (h.near_slice.mono fun _ hy => hy.data κ) κ)

lemma exact_slice [CurvatureAPI] :
    ExactSp (adm κ (sliceData g t)) κ x (charge κ (sliceData g t) x) := by
  rw [charge_sliceData (h.met.of_le (by decide)) h.hs]
  exact (h.cut_ex κ).congr (h.near_slice.mono fun _ hy => hy.eq κ)

end Space

/-! ## Gaussian collar -/

namespace Collar

section
variable (d : Data)
def q (z : V 4) := d.h (sp z) + z 0 • ((2:ℝ) • d.k (sp z))
def m (z : V 4) : Mat 4 4 :=
  Matrix.of (Fin.cons (Pi.single 0 (-1)) (fun i => tx 0 (q d z i)))

lemma top (z : V 4) : m d z 0 = Pi.single 0 (-1) := rfl

lemma left (z : V 4) (i : Fin 3) : m d z i.succ 0 = 0 := by simp [m]

lemma corner (z : V 4) (i j : Fin 3) : m d z i.succ j.succ = q d z i j := by simp [m]

lemma time (z w : V 4) : bil (m d z) T w = -w 0 := by
  rw [T_axis, bil_single_left, mulVec, top]
  simp

lemma q_base (x : V 3) : q d (tx 0 x) = d.h x := by simp [q]

lemma slice_base (x : V 3) : sliceMetric (m d (tx 0 x)) = d.h x := by
  ext i j
  exact (corner d _ i j).trans (by rw [q_base])
end

lemma symm {z : V 4} (hd : d.ValidAt (sp z)) : (m d z).IsSymm := by
  have e : (q d z).IsSymm :=
    (show (d.h (sp z)).IsSymm from hd.pos.isHermitian).add ((hd.symm.smul _).smul _)
  ext i j
  rw [transpose_apply]
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · simp [left, top]
  · simp [left, top]
  · rw [corner, corner, e.apply]

variable (hd : DataAt 4 d x)
include hd

lemma cd_d : ContDiffAt ℝ 4 (d ∘ sp) (tx 0 x) :=
  ContDiffAt.comp _ (by rw [sp_tx]; exact hd.cd) contDiffAt_id.sp

lemma cd_q : ContDiffAt ℝ 4 (q d) (tx 0 x) :=
  (cd_d hd).fst.add ((contDiffAt_pi.mp contDiffAt_id 0).fun_smul
    (contDiffAt_const.fun_smul (cd_d hd).snd))

lemma cd : ContDiffAt ℝ 4 (m d) (tx 0 x) := by
  refine contDiffAt_matrix.mpr fun i j => ?_
  cases i using Fin.cases
  · simp only [top]; exact contDiffAt_const
  cases j using Fin.cases
  · simp only [left]; exact contDiffAt_const
  · simp only [corner]; exact (cd_q hd).matrix_elem _ _

lemma space : Space (m d) (tx 0 x) := by
  have h : ∀ᶠ z in 𝓝 (tx 0 x), (m d z).IsSymm := by
    have c : Tendsto sp (𝓝 (tx 0 x)) (𝓝 x) := by simpa using
      (show ContinuousAt sp (tx 0 x) from continuousAt_id.sp).tendsto
    exact (c.eventually hd.valid).mono fun _ => symm
  refine ⟨cd hd, (cd hd).continuousAt.tendsto.eventually_sliced ?_ h⟩
  refine sliced_of_sliceMetric h.self_of_nhds ?_ (u := T) ?_
  · rw [slice_base]; exact hd.valid.self_of_nhds.pos
  · rw [time]; simp [T]

lemma normal : sliceNormal (m d (tx 0 x)) = T :=
  ((space hd).hs.sliceNormal_unique ⟨by rw [time]; simp [T], by simp [T]⟩
    (by rw [time]; simp [T]) (fun _ h => by rw [time,h,neg_zero])).symm

lemma pd_q : pd 0 (q d) (tx 0 x) = (2:ℝ) • d.k x := by
  have e := (cd_d hd).differentiableAt (by decide)
  have dh : DifferentiableAt ℝ d.h (sp (tx 0 x)) := by
    rw [sp_tx]; exact hd.cd.fst.differentiableAt (by decide)
  have a : DifferentiableAt ℝ (fun z => d.h (sp z)) (tx 0 x) := e.fst
  have b : DifferentiableAt ℝ (fun z => (2:ℝ) • d.k (sp z)) (tx 0 x) :=
    (differentiableAt_const (2:ℝ)).smul e.snd
  have t : DifferentiableAt ℝ (fun z : V 4 => z 0) (tx 0 x) :=
    differentiableAt_pi.mp differentiableAt_id 0
  have pt : pd 0 (fun z : V 4 => z 0) (tx 0 x) = 1 := by
    change pd 0 (fun z => id z 0) (tx 0 x) = _
    rw [pd_apply differentiableAt_id]
    simp [pd]
  have s : pd 0 sp (tx 0 x) = 0 := by rw [pd_sp]; ext; simp [sp]
  have c : DifferentiableAt ℝ (fun z : V 4 => z 0 • (2:ℝ) • d.k (sp z)) (tx 0 x) := t.smul b
  have ds : DifferentiableAt ℝ sp (tx 0 x) := differentiableAt_id.sp
  unfold q
  rw [pd_fun_add a c, pd_fun_smul t b, pt, tx_zero,
    pd_fun_comp dh ds, s, map_zero, zero_smul, one_smul, zero_add,
    add_zero, sp_tx]

lemma data [SecondAPI] : sliceData (m d) 0 x = d x := by
  refine Prod.ext (slice_base d x) ?_
  change (sliceData (m d) 0).k x = d.k x
  have dm := (cd hd).differentiableAt (by decide)
  have el i (j : Fin 3) : pd i (m d) (tx 0 x) j.succ 0 = 0 := by
    rw [← pd_matrix_elem dm]
    simp only [left, pd_const]
  ext i j
  rw [data_k (space hd).hs, normal hd, T_axis, single_dotProduct, one_mul,
    low, el, el, ← pd_matrix_elem dm]
  simp only [corner, pd_matrix_elem ((cd_q hd).differentiableAt (by decide)),
    pd_q hd, Matrix.smul_apply, smul_eq_mul]
  ring

end Collar

lemma exact_adm [BridgeAPI] [SecondAPI] [CurvatureAPI]
    (hd : DataAt 4 d x) (κ : ℝ) :
    ExactSp (adm κ d) κ x (charge κ d x) := by
  have e : sliceData (Collar.m d) 0 =ᶠ[𝓝 x] d := by
    filter_upwards [hd.cd.eventually (by decide), hd.valid.eventually_nhds] with y hy hv
    exact Collar.data ⟨hy,hv⟩
  rw [← charge_congr e]
  exact ((Collar.space hd).exact_slice κ).congr (e.eventuallyEq_nhds.mono fun _ h => adm_congr h κ)

lemma liftCorrect [BridgeAPI] [SecondAPI] [CurvatureAPI] : LiftCorrect :=
  fun hd κ => exact_adm hd κ

/-! ## Specifying canonical gauges -/

variable {u : V 3 → RawSp} {H : V 3 → Mat 6 6}
variable {Ω : V 3 → ℝ} {κ : ℝ}
variable {k : ℕ∞ω} {h : Mat 3 3}

lemma lor_one (hp : h.PosDef) : legLor 1 T (admLeg h) h = 1 := by
  refine (legs_adm hp).matrix_ext ?_ ?_
  · rw [(legs_adm hp).lor_n]; simp
  · intro i; rw [(legs_adm hp).lor_leg]; simp

namespace Change
variable (c : Change H x)
include c

lemma inv : Change (fun z => (H z)⁻¹) x :=
  ⟨c.cd.matrix_inv c.g.det_ne, c.fg.mono fun _ => FutureGauge.inv⟩

local notation "f" => factor (H x)
local notation "Q" => quotientMap (H x)
local notation "b" => shift (H x)

lemma lam (i : Fin 3) :
    ((gaugeSp u H x).A i).lam =
      ((u x).A i).lam + mdot b ((u x).leg i) - pd i (factor ∘ H) x / f :=
  (Cov.gaugeA_slots c.diff c.gs _ _).2.2.1

local notation "v" => gaugeSp (adm κ d) H
local notation "Q₀" => legLor f T (admLeg (d.h x)) (d.h x)

lemma omega_adm : (v x).I.Ω = f := by rw [c.omega, adm_I]; exact mul_one _

lemma n_adm : (v x).I.n = Q *ᵥ b := by
  rw [gaugeSp_I, gaugeI_n _ c.g, adm_I]
  change Q *ᵥ (0 + (1:ℝ) • b) = _
  rw [zero_add, one_smul]

lemma aligned_iff (hp : (d.h x).PosDef) :
    Aligned (v x) ↔ Q = Q₀ := by
  have ha := (seated_adm hp κ).aligned
  have g := legs_adm hp
  constructor
  · intro hv
    refine g.matrix_ext ?_ ?_
    · have r := c.N ha.1
      rw [hv.N, ha.N] at r
      rw [g.lor_n]
      exact (show (f / |f|) • T = Q *ᵥ T from calc
        _ = (f / |f|) • ((f / |f|) • (Q *ᵥ T)) := congrArg (_ • ·) r
        _ = _ := by rw [smul_smul, ← sq, sign_sq c.ne, one_smul]).symm
    · intro i
      have r := c.leg (u := adm κ d) i
      rw [hv.2, c.gram, (adm_gram hp κ).1, adm_leg] at r
      rw [g.lor_leg, r, inv_smul_smul₀ c.ne]
  · intro he
    refine aligned_leg (pos_scale hp c.ne) ?_
    funext i
    rw [c.leg, adm_leg, he, g.lor_leg, smul_inv_smul₀ c.ne]

local notation "C" => cholesky (d.h x)

lemma canonical_iff (hp : (d.h x).PosDef) (ho : factor ∘ H =ᶠ[𝓝 x] Ω) :
    CanonicalSp (v x) ↔ Q = Q₀ ∧ sp b = f⁻¹ • (C⁻¹ᵀ *ᵥ parts3 Ω x) := by
  have e (i : Fin 3) : ((v x).A i).lam =
      (Cᵀ *ᵥ sp b) i - (f⁻¹ • parts3 Ω x) i := by
    rw [c.lam, (adm_gram hp κ).2.lam, zero_add, adm_leg, m_comm, admLeg, m_tx_leg,
      ho.pd_eq, div_eq_inv_mul]
    rfl
  have hd := isUnit_det_cholesky hp
  constructor
  · intro a
    have m : Cᵀ *ᵥ sp b = f⁻¹ • parts3 Ω x := by
      funext i; rw [← sub_eq_zero, ← e, a.lam]
    refine ⟨(c.aligned_iff hp).mp (aligned_can a), ?_⟩
    rw [← mulVec_smul, ← m, mulVec_mulVec, ← transpose_mul,
      mul_nonsing_inv _ hd, transpose_one, one_mulVec]
  · rintro ⟨q,r⟩
    have a : Aligned (v x) := (c.aligned_iff hp).mpr q
    refine ⟨a.1, a.2, fun i => ?_⟩
    rw [e, r, mulVec_smul, mulVec_mulVec, ← transpose_mul,
      nonsing_inv_mul _ hd, transpose_one, one_mulVec, sub_self]

lemma normalized_iff (hd : ∀ᶠ z in 𝓝 x, d.ValidAt z)
    (du : DifferentiableAt ℝ (adm κ d) x)
    (hc : ∀ᶠ z in 𝓝 x, CanonicalSp (v z)) :
    Normalized (v x) ↔ b 0 = d.k x 0 0 / d.h x 0 0 := by
  have hp := hd.self_of_nhds.pos
  have hb := bent_aligned du (hd.mono fun _ hz => (seated_adm hz.pos κ).aligned)
  have hv := bent_aligned (diff_gaugeSp du c.cd c.g) (hc.mono fun _ hz => aligned_can hz)
  rw [show Normalized (v x) ↔ (v x).boost 0 0 = 0 from ⟨Normalized.boost,
      fun e => ⟨hc.self_of_nhds,e⟩⟩, ← hv, c.bent_eq du (seated_adm hp κ).inside.1,
    hb, boost_adm hp, (seated_adm hp κ).aligned.N, m_T, (adm_gram hp κ).1,
    Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_eq_zero, or_iff_right (abs_ne_zero.mpr c.ne), neg_mul, ← sub_eq_add_neg, sub_eq_zero,
    eq_div_iff hp.diag_pos.ne', eq_comm]

lemma eq_normGauge (ho : factor ∘ H =ᶠ[𝓝 x] Ω)
    (hd : ∀ᶠ z in 𝓝 x, d.ValidAt z) (du : DifferentiableAt ℝ (adm κ d) x)
    (hc : ∀ᶠ z in 𝓝 x, Normalized (v z)) :
    H x = normGauge Ω d x := by
  have hn := (c.normalized_iff hd du (hc.mono fun _ hz => hz.toCanonicalSp)).mp hc.self_of_nhds
  obtain ⟨q,r⟩ := (c.canonical_iff hd.self_of_nhds.pos ho).mp hc.self_of_nhds.toCanonicalSp
  rw [normGauge, normGaugeSlot, ← (show f = _ from ho.eq_of_nhds), ← hn, ← r, tx_sp]
  change H x = parabolic f Q₀ b
  rw [← q, c.g.parabolic_eq]

lemma eq_nilGauge (hp : (d.h x).PosDef)
    (ho : factor ∘ H =ᶠ[𝓝 x] fun _ => 1)
    (hc : CanonicalSp (v x)) :
    H x = nilGauge ((v x).I.n 0) := by
  obtain ⟨q,r⟩ := (c.canonical_iff hp ho).mp hc
  have e : f = 1 := ho.eq_of_nhds
  rw [e, lor_one hp] at q
  rw [show parts3 (fun _ => (1:ℝ)) x = 0 from funext fun _ => pd_const _,
    mulVec_zero, smul_zero] at r
  rw [c.n_adm, q, one_mulVec, nilGauge, ← r, tx_sp, ← q, ← e, c.g.parabolic_eq]

lemma adm_spec [BridgeAPI] [SecondAPI] [CurvatureAPI] [TransformAPI]
    (hd : DataAt 4 d x) :
    ExactSp v κ x (gaugeY (H x) (charge κ d x)) ∧ selector v x = d x := by
  have h := hd.of_le (show (3 : ℕ∞ω) ≤ 4 by decide)
  have du := diff_adm h κ
  exact ⟨exact_gaugeSp du c.cd c.gs (exact_adm hd κ),
    (selector_gauge du (seated_adm hd.valid.self_of_nhds.pos κ).inside c.cd c.fg).2.trans
      (selector_adm h κ)⟩

end Change

/-! ## Uniqueness -/

def unseat (u : V 3 → RawSp) (z : V 3) := (physicalGauge (u z))⁻¹

lemma unseat_factor (h : SolSp u κ x) :
    factor (unseat u x) = (u x).I.Ω := by
  rw [unseat, (physicalGauge_future h.inside).gauge.factor_inv,
    physicalGauge_factor, inv_inv]

lemma unseat_change (h : SolSp u κ x) : Change (unseat u) x :=
  (input_of_sol h).change.inv

section
variable [TransformAPI]

lemma unseat_adm (h : SolSp u κ x) :
    u =ᶠ[𝓝 x] gaugeSp (adm κ (selector u)) (unseat u) :=
  (near_sol h).mono fun _ hz => eq_back hz

lemma unseat_norm (h : SolSp u κ x)
    (hs : ∀ᶠ z in 𝓝 x, Normalized (u z)) :
    unseat u x = normGauge (fun z => (u z).I.Ω) (selector u) x := by
  have a := input_of_sol h
  refine (unseat_change h).eq_normGauge ((near_sol h).mono fun _ hz => unseat_factor hz)
    a.data.valid (κ := κ)
    (a.diff_seat.congr_of_eventuallyEq ((near_sol h).mono fun _ hz => (seat_eq hz).symm)) ?_
  filter_upwards [unseat_adm h, hs] with _ he hg using he ▸ hg

lemma eq_normADM (h : SolSp u κ x)
    (hs : ∀ᶠ z in 𝓝 x, Normalized (u z)) :
    u x = normADM κ (fun z => (u z).I.Ω) (selector u) x := by
  refine (unseat_adm h).eq_of_nhds.trans (gaugeSp_congr rfl ?_)
  filter_upwards [near_sol h,hs.eventually_nhds] with _ hz he using unseat_norm hz he

lemma eq_nilADM (h : SolSp u κ x)
    (hs : ∀ᶠ z in 𝓝 x, CanonicalSp (u z))
    (ho : ∀ᶠ z in 𝓝 x, (u z).I.Ω = 1) :
    u x = nilADM κ (fun z => (u z).I.n 0) (selector u) x := by
  have he : factor ∘ unseat u =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [near_sol h,ho] with _ hz he using (unseat_factor hz).trans he
  refine (unseat_adm h).eq_of_nhds.trans (gaugeSp_congr rfl ?_)
  filter_upwards [near_sol h,hs,he.eventuallyEq_nhds,unseat_adm h] with _ hz hc hf eq
  rw [eq] at hc ⊢
  exact (unseat_change hz).eq_nilGauge (selector_valid hz.inside).pos hf hc

end

/-! ## Nil gauges -/

lemma cd_nilGauge : ContDiff ℝ k nilGauge :=
  contDiff_iff_contDiffAt.mpr fun _ => cd_parabolic contDiffAt_const one_ne_zero
    contDiffAt_const (contDiffAt_id.tx contDiffAt_const)

lemma nil_Q (t : ℝ) : quotientMap (nilGauge t) = 1 := parabolic_quotientMap ..

lemma nil_b (t : ℝ) : shift (nilGauge t) = tx t 0 :=
  parabolic_shift _ _ _ (by simp)

lemma nil_M (t : ℝ) : gaugeM (nilGauge t) = 1 := by
  rw [gaugeM, factor_nilGauge, nil_Q, one_smul]

lemma future_nilGauge (t : ℝ) : FutureGauge (nilGauge t) :=
  ⟨isGauge_parabolic _ one_ne_zero (by simp [pull]),
    fun _ h => by rwa [nil_M, one_mulVec]⟩

lemma nil_action {w : V 3 → ℝ} (hg : DifferentiableAt ℝ (fun z => nilGauge (w z)) x)
    (hc : CanonicalSp (u x)) :
    let v := gaugeSp u (fun z => nilGauge (w z)) x
    CanonicalSp v ∧ v.boost = (u x).boost - w x • (u x).gram := by
  let H z := nilGauge (w z)
  have gs := Eventually.of_forall (f := 𝓝 x) (fun z =>
    show IsGauge (H z) from (future_nilGauge (w z)).gauge)
  let v := gaugeSp u H x
  have leg : v.leg = (u x).leg := by
    funext i
    refine (gaugeSp_leg hg gs u i).trans ?_
    rw [nil_M, one_mulVec]
  have a := aligned_leg hc.spacelike (leg.trans hc.leg)
  have b i : mdot (tx (w x) 0) ((u x).leg i) = 0 := by
    rw [hc.leg, admLeg, m_tx]; simp
  refine ⟨⟨a.1, a.2, fun i => ?_⟩, ?_⟩
  · refine (Cov.gaugeA_slots hg gs ((u x).A i) i).2.2.1.trans ?_
    rw [hc.lam, zero_add, nil_b,
      show factor ∘ (fun z => nilGauge (w z)) = (fun _ => 1) from funext (fun _ => factor_nilGauge _),
      pd_const, zero_div, sub_zero]
    exact b i
  · change v.boost = _
    ext i j
    have e := (Cov.gaugeA_slots hg gs ((u x).A i) i).2.2.2
    rw [nil_Q, mul_one, one_mul, nil_b,
      show quotientMap ∘ (fun z => nilGauge (w z)) = (fun _ => 1) from funext (fun _ => nil_Q _),
      pd_const, sub_zero] at e
    change (v.A i).γ.mat = (((u x).A i).γ + skew ((u x).leg i) (tx (w x) 0)).mat at e
    rw [Matrix.sub_apply, Matrix.smul_apply, RawSp.boost, RawSp.boost, of_apply, of_apply,
      leg, ← LorAlg.mat_mulVec, e, LorAlg.mat_add, add_mulVec, LorAlg.mat_mulVec,
      LorAlg.mat_mulVec, Cov.skew_act, b, zero_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, tx_zero, gram_leg, Pi.zero_apply, smul_eq_mul, smul_eq_mul]
    ring

lemma cd_fixGauge {a : RawSp} (ha : a.Spacelike) : ContDiffAt ℝ k fixGauge a := by
  have c : ContDiffAt ℝ k id a := contDiffAt_id
  have cb : ContDiffAt ℝ k (fun z : RawSp => z.boost 0 0) a := by
    simp only [RawSp.boost, of_apply, ← LorAlg.mat_mulVec]
    have cg := LorAlg.cd_mat (contDiffAt_pi.mp c.snd.fst 0).snd.snd.snd
    exact contDiffAt_pi.mp (cg.matrix_mulVec (legCL 0).contDiff.contDiffAt) 0
  exact cd_nilGauge.comp_contDiffAt _ (cb.div (cd_gram.contDiffAt.matrix_elem 0 0)
    (PosDef.diag_pos ha).ne')

lemma normalized_fixGauge (hu : DifferentiableAt ℝ u x)
    (hc : CanonicalSp (u x)) :
    Normalized (gaugeSp u (fun z => fixGauge (u z)) x) := by
  have hg := ((cd_fixGauge (k := 1) hc.spacelike).differentiableAt (by decide)).comp x hu
  obtain ⟨h,e⟩ := nil_action (w := fun z => (u z).boost 0 0 / (u z).gram 0 0) hg hc
  unfold fixGauge
  refine ⟨h,?_⟩
  rw [e, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    div_mul_cancel₀ _ (PosDef.diag_pos hc.spacelike).ne', sub_self]

lemma cd_nilADM {v : V 3 → ℝ} (hv : ContDiffAt ℝ (k+1) v x)
    (hd : ContDiffAt ℝ (k+2) d x) (hp : (d.h x).PosDef) (κ : ℝ) :
    ContDiffAt ℝ k (nilADM κ v d) x :=
  cd_gaugeSp (cd_adm hd hp κ) (cd_nilGauge.comp_contDiffAt x hv) (future_nilGauge _).gauge

lemma nilADM_spec [BridgeAPI] [SecondAPI] [CurvatureAPI] [TransformAPI]
    {v : V 3 → ℝ} (hv : ContDiffAt ℝ 2 v x)
    (hd : DataAt 4 d x) (κ : ℝ) :
    let u := nilADM κ v d
    ExactSp u κ x (charge κ d x) ∧
      selector u x = d x ∧ CanonicalSp (u x) ∧ (u x).I.Ω = 1 ∧
      (u x).I.n = tx (v x) 0 := by
  have c : Change (fun z => nilGauge (v z)) x :=
    ⟨cd_nilGauge.comp_contDiffAt x hv, Eventually.of_forall fun _ => future_nilGauge _⟩
  obtain ⟨ex,eq⟩ := c.adm_spec hd (κ := κ)
  rw [gaugeY, factor_nilGauge, nil_Q, inv_one, det_one, mul_one, one_mulVec, one_smul] at ex
  refine ⟨ex, eq, (nil_action c.diff (adm_gram hd.valid.self_of_nhds.pos κ).2).1,
    c.omega_adm.trans (factor_nilGauge _), c.n_adm.trans ?_⟩
  rw [nil_Q, nil_b, one_mulVec]

/-! ## Normalized lift -/

lemma cd_normGaugeSlot
    {w : ℝ} (hne : w ≠ 0) (dw : V 3) (hp : h.PosDef) (s : Mat 3 3) :
    ContDiffAt ℝ k (fun z => normGaugeSlot z.1 z.2.1 z.2.2.1 z.2.2.2) (w,dw,h,s) := by
  have c : ContDiffAt ℝ k id (w,dw,h,s) := contDiffAt_id
  have ch := c.snd.snd.fst
  have cq := cd_lor c.fst hne (contDiffAt_const (c := T))
    ((cd_admLeg hp).fun_comp _ ch) ch (legs_adm hp)
  have cb := ((contDiffAt_cholesky hp).fun_comp _ ch).matrix_inv
    (isUnit_det_cholesky hp).ne_zero
  exact cd_parabolic c.fst hne cq (((c.snd.snd.snd.matrix_elem 0 0).div (ch.matrix_elem 0 0)
    hp.diag_pos.ne').tx ((c.fst.inv hne).smul (cb.matrix_transpose.matrix_mulVec c.snd.fst)))

lemma future_normGauge (hp : (d.h x).PosDef) (hne : Ω x ≠ 0) :
    FutureGauge (normGauge Ω d x) := (legs_adm hp).future hne _

lemma cd_normGauge (ho : ContDiffAt ℝ (k+1) Ω x) (hne : Ω x ≠ 0)
    (hd : ContDiffAt ℝ k d x) (hp : (d.h x).PosDef) :
    ContDiffAt ℝ k (normGauge Ω d) x :=
  (cd_normGaugeSlot hne _ hp _).comp (f := fun z => (Ω z, parts3 Ω z, d z)) x
    ((ho.of_le le_self_add).prodMk ((cd_parts3 ho).prodMk hd))

lemma cd_normADM (ho : ContDiffAt ℝ (k+2) Ω x) (hne : Ω x ≠ 0)
    (hd : ContDiffAt ℝ (k+2) d x) (hp : (d.h x).PosDef) (κ : ℝ) :
    ContDiffAt ℝ k (normADM κ Ω d) x :=
  cd_gaugeSp (cd_adm hd hp κ)
    (cd_normGauge (by rwa [add_assoc]) hne
      (hd.of_le (by rw [show k+2=k+1+1 by rw [add_assoc]; rfl]; exact le_self_add)) hp)
    (future_normGauge hp hne).gauge

lemma norm_b (c : Change (normGauge Ω d) x) :
    shift (normGauge Ω d x) =
      tx (d.k x 0 0 / d.h x 0 0) ((Ω x)⁻¹ • ((cholesky (d.h x))⁻¹ᵀ *ᵥ parts3 Ω x)) := by
  have h := c.g.det_quotientMap
  rw [normGauge, normGaugeSlot, parabolic_quotientMap] at h
  exact parabolic_shift _ _ _ h

lemma can_norm (c : Change (normGauge Ω d) x) (hp : (d.h x).PosDef) :
    CanonicalSp (normADM κ Ω d x) := by
  refine (c.canonical_iff hp (Ω := Ω)
    (Eventually.of_forall fun _ => factor_normGauge ..)).mpr ?_
  rw [factor_normGauge, norm_b c, sp_tx]
  exact ⟨parabolic_quotientMap .., rfl⟩

lemma normADM_spec [BridgeAPI] [SecondAPI] [CurvatureAPI] [TransformAPI]
    (ho : ContDiffAt ℝ 4 Ω x) (hne : Ω x ≠ 0)
    (hd : DataAt 4 d x) (κ : ℝ) :
    let u := normADM κ Ω d
    ExactSp u κ x (gaugeY (normGauge Ω d x) (charge κ d x)) ∧
      selector u x = d x ∧ Normalized (u x) ∧ (u x).I.Ω = Ω x := by
  have c : Change (normGauge Ω d) x := by
    refine ⟨cd_normGauge (ho.of_le (by decide)) hne (hd.cd.of_le (by decide))
      hd.valid.self_of_nhds.pos, ?_⟩
    filter_upwards [ho.continuousAt.eventually_ne hne, hd.valid] with _ hn hz
    exact future_normGauge hz.pos hn
  have hc : ∀ᶠ z in 𝓝 x, CanonicalSp (normADM κ Ω d z) := by
    filter_upwards [c.near, hd.valid] with _ cz hz using can_norm cz hz.pos
  obtain ⟨ex,eq⟩ := c.adm_spec hd (κ := κ)
  refine ⟨ex, eq,
    (c.normalized_iff hd.valid (diff_adm (hd.of_le (by decide)) κ) hc).mpr ?_,
    c.omega_adm.trans (factor_normGauge ..)⟩
  rw [norm_b c, tx_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Cut
