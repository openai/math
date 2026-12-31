module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryFinish
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanTransformPull
import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Curvature test for CEFE

The H equation is equivalent to algebraic curvature symmetries and
the prescribed Einstein contraction for the divided field.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix TensorRing.Gen

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Matrix
open Cartan

lemma AlgebraicCurv.ricContract_symm {d : T4 4} (hd : AlgebraicCurv d)
    {g : Mat 4 4} (hg : g.IsSymm) : (ricContract g d).IsSymm := by
  ext i j
  simp only [ricContract, transpose_apply, of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hd.exch, hg.inv.apply]

lemma AlgebraicCurv.pull4 {d : T4 4} (hd : AlgebraicCurv d) (P : Mat 4 4) :
    AlgebraicCurv (pull4 d P) := by
  unfold SmoothBranching.pull4 eval4
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro l k i j; tensor_ring! [hd.left]
  · intro l k i j; tensor_ring! [hd.right]
  · intro l k i j
    calc
      _ = ∑ a, ∑ b, ∑ c, ∑ e,
        (d a b c e + d a c e b + d a e b c) *
          P.col l a * P.col k b * P.col i c * P.col j e := by tensor_ring!
      _ = _ := by simp [hd.cyclic]
  · intro l k i j; tensor_ring! [hd.exch]

lemma ricContract_pull (g : Mat 4 4) (d : T4 4) {P : Mat 4 4} (hP : P.det ≠ 0) :
    ricContract (pull g P) (pull4 d P) = pull (ricContract g d) P := by
  ext k j
  conv_rhs => rw [pull]
  simp only [ricContract, of_apply, pull4, eval4, col_apply, Matrix.mul_apply, transpose_apply]
  tensor_ring! [inv_pull_trace (g := g) hP]

namespace Manufacture
open SmoothBranching.Extensions
open scoped PolyFamily VRing

private def wedge1 (r : Two LorAlg) : Tri HP := hWedge (col 1) r

open SlotExpand

private lemma lower_one (r : Two LorAlg) : lowerR 1 r = fun i j k l =>
    sum4 fun b => eta 4 i b * (r.get k l).mat b j := by
  funext i j k l
  rw [lowerR, pull, transpose_one, one_mul, mul_one, mul_apply, sum4_eq]

private lemma wedge1_fst_iff (r : Two LorAlg) :
    (fun i => (wedge1 r i).1) = 0 ↔ AlgebraicCurv (lowerR 1 r) := by
  constructor
  · intro h
    refine ⟨pairSkew_lowerR .., ?_, ?_⟩
    · have e : (fun i j k l => lowerR 1 r i j k l + lowerR 1 r i k l j +
                    lowerR 1 r i l j k) = 0 := by
        simp only [lower_one]
        vring_mod [h]
      exact fun i j k l => congrFun (congrFun (congrFun (congrFun e i) j) k) l
    · have e : lowerR 1 r = fun i j k l => lowerR 1 r k l i j := by
        simp only [lower_one]
        vring_mod [h]
      exact fun i j k l => congrFun (congrFun (congrFun (congrFun e i) j) k) l
  · intro h
    have hcyc : (fun i => tri (fun j k l =>
        lowerR 1 r i j k l + lowerR 1 r i k l j + lowerR 1 r i l j k)) = 0 := by
      simp only [h.cyclic]
      funext i j
      fin_cases j <;> rfl
    simp only [lower_one] at hcyc
    have e : (fun i => (wedge1 r i).1) = 0 := by vring_mod [hcyc]
    exact e

private lemma wedge1_snd (r : Two LorAlg) :
    (fun i => (wedge1 r i).2) =
      current 1 (reverseTr (eta 4) (ricContract (eta 4) (lowerR 1 r))ᵀ) := by
  apply legsMat_injective
  rw [legsMat_current, det_one, one_smul, pull, transpose_one, one_mul, mul_one, one_mul]
  simp only [reverseTr, metricTrace, ricContract, inv_eta, lower_one, mm4, ← sum4_eq]
  vring

private lemma wedge_fst (m : Mat 4 4) (r : Two LorAlg) :
    (fun i => (hWedge m.col (pull₂ m r) i).1) = pull₃ m (fun i => (wedge1 r i).1) := by
  have e : pull₁ m (col 1) = m.col := legsMat_injective (by
    rw [legsMat_pull, legsMat_cols, legsMat_cols, one_mul])
  rw [← e, hWedge_pull]
  rfl

private lemma wedge_snd (m : Mat 4 4) (r : Two LorAlg) :
    (fun i => (hWedge m.col (pull₂ m r) i).2) = pull₃ m (fun i => (wedge1 r i).2) := by
  have e : pull₁ m (col 1) = m.col := legsMat_injective (by
    rw [legsMat_pull, legsMat_cols, legsMat_cols, one_mul])
  rw [← e, hWedge_pull]
  rfl

private lemma wedge_alg {m : Mat 4 4} (hm : m.det ≠ 0) (r : Two LorAlg) :
    (fun i => (hWedge m.col r i).1) = 0 ↔ AlgebraicCurv (lowerR m r) := by
  let a := pull₂ m⁻¹ r
  have ea : pull₂ m a = r := by rw [← pull₂_mul, mat_inv_mul hm, pull₂_one]
  have e : (fun i => (hWedge m.col r i).1) = pull₃ m (fun i => (wedge1 a i).1) := by
    rw [← wedge_fst, ea]
  rw [e]
  constructor
  · intro hz
    have h : AlgebraicCurv (lowerR 1 a) := (wedge1_fst_iff _).mp (by
      rw [← pull₃_one (fun i => (wedge1 a i).1), ← mat_mul_inv hm,
         pull₃_mul, hz, pull₃_zero_current])
    have hh := h.pull4 m
    rwa [← Cov.lowerR_pull, one_mul, ea] at hh
  · intro h
    have hh := h.pull4 m⁻¹
    rw [← Cov.lowerR_pull, mat_mul_inv hm] at hh
    rw [(wedge1_fst_iff a).mpr hh, pull₃_zero_current]

private lemma wedge_ric {m : Mat 4 4} (hm : m.det ≠ 0) (r : Two LorAlg) :
    (fun i => (hWedge m.col r i).2) =
      current m (reverseTr (pull (eta 4) m)
        (ricContract (pull (eta 4) m) (lowerR m r))ᵀ) := by
  let a := pull₂ m⁻¹ r
  have ea : pull₂ m a = r := by rw [← pull₂_mul, mat_inv_mul hm, pull₂_one]
  have ed : lowerR m (pull₂ m a) = pull4 (lowerR 1 a) m := by
    rw [← Cov.lowerR_pull, one_mul]
  have transpose_pull (g : Mat 4 4) : (pull g m)ᵀ = pull gᵀ m := by
    simp only [pull, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [← ea, wedge_snd, wedge1_snd, ed, ricContract_pull _ _ hm, transpose_pull,
    reverseTr_pull (isSymm_eta _) hm, ← current_pull _ _ hm, one_mul]

lemma resH_test {m : Mat 4 4} (hm : m.det ≠ 0) (Ω : ℝ) (r : Two LorAlg) (s : Mat 4 4) :
    resH Ω m.col r (current m s) = 0 ↔
      AlgebraicCurv (lowerR m r) ∧
      ricContract (pull (eta 4) m) (lowerR m r) =
        Ω • reverseTr (pull (eta 4) m) s := by
  have hs := (isSymm_eta 4).pull m
  have hd := det_pull_eta hm
  rw [resH, sub_eq_zero]
  constructor
  · intro h
    have ha := (wedge_alg hm r).mp (by rw [h]; rfl)
    have he := (wedge_ric hm r).symm
    rw [h, (ha.ricContract_symm hs).eq] at he
    have hb := current_injective hm (he.trans (current_smul m s Ω).symm)
    exact ⟨ha, by rw [← reverseTr_smul, ← hb, reverseTr_invol hs hd]⟩
  · rintro ⟨ha,he⟩
    have hb := wedge_ric hm r
    rw [(ha.ricContract_symm hs).eq, he, reverseTr_smul, reverseTr_invol hs hd,
      current_smul] at hb
    exact funext fun i => Prod.ext (congrFun ((wedge_alg hm r).mpr ha) i) (congrFun hb i)

/-! ## Curvature residual -/

section
variable {u : V 4 → Raw} {x : V 4} {κ : ℝ} {Y : Current}

lemma F_zero
    (hu : DifferentiableAt ℝ u x) (hd : (u x).cof.det ≠ 0)
    (ho : (u x).I.Ω ≠ 0)
    (hk : K (rawConn u) x = 0)
    (hi : ∀ i j, F (rawConn u) x i j *ᵥ rawTr u x = 0)
    (hw : wCurv (rawConn u) x = (u x).I.Ω • (u x).d) :
    (unsplitAt u x Y).F = 0 := by
  have he k : e (rawConn u x) k 0 = 0 := ((u x).skew_conn k).mulVec_X_zero
  have hm k : middle (e (rawConn u x) k) = ((u x).A k).e := TAlg.middle_mulVec_X _
  have b := (show Good (rawConn u x) from Raw.good_conn hd).basis
  rw [F_eq_zero_iff hu]
  intro i j
  rw [← sub_eq_zero, ← F_mat hu Y]
  let t := (unsplitAt u x Y).F.get i j
  have ht : t.mat = _ := F_mat hu Y i j
  have hx : t.mat *ᵥ X = 0 := by
    rw [ht, sub_mulVec, insertJ_mulVec_X, sub_zero, ← K, hk]
    rfl
  have hv : t.mat *ᵥ rawTr u x = 0 := by
    rw [ht, sub_mulVec, hi, rawTr, insertJ_mulVec_i, sub_self]
  refine b.skew_ext t.skew_mat skew_zero (by rw [hx, zero_mulVec]) (fun k => ?_)
  rw [zero_mulVec]
  have hz : pair X (t.mat *ᵥ e (rawConn u x) k) = 0 := by
    rw [t.skew_mat.pair_right, hx, pair_zero_left, neg_zero]
  have hl l : pair (e (rawConn u x) l) (t.mat *ᵥ e (rawConn u x) k) = 0 := by
    rw [ht, sub_mulVec, pair_sub_right, pair_insertJ (he l) (he k), hm, hm,
      ← Raw.d_mdot, ← wCurv, hw]
    exact sub_self _
  have hg : pair (rawTr u x) (t.mat *ᵥ e (rawConn u x) k) = 0 := by
    rw [t.skew_mat.pair_right, hv, pair_zero_left, neg_zero]
  rw [b.eq_smul hz hl, pair_smul_right, pair_X_right] at hg
  rw [b.eq_smul hz hl, (mul_eq_zero.mp hg).resolve_right ho, zero_smul]

private lemma pair_leg {w : V 6} (hw : w 0 = 0) (v : V 6) (i : Tcr) (a : LorAlg) :
    pair v ((insertJ i a).mat *ᵥ w) =
      mdot (i.Ω • middle v - v 0 • i.n) (a.act (middle w)) := by
  rw [pair_slots, TAlg.mulVec_bottom, TAlg.mulVec_top, TAlg.middle_mulVec,
    ← mdot_eq_bil, hw]
  vring

lemma L_zero (hu : DifferentiableAt ℝ u x) (hd : (u x).cof.det ≠ 0)
    (hf : (unsplitAt u x Y).F = 0)
    (hr : ricContract (u x).metric (u x).d = 0) :
    L (rawConn u) x = 0 := by
  have he k : e (rawConn u x) k 0 = 0 := ((u x).skew_conn k).mulVec_X_zero
  have hm k : middle (e (rawConn u x) k) = ((u x).A k).e := TAlg.middle_mulVec_X _
  funext j
  refine ext_bil_right det_tau_ne fun v => ?_
  change pair v (L _ x j) = pair v 0
  let p := (u x).cof⁻¹ *ᵥ ((u x).I.Ω • middle v - v 0 • (u x).I.n)
  have hp : (u x).I.Ω • middle v - v 0 • (u x).I.n =
      ∑ k, p k • ((u x).A k).e := by
    calc
      _ = (u x).cof *ᵥ p := (mulVec_inv_mulVec₀ hd _).symm
      _ = _ := by rw [Raw.cof, legsMat_mulVec, sum4_eq]; rfl
  have term i k : pair v (F (rawConn u) x i j *ᵥ e (rawConn u x) k) =
      ∑ l, p l * (u x).d l k i j := by
    rw [(F_eq_zero_iff hu Y).mp hf, pair_leg (he k), hm, hp, mdot_eq_bil]
    simp only [bil_sum_left, bil_smul_left, ← mdot_eq_bil, ← Raw.d_mdot]
  have hg : metric (rawConn u x) = (u x).metric := (u x).metric_conn
  simp only [pair_zero_right, L, hg, pair_sum_right, pair_smul_right, term]
  calc
    _ = -(∑ l, p l * ricContract (u x).metric (u x).d l j) := by
      simp only [ricContract, of_apply]
      tensor_ring! [(u x).pairSkew_d.left]
    _ = 0 := by simp [hr]

lemma exact_ric {s : Mat 4 4} (he : Exact u κ x (current (u x).cof s)) :
    ricContract (u x).metric (u x).d = (u x).I.Ω • reverseTr (u x).metric s := by
  refine ((resH_test he.det _ _ _).mp ?_).2
  exact (show (unsplitAt u x (current (u x).cof s)).H = 0 by rw [he.eqn]; rfl)

lemma vac_exact (hu : DifferentiableAt ℝ u x) (he : Exact u κ x 0) :
    Vac (rawConn u) (rawTr u) κ x := by
  have hf : (unsplitAt u x 0).F = 0 := by rw [he.eqn]; rfl
  refine ⟨⟨K_of_F hu hf, L_zero hu he.det hf ?_⟩, he.parallel hu, he.pair_self⟩
  rw [exact_ric (κ := κ) (s := 0) (by rwa [current_zero]), reverseTr_zero, smul_zero]

end

/-! ## Regularity and locality -/

lemma cd_peel {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] {k : ℕ∞ω} {x : S}
    {m : S → Mat 4 4} {n : S → V 4} {v : S → Two (V 4)} {h : S → Tri HP}
    (hm : ContDiffAt ℝ k m x) (hd : (m x).det ≠ 0)
    (hn : ContDiffAt ℝ k n x) (hne : mdot (n x) (n x) ≠ 0)
    (hv : ContDiffAt ℝ k v x) (hh : ContDiffAt ℝ k h x) :
    ContDiffAt ℝ k (fun z => peel (m z) (n z) (v z) (h z)) x := by
  poly_fam <;> assumption

lemma cd_unsplitAt {u : V 4 → Raw} {Y : V 4 → Current} {x : V 4} {k : ℕ∞ω}
    (hu : ContDiffAt ℝ (k+1) u x) (hy : ContDiffAt ℝ k Y x) :
    ContDiffAt ℝ k (fun z => unsplitAt u z (Y z)) x := by
  poly_fam [parts]
  all_goals first | exact hu.of_le le_self_add | assumption | (apply cd_parts; poly_fam; assumption)

lemma make_congr {c c' : Cap} {m m' s s' : V 4 → Mat 4 4} {x : V 4}
    (hg : c.g =ᶠ[𝓝 x] c'.g) (ho : c.Ω =ᶠ[𝓝 x] c'.Ω) (hd : c.d x = c'.d x)
    (hm : m =ᶠ[𝓝 x] m') (hs : s x = s' x) :
    make c m s x = make c' m' s' x := by
  have p : matterP c s x = matterP c' s' x := by
    rw [matterP, matterP, hg.eq_of_nhds, ho.eq_of_nhds, Coord.schouten_congr hg, hs]
  simp only [make, build_congr hg hm p, buildI_congr hg hm.eq_of_nhds p ho, hd]

section

variable [CurvatureAPI] {c : Cap} {m s : V 4 → Mat 4 4} {x : V 4} {k : ℕ∞ω}

lemma make_conn (hg : Framed c.g m 1 x) (s : V 4 → Mat 4 4) :
    (make c m s x).conn = build c.g m (matterP c s) x :=
  pack_conn (hg.good_build _).sk ..

omit [CurvatureAPI] in
lemma cd_matterP (hg : Framed c.g m (k+2) x) (ho : ContDiffAt ℝ k c.Ω x)
    (hs : ContDiffAt ℝ k s x) : ContDiffAt ℝ k (matterP c s) x :=
  cd_adjustP (hg.isMetricAt.contDiffAt.of_le le_self_add) hg.isMetricAt.det_ne
    (hg.isMetricAt.schouten_contDiffAt le_rfl) ho hs

lemma cd_make (hg : Framed c.g m (k+2) x) (ho : ContDiffAt ℝ (k+2) c.Ω x)
    (hd : ContDiffAt ℝ k c.d x) (hs : ContDiffAt ℝ k s x) :
    ContDiffAt ℝ k (make c m s) x := by
  have hp := cd_matterP hg (ho.of_le le_self_add) hs
  have ht := hg.of_le (show k+1 ≤ k+2 from add_le_add_right (by decide) k)
  refine cd_pack (ht.build_reg hp).cd ?_ (ht.buildI_reg hp ho) hd
  rw [hg.build_coframe]
  exact hg.det

end

/-! ## Physical correspondence -/

variable {c : Cap} {x : V 4} {k : ℕ∞ω} {κ : ℝ}

lemma det_phys (hd : (c.g x).det ≠ 0) (hn : c.Ω x ≠ 0) :
    (c.physical x).det ≠ 0 := by
  rw [Cap.physical, det_smul]; exact mul_ne_zero (by positivity) hd

lemma met_phys (hg : Coord.IsMetricAt k c.g x) (ho : ContDiffAt ℝ k c.Ω x) (hn : c.Ω x ≠ 0) :
    Coord.IsMetricAt k c.physical x :=
  ⟨((ho.inv hn).pow _).smul hg.contDiffAt,
   hg.eventually_isSymm.mono (fun _ h => h.smul _), det_phys hg.det_ne hn⟩

lemma reverse_self {g : Mat 4 4} (hs : g.IsSymm) (hd : g.det ≠ 0) :
    reverseTr g g = -g := by
  rw [reverseTr, metricTrace_self hs hd]; module

lemma reverse_phys (s : Mat 4 4) (hn : c.Ω x ≠ 0) :
    reverseTr (c.physical x) s = reverseTr (c.g x) s := by
  unfold reverseTr
  have h := metricTrace_scale (show c.physical x = _ from rfl) (inv_ne_zero hn) s
  rw [← h, Cap.physical, smul_smul, mul_div_assoc, mul_comm]

lemma einstein_iff (hs : (c.g x).IsSymm) (hd : (c.g x).det ≠ 0) (hn : c.Ω x ≠ 0)
    (κ : ℝ) (s : Mat 4 4) :
    Coord.einstein c.physical x = (3*κ) • c.physical x + c.Ω x ^ 2 • s ↔
    Coord.ricci c.physical x = c.Ω x ^ 2 • reverseTr (c.g x) s - (3*κ) • c.physical x := by
  have hs' : (c.physical x).IsSymm := hs.smul _
  have hd' := det_phys hd hn
  have hi := (show Function.Involutive (reverseTr (c.physical x)) from reverseTr_invol hs' hd')
  have he : Coord.einstein c.physical x = reverseTr (c.physical x) (Coord.ricci c.physical x) := by
    rw [Coord.einstein, reverseTr, div_eq_inv_mul]; rfl
  rw [he, ← hi.injective.eq_iff, hi, reverseTr_add, reverseTr_smul, reverseTr_smul,
    reverse_self hs' hd', reverse_phys s hn, smul_neg, add_comm, sub_eq_add_neg]

lemma physEq_zero_iff (hs : (c.g x).IsSymm)
    (hd : (c.g x).det ≠ 0) :
    PhysEq c κ x 0 ↔ c.Ω x ≠ 0 ∧
      c.d x = c.Ω x • defect κ c.physical x ∧
      Coord.ricci c.physical x = (-3*κ) • c.physical x := by
  rw [neg_mul, neg_smul]
  constructor
  · intro h
    exact ⟨h.nonzero, h.divided, by
      simpa only [reverseTr_zero, smul_zero, zero_sub] using
        (einstein_iff hs hd h.nonzero κ 0).mp h.einstein⟩
  · rintro ⟨hn,h,hr⟩
    refine ⟨hn, h, (einstein_iff hs hd hn κ 0).mpr ?_⟩
    rw [hr, reverseTr_zero, smul_zero, zero_sub]

lemma alg_defect [CurvatureAPI] {g : V 4 → Mat 4 4} (hg : Coord.IsMetricAt 2 g x) (a : ℝ) :
    AlgebraicCurv (a • defect κ g x) := by
  refine ⟨⟨?_,?_⟩, ?_, ?_⟩ <;>
    intro l k i j <;> simp only [Pi.smul_apply, smul_eq_mul, defect]
  · rw [hg.riemann_skew_left]; ring
  · rw [hg.riemann_skew_right]; ring
  · linear_combination (norm := tensor_ring! [hg.isSymm.apply]) a * hg.bianchi l k i j
  · rw [hg.riemann_swap]; tensor_ring! [hg.isSymm.apply]

lemma z_of_F {u : V 4 → Raw} (hu : DifferentiableAt ℝ u x) {Y : Current}
    (hf : (unsplitAt u x Y).F = 0) :
    zCurv (rawConn u) x = (u x).I.Ω • ricContract (u x).metric (u x).d := by
  rw [zCurv, wCurv_of_F hu hf, rawConn_metric]
  ext
  simp only [ricContract, cap, of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  tensor_ring!

lemma ricSlot_adjust {g : Mat 4 4} (hs : g.IsSymm) (hd : g.det ≠ 0)
    (p s : Mat 4 4) (a : ℝ) :
    ricSlot g (adjustP g p a s) = ricSlot g p - a^2 • reverseTr g s := by
  have sub (x y) : metricTrace g (x-y) = metricTrace g x - metricTrace g y := by
    rw [eq_sub_iff_add_eq, ← metricTrace_add, sub_add_cancel]
  simp only [ricSlot, adjustP, reverseTr, sub, metricTrace_smul_right, metricTrace_self hs hd]
  module

lemma z_iff {A : Conn} (ha : Regular A 2 x) (hk : ∀ᶠ z in 𝓝 x, K A z = 0)
    {g : V 4 → Mat 4 4} (he : toMetric A =ᶠ[𝓝 x] g) (a : ℝ) (s : Mat 4 4) :
    zCurv A x = a^2 • reverseTr (g x) s ↔
      sch A x = adjustP (g x) (Coord.schouten g x) a s := by
  rw [ha.zCurv_form hk, ← he.eq_of_nhds, ← Coord.schouten_congr he, ← ricSlot_schouten ha.met,
    sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', ← ricSlot_adjust ha.met.isSymm ha.met.det_ne,
    (ricSlot_injective ha.met.isSymm ha.met.det_ne).eq_iff, eq_comm]

/-- The first two residuals and the norm constraint hold in a neighborhood. -/
structure Almost (u : V 4 → Raw) (x : V 4) (κ : ℝ) : Prop where
  cd : ContDiffAt ℝ 2 u x
  co : ContDiffAt ℝ 3 (cap u).Ω x
  det : (u x).cof.det ≠ 0
  ne : (u x).I.Ω ≠ 0
  par : ∀ᶠ z in 𝓝 x, Par (rawConn u) (rawTr u) κ z
  curv : ∀ᶠ z in 𝓝 x, (unsplitAt u z 0).F = 0

variable {u : V 4 → Raw}

namespace Almost

variable (h : Almost u x κ)
include h

lemma diff : DifferentiableAt ℝ u x := h.cd.differentiableAt (by decide)

lemma reg : Regular (rawConn u) 2 x := regular_rawConn h.cd h.det

lemma met : Coord.IsMetricAt 2 (cap u).g x := rawConn_metric u ▸ h.reg.met

lemma k_zero : ∀ᶠ z in 𝓝 x, K (rawConn u) z = 0 := by
  filter_upwards [h.cd.eventually (by decide), h.curv] with z cz hz
  exact K_of_F (cz.differentiableAt (by decide)) hz

lemma physical :
    Reduced (rawConn u) (cap u).physical κ x ∧
    (u x).d = (u x).I.Ω • defect κ (cap u).physical x := by
  obtain ⟨he,hw⟩ := physical_correspondence h.reg
    ((cd_rawTr h.cd).of_le (by decide)) (by rw [rawTr_omega]; exact h.co) (by rw [rawTr_omega]; exact h.ne)
    (g := (cap u).physical) (by rw [rawTr_omega, rawConn_metric]; rfl)
    h.k_zero (h.par.mono fun _ hp => .of_parallel hp.1) κ
  have hr := (he.mp h.par).self_of_nhds
  refine ⟨hr, smul_right_injective _ h.ne ?_⟩
  dsimp only
  rw [← wCurv_of_F h.diff h.curv.self_of_nhds, hw hr, rawTr_omega, sq, mul_smul]
  rfl

lemma recover {s : Mat 4 4} (he : Exact u κ x (current (u x).cof s)) :
    PhysEq (cap u) κ x s := by
  refine ⟨h.ne, h.physical.2, (einstein_iff h.met.isSymm h.met.det_ne h.ne κ s).mpr ?_⟩
  rw [show Coord.ricci _ _ = _ from h.physical.1,
    z_of_F h.diff h.curv.self_of_nhds, exact_ric he, ← mul_smul, ← sq]
  rfl

lemma complete [CurvatureAPI] [CoreAPI] {s : Mat 4 4}
    (hz : zCurv (rawConn u) x = (u x).I.Ω ^ 2 • reverseTr (u x).metric s) :
    Exact u κ x (current (u x).cof s) := by
  obtain ⟨hd,hp⟩ := h.par.self_of_nhds
  refine ⟨h.det, (Tcr.pair_vec ..).symm.trans hp, CoreAPI.get_G h.cd h.ne
    ((E_eq_zero_iff h.diff 0).mpr hd) h.curv ((resH_test h.det (u x).I.Ω (u x).r s).mpr ?_)⟩
  constructor
  · change AlgebraicCurv (u x).d
    rw [h.physical.2]
    exact alg_defect (met_phys h.met (h.co.of_le (by decide)) h.ne) _
  · rw [z_of_F h.diff h.curv.self_of_nhds, sq, mul_smul] at hz
    exact smul_right_injective _ h.ne hz

end Almost

lemma recover {Y : V 4 → Current}
    (hu : ContDiffAt ℝ 3 u x) (he : ∀ᶠ z in 𝓝 x, Exact u κ z (Y z)) (ho : (u x).I.Ω ≠ 0) :
    PhysEq (cap u) κ x (stress (u x).cof (Y x)) := by
  have ex := he.self_of_nhds
  refine Almost.recover ⟨hu.of_le (by decide), cd_rawIΩ hu, ex.det, ho, ?_, ?_⟩
    (by rwa [current_stress ex.det])
  · filter_upwards [hu.eventually (by decide), he] with z cz ez
    exact ⟨ez.parallel (cz.differentiableAt (by decide)), ez.pair_self⟩
  · exact he.mono fun z ez => congrArg Res.F ez.eqn

/-! ## Manufacturing from a physical solution -/

structure Input (c : Cap) (m s : V 4 → Mat 4 4) (x : V 4) : Prop where
  fr : Framed c.g m 4 x
  co : ContDiffAt ℝ 4 c.Ω x
  cd : ContDiffAt ℝ 2 c.d x
  cs : ContDiffAt ℝ 2 s x

structure Interior (c : Cap) (m s : V 4 → Mat 4 4) (κ : ℝ) (x : V 4) : Prop
    extends Input c m s x where
  eqs : ∀ᶠ z in 𝓝 x, PhysEq c κ z (s z)

variable {m s : V 4 → Mat 4 4}

namespace Input

variable (h : Input c m s x)
include h

lemma near : ∀ᶠ z in 𝓝 x, Input c m s z := by
  filter_upwards [h.fr.eventually (by decide), h.co.eventually (by decide),
    h.cd.eventually (by decide), h.cs.eventually (by decide)] with z
  exact Input.mk

lemma cu [CurvatureAPI] : ContDiffAt ℝ 2 (make c m s) x := cd_make h.fr h.co h.cd h.cs

lemma cof : (make c m s x).cof = m x := make_cof h.fr.det _

lemma det : (make c m s x).cof.det ≠ 0 := h.cof.symm ▸ h.fr.det

end Input

lemma omega_make :
    omegaOf (rawTr (make c m s)) = c.Ω := by
  rw [rawTr_omega]
  exact funext <| make_Ω c m s

lemma sch_congr {A B : Conn} (he : A =ᶠ[𝓝 x] B) : sch A x = sch B x := by
  ext i j
  rw [sch_apply, sch_apply, he.eq_of_nhds, diffE,
    D_congr he.eq_of_nhds (he.mono fun _ => congrArg (fun a => e a j))]
  rfl

namespace Interior

variable (h : Interior c m s κ x)
include h

lemma near : ∀ᶠ z in 𝓝 x, Interior c m s κ z := by
  filter_upwards [h.toInput.near, h.eqs.eventually_nhds] with z hz ez
  exact ⟨hz, ez⟩

lemma eqn : PhysEq c κ x (s x) := h.eqs.self_of_nhds

lemma ne : (make c m s x).I.Ω ≠ 0 := by rw [make_Ω]; exact h.eqn.nonzero

lemma met : Coord.IsMetricAt 2 c.g x := (h.fr.of_le (by decide)).isMetricAt

lemma phys_met : Coord.IsMetricAt 2 c.physical x :=
  met_phys h.met (h.co.of_le (by decide)) h.eqn.nonzero

lemma cp : ContDiffAt ℝ 1 (matterP c s) x :=
  (cd_matterP (k := 2) h.fr (h.co.of_le (by decide)) h.cs).of_le (by decide)

variable [CurvatureAPI]
local notation "A" => rawConn (make c m s)
local notation "I" => rawTr (make c m s)

lemma symm_s : (s x).IsSymm := by
  have ee : (Coord.einstein c.physical x).IsSymm :=
    h.phys_met.isSymm_ricci.sub (h.phys_met.isSymm.smul _)
  have hs : (c.Ω x ^ 2 • s x).IsSymm := by
    rw [← sub_eq_iff_eq_add'.mpr h.eqn.einstein]
    exact ee.sub (h.phys_met.isSymm.smul _)
  rw [← inv_smul_smul₀ (pow_ne_zero 2 h.eqn.nonzero) (s x)]
  exact hs.smul _

lemma symm_p : (matterP c s x).IsSymm :=
  h.met.isSymm_schouten.sub ((h.symm_s.sub (h.met.isSymm.smul _)).smul _)

lemma made : Made (make c m s) c x :=
  made_make h.fr (by rw [h.eqn.divided]; exact (alg_defect h.phys_met _).toPairSkew) s

lemma met_germ : toMetric A =ᶠ[𝓝 x] c.g := by
  rw [rawConn_metric]; exact h.near.mono fun _ hz => hz.made.metric

lemma reg : Regular A 2 x := regular_rawConn h.cu h.det

lemma conn : A =ᶠ[𝓝 x] build c.g m (matterP c s) :=
  h.near.mono fun _ hz => make_conn (hz.fr.of_le (by decide)) _

lemma k_zero : ∀ᶠ z in 𝓝 x, K A z = 0 :=
  h.near.mono fun _ hz => (K_congr hz.conn).trans
    ((hz.fr.of_le (by decide)).K_build hz.cp hz.symm_p)

lemma weak : WeakScale A I x := by
  rw [show I = _ from funext <| make_I c m s]
  exact ((h.fr.of_le (by decide)).weakScale_build h.cp h.symm_p
    (h.co.of_le (by decide))).congr h.conn.eq_of_nhds

lemma z : zCurv A x = c.Ω x ^ 2 • reverseTr (c.g x) (s x) :=
  (z_iff h.reg h.k_zero h.met_germ ..).mpr
    ((sch_congr h.conn).trans ((h.fr.of_le (by decide)).sch_build _))

lemma reduced : Reduced A c.physical κ x := by
  rw [Reduced, h.z]
  exact (einstein_iff h.met.isSymm h.met.det_ne h.eqn.nonzero ..).mp h.eqn.einstein

lemma par_w :
    (∀ᶠ z in 𝓝 x, Par A I κ z) ∧
    wCurv A x = (make c m s x).I.Ω • (make c m s x).d := by
  have hg : c.physical =ᶠ[𝓝 x] phys (toMetric A) (omegaOf I) := by
    rw [omega_make]
    filter_upwards [h.met_germ] with z hz
    rw [phys, hz]; rfl
  obtain ⟨hp,hw⟩ := physical_correspondence h.reg
    ((cd_rawTr h.cu).of_le (by decide)) (by rw [omega_make]; exact h.co.of_le (by decide))
    (by rw [omega_make]; exact h.eqn.nonzero) hg
    h.k_zero (h.near.mono fun _ hz => hz.weak) κ
  refine ⟨hp.mpr (h.near.mono fun _ hz => hz.reduced), ?_⟩
  rw [hw h.reduced, omega_make, make_Ω, h.made.divided, h.eqn.divided, sq, mul_smul]

lemma almost : Almost (make c m s) x κ where
  cd := h.cu
  co := by rw [← rawTr_omega, omega_make]; exact h.co.of_le (by decide)
  det := h.det
  ne := h.ne
  par := h.par_w.1
  curv := by
    filter_upwards [h.near] with z hz
    have hi := F_mulVec_of_parallel (hz.reg.cd.differentiableAt (by decide))
      (cd_rawTr hz.cu) (hz.par_w.1.mono fun _ hp => hp.1)
    exact F_zero (hz.cu.differentiableAt (by decide)) hz.det hz.ne hz.k_zero.self_of_nhds
      hi hz.par_w.2

lemma complete [CoreAPI] : Exact (make c m s) κ x (current (m x) (s x)) := by
  suffices Exact (make c m s) κ x (current (make c m s x).cof (s x)) by rwa [h.cof] at this
  refine h.almost.complete ?_
  rw [h.z, h.made.metric, h.made.omega]

end Interior

lemma exact_limit {l : Filter (V 4)} [l.NeBot] (hl : l ≤ 𝓝 x)
    {Y : V 4 → Current} (hu : ContDiffAt ℝ 1 u x) (hd : (u x).cof.det ≠ 0)
    (hy : ContDiffAt ℝ 0 Y x)
    (he : ∀ᶠ z in l, Exact u κ z (Y z)) :
    Exact u κ x (Y x) := by
  have hi : ContDiffAt ℝ 1 (fun z => (u z).I.dot (u z).I) x := by poly_fam; exact hu
  exact ⟨hd,
    eq_limit hl hi.continuousAt continuousAt_const (he.mono fun _ hz => hz.normEq),
    eq_limit hl (cd_unsplitAt hu hy).continuousAt continuousAt_const (he.mono fun _ hz => hz.eqn)⟩

lemma make_exact [CurvatureAPI] [CoreAPI]
    (hg : Framed c.g m 4 x) (ho : ContDiffAt ℝ 4 c.Ω x)
    (hd : ContDiffAt ℝ 2 c.d x) (hs : ContDiffAt ℝ 2 s x)
    (hx : x ∈ physEqClosure c κ s) :
    Made (make c m s) c x ∧ Exact (make c m s) κ x (current (m x) (s x)) := by
  have h : Input c m s x := ⟨hg,ho,hd,hs⟩
  let l := 𝓝[interior {z | PhysEq c κ z (s z)}] x
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hl : l ≤ 𝓝 x := nhdsWithin_le_nhds
  have hi : ∀ᶠ z in l, Interior c m s κ z := by
    filter_upwards [h.near.filter_mono hl, self_mem_nhdsWithin] with z hz ez
    exact ⟨hz, mem_interior_iff_mem_nhds.mp ez⟩
  constructor
  · exact ⟨by rw [Raw.metric, h.cof]; exact hg.pull.self_of_nhds, make_Ω ..,
      eq_limit hl (cd_rawd h.cu).continuousAt hd.continuousAt (hi.mono fun _ hz => hz.made.divided)⟩
  · exact exact_limit hl (h.cu.of_le (by decide)) h.det
      (cd_current (hg.cd.of_le (by decide)) hg.det (hs.of_le (by decide)))
      (hi.mono fun _ hz => hz.complete)

/-! ## Completion from torsion -/

lemma norm_parallel {I : V 4 → V 6} {A : Conn}
    (hi : ContDiffAt ℝ 1 I x)
    (hs : ∀ᶠ z in 𝓝 x, ∀ i, Cartan.skew (A z i))
    (hp : ∀ᶠ z in 𝓝 x, D A I z = 0) :
    ∀ᶠ z in 𝓝 x, pair (I z) (I z) = pair (I x) (I x) := by
  let f z := pair (I z) (I z)
  have h : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z ∧ fderiv ℝ f z = 0 := by
    filter_upwards [hi.eventually (by decide), hs, hp] with z ci sk he
    have di := ci.differentiableAt (by decide)
    refine ⟨(cd_pair ci ci).differentiableAt (by decide), ContinuousLinearMap.ext fun v => ?_⟩
    have hd i : pd i f z = 0 := by
      unfold f; rw [pd_pair_D (sk i) di di, he]
      simp only [Pi.zero_apply, pair_zero_left, pair_zero_right, add_zero]
    simp [fderiv_apply_eq_sum_pd, hd]
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds x hr] with z hz
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball x r).isPreconnected
    (fun _ hx => (hb hx).1.differentiableWithinAt) (fun _ hx => (hb hx).2) hz (Metric.mem_ball_self hr)

lemma annihilator {a : TAlg} {v : V 6}
    (hv : a.mat *ᵥ v = 0) (hne : v 0 ≠ 0)
    (he : a.e = 0) (hg : a.γ = 0) :
    a = 0 := by
  have hl := a.mulVec_top v
  have hp := a.middle_mulVec v
  rw [hv, he, show mdot 0 _ = 0 by vring, sub_zero, Pi.zero_apply, eq_comm] at hl
  rw [hv, he, hg, show LorAlg.act 0 _ = 0 by vring, add_zero, smul_zero, add_zero,
    show middle 0 = 0 from rfl, eq_comm] at hp
  exact Prod.ext ((mul_eq_zero.mp hl).resolve_right hne)
    (Prod.ext he (Prod.ext ((smul_eq_zero.mp hp).resolve_left hne) hg))

lemma almost_of_torsion
    (hu : ContDiffAt ℝ 3 u x) (hd : (u x).cof.det ≠ 0)
    (ho : (u x).I.Ω ≠ 0) (hn : (u x).I.dot (u x).I = κ)
    (he : ∀ᶠ p in 𝓝 x, (unsplitAt u p 0).E = 0)
    (ht : ∀ᶠ p in 𝓝 x, ∀ i j, ((unsplitAt u p 0).F.get i j).e = 0)
    (hr : ∀ᶠ p in 𝓝 x, ∀ i j, ((unsplitAt u p 0).F.get i j).γ = 0) :
    Almost u x κ := by
  have hp : ∀ᶠ z in 𝓝 x, D (rawConn u) (rawTr u) z = 0 := by
    filter_upwards [hu.eventually (by decide), he] with z cz ez
    exact (E_eq_zero_iff (cz.differentiableAt (by decide)) 0).mp ez
  have hh := norm_parallel ((cd_rawTr hu).of_le (by decide))
    (Eventually.of_forall fun z => (u z).skew_conn) hp
  refine ⟨hu.of_le (by decide), cd_rawIΩ hu, hd, ho,
    (hp.and hh).mono (fun z ⟨p,h⟩ => ⟨p,h.trans ((Tcr.pair_vec ..).trans hn)⟩), ?_⟩
  filter_upwards [hu.eventually (by decide), hp.eventually_nhds, ht, hr,
    (cd_rawIΩ hu).continuousAt.eventually_ne ho] with z cz pz tz rz nz
  have hi := F_mulVec_of_parallel (show DifferentiableAt ℝ (rawConn u) z from
    (cd_rawconn cz).differentiableAt (by decide))
    ((cd_rawTr cz).of_le (by decide)) pz
  have dz := cz.differentiableAt (by decide)
  rw [F_eq_zero_iff dz]
  intro i j
  have ha : (unsplitAt u z 0).F.get i j = 0 := by
    refine annihilator (v := rawTr u z) ?_ nz (tz i j) (rz i j)
    rw [F_mat dz, sub_mulVec, hi, rawTr, insertJ_mulVec_i, sub_self]
  rw [← sub_eq_zero, ← F_mat dz 0, ha, TAlg.mat_zero]

lemma exact_of_torsion [CurvatureAPI] [CoreAPI] {v : V 4 → Raw} {κ : ℝ}
    {z : V 4} (hu : ContDiffAt ℝ 3 v z)
    (hd : (v z).cof.det ≠ 0) (ho : (v z).I.Ω ≠ 0)
    (hn : (v z).I.dot (v z).I = κ)
    (he : ∀ᶠ p in 𝓝 z, (unsplitAt v p 0).E = 0)
    (ht : ∀ᶠ p in 𝓝 z, ∀ i j, ((unsplitAt v p 0).F.get i j).e = 0)
    (hr : ∀ᶠ p in 𝓝 z, ∀ i j, ((unsplitAt v p 0).F.get i j).γ = 0)
    {s : Mat 4 4}
    (hs : Coord.ricci (cap v).physical z + (3*κ) • (cap v).physical z =
      (v z).I.Ω^2 • s) :
  let g := (cap v).g
  let w := (v z).I.Ω
  let m := reverseTr (g z) s
  Exact v κ z (current (v z).cof m) ∧
    w • (v z).d = Coord.riemann g z -
      kulkarni (g z) (adjustP (g z) (Coord.schouten g z) w m) := by
  intro g w m
  have h := almost_of_torsion hu hd ho hn he ht hr
  have hz : zCurv (rawConn v) z = w^2 • reverseTr (g z) m := by
    unfold m g w
    rw [reverseTr_invol h.met.isSymm h.met.det_ne, ← hs,
      show Coord.ricci _ _ = _ from h.physical.1, sub_add_cancel]
  refine ⟨h.complete hz, ?_⟩
  have hp := (z_iff h.reg h.k_zero (g := g) (by rw [rawConn_metric]) w m).mp hz
  unfold w
  rw [← wCurv_of_F h.diff h.curv.self_of_nhds, h.reg.wCurv_form h.k_zero, hp, rawConn_metric]

end Manufacture

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE
