module

public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Chamber

/-!
# Chamber probes and determinant algebra

For large n both chambers are indefinite (R tends to +∞), and our
probe pairings with h are on opposite sides of zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment.Chamber
open Matrix MeasureTheory Filter Energy
open scoped Matrix.Norms.Frobenius Topology ENNReal

variable (β : Beta) (c : Chamber)

theorem symmetrize_quad (m : GBin) (x : Fin 2 → ℝ) :
    (symmetrize β m).quad x = quadM m x := by
  change x ⬝ᵥ ((1/2 : ℝ) • (m + mᵀ)) *ᵥ x = x ⬝ᵥ m *ᵥ x
  rw [smul_mulVec, dotProduct_smul, add_mulVec, dotProduct_add, mulVec_transpose,
    dotProduct_comm x (_ ᵥ* _), ← dotProduct_mulVec, smul_eq_mul]
  ring

def A : β.Form (Fin 2) := β.sq c.p + β.sq c.q
def B : β.Form (Fin 2) := β.sq c.p + (1 + ((1001/999 : ℝ)^2 - 1)) • β.sq c.q

theorem A_pd : (c.A β).PD := by
  rw [Form.pd_iff_quad]
  intro x hx
  simp only [Form.quad, A, map_add, LinearMap.add_apply, Form.bilin_eq, Beta.sq_apply, SymMat.ev_sq]
  by_contra! he
  have hp : c.p ⬝ᵥ x = 0 := by nlinarith [sq_nonneg (c.q ⬝ᵥ x)]
  have hq : c.q ⬝ᵥ x = 0 := by nlinarith
  apply hx
  cases h : c.pos <;> simp [p, q, pair, h, dotProduct, Fin.sum_univ_two] at hp hq <;>
    ext i <;> fin_cases i <;> assumption

/-- Signed chamber size. -/
def sn : ℝ := if c.pos then c.n else -(c.n : ℝ)

theorem sn_sq : c.sn ^ 2 = (c.n : ℝ) ^ 2 := by cases h : c.pos <;> simp [sn, h]

theorem d_symm : c.d.IsSymm := isSymm_diagonal _

def mat (t : TBin) : GBin := realM c.d + realM t

theorem mat_symm {t : TBin} (ht : t.IsSymm) : (c.mat t).IsSymm :=
  (realM_isSymm c.d_symm).add (realM_isSymm ht)

theorem d_real : realM c.d = diagonal ![c.sn, -c.sn] := by
  ext i j
  cases h : c.pos <;> fin_cases i <;> fin_cases j <;> simp [d, sn, pair, h]

theorem R_det (t : TBin) : c.R t = -(c.mat t).det := by
  simp only [R, mat, ← realM_add, realM_det]

theorem h_adj (t : TBin) : c.h t = (c.R t)⁻¹ • (c.mat t).adjugate := by
  rw [h, mat, ← realM_add]
  exact congrArg (_ • ·) ((Int.castRingHom ℝ).map_adjugate _)

theorem h_symm {t : TBin} (ht : t.IsSymm) : (c.h t).IsSymm := by
  rw [h_adj]
  exact (c.mat_symm ht).adjugate.smul _

theorem R_eq (t : TBin) :
    c.R t = (c.n : ℝ)^2 + c.sn * (realM t 0 0 - realM t 1 1) - (realM t).det := by
  rw [← sn_sq, R_det, mat, d_real]
  simp [det_fin_two]; ring

theorem R_tendsto (pos : Bool) (t : TBin) :
    Tendsto (fun n ↦ (mk pos n).R t) atTop atTop := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have a (k : ℝ) := tendsto_atTop_add_const_right _ (-(realM t).det)
    (hn.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ k hn))
  cases pos
  · refine (a (-(realM t 0 0 - realM t 1 1))).congr (fun n ↦ ?_)
    simp [R_eq, sn]; ring
  · refine (a (realM t 0 0 - realM t 1 1)).congr (fun n ↦ ?_)
    simp [R_eq, sn]; ring

structure Good (t : TBin) : Prop where
  large : 1 ≤ c.R t
  neg : (c.A β).dot (symmetrize β (c.h t)) < 0
  pos : 0 < (c.B β).dot (symmetrize β (c.h t))

theorem Good.R_pos {t : TBin} {β} {c : Chamber} (h : c.Good β t) : 0 < c.R t :=
  one_pos.trans_le h.large

theorem eventually_good (pos : Bool) (t : TBin) :
    ∀ᶠ n in atTop, (mk pos n).Good β t := by
  filter_upwards [(R_tendsto pos t).eventually (eventually_ge_atTop 1),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (2000 * (|realM t 0 0| + |realM t 1 1|)))] with n hR hn
  refine ⟨hR, ?_, ?_⟩ <;> rw [h_adj, map_smul, map_smul, smul_eq_mul]
  case' refine_1 => apply mul_neg_of_pos_of_neg (inv_pos.mpr (one_pos.trans_le hR))
  case' refine_2 => apply mul_pos (inv_pos.mpr (one_pos.trans_le hR))
  all_goals
    simp only [A, B, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, Beta.sq_dot,
      symmetrize_quad]
    cases pos <;> simp [p, q, pair, quadM, dotProduct, mulVec, Fin.sum_univ_two,
      adjugate_fin_two, mat, d_real, sn, -realM_apply] <;>
      linarith only [hn, le_abs_self (realM t 0 0), le_abs_self (realM t 1 1),
        neg_le_abs (realM t 0 0), neg_le_abs (realM t 1 1)]

/-- Factor from insisting on integer probe vectors. -/
def factor : ℝ := 1000^2 * 999^2

theorem probe_euler {e : β.Euler (Fin 2)} (hs : e.IsSymm) :
    e (β.sq c.p) (β.sq c.q) = factor *
      e (β.sq (Pi.single 0 1)) (β.sq (Pi.single 1 1)) := by
  have hp : c.p = (1000 : ℝ) • Pi.single (if c.pos then 0 else 1) 1 := by
    ext i; cases h : c.pos <;> fin_cases i <;> simp [p, pair, h]
  have hq : c.q = (999 : ℝ) • Pi.single (if c.pos then 1 else 0) 1 := by
    ext i; cases h : c.pos <;> fin_cases i <;> simp [q, pair, h]
  rw [hp, hq]
  simp only [← Beta.xy_self, map_smul, LinearMap.smul_apply, _root_.smul_apply,
    factor, smul_eq_mul]
  cases c.pos <;> simp
  · rw [hs _ _]; ring
  · ring

theorem probe_cost (m : GBin) (hm : m.IsSymm) :
    let s := symmetrize β m
    let p := β.probe c.p
    let q := β.probe c.q
    p.sq.dot s * q.sq.dot s - p.k q * ((p.xy q).dot s)^2 = factor * GVal.q β m := by
  dsimp only
  have he : (((symmetrize β m) ()).mat) = m := by
    change (1/2 : ℝ) • (m + mᵀ) = m
    rw [hm.eq, ← two_smul ℝ, smul_smul]
    norm_num
  rw [← Form.Q_probe_self, β.probe_sq, β.probe_sq, probe_euler _ _ (Form.Q_symm _ _), β.Q_sq_self]
  simp only [Form.quad, Form.bilin_eq, SymMat.ev_single, he, GVal.q]

/-- Chamber score and its weighted observables. -/
def S (x : GVal) (v : ℝ) : GBin := x.g + v • c.h x.t

def z (x : GVal) (v : ℝ) : ℝ := c.R x.t * c.S x v 0 0

def w (x : GVal) (v : ℝ) : ℝ := c.R x.t * GVal.q β (c.S x v)

theorem S_symm (x : GVal) (v : ℝ) (hg : x.g.IsSymm) (ht : x.t.IsSymm) : (c.S x v).IsSymm :=
  hg.add ((c.h_symm ht).smul _)

theorem z_eq (x : GVal) (v : ℝ) (hR : 0 < c.R x.t) :
    c.z x v = c.R x.t * x.g 0 0 + v * (x.r 1 1 - c.sn) := by
  simp [z, S, h_adj, adjugate_fin_two, mat, d_real, GVal.r]
  field_simp; ring

theorem z_pair (n : ℕ) (x : GVal) (v : ℝ)
    (hR : ∀ pos, 0 < (mk pos n).R x.t) :
    (mk true n).z x v - (mk false n).z x v =
      2 * (n:ℝ) * (x.g 0 0 * x.r 0 0 - x.g 0 0 * x.r 1 1 - v) := by
  rw [z_eq _ _ _ (hR _), z_eq _ _ _ (hR _), R_eq, R_eq]
  simp [sn, GVal.r]; ring

private theorem expansion (m g : GBin) (hm : m.IsSymm) (v r : ℝ)
    (hr : r = -m.det) (hp : 0 < r) :
    r * GVal.q β (g + v • r⁻¹ • m.adjugate) =
      r * GVal.q β g +
      v * (g 0 0 * m 0 0 + g 1 1 * m 1 1 + 2*β.val * g 0 1 * m 0 1) -
      v^2 + (1-β.val)*(m 0 1)^2/r * v^2 := by
  rw [det_fin_two, hm.apply 0 1] at hr
  simp [GVal.q, adjugate_fin_two]
  field_simp
  linear_combination v^2 * hr

def err (t : TBin) : ℝ := (1-β.val) * (realM t 0 1)^2 / c.R t

theorem err_tendsto (pos : Bool) (t : TBin) :
    Tendsto (fun n ↦ (mk pos n).err β t) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (R_tendsto pos t)

theorem w_eq (x : GVal) (v : ℝ) (ht : x.t.IsSymm) (hR : 0 < c.R x.t) :
    c.w β x v =
      c.R x.t * GVal.q β x.g +
      v * (x.cash β + c.sn * (x.g 0 0 - x.g 1 1)) -
      v^2 + c.err β x.t * v^2 := by
  rw [w, S, h_adj, expansion _ _ _ (c.mat_symm ht) _ _ (R_det _ _) hR]
  simp [mat, d_real, GVal.cash, GVal.r, err]
  left
  ring

theorem w_pair (n : ℕ) (x : GVal) (v ε : ℝ) (ht : x.t.IsSymm)
    (hR : ∀ pos, 0 < (mk pos n).R x.t) (he : ∀ pos, (mk pos n).err β x.t ≤ ε) :
    (mk true n).w β x v + (mk false n).w β x v ≤
      2 * ((n:ℝ)^2 * GVal.q β x.g - x.penalty β v + ε * v^2) := by
  rw [w_eq _ _ _ _ ht (hR _), w_eq _ _ _ _ ht (hR _), R_eq, R_eq]
  simp [sn, GVal.penalty, GVal.r]
  linear_combination v^2 * (he true) + v^2 * (he false)

end OAI.NumberTheory.BSD.RADCOM.C11.Moment.Chamber
