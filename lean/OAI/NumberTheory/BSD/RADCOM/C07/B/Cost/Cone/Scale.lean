module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Cone.Case
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Grid
import OAI.NumberTheory.BSD.RADCOM.C07.B.Cap
import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.WallPD
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBlock

/-!
# Scales for cone cost

Grid level, slack, budget and final bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Cones.CostProof.Case
open Sheet

variable {W : Coh} [W.Coords] {Ps : GoodSet} [W.RRegular Ps] {E : Curve} {ι : Type}
  (k : Case W Ps E ι)

theorem pos_diag {i} (hi : i ∈ k.I) :
    0 < k.A.diagonal i ∧ 0 < k.A'.diagonal i ∧ 0 < k.C.diagonal (k.j i) :=
  ⟨k.p.dp.pos (k.p.left hi), k.p.enlarged.pos (k.p.left hi),
    k.p.horiz.pos (k.p.bij.mapsTo hi)⟩

theorem le_enlarged : k.A ≤ k.A' := by
  rw [k.p.dp.le_iff k.p.enlarged]
  intro i hi
  by_cases h : i ∈ k.I
  · exact le_trans (le_add_of_nonneg_right (div_nonneg (k.pos_diag h).2.2.le
      (Real.exp_pos _).le)) (k.p.wide i h)
  · exact (k.p.fixed i hi h).ge

variable (l : ℕ)

def n := k.N + l + 4

theorem n_pos : 0 < k.n l := by unfold n; omega

def δ := k.T * (1/2)^l / 16

def D (i : ℕ) := PacketGrid.depth (k.A'.diagonal i) (k.n l)

theorem D_nn : ∀ i ∈ k.I, 0 ≤ k.D l i :=
  fun _ hi => (PacketGrid.depth_pos (k.pos_diag hi).2.1 _).le

theorem δ_nn : 0 ≤ k.δ l := by unfold δ; have := k.p.pos; positivity

theorem δ_le : k.δ l ≤ k.T :=
  (div_le_self (mul_nonneg k.p.pos.le (by positivity)) (by norm_num)).trans
    (mul_le_of_le_one_right k.p.pos.le (pow_le_one₀ (by norm_num) (by norm_num)))

theorem slack (v) (hv : v ∈ k.B.cc) :
    Real.exp v * ∑ i ∈ k.I, k.D l i ≤ k.δ l := by
  calc
    _ ≤ k.B.nuHi * ∑ i ∈ k.I, k.D l i :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hv.2)
        (Finset.sum_nonneg (k.D_nn l))
    _ ≤ 2 ^ k.N * k.T / ((2 ^ k.n l) ^ 2) := by
      simp only [D, PacketGrid.depth, ← Finset.sum_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right k.p.depth (by positivity)
    _ ≤ 2 ^ k.N * k.T / 2 ^ k.n l := by
      apply div_le_div_of_nonneg_left (mul_nonneg (by positivity) k.p.pos.le) (by positivity)
      exact le_self_pow₀ (one_le_pow₀ (by norm_num)) (by norm_num)
    _ = k.δ l := by
      rw [δ, n, pow_add, pow_add, div_pow, one_pow]
      field_simp
      ring

def sites : Finset E.dyadic :=
  Finset.univ.map ⟨PacketGrid.label, PacketGrid.injective_label E (k.n l)⟩

theorem budget (τ) {t} (ht : t ≤ k.T) :
    Net.Budget k.shape k.B (k.pair τ) (.const k.I (t - k.δ l) k.L)
      (fun _ => k.sites l) (k.D l) := by
  have cap (i) (hi : i ∈ k.I) v (hv : v ∈ k.B.cc) :
      k.T ≤ k.shape.cap (k.pair τ) i v / 4 :=
    (k.p.small i hi).trans (div_le_div_of_nonneg_right
      (cap_mono (k.pos_diag hi).1 (k.pos_diag hi).2.2 le_rfl le_rfl hv.1) (by norm_num))
  refine ⟨k.D_nn l, ?_, ?_, ?_⟩
  · intro i hi v hv
    rw [sites, Finset.card_map, Finset.card_univ, Curve.card_grid, D, PacketGrid.depth]
    push_cast
    rw [mul_div_cancel₀ _ (by positivity)]
    exact le_trans (add_le_add le_rfl (div_le_div_of_nonneg_left (k.pos_diag hi).2.2.le
      (Real.exp_pos _) (Real.exp_le_exp.mpr hv.1))) (k.p.wide i hi)
  · exact fun i hi _ hv => (k.slack l _ hv).trans ((k.δ_le l).trans (cap i hi _ hv))
  · intro i hi x hx
    simp only [Test.price_const, Test.s_const, Price.surplus_const]
    linarith only [ht, mul_nonneg k.L_nn hx.2.1, cap i hi _ hx.1, k.p.pos, k.slack l _ hx.1]

/-- Pole coefficient per enlarged rank. -/
def P := 32 * (k.K + 1) * ((k.R + k.T) * (k.N + 1 : ℝ)^2)

def cellFee := W.r k.V' * PacketGrid.bound k.B k.K k.A'.diagonal k.I (k.n l)

theorem P_nn : 0 ≤ k.P := by
  unfold P
  have := k.full.K_nonneg
  have := k.R_nn
  have := k.p.pos
  positivity

theorem bound_le :
    PacketGrid.bound k.B k.K k.A'.diagonal k.I (k.n l) ≤
      k.K * k.n l * (k.R + k.T) := by
  calc
    _ = k.K * k.n l * (k.R + k.B.nuLo * ∑ i ∈ k.I, k.D l i) := by
      unfold PacketGrid.bound R D
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ((k.slack l k.B.lo ⟨le_rfl,k.B.lo_lt_hi.le⟩).trans (k.δ_le l)))
      (mul_nonneg k.full.K_nonneg (by positivity))

theorem pole_le :
    2 * k.n l * k.cellFee l * W.r k.H ≤ W.r (k.V' * k.H) * k.P * (l+1 : ℝ)^2 := by
  rw [W.r_mul k.V' k.H, cellFee]
  have hV := W.r_nonneg k.V'
  have hH := W.r_nonneg k.H
  have hn : (k.n l : ℝ) ≤ 4 * (k.N+1 : ℝ) * (l+1 : ℝ) := by
    unfold n
    push_cast
    nlinarith
  calc
    _ ≤ 2 * k.n l * (W.r k.V' * (k.K * k.n l * (k.R + k.T))) * W.r k.H := by
      gcongr
      exact k.bound_le l
    _ ≤ 2 * (4 * (k.N+1 : ℝ) * (l+1 : ℝ)) *
         (W.r k.V' * ((k.K+1) * (4 * (k.N+1 : ℝ) * (l+1 : ℝ)) * (k.R + k.T))) *
         W.r k.H := by
      have := k.full.K_nonneg
      have := add_nonneg k.R_nn k.p.pos.le
      gcongr
      exact le_add_of_nonneg_right zero_le_one
    _ = _ := by
      unfold P
      generalize (k.K + 1) = K, (k.R + k.T) = r, (k.N+1 : ℝ) = N, (l+1 : ℝ) = m
      ring

-- Small duplicate of C07.D.Schedule volume_product to avoid larger imports.
private theorem determinant {A : HMat ℕ} {s} (ha : A.DP s) :
    (A.restr s).detP = ∏ i ∈ s, A.diagonal i := by
  rw [ha.pd.restr.detP_eq, ha.diag.restr_eq, HMat.det_diag]
  calc
    _ = ∏ i : s, A.diagonal i :=
      Finset.prod_congr rfl fun i _ => abs_of_pos (ha.pos i.property)
    _ = _ := Finset.prod_attach ..

private theorem volume {A : HMat ℕ} (ha : A.DP k.y) :
    W.r ((k.G A).S k.B k.w) =
      k.c * k.B.mass * ∏ i ∈ k.y, A.diagonal i := by
  rw [Coh.r, k.retro.eta ha, k.full.rk_gS ha.wallPD.valid, determinant ha]

theorem volume_ratio :
    W.r (k.V' * k.H) = W.r (k.V * k.H) *
      ∏ i ∈ k.I, k.A'.diagonal i / k.A.diagonal i := by
  have e := Finset.prod_subset k.p.left
    (f := fun i => k.A'.diagonal i / k.A.diagonal i)
    (fun i hi h => by rw [k.p.fixed i hi h, div_self (k.p.dp.pos hi).ne'])
  rw [W.r_mul k.V' k.H, W.r_mul k.V k.H, V, V',
    k.volume k.p.dp, k.volume k.p.enlarged, e, Finset.prod_div_distrib]
  have nz := (Finset.prod_pos (fun _ hi => k.p.dp.pos hi)).ne'
  field_simp

private theorem last_aux (K r t N F : ℝ)
    (hk : 0 ≤ K) (hr : 0 ≤ r) (ht : 0 ≤ t) (hn : 1 ≤ N) (hf : 0 ≤ F) :
    2 * ((K + 2) * r + F) + 12 * (32 * (K + 1) * ((r+t)*N)) ≤
      10000 * (K + 1) * (F + (r+t)*N) := by
  obtain ⟨n, hn, rfl⟩ := exists_nonneg_add_of_le hn
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem final_bound :
    2 * (k.J * W.r (k.V' * k.H)) + 12 * (W.r (k.V' * k.H) * k.P) ≤
      costBound k.K k.I k.B k.A k.A' k.T k.N k.F * W.r (k.V * k.H) := by
  calc
    _ = (2 * k.J + 12 * k.P) * W.r (k.V' * k.H) := by ring
    _ ≤ (10000 * (k.K+1) * (k.F + (k.R+k.T)*(k.N+1 : ℝ)^2)) * W.r (k.V' * k.H) :=
      mul_le_mul_of_nonneg_right
        (last_aux _ _ _ _ _ k.full.K_nonneg k.R_nn k.p.pos.le
          (one_le_pow₀ (le_add_of_nonneg_left (by positivity))) k.nn)
        (W.r_nonneg _)
    _ = _ := by
      rw [k.volume_ratio, costBound, R]
      ac_rfl

end OAI.NumberTheory.BSD.RADCOM.Cones.CostProof.Case
