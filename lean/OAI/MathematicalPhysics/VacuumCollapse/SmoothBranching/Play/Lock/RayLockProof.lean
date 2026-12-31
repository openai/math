module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Play.Lock.RayLock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Spin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeSpeed

/-!
# Locking the aligning frame

The main device here is a unipotent shear of the zweibein.

* With a slot path and metric one reads a 2×2 matrix E (zweibein),
  the screen components of the chart's angular columns. Its Gram
  matrix is simply the angular metric at chart center.
* If all non-spin equations are right, the remaining spin equation
  is just a condition on the skew part of (Ė + E diag b) E⁻¹.
* An upper triangular shear on E (on the right) gets this skew
  condition right; this entails solving a scalar constant-coefficient
  ODE for the amount of shear v.
* We implement the change of Gram matrix by an algebraic operation
  on the metric, then a change of shift (leaving Gram unchanged)
  to get all non-spin equations right; Gram compatibility allows
  updating the spin angle to achieve exactly the new zweibein.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Play.Lock

set_option autoImplicit false

noncomputable section
section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter SmoothBranching.Frame
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {a : ℕ}

/-! ## Rank-one updates of the metric -/

def rank (y p : V 4) : Mat 4 4 :=
  1 + Matrix.vecMulVec y p

lemma rank_zero (p : V 4) : rank 0 p = 1 := by simp [rank]

lemma rank_mul (y p z : V 4) :
    rank y p *ᵥ z = z + (p ⬝ᵥ z) • y := by
  rw [rank, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec]
  rw [op_smul_eq_smul]

lemma rank_det {y p : V 4} (h : p ⬝ᵥ y = 0) : (rank y p).det ≠ 0 := by
  have inv : rank (-y) p * rank y p = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, rank_mul, rank_mul, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, h, smul_zero, add_zero, smul_neg,
      add_neg_cancel_right]
  exact right_ne_zero_of_mul (by rw [← Matrix.det_mul, inv, Matrix.det_one]; exact one_ne_zero)

lemma sliced_rank {G : Mat 4 4} (hG : Sliced G) {y p : V 4} (hy : y 0 = 0)
    (h : p ⬝ᵥ y = 0) : Sliced (pull G (rank y p)) := by
  apply hG.pull_of_zero
  · exact rank_det h
  · intro z hz
    rw [rank_mul, Pi.add_apply, Pi.smul_apply, hz, hy, smul_zero, add_zero]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {z : X}

lemma cd_rank {y p : X → V 4}
    (hy : ContDiffAt ℝ ∞ y z) (hp : ContDiffAt ℝ ∞ p z) :
    ContDiffAt ℝ ∞ (fun z => rank (y z) (p z)) z :=
  contDiffAt_const.add (contDiffAt_matrix.mpr fun i j =>
    (contDiffAt_pi.mp hy i).mul (contDiffAt_pi.mp hp j))

/-! ### Shear -/

open Frame.Slot renaming legs → Y

def cov (s : Slot a) : V 4 :=
  tx 0 ((s.DX 0)⁻¹ (Fin.succ 1))

def shear (s : Slot a) (v : ℝ) : Mat 4 4 :=
  rank (v • Y s 0) (cov s)

lemma cov_Y {s : Slot a} (hs : s.OK) (i : Fin 2) :
    cov s ⬝ᵥ Y s i = if i = 1 then 1 else 0 := by
  simp only [cov, Y, dotProduct, Fin.sum_univ_succ, tx_zero, tx_succ, mul_zero, zero_add]
  change ((s.DX 0)⁻¹ * (s.DX 0)) _ _ = _
  simp only [Matrix.nonsing_inv_mul _ (hs.unit_DX _), Matrix.one_apply, Fin.succ_inj, eq_comm]

lemma sliced_shear {G : Mat 4 4} (hG : Sliced G) {s : Slot a} (hs : s.OK) (v : ℝ) :
    Sliced (pull G (shear s v)) := by
  apply sliced_rank hG
  · rw [Pi.smul_apply, Y, tx_zero, smul_zero]
  · rw [dotProduct_smul, cov_Y hs, ite_eq_right (by decide), smul_zero]

lemma cd_shear {s : X → Slot a} {v : X → ℝ}
    (hs : ContDiffAt ℝ ∞ s z) (ho : (s z).OK) (hv : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (fun z => shear (s z) (v z)) z := by
  have h := Slot.cd_DX hs (contDiffAt_const (c := 0))
  refine cd_rank (hv.smul (contDiffAt_const.tx ?_)) (contDiffAt_const.tx ?_)
  · exact contDiffAt_pi.mpr fun i => contDiffAt_matrix.mp h i _
  · exact contDiffAt_pi.mpr (contDiffAt_matrix.mp (h.matrix_inv (ho.unit_DX 0).ne_zero) _)

lemma shear_zero (s : Slot a) : shear s 0 = 1 := by rw [shear, zero_smul, rank_zero]

/-! ### Shift -/

def boost (b : V 3) : Mat 4 4 :=
  rank (tx 0 (-b)) (Pi.single 0 1)

lemma cd_boost {b : X → V 3} (hb : ContDiffAt ℝ ∞ b z) :
    ContDiffAt ℝ ∞ (fun z => boost (b z)) z :=
  cd_rank (contDiffAt_const.tx hb.neg) contDiffAt_const

lemma sliced_boost {G : Mat 4 4} (hG : Sliced G) (b : V 3) :
    Sliced (pull G (boost b)) := by
  exact sliced_rank hG rfl (by rw [single_dotProduct, tx_zero, mul_zero])

lemma boost_zero : boost 0 = 1 := by rw [boost, neg_zero, tx_zero_zero, rank_zero]

lemma boost_Y (s : Slot a) (b : V 3) (i : Fin 2) :
    boost b *ᵥ Y s i = Y s i := by
  rw [boost, rank_mul, single_dotProduct, Y, tx_zero, mul_zero, zero_smul, add_zero]

/-! ## Probe field with frozen shear -/

def pulled (A : Mat 4 4) : Mat 4 4 →L[ℝ] Mat 4 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun G => pull G A
      map_add' := fun _ _ => add_pull ..
      map_smul' := fun _ _ => smul_pull .. }

def take (A : Mat 4 4) (T : Tape a) : Tape a :=
  (fun i => pull (T.1 i) A, pull T.2 A)

lemma cd_take {A : X → Mat 4 4} {T : X → Tape a}
    (hA : ContDiffAt ℝ ∞ A z) (hT : ContDiffAt ℝ ∞ T z) :
    ContDiffAt ℝ ∞ (fun z => take (A z) (T z)) z :=
  (contDiffAt_pi.mpr fun i => (contDiffAt_pi.mp hT.fst i).pull hA).prodMk (hT.snd.pull hA)

lemma take_one (T : Tape a) : take 1 T = T := by
  unfold take
  simp only [pull_one]

lemma fake_take (A : Mat 4 4) (T : Tape a) (x : V 4) :
    fake (take A T) x = pull (fake T x) A := by
  change _ = pulled A _
  simp only [fake, take, Taylor.unpack, map_add, map_sum, map_smul]
  rfl

lemma tape_pull (ha : 2 ≤ a) {g : Bichar.Met} {x : V 4}
    (hg : ContDiffAt ℝ a g x) (A : Mat 4 4) :
    tape a (fun z => pull (g z) A) x = take A (tape a g x) := by
  have hc : ContDiffAt ℝ a (fun y => g (x + tx 0 y)) 0 := by
    refine ContDiffAt.comp (f := fun y => x + tx 0 y) _ ?_
      (contDiffAt_const.add (contDiffAt_const.tx contDiffAt_id))
    simpa using hg
  apply Prod.ext
  · funext s
    exact Taylor.coeff_clm (pulled A)
      (hc.of_le (by exact_mod_cast Taylor.mem_through.mp s.prop))
  · exact pd_clm_comp (pulled A)
      (hg.differentiableAt (by exact_mod_cast show a ≠ 0 by omega))

/-! ## Construct edit: non-spin -/

def mat (p : Stamp a) : Mat 4 4 := fake p.1 0

abbrev slot (p : Stamp a) : Slot a := p.2.2.1

abbrev rates (p : Stamp a) : Rates := p.2.2.2

def arm (p : Stamp a) (v : ℝ) : Mat 4 4 :=
  shear (slot p) v

def probe (p : Stamp a) (v : ℝ) : Slot a :=
  factory (take (arm p v) p.1, rates p, slot p)

def correction (σ : Signal a) : Slot a :=
  σ.2.1 + probe σ.1 0 - probe σ.1 σ.2.2

/-- Frozen shear followed by a spatially varying shift. -/
def tilt (σ : Signal a) (x : V 3) : Mat 4 4 :=
  arm σ.1 σ.2.2 * boost ((correction σ).X ((slot σ.1).inv x))

lemma sliced_tilt {σ : Signal a} (hp : σ.1.OK) {G : Mat 4 4} (hG : Sliced G) (x : V 3) :
    Sliced (pull G (tilt σ x)) := by
  rw [tilt, pull_mul]
  exact sliced_boost (sliced_shear hG hp.2 _) _

lemma tilt_zero (p : Stamp a) (x : V 3) : tilt (p, 0, 0) x = 1 := by
  unfold tilt correction arm
  simp only [shear_zero, Matrix.one_mul, zero_add, sub_self]
  rw [(Slot.lin_X _).map_zero, boost_zero]

section Tilt

variable {p : X → Stamp a}

lemma cd_mat (hp : ContDiffAt ℝ ∞ p z) : ContDiffAt ℝ ∞ (fun z => mat (p z)) z :=
  (Taylor.contDiff_uncurry_unpack.contDiffAt.comp _
    (hp.fst.fst.prodMk contDiffAt_const)).add ((contDiffAt_const (c := (0 : ℝ))).smul hp.fst.snd)

variable [InstantAPI]

lemma cd_probe (ha : 2 ≤ a) (hp : ContDiffAt ℝ ∞ p z) (ho : (p z).OK) {v : X → ℝ}
    (hv : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (fun z => probe (p z) (v z)) z := by
  have hs := hp.snd.snd.fst
  refine ContDiffAt.comp _ (cd_factory ha ?_ _ ho.2)
    ((cd_take (cd_shear hs ho.2 hv) hp.fst).prodMk (hp.snd.snd.snd.prodMk hs))
  rw [tapeOK, fake_take]
  exact sliced_shear ho.1 ho.2 _

lemma cd_tilt (ha : 2 ≤ a) {σ : X → Signal a} {x : X → V 3}
    (h : ContDiffAt ℝ ∞ σ z) (ho : (σ z).1.OK)
    (hx : ContDiffAt ℝ ∞ x z) :
    ContDiffAt ℝ ∞ (fun z => tilt (σ z) (x z)) z := by
  have hs := h.fst.snd.snd.fst
  refine (cd_shear hs ho.2 h.snd.snd).matrix_mul
    (cd_boost (Slot.cd_X ?_ (Slot.cd_inv hs hx ho.2)))
  exact (h.snd.fst.add (cd_probe ha h.fst ho contDiffAt_const)).sub
    (cd_probe ha h.fst ho h.snd.snd)

end Tilt

/-! ## Non-spin equations -/

lemma ham_boost {G : Mat 4 4} (hG : Sliced G) (b : V 3) (p : V 3) :
    Bichar.ham (pull G (boost b)) p = Bichar.ham G p + p ⬝ᵥ b := by
  have hd : (boost b).det ≠ 0 := rank_det (by rw [single_dotProduct, tx_zero, mul_zero])
  have hb : (boost b)ᵀ = rank (Pi.single 0 1) (tx 0 (-b)) := by
    simp [boost, rank]
  have e : (boost b)ᵀ *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
    rw [hb, rank_mul, dotProduct_single, tx_zero, zero_mul, zero_smul, add_zero]
  have ep : (boost b)ᵀ *ᵥ tx (p ⬝ᵥ b) p = tx 0 p := by
    have q : tx 0 (-b) ⬝ᵥ tx (p ⬝ᵥ b) p = -(p ⬝ᵥ b) := by
      rw [dotProduct_comm, dotProduct, Fin.sum_univ_succ, tx_zero, tx_zero, mul_zero,
        zero_add]
      exact dotProduct_neg ..
    rw [hb, rank_mul, q]
    funext i
    cases i using Fin.cases <;> simp
  have h := minSpeed_pull hd G (Pi.single 0 1) (tx (p ⬝ᵥ b) p)
  rw [e, ep, hG.minSpeed_tx, add_comm] at h
  exact h

variable {s : ℝ → Slot a} {g : Bichar.Met} {t : ℝ}

def frozen (g : Bichar.Met) (s : Slot a) (v : ℝ) : Bichar.Met :=
  fun z => pull (g z) (shear s v)

lemma good_frozen {u : Slot a} (hg : Good g t u) (v : ℝ) :
    Good (frozen g u v) t u :=
  ⟨hg.ok, ⟨hg.reg.cd.pull contDiffAt_const,
    hg.reg.sliced_near.mono fun _ hy => sliced_shear hy hg.ok _⟩,
    hg.cd.pull contDiffAt_const⟩

section

variable [InstantAPI]

lemma probe_eq (ha : 2 ≤ a) (hg : Good g t (s t)) (r : Rates) (v : ℝ) :
    probe (stamp g r s t) v = field (frozen g (s t) v) r t (s t) := by
  have he := good_frozen hg v
  have hk : (a : ℕ∞ω) ≤ (a + 2 : ℕ) := by exact_mod_cast Nat.le_add_right a 2
  rw [← factory_tape ha hg.ok he.reg.sliced_near.self_of_nhds (he.cd.of_le hk)]
  unfold frozen
  rw [tape_pull ha (hg.cd.of_le hk)]
  rfl

omit [InstantAPI] in
lemma frozen_zero (g : Bichar.Met) (u : Slot a) : frozen g u 0 = g := by
  funext z; rw [frozen, shear_zero, pull_one]

lemma field_X (ha : 2 ≤ a) {g' : Bichar.Met}
    (hg : Good g t (s t)) (hg' : Good g' t (s t)) {r : Rates} {v : ℝ → ℝ}
    (hm : ∀ᶠ z in 𝓝 ((s t).pt t),
      g' z = pull (g z) (tilt (signal g r s v (z 0)) (sp z))) :
    (field g' r t (s t)).X = (deriv s t).X := by
  let σ := signal g r s v t
  let h := frozen g (s t) (v t)
  have hh : Good h t (s t) := good_frozen hg _
  have e : field h r t (s t) + correction σ = deriv s t := by
    simp only [correction, σ, signal, defect, probe_eq ha hg, frozen_zero, sub_add_cancel]
    exact add_sub_cancel _ _
  rw [← e]
  refine field_ham_shift ha hh hg' ?_ _
  have hc : Tendsto (fun x => tx t ((s t).X x)) (𝓝 0) (𝓝 ((s t).pt t)) :=
    ((contDiffAt_const.tx (Slot.contDiff_X (k := ∞) (s t)).contDiffAt).continuousAt)
  filter_upwards [hc.eventually hm, hc.eventually hh.reg.sliced_near] with x hm' hsl
  intro p hp
  rw [hm', tx_zero, sp_tx, tilt, pull_mul]
  change Bichar.ham (pull (h _) (boost ((correction σ).X ((s t).inv _)))) _ = _
  rw [hg.ok.inv_X, ham_boost hsl]

end

/-! ## Unipotent shear in two dimensions -/

open Spin (skew)

def N : Mat 2 2 := Matrix.single 0 1 1

def rho (v : ℝ) : Mat 2 2 := 1 + v • N

def factor (A : Mat 2 2) : ℝ := skew (A * N * A⁻¹)

lemma rho_zero : rho 0 = 1 := by rw [rho, zero_smul, add_zero]

lemma rho_det (v : ℝ) : (rho v).det = 1 := by
  simp [Matrix.det_fin_two, rho, N]

lemma N_rho (v : ℝ) : N * rho v = N := by
  simp [rho, mul_add, N, Matrix.single_mul_single_of_ne]

lemma factor_ne {A : Mat 2 2} (h : 0 < A.det) : factor A ≠ 0 := by
  -- explicit det*factor
  have e : factor A = -((A 0 0)^2 + (A 1 0)^2) * A.det⁻¹ / 2 := by
    simp [factor, skew, N, Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
    ring
  rw [e]
  refine div_ne_zero (mul_ne_zero (neg_ne_zero.mpr ?_) (inv_ne_zero h.ne')) two_ne_zero
  intro g
  obtain ⟨u,w⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp g
  rw [Matrix.det_fin_two, sq_eq_zero_iff.mp u, sq_eq_zero_iff.mp w, zero_mul,
    mul_zero, sub_self] at h
  exact lt_irrefl _ h

def omega (r : Rates) (A D : Mat 2 2) : ℝ :=
  skew ((D + A * Matrix.diagonal r.b) * A⁻¹)

lemma skew_add (A B : Mat 2 2) : skew (A + B) = skew A + skew B := by
  simp only [skew, Matrix.add_apply]; ring

lemma skew_smul (x : ℝ) (A : Mat 2 2) : skew (x • A) = x * skew A := by
  simp only [skew, Matrix.smul_apply, smul_eq_mul]; ring

lemma comm (r : Rates) :
    N * Matrix.diagonal r.b = Matrix.diagonal r.b * N + gap r • N := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.add_apply, Matrix.diagonal_mul, Matrix.smul_apply,
    smul_eq_mul, gap, N, Matrix.single_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    ring
  · simp

lemma omega_shear (r : Rates) (A D : Mat 2 2) (v w : ℝ) :
    omega r (A * rho v) (D * rho v + A * (w • N)) =
      omega r A D + (w + gap r * v) * factor A := by
  let B := Matrix.diagonal r.b
  have hc : rho v * B = B * rho v + (gap r * v) • N := by
    rw [rho, add_mul, mul_add, mul_smul_comm, smul_mul_assoc, comm,
      smul_add, smul_smul, one_mul, mul_one, add_assoc, mul_comm (gap r)]
  have e : D * rho v + A * (w • N) + A * rho v * B =
      (D + A * B + (w + gap r * v) • (A * N)) * rho v := by
    rw [mul_assoc, hc, mul_add, mul_smul_comm, mul_smul_comm]
    rw [add_mul, add_mul, mul_assoc, smul_mul_assoc, mul_assoc, N_rho, add_smul]
    exact add_add_add_comm ..
  rw [omega, e, Matrix.mul_inv_rev, ← mul_assoc _ (rho v)⁻¹,
    Matrix.mul_nonsing_inv_cancel_right _ _ (by rw [rho_det]; exact isUnit_one),
    add_mul, smul_mul_assoc, skew_add, skew_smul]
  rfl

lemma tilt_Y {σ : Signal a} (hp : σ.1.OK) (x : V 3) (i : Fin 2) :
    tilt σ x *ᵥ Y (slot σ.1) i =
      ∑ j, rho σ.2.2 j i • Y (slot σ.1) j := by
  rw [tilt, ← Matrix.mulVec_mulVec, boost_Y, arm, shear, rank_mul, cov_Y hp.2]
  fin_cases i <;> simp [rho, N, Fin.sum_univ_two, add_comm]

def gram (s : Slot a) (G : Mat 4 4) : Mat 2 2 :=
  Matrix.of fun i j => bil G (Y s i) (Y s j)

lemma gram_tilt {σ : Signal a} (hp : σ.1.OK) (G : Mat 4 4) (x : V 3) :
    gram (slot σ.1) (pull G (tilt σ x)) =
      pull (gram (slot σ.1) G) (rho σ.2.2) := by
  ext i j
  rw [gram, Matrix.of_apply, bil_pull, tilt_Y hp, tilt_Y hp, bil_sum_right,
    pull, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bil_smul_right, bil_sum_left, Matrix.mul_apply, mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => bil_smul_left ..

/-! ## Screen formulas -/

open Frame.Slot renaming zweibein → E

lemma cd_E {s : Slot a} (hs : s.OK) {G : Mat 4 4} (hG : Sliced G) :
    ContDiffAt ℝ ∞ (Function.uncurry E) (s, G) := Slot.cd_zweibein hs hG

lemma gram_E {s : Slot a} (hs : s.OK) {G : Mat 4 4} (hG : Sliced G) :
    (E s G)ᵀ * E s G = gram s G := by
  ext i j
  exact hs.gram_zweibein hG i j

lemma E_reset {s : Slot a} (hs : s.OK) {G : Mat 4 4} (hG : Sliced G)
    {A : Mat 2 2} (d : 0 < A.det) (h : Aᵀ * A = gram s G) :
    E (s.addSpin (s.offset G A)) G = A :=
  hs.zweibein_reset hG d (by rw [h, gram_E hs hG])

def path (s : ℝ → Slot a) (g : Bichar.Met) (t : ℝ) : Mat 2 2 :=
  E (s t) (g ((s t).pt t))

lemma omega_path [InstantAPI] [CurvatureAPI] (ha : 2 ≤ a) (hg : Good g t (s t))
    (hs : DifferentiableAt ℝ s t)
    {r : Rates} (hx : (deriv s t).X = (field g r t (s t)).X) :
    omega r (path s g t) (deriv (path s g) t) =
      r.ω + ((field g r t (s t)).spin - (deriv s t).spin) := by
  have d := hs.hasDerivAt
  have h := kinematic ha hg d hx
  change _ = r.ω + (turnVel g ((s t).pt t) (s t).slope - r.ω - _)
  rw [← add_sub_assoc, add_sub_cancel]
  exact h.skew_zweibein hg.ok hg.reg d

/-! ## Force for the auxiliary scalar -/

def source (p : Stamp a) : Mat 2 2 := E (slot p) (mat p)

def d (p : Stamp a) (v : Slot a) (w : ℝ) : Mat 2 2 :=
  fderiv ℝ (Function.uncurry E) (slot p, mat p) (v, p.2.1 (tx w (v.X 0)))

def drive (p : Stamp a) (v : Slot a) : ℝ :=
  -skew (d p v 0 * (source p)⁻¹) / factor (source p)

lemma drive_zero (p : Stamp a) : drive p 0 = 0 := by
  rw [drive, d, (Slot.lin_X _).map_zero, tx_zero_zero, map_zero]
  rw [Prod.mk_zero_zero, map_zero, Matrix.zero_mul]
  simp [skew]

lemma det_source {p : Stamp a} (hp : p.OK) : 0 < (source p).det :=
  hp.2.det_zweibein hp.1

lemma cd_skew {A : X → Mat 2 2} (h : ContDiffAt ℝ ∞ A z) :
    ContDiffAt ℝ ∞ (fun z => skew (A z)) z :=
  ((contDiffAt_matrix.mp h _ _).sub (contDiffAt_matrix.mp h _ _)).div_const _

section

variable {p : X → Stamp a}

lemma cd_source (h : ContDiffAt ℝ ∞ p z) (ho : (p z).OK) :
    ContDiffAt ℝ ∞ (fun z => source (p z)) z :=
  (cd_E ho.2 ho.1).comp (f := fun z => (slot (p z), mat (p z))) z (h.snd.snd.fst.prodMk (cd_mat h))

lemma cd_factor (h : ContDiffAt ℝ ∞ p z) (ho : (p z).OK) :
    ContDiffAt ℝ ∞ (fun z => factor (source (p z))) z :=
  let c := cd_source h ho
  cd_skew ((c.matrix_mul contDiffAt_const).matrix_mul (c.matrix_inv (det_source ho).ne'))

lemma cd_drive (h : ContDiffAt ℝ ∞ p z) (ho : (p z).OK)
    {v : X → Slot a} (hv : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (fun z => drive (p z) (v z)) z := by
  refine (cd_skew (ContDiffAt.matrix_mul ?_
    ((cd_source h ho).matrix_inv (det_source ho).ne'))).neg.div
    (cd_factor h ho) (factor_ne (det_source ho))
  exact (((cd_E ho.2 ho.1).fderiv_right (by simp)).comp z
    (h.snd.snd.fst.prodMk (cd_mat h))).clm_apply (hv.prodMk (h.snd.fst.clm_apply
      (contDiffAt_const.tx (Slot.cd_X hv contDiffAt_const))))

end

section

variable [InstantAPI]

lemma mat_stamp (g : Bichar.Met) (r : Rates) (s : ℝ → Slot a) (t : ℝ) :
    mat (stamp g r s t) = g ((s t).pt t) := fake_tape ..

lemma source_stamp (g : Bichar.Met) (r : Rates) (s : ℝ → Slot a) (t : ℝ) :
    source (stamp g r s t) = path s g t := by
  rw [source, mat_stamp]
  rfl

lemma hasDerivAt_path (hg : Good g t (s t)) {u : Slot a} (hs : HasDerivAt s u t) (r : Rates) :
    HasDerivAt (path s g) (d (stamp g r s t) u 1) t := by
  have hd := (cd_E hg.ok hg.reg.sliced_near.self_of_nhds).differentiableAt (by simp)
  have hp : HasDerivAt (fun t => (s t).pt t) (tx 1 (u.X 0)) t :=
    (hasDerivAt_id' t).tx (lin_hasDerivAt (Slot.lin_X 0) hs)
  rw [d, mat_stamp]
  exact hd.hasFDerivAt.comp_hasDerivAt
    (f := fun t => (s t, g ((s t).pt t))) t (hs.prodMk
      ((hg.reg.cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        (f := fun t => (s t).pt t) t hp))

lemma omega_field [CurvatureAPI] (ha : 2 ≤ a) (hg : Good g t (s t)) (r : Rates) :
    omega r (path s g t) (d (stamp g r s t) (field g r t (s t)) 1) = r.ω := by
  let u := field g r t (s t)
  let b (x : ℝ) := s t + (x - t) • u
  have eb : b t = s t := by simp [b]
  have db : HasDerivAt b u t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).sub_const t).smul_const u).const_add (s t)
  have hb : Good g t (b t) := by rwa [eb]
  have dx : deriv b t = field g r t (b t) := by rw [eb, db.deriv]
  have h := omega_path ha hb db.differentiableAt (congrArg Slot.X dx)
  rwa [(hasDerivAt_path hb db r).deriv, dx, path, stamp, eb, sub_self, add_zero] at h

omit [InstantAPI] in
lemma d_rel (p : Stamp a) (u v : Slot a) :
    d p u 1 = d p (u - v) 0 + d p v 1 := by
  rw [d, d, d, ← map_add, Prod.mk_add_mk, ← map_add, ← tx_add, ← (Slot.lin_X _).map_add,
    sub_add_cancel, zero_add]

lemma omega_drive [CurvatureAPI] (ha : 2 ≤ a) (hg : Good g t (s t)) (r : Rates)
    (hs : DifferentiableAt ℝ s t) :
    omega r (path s g t) (deriv (path s g) t) =
      r.ω - drive (stamp g r s t) (defect g r s t) * factor (source (stamp g r s t)) := by
  rw [drive, div_mul_cancel₀ _ (factor_ne (det_source (stamp_ok hg r))), source_stamp,
    (hasDerivAt_path hg hs.hasDerivAt r).deriv, d_rel _ _ (field g r t (s t)), omega,
    add_assoc, add_mul, skew_add, sub_neg_eq_add, ← omega, omega_field ha hg, defect, add_comm]

end

/-! ## Edit of spin angle -/

def target (σ : Signal a) : Mat 2 2 := source σ.1 * rho σ.2.2

def center (σ : Signal a) : Mat 4 4 :=
  pull (mat σ.1) (tilt σ ((slot σ.1).X 0))

def angle (σ : Signal a) : ℝ :=
  Slot.offset (slot σ.1) (center σ) (target σ) -
    Slot.offset (slot σ.1) (mat σ.1) (source σ.1)

def safe : Set (Signal a) :=
  {σ | ContDiffAt ℝ ∞ (fun p => Slot.offset p.1 p.2.1 p.2.2)
    (slot σ.1, center σ, target σ)}

lemma target_zero (p : Stamp a) : target (p, 0, 0) = source p := by
  simp only [target, rho_zero, Matrix.mul_one]

lemma center_zero (p : Stamp a) : center (p, 0, 0) = mat p := by
  rw [center, tilt_zero, pull_one]

lemma angle_zero (p : Stamp a) : angle (p, 0, 0) = 0 := by
  rw [angle, center_zero, target_zero, sub_self]

lemma edit_E {σ : Signal a} (hp : σ.1.OK) :
    E ((slot σ.1).addSpin (angle σ)) (center σ) = target σ := by
  have hg : Sliced (mat σ.1) := hp.1
  rw [angle, source, hp.2.offset_self hg, sub_zero]
  apply E_reset hp.2 (sliced_tilt hp hg _)
  · rw [target, Matrix.det_mul, rho_det, mul_one]
    exact det_source hp
  · rw [target, Matrix.transpose_mul, gram_tilt hp, source,
      ← gram_E hp.2 hg, pull, mul_assoc, mul_assoc, mul_assoc]

section Angle

variable [InstantAPI]

lemma cd_args (ha : 2 ≤ a) {σ : Signal a} (hp : σ.1.OK) :
    ContDiffAt ℝ ∞ (fun σ => (slot σ.1, center σ, target σ)) σ := by
  refine contDiffAt_id.fst.snd.snd.fst.prodMk (ContDiffAt.prodMk ?_ ?_)
  · exact (cd_mat contDiffAt_id.fst).pull (cd_tilt ha contDiffAt_id hp
      (Slot.cd_X contDiffAt_id.fst.snd.snd.fst contDiffAt_const))
  · exact (cd_source contDiffAt_id.fst hp).matrix_mul
      (contDiffAt_const.add (contDiffAt_id.snd.snd.smul contDiffAt_const))

lemma safe_mem (ha : 2 ≤ a) {p : Stamp a} (hp : p.OK) : safe ∈ 𝓝 (p, 0, 0) := by
  refine (cd_args ha (σ := (p, 0, 0)) hp).continuousAt.eventually ?_
  simp only [center_zero, target_zero]
  exact ((Slot.cd_offset (m := ω) hp.2 hp.1).eventually (by decide)).mono fun _ h => h.of_le le_top

lemma cd_angle (ha : 2 ≤ a) {σ : Signal a} (hp : σ.1.OK) (hs : σ ∈ safe) :
    ContDiffAt ℝ ∞ angle σ := by
  simp only [safe, mem_ofPred_eq] at hs
  refine (hs.comp (f := fun σ : Signal a => (slot σ.1, center σ, target σ)) σ
    (cd_args ha hp)).sub ?_
  exact (Slot.cd_offset (m := ∞) hp.2 hp.1).comp
    (f := fun σ : Signal a => (slot σ.1, mat σ.1, source σ.1)) σ
    (contDiffAt_id.fst.snd.snd.fst.prodMk
      ((cd_mat contDiffAt_id.fst).prodMk (cd_source contDiffAt_id.fst hp)))

end Angle

/-! ## Exact identity -/

lemma path_edited [InstantAPI] {r : Rates} {v : ℝ → ℝ} {s' : ℝ → Slot a} {g' : Bichar.Met}
    (hg : Good g t (s t))
    (he : s' t = (s t).addSpin (angle (signal g r s v t)))
    (hm : g' ((s t).pt t) = pull (g ((s t).pt t))
      (tilt (signal g r s v ((s t).pt t 0)) (sp ((s t).pt t)))) :
    path s' g' t = path s g t * rho (v t) := by
  have hc : center (signal g r s v t) = g' ((s t).pt t) := by
    rw [hm, Slot.pt, tx_zero, sp_tx, center]
    congr 1
    exact mat_stamp ..
  rw [path, he, Slot.addSpin_pt, ← hc]
  refine (edit_E (σ := signal g r s v t) (stamp_ok hg r)).trans ?_
  simp only [target, signal, source_stamp]

lemma edited_deriv_X {s' : ℝ → Slot a} (hs : DifferentiableAt ℝ s t)
    (hs' : DifferentiableAt ℝ s' t)
    {α : ℝ → ℝ} (he : ∀ᶠ u in 𝓝 t, s' u = (s u).addSpin (α u)) :
    (deriv s' t).X = (deriv s t).X := by
  funext x
  refine (lin_hasDerivAt (Slot.lin_X x) hs'.hasDerivAt).unique
    ((lin_hasDerivAt (Slot.lin_X x) hs.hasDerivAt).congr_of_eventuallyEq ?_)
  filter_upwards [he] with u hu
  rw [hu, Slot.addSpin_X]

def weight (p : Stamp a) := -factor (source p)

lemma identity [InstantAPI] [CurvatureAPI] (ha : 2 ≤ a)
    {g' : Bichar.Met} {r : Rates} {s' : ℝ → Slot a} {v : ℝ → ℝ}
    (hg : ∀ᶠ u in 𝓝 t, Good g u (s u))
    (hg' : Good g' t (s' t))
    (hs : DifferentiableAt ℝ s t)
    (hs' : DifferentiableAt ℝ s' t)
    (hv : DifferentiableAt ℝ v t)
    (he : ∀ᶠ u in 𝓝 t, s' u = (s u).addSpin (angle (signal g r s v u)))
    (hm : ∀ᶠ z in 𝓝 ((s t).pt t),
      g' z = pull (g z) (tilt (signal g r s v (z 0)) (sp z))) :
    deriv s' t = (field g' r t (s' t)).addSpin (weight (stamp g r s t) *
      (deriv v t + gap r * v t - drive (stamp g r s t) (defect g r s t))) := by
  have h := hg.self_of_nhds
  have hx : (deriv s' t).X = (field g' r t (s' t)).X := by
    have ep : (s t).pt t = (s' t).pt t := by rw [he.self_of_nhds, Slot.addSpin_pt]
    have hk : Good g' t (s t) := ⟨h.ok, ep.symm ▸ hg'.reg, ep.symm ▸ hg'.cd⟩
    rw [edited_deriv_X hs hs' he, he.self_of_nhds, field_addSpin, field_X ha h hk hm]
  refine Slot.ext_X (by rw [hx, Slot.addSpin_X]) ?_
  have hpath : path s' g' =ᶠ[𝓝 t] fun u => path s g u * rho (v u) := by
    have hc : Tendsto (fun u => (s u).pt u) (𝓝 t) (𝓝 ((s t).pt t)) :=
      continuousAt_id.tx (lin_hasDerivAt (Slot.lin_X 0) hs.hasDerivAt).continuousAt
    filter_upwards [hg, he, hc.eventually hm] with u h₁ h₂ h₃
    exact path_edited h₁ h₂ h₃
  have hr : HasDerivAt (fun u => rho (v u)) (deriv v t • N) t :=
    (hv.hasDerivAt.smul_const _).const_add _
  have dp := (hasDerivAt_path h hs.hasDerivAt r).differentiableAt.hasDerivAt.matrix_mul hr
  have e := omega_path ha hg' hs' hx
  rw [hpath.deriv_eq, dp.deriv, hpath.self_of_nhds, omega_shear, omega_drive ha h _ hs,
    source_stamp] at e
  rw [Slot.addSpin_spin, weight, source_stamp]
  linear_combination e

def projector (a : ℕ) : Reader a where
  drive p := drive p.1 p.2
  angle := angle
  tilt p := tilt p.1 p.2
  safe := safe
  weight := weight

lemma projector_good [InstantAPI] [CurvatureAPI] (ha : 2 ≤ a) : (projector a).Good where
  drive_zero := drive_zero
  angle_zero := angle_zero
  tilt_zero := tilt_zero
  safe_mem := safe_mem ha
  drive_cd {p} hp d := cd_drive (z := (p, d)) contDiffAt_id.fst hp contDiffAt_id.snd
  angle_cd hp hs := cd_angle ha hp hs
  tilt_cd {σ} hp _ x := cd_tilt (z := (σ, x)) ha contDiffAt_id.fst hp contDiffAt_id.snd
  weight_cd hp := (cd_factor contDiffAt_id hp).neg
  sliced_tilt {_} hp _ {_} h := sliced_tilt hp h
  locks hg hg' hs hs' hv _ := identity ha hg hg' hs hs' hv

public theorem provide [InstantAPI] [CurvatureAPI] : API where
  good ha := Classical.epsilon_spec ⟨_, projector_good ha⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Play.Lock.provide

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Play.Lock
