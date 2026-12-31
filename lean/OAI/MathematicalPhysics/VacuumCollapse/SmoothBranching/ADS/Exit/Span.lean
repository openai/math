module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# The gauge estimate from good components

Part of the exit extraction. For a metric close to Minkowski in the
panel jets at a point, we treat the conversion to the extra-decaying
gauge and the radiation signal.

In the near-cone regime there is one Cartesian derivative (the
retarded derivative) that needn't pay the inverse slab size. We
suppose the good-good components of this derivative admit the
correct approximation.

The estimate works through jets; in this file the jets are all in
the panel variables or all at the isotropic scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Span

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

section

open _root_.Filter Ultra Panel Past
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-- Restriction to the good frame. -/
@[expose] public def boost (p : V 4) (h : Mat 4 4) : Mat 3 3 :=
  Matrix.of fun i j => bil h (roll p i) (roll p j)

/-- Restriction of the retarded derivative to the good frame. -/
@[expose] public def flux (g : Rep) (p : V 4) : Mat 3 3 :=
  boost p (pd 0 g p)

/-! ### Frame identities -/

open _root_.Matrix

def block (h : Mat 4 4) : Mat 3 3 := h.submatrix Fin.succ Fin.succ

def mixed (h : Mat 4 4) : V 3 := fun i => h i.succ 0

def ds (p : V 4) : V 4 := tx 1 (-angle p)

abbrev Der := Fin 4 → Mat 4 4

def tensor (a : V 4) (h : Mat 4 4) : Der :=
  fun i => a i • h

/-- Gauge contraction (first argument is the inverse metric). -/
def contraction (a : Mat 4 4) (d : Der) : V 4 :=
  fun i => ∑ j, ∑ k, a j k * (d j k i - d i j k / 2)

lemma contraction_eta (d : Der) (i) :
    contraction (eta 4) d i =
      -(d 0 0 i - d i 0 0 / 2) +
        ∑ j : Fin 3, (d j.succ j.succ i - d i j.succ j.succ / 2) := by
  simp only [contraction, eta_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_succ]
  simp

section

variable {h : Mat 4 4} {p : V 4}

lemma boost_symm (hS : h.IsSymm) : (boost p h).IsSymm := by
  ext i j
  exact bil_comm hS _ _

lemma boost_block (p) (hS : h.IsSymm) :
    boost p h = block h + vecMulVec (mixed h) (angle p) +
      vecMulVec (angle p) (mixed h) + h 0 0 • vecMulVec (angle p) (angle p) := by
  ext i j
  simp only [boost, of_apply, roll_eq, bil_add_left, bil_add_right, bil_smul_left,
    bil_smul_right, bil_single, block, Matrix.add_apply, submatrix_apply, vecMulVec_apply, mixed,
    Matrix.smul_apply, smul_eq_mul]
  rw [hS.apply j.succ 0]
  ring

lemma unit (hs : sp p ≠ 0) : angle p ⬝ᵥ angle p = 1 :=
  rad_eq_one.mp (rad_dir hs)

lemma dyad_mulVec (x y z : V 3) :
    vecMulVec x y *ᵥ z = (y ⬝ᵥ z) • x := by
  rw [vecMulVec_mulVec]
  ext i
  exact mul_comm _ _

lemma boost_trace (hs : sp p ≠ 0) (hS : h.IsSymm) :
    (boost p h).trace = (block h).trace + 2 * (angle p ⬝ᵥ mixed h) + h 0 0 := by
  rw [boost_block _ hS, trace_add, trace_add, trace_add, trace_vecMulVec,
    trace_vecMulVec, trace_smul, trace_vecMulVec, unit hs, smul_eq_mul,
    mul_one, dotProduct_comm (mixed h)]
  ring

lemma boost_radial (hs : sp p ≠ 0) (hS : h.IsSymm) :
    boost p h *ᵥ angle p =
      block h *ᵥ angle p + mixed h + (angle p ⬝ᵥ mixed h) • angle p + h 0 0 • angle p := by
  rw [boost_block _ hS, add_mulVec, add_mulVec, add_mulVec, smul_mulVec,
    dyad_mulVec, dyad_mulVec, dyad_mulVec, unit hs,
    one_smul, one_smul, dotProduct_comm (mixed h)]

lemma contraction_tensor (p : V 4) (h : Mat 4 4) (i : Fin 4) :
    contraction (eta 4) (tensor (ds p) h) i =
      - h 0 i - (angle p ⬝ᵥ fun j : Fin 3 => h j.succ i) +
      ds p i * (h 0 0 - (block h).trace) / 2 := by
  have t : (block h).trace = ∑ j : Fin 3, h j.succ j.succ := rfl
  simp only [contraction_eta, tensor, Matrix.smul_apply, smul_eq_mul, ds, tx_zero,
    tx_succ, Pi.neg_apply, one_mul, t, Finset.sum_sub_distrib, neg_mul,
    Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum, dotProduct]
  ring

lemma contraction_flux (hs : sp p ≠ 0) (hS : h.IsSymm) :
    contraction (eta 4) (tensor (ds p) h) =
      tx (- (boost p h).trace / 2)
        (- (boost p h *ᵥ angle p) + ((boost p h).trace / 2) • angle p) := by
  rw [boost_trace hs hS, boost_radial hs hS]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [tx_zero, contraction_tensor, ds, tx_zero]
    change - h 0 0 - (angle p ⬝ᵥ mixed h) + _ = _
    ring
  · have hw : (angle p ⬝ᵥ fun k : Fin 3 => h k.succ j.succ) =
        (block h *ᵥ angle p) j := by
      rw [dotProduct_comm]
      exact congrArg (· ⬝ᵥ angle p) (funext fun _ => hS.apply _ _)
    rw [tx_succ, contraction_tensor, ds, tx_succ, hw, hS.apply j.succ 0]
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, mixed, smul_eq_mul]
    ring

/-- Correction removed in projecting to the screen. -/
def correction (w v : V 3) : Mat 3 3 :=
  vecMulVec v w + vecMulVec w v * scrProj w

lemma screen_boost (hs : sp p ≠ 0) (hS : h.IsSymm) :
    scrProj (angle p) * boost p h * scrProj (angle p) =
      scrProj (angle p) * block h * scrProj (angle p) := by
  have kl : scrProj (angle p) *ᵥ angle p = 0 := by
    rw [scrProj, sub_mulVec, one_mulVec, dyad_mulVec, unit hs, one_smul, sub_self]
  have t : (scrProj (angle p))ᵀ = scrProj (angle p) := by
    rw [scrProj, transpose_sub, transpose_one, transpose_vecMulVec]
  have kr : angle p ᵥ* scrProj (angle p) = 0 := by rwa [← t, vecMul_transpose]
  rw [boost_block _ hS, mul_add, Matrix.mul_smul, mul_vecMulVec _ (angle p) (angle p),
    kl, zero_vecMulVec, smul_zero, add_zero, mul_add,
    mul_vecMulVec, kl, zero_vecMulVec, add_zero, mul_add, add_mul,
    mul_assoc _ (vecMulVec (mixed h) _), vecMulVec_mul, kr, vecMulVec_zero, mul_zero, add_zero]

lemma screen_sub {M : Mat 3 3} (hS : M.IsSymm) (w : V 3) :
    scrProj w * M * scrProj w = M - correction w (M *ᵥ w) := by
  have h : scrProj w * M = M - vecMulVec w (M *ᵥ w) := by
    rw [scrProj, sub_mul, one_mul, vecMulVec_mul, ← mulVec_transpose, hS.eq]
  rw [h, sub_mul, correction, ← sub_sub]
  congr 1
  rw [scrProj, mul_sub, mul_one, mul_vecMulVec]

lemma scrTF_flux (hs : sp p ≠ 0) (hS : h.IsSymm) :
    scrTF (angle p) h - boost p h =
      let C := correction (angle p) (boost p h *ᵥ angle p)
      (-C) - (((boost p h).trace - C.trace) / 2) • scrProj (angle p) := by
  have t :
      scrProj (angle p) * h.submatrix Fin.succ Fin.succ * scrProj (angle p) =
        boost p h - correction (angle p) (boost p h *ᵥ angle p) :=
    (screen_boost hs hS).symm.trans (screen_sub (boost_symm hS) _)
  simp only [scrTF, t, trace_sub]
  abel

end

def dyadB : V 3 →ₗ[ℝ] V 3 →ₗ[ℝ] Mat 3 3 :=
  LinearMap.mk₂ ℝ vecMulVec add_vecMulVec smul_vecMulVec vecMulVec_add vecMulVec_smul

def tensorB : V 4 →ₗ[ℝ] Mat 4 4 →ₗ[ℝ] Der :=
  LinearMap.mk₂ ℝ tensor
    (fun _ _ _ => funext fun _ => add_smul ..)
    (fun _ _ _ => funext fun _ => mul_smul ..)
    (fun _ _ _ => funext fun _ => smul_add ..)
    (fun _ _ _ => funext fun _ => smul_comm ..)

def contractB : Mat 4 4 →ₗ[ℝ] Der →ₗ[ℝ] V 4 := by
  refine LinearMap.mk₂ ℝ contraction ?_ ?_ ?_ ?_
  · intro x y d
    funext i
    simp only [contraction, Matrix.add_apply, add_mul, Finset.sum_add_distrib, Pi.add_apply]
  · intro c x d
    funext i
    simp only [contraction, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
      Finset.mul_sum]
  · intro x d e
    funext i
    simp only [contraction, Pi.add_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · intro c x d
    funext i
    simp only [contraction, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-! ### Fixed linear and bilinear operations on jets -/

section

variable {b : Budget} {n : ℕ} {A B C : Hy ℝ} {x : Hy (V 4)}
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

public theorem jet_bilin [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L : E →ₗ[ℝ] F →ₗ[ℝ] G) {f : Hy (V 4 → E)} {g : Hy (V 4 → F)}
    (hf : JetAt b n A f x) (hg : JetAt b n B g x) (h : A * B ≲[b] C) :
    JetAt b n C (fun y => L (f y) (g y)) x :=
  (hf.bilinear (LinearMap.toContinuousLinearMap.toLinearMap.comp L).toContinuousLinearMap
    hg (.const n)).mono h

public theorem jet_smul {f : Hy (V 4 → ℝ)} {g : Hy (V 4 → E)}
    (hf : JetAt b n A f x) (hg : JetAt b n B g x) (h : A * B ≲[b] C) :
    JetAt b n C (fun y => f y • g y) x :=
  (hf.smul hg (.const n)).mono h

public theorem jet_trace {f : Hy (V 4 → Mat 3 3)} (hf : JetAt b n A f x) :
    JetAt b n A (fun y => (f y).trace) x :=
  hf.map (traceLinearMap (Fin 3) ℝ ℝ).toContinuousLinearMap

public theorem jet_mulVec {f : Hy (V 4 → Mat 3 3)} {g : Hy (V 4 → V 3)}
    (hf : JetAt b n A f x) (hg : JetAt b n B g x) (h : A * B ≲[b] C) :
    JetAt b n C (fun y => f y *ᵥ g y) x :=
  jet_bilin (mulVecBilin ℝ ℝ) hf hg h

lemma jet_mat {k : ℕ} {f g : Hy (V 4 → Mat k k)}
    (hf : JetAt b n A f x) (hg : JetAt b n B g x) (h : A * B ≲[b] C) :
    JetAt b n C (fun y => f y * g y) x :=
  jet_bilin (LinearMap.mul ℝ _) hf hg h

lemma jet_tx {f : Hy (V 4 → ℝ)} {g : Hy (V 4 → V 3)}
    (hf : JetAt b n A f x) (hg : JetAt b n A g x) :
    JetAt b n A (fun y => tx (f y) (g y)) x :=
  (hf.prodMk hg).map (txCLE 3).toContinuousLinearMap

lemma jet_half {f : Hy (V 4 → ℝ)} (hf : JetAt b n A f x) :
    JetAt b n A (fun y => f y / 2) x := by
  have hh : JetAt b n 1 (fun _ => (2 : ℝ)⁻¹) x := .const (by ugrow [])
  simpa only [div_eq_mul_inv, mul_one] using hf.mul hh (.const n)

public theorem jet_fixed (e : E) :
    JetAt b n 1 (fun _ => e) x := .const (by ugrow [])

lemma jet_inverse {f : Hy (V 4 → Mat 4 4)}
    (hf : JetAt b n A (fun y => f y - eta 4) x) (small : A ≺[b] 1) :
    JetAt b n 1 (fun y => (f y)⁻¹) x ∧
      JetAt b n A (fun y => (f y)⁻¹ - eta 4) x := by
  have h : ‖f x - eta 4‖ ≲[b] A := hf.val
  have hn : Near (𝓝 (eta 4)) (f x) :=
    near_nhds_iff.mpr (by simp only [dist_eq_norm]; ugrow [small, h])
  have hdet : (eta 4).det ≠ 0 := by
    have hd := congrArg det (eta_mul_eta 4)
    rw [det_mul, det_one] at hd
    exact left_ne_zero_of_mul (ne_zero_of_eq_one hd)
  have hw : JetAt b n 1 f x := by
    simpa only [sub_add_cancel] using (hf.mono (by ugrow [small])).add (jet_fixed (eta 4))
  have hi : JetAt b n 1 (fun y => (f y)⁻¹) x :=
    hw.comp_left (JetAt.of_near (contDiffAt_matrix_inv hdet) hn) (.const n)
  have ha := jet_mat hi hf (C := A) (by ugrow [])
  refine ⟨hi, (jet_mat ha (jet_fixed (eta 4)) (by ugrow [])).neg.congr ?_⟩
  have hd : Ev ((f x).det ≠ 0) :=
    hn.tendsto.eventually (continuous_id.matrix_det.continuousAt.eventually_ne hdet)
  filter_upwards [hw.cd, hd] with i e d
  filter_upwards [e.continuousAt.matrix_det.eventually_ne d] with y hy
  rw [mul_sub, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hy), sub_mul,
    mul_assoc, eta_mul_eta, one_mul, mul_one, neg_sub]

end

/-! ### Isotropic gauge -/

variable {b : Budget} {n : ℕ} {R : Hy ℝ} {g : Hy Rep}

public theorem body {x : Hy (V 4)}
    (large : 1 ≺[b] R)
    (hg : JetAt b (n + 1) R⁻¹ (fun y => offset g (R • y)) x) :
    JetAt b n (R⁻¹ ^ 2) (fun y => LR.H g (R • y)) x := by
  have hgr : JetAt b n (R⁻¹ ^ 2) (fun y => grad g (R • y)) x := by
    refine JetAt.pi fun i => ?_
    refine (((hg.pd i).const_smul (c := R⁻¹) .rfl).mono (by ugrow [])).congr ?_
    have hn : Ev (R ≠ 0) := by ugrow [large]
    filter_upwards [hn] with j hj
    exact Eventually.of_forall fun y => by
      dsimp only [grad, offset]
      rw [pd_sub_const, pd, pd, fderiv_comp_smul, _root_.smul_apply,
        inv_smul_smul₀ hj]
  have hdev : JetAt b n R⁻¹ (fun y => g (R • y) - eta 4) x :=
    hg.of_le (Eventually.of_forall fun _ => Nat.le_succ n)
  exact jet_bilin contractB (jet_inverse hdev (by ugrow [large])).1 hgr (by ugrow [])

/-! ### Converting derivative estimates on a panel -/

variable {l : Sleeve} {U : Hy ℝ} {x : Hy (V 4)}
local notation "Φ" => into l R U
local notation "J(" e "," f ")" => JetAt b n (e) ((f) ∘ Φ) x

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} {A : Hy ℝ}

public theorem ev_diff (w : Window l R U x)
    (hf : JetAt b (n + 1) A (f ∘ Φ) x) :
    Ev (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f (Φ y)) := by
  filter_upwards [w.clear, hf.cd] with i c d
  filter_upwards [d.eventually (by simp), c.eventually] with y hy cy
  exact (cd_of_into _ cy hy).differentiableAt (by simp)

public theorem jet_pd (w : Window l R U x)
    (hf : JetAt b (n + 1) A (f ∘ Φ) x) :
    J(U⁻¹ * A, pd 0 f) := by
  refine ((hf.pd 0).const_smul (c := U⁻¹) .rfl).congr ?_
  filter_upwards [w.clear, ev_diff w hf] with i c d
  filter_upwards [c.eventually, d] with y c h
  dsimp only [Function.comp_apply]
  rw [c.pd_zero_comp _ h, inv_smul_smul₀ c.U_pos.ne']

lemma jet_roll (w : Window l R U x)
    (hf : JetAt b (n + 1) A (f ∘ Φ) x) (j : Fin 3) :
    J(R⁻¹ * A, fun p => fderiv ℝ f p (roll p j)) := by
  refine ((hf.pd j.succ).const_smul (c := R⁻¹) .rfl).congr ?_
  filter_upwards [w.clear, ev_diff w hf] with i c d
  filter_upwards [c.eventually, d] with y c h
  dsimp only [Function.comp_apply]
  rw [c.pd_succ_comp _ h, inv_smul_smul₀ c.R_pos.ne']

end

def leading (g : Rep) (p : V 4) : Der := tensor (ds p) (pd 0 g p)
def good (g : Rep) (p : V 4) : Der := grad g p - leading g p

lemma good_zero (g : Rep) (p) : good g p 0 = 0 := by
  rw [good, Pi.sub_apply, leading, tensor, ds, tx_zero, one_smul, grad, sub_self]

lemma good_succ (g : Rep) (p) (j : Fin 3) :
    good g p j.succ = fderiv ℝ (offset g) p (roll p j) := by
  unfold offset
  rw [good, Pi.sub_apply, leading, tensor, ds, tx_succ, Pi.neg_apply,
    neg_smul, sub_neg_eq_add, roll_eq, fderiv_sub_const, map_add, map_smul]
  rfl

lemma jet_leading (w : Window l R U x)
    (hg : JetAt b (n + 1) R⁻¹ (offset g ∘ Φ) x) :
    J(R⁻¹, leading g) := by
  have hd : J(1, ds) :=
    jet_tx (jet_fixed 1) ((w.jet_angle n).neg.mono_budget (Budget.base_le _))
  have he : J(U⁻¹ * R⁻¹, pd 0 g) := by
    refine (jet_pd w hg).congr (Eventually.of_forall fun _ =>
      Eventually.of_forall fun q => ?_)
    dsimp only [Function.comp_apply]
    unfold offset
    rw [pd_sub_const]
  exact jet_bilin tensorB hd he (by ugrow [w.lower])

lemma jet_good (w : Window l R U x)
    (hg : JetAt b (n + 1) R⁻¹ (offset g ∘ Φ) x) :
    J(R⁻¹ ^ 2, good g) := by
  simp only [sq]
  refine JetAt.pi ?_
  refine Fin.cases ?_ fun j => ?_
  · exact JetAt.zero.congr (Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => good_zero ..)
  · exact (jet_roll w hg j).congr (Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => good_succ ..)

/-! ### Gauge and signal from the flux -/

lemma H_eq (g : Rep) (p) :
    LR.H g p =
      contraction (eta 4) (leading g p) +
      contraction ((g p)⁻¹ - eta 4) (leading g p) +
      contraction (g p)⁻¹ (good g p) := by
  change contractB (g p)⁻¹ (grad g p) =
    contractB (eta 4) _ + contractB ((g p)⁻¹ - eta 4) _ + contractB (g p)⁻¹ (good g p)
  rw [good, map_sub, LinearMap.sub_apply, map_sub]
  abel

lemma gauge
    (w : Window l R U x) (large : 1 ≺[b] R)
    (sym : Ev (∀ᶠ y in 𝓝 x, (pd 0 g (Φ y)).IsSymm))
    (hg : JetAt b (n + 1) R⁻¹ (offset g ∘ Φ) x)
    (tr : J(R⁻¹ ^ 2, fun p => (flux g p).trace))
    (v : J(R⁻¹ ^ 2, fun p => flux g p *ᵥ angle p)) :
    J(R⁻¹ ^ 2, LR.H g) := by
  have a : J(R⁻¹ ^ 2, fun p => contraction (eta 4) (leading g p)) := by
    have hj := jet_tx (jet_half tr.neg) (v.neg.add (jet_smul (jet_half tr)
      ((w.jet_angle n).mono_budget (Budget.base_le _)) (by ugrow [])))
    refine hj.congr ?_
    filter_upwards [w.clear, sym] with i c h
    filter_upwards [c.eventually, h] with y cy hy
    exact contraction_flux (cy.space_into l) hy
  have hi := jet_inverse (f := g ∘ Φ)
    (hg.of_le (Eventually.of_forall fun _ => Nat.le_succ n)) (by ugrow [large])
  refine ((a.add (jet_bilin contractB hi.2 (jet_leading w hg) (by ugrow []))).add
    (jet_bilin contractB hi.1 (jet_good w hg) (by ugrow []))).congr ?_
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => H_eq ..

lemma projected
    (w : Window l R U x)
    (sym : Ev (∀ᶠ y in 𝓝 x, (pd 0 g (Φ y)).IsSymm))
    (tr : J(R⁻¹ ^ 2, fun p => (flux g p).trace))
    (v : J(R⁻¹ ^ 2, fun p => flux g p *ᵥ angle p)) :
    J(R⁻¹ ^ 2, fun p => scrTF (angle p) (pd 0 g p) - flux g p) := by
  have ha : J(1, angle) := (w.jet_angle n).mono_budget (Budget.base_le _)
  have hp : J(1, fun p => scrProj (angle p)) :=
    (jet_fixed (1 : Mat 3 3)).sub (jet_bilin dyadB ha ha (by ugrow []))
  have hq := jet_bilin dyadB ha v (C := R⁻¹ ^ 2) (by ugrow [])
  have hc : J(R⁻¹ ^ 2, fun p => correction (angle p) (flux g p *ᵥ angle p)) :=
    (jet_bilin dyadB v ha (by ugrow [])).add (jet_mat hq hp (by ugrow []))
  refine (hc.neg.sub (jet_smul (jet_half (tr.sub (jet_trace hc))) hp (by ugrow []))).congr ?_
  filter_upwards [w.clear, sym] with i c h
  filter_upwards [c.eventually, h] with y cy hy
  exact scrTF_flux (cy.space_into l) hy

/-- Derive gauge and signal estimates from the metric bound
and the approximation of the good-good flux by `2 P / r`
where `P` is almost traceless transverse. -/
public theorem cone
    (w : Window l R U x) (large : 1 ≺[b] R)
    (sym : Ev (∀ᶠ q in 𝓝 (Φ x), (g q).IsSymm))
    (hg : JetAt b (n + 1) R⁻¹ (offset g ∘ Φ) x)
    (P : Hy (V 4 → Mat 3 3))
    (err : J(R⁻¹ ^ 2, fun p => flux g p - (2 / rad (sp p)) • P p))
    (tr : J(R⁻¹, fun p => (P p).trace))
    (v : J(R⁻¹, fun p => P p *ᵥ angle p)) :
    J(R⁻¹ ^ 2, LR.H g) ∧
    J(R⁻¹, fun p => screenSignal g p - (2 : ℝ) • P p) := by
  have hs : Ev (∀ᶠ y in 𝓝 x, (pd 0 g (Φ y)).IsSymm) := by
    filter_upwards [sym] with i h
    filter_upwards [(continuous_into l R U).continuousAt.eventually h.eventually_nhds]
      with y hy
    exact pd_symm hy 0
  have hz : J(R⁻¹, fun p => 2 / rad (sp p)) := by
    simp only [div_eq_mul_inv]
    exact jet_smul (jet_fixed 2)
      ((w.jet_rad_inv n).mono_budget (Budget.base_le _)) (by ugrow [])
  have ht : J(R⁻¹ ^ 2, fun p => (flux g p).trace) := by
    refine ((jet_trace err).add (jet_smul hz tr (by ugrow []))).congr ?_
    exact Eventually.of_forall fun _ => Eventually.of_forall fun y =>
      by simp only [Function.comp_apply, trace_sub, trace_smul, sub_add_cancel]

  have hv : J(R⁻¹ ^ 2, fun p => flux g p *ᵥ angle p) := by
    have v1 := jet_mulVec err ((w.jet_angle n).mono_budget (Budget.base_le _))
      (C := R⁻¹ ^ 2) (by ugrow [])
    refine (v1.add (jet_smul hz v (by ugrow []))).congr ?_
    exact Eventually.of_forall fun _ => Eventually.of_forall fun y =>
      by simp only [Function.comp_apply, sub_mulVec, smul_mulVec, sub_add_cancel]
  refine ⟨gauge w large hs hg ht hv, ?_⟩
  refine (jet_smul ((w.jet_rad n).mono_budget (Budget.base_le _))
    ((projected w hs ht hv).add err) (by ugrow [])).congr ?_
  filter_upwards [w.clear] with i c
  filter_upwards [c.eventually] with y cy
  dsimp only [Function.comp_apply]
  rw [sub_add_sub_cancel, smul_sub, smul_smul, mul_div_cancel₀ _
    (rad_pos_iff.mpr (cy.space_into l)).ne']
  rfl

end

/-! ### Conversion to LR coordinates

The estimates are ultimately needed on another kind of conormal
panel (the LR charts). We give the transition formulas and their
prices, including the fixed translation in time.
-/

open _root_.Filter Ultra Panel Past
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-- From an LR chart on shifted spacetime, return Cartesian coordinates. -/
@[expose] public def nav (a : Band) (p : V 4) :=
  a.unshifted ∘ LR.chart (a.shifted p)

def part (v : V 3) (z : V 4) := v + sp z

def den (v : V 3) (z : V 4) :=
  Real.sqrt (1 - v ⬝ᵥ v + (part v z ⬝ᵥ part v z))

def sectionMap (v : V 3) (z : V 4) :=
  tx (1 + z 0) (((1 + z 0) / den v z) • part v z)

def clock (v : V 3) (z : V 4) :=
  (1 + z 0) * (1 + rad v) / (den v z * (den v z + rad (part v z)))

section
variable (v : V 3)

lemma part_zero : part v 0 = v := add_zero _

lemma den_zero : den v 0 = 1 := by
  rw [den, part_zero, sub_add_cancel, Real.sqrt_one]

lemma section_zero : sectionMap v 0 = tx 1 v := by
  rw [sectionMap, den_zero, part_zero, Pi.zero_apply, add_zero, div_one, one_smul]

lemma cd_part :
    ContDiffAt ℝ ∞ (fun z : V 3 × V 4 => part z.1 z.2) (v, 0) :=
  contDiffAt_fst.add (contDiff_sp.comp contDiff_snd).contDiffAt

lemma cd_den :
    ContDiffAt ℝ ∞ (fun z : V 3 × V 4 => den z.1 z.2) (v, 0) := by
  refine ((contDiffAt_const.sub (contDiffAt_fst.dotProduct contDiffAt_fst)).add
    ((cd_part v).dotProduct (cd_part v))).sqrt ?_
  simp only [part_zero, sub_add_cancel, ne_eq, one_ne_zero, not_false_eq_true]

lemma cd_time : ContDiffAt ℝ ∞ (fun z : V 3 × V 4 => 1 + z.2 0) (v, 0) :=
  contDiffAt_const.add ((contDiff_apply ℝ ℝ 0).comp contDiff_snd).contDiffAt

lemma cd_section :
    ContDiffAt ℝ ∞ (fun z : V 3 × V 4 => sectionMap z.1 z.2) (v, 0) :=
  (cd_time v).tx (((cd_time v).div (cd_den v)
    (ne_zero_of_eq_one (den_zero v))).smul (cd_part v))

lemma cd_clock (hne : v ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : V 3 × V 4 => clock z.1 z.2) (v, 0) := by
  have hr : ContDiffAt ℝ ∞ (fun z : V 3 × V 4 => 1 + rad z.1) (v, 0) :=
    contDiffAt_const.add ((contDiffAt_rad hne).fun_comp _ contDiffAt_fst)
  have hp : part v 0 ≠ 0 := by rwa [part_zero]
  refine ((cd_time v).mul hr).div ((cd_den v).mul
    ((cd_den v).add ((contDiffAt_rad hp).fun_comp (v, 0) (cd_part v)))) ?_
  simp only [den_zero, one_mul]
  exact (add_pos_of_pos_of_nonneg zero_lt_one (rad_nonneg _)).ne'

lemma den_ok : ∀ᶠ z in 𝓝 (0 : V 4), 0 < den v z ∧ 0 < 1 + z 0 := by
  have d : ContinuousAt (den v) 0 :=
    (cd_den v).continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  refine (d.eventually (lt_mem_nhds (by rw [den_zero]; exact zero_lt_one))).and ?_
  exact (continuous_const.add (continuous_apply 0)).continuousAt.eventually
    (lt_mem_nhds (by simp))

lemma den_sq {z} (h : 0 < den v z) :
    den v z ^ 2 - rad (part v z) ^ 2 = 1 - rad v ^ 2 := by
  rw [den] at h ⊢
  rw [Real.sq_sqrt (Real.sqrt_pos.mp h).le, rad_sq, rad_sq, add_sub_cancel_right]

end

lemma chart_formula (p : V 4) (z : V 4) :
    LR.chart p z = LR.t p • sectionMap (LR.n p) z := by
  rw [LR.chart, sectionMap, ← tx_smul, smul_smul, ← mul_div_assoc]
  rfl

public lemma continuousAt_chart (p : V 4) :
    ContinuousAt (LR.chart p) 0 := by
  rw [show LR.chart p = _ from funext (chart_formula p)]
  exact ((cd_section (LR.n p)).continuousAt.comp
    (continuousAt_const.prodMk_nhds continuousAt_id)).const_smul (LR.t p)

public lemma chart_zero {p : V 4} (ht : LR.t p ≠ 0) : LR.chart p 0 = p := by
  rw [chart_formula, section_zero, ← tx_smul, mul_one, LR.n, smul_inv_smul₀ ht]
  exact tx_sp p

lemma section_slip (v : V 3) :
    ∀ᶠ z in 𝓝 (0 : V 4), slip (sectionMap v z) = (1 - rad v) * clock v z := by
  filter_upwards [den_ok v] with z hz
  rw [slip, sectionMap, tx_zero, sp_tx, rad_smul,
    abs_of_pos (div_pos hz.2 hz.1), clock]
  have d : 0 < den v z + rad (part v z) :=
    add_pos_of_pos_of_nonneg hz.1 (rad_nonneg _)
  have t := hz.1
  field_simp
  linear_combination (1 + z 0) * den_sq v hz.1

lemma chart_slip {p : V 4} (ht : 0 < LR.t p) :
    ∀ᶠ z in 𝓝 (0 : V 4), slip (LR.chart p z) = slip p * clock (LR.n p) z := by
  have e (q : V 4) : slip (LR.t p • q) = LR.t p * slip q := by
    rw [slip, Pi.smul_apply, smul_eq_mul, sp_smul, rad_smul, abs_of_pos ht, slip, mul_sub]
  have r : LR.t p * (1 - rad (LR.n p)) = slip p := by
    rw [LR.n, rad_smul, abs_of_pos (inv_pos.mpr ht), mul_sub, mul_one,
      mul_inv_cancel_left₀ ht.ne']
    rfl
  filter_upwards [section_slip (LR.n p)] with z hz
  rw [chart_formula, e, hz, ← mul_assoc, r]

public theorem nav_zero {a : Band} {p : V 4} (ht : LR.t (a.shifted p) ≠ 0) :
    nav a p 0 = p := by
  rw [nav, Function.comp_apply, chart_zero ht, a.unshifted_shifted]

public theorem continuousAt_nav (a : Band) (p : V 4) :
    ContinuousAt (nav a p) 0 :=
  (continuousAt_chart _).add continuousAt_const

section

variable {l : Sleeve} {p : Hy (V 4)} {R : Hy ℝ}
  (a : Band)

local notation "q" => a.shifted p

/-- Time coordinate at the basepoint. -/
public theorem nav_pos (h : Range l R p) : Ev (0 < LR.t q) := by
  simp only [LR.t, Band.time_shifted]
  ugrow [h.time, h.large]

lemma t_rate (h : Range l R p) : LR.t q ≐ R := by
  simp only [LR.t, Band.time_shifted]
  ugrow [h.time_rate, h.large]

lemma n_rate (h : Range l R p) : ‖LR.n q‖ ≲ 1 := by
  simp only [LR.n, norm_smul, Band.sp_shifted]
  ugrow [t_rate a h, h.sp_rate]

lemma rad_rate (h : Light l R p) : 1 ≲ rad (LR.n q) := by
  simp only [LR.n, rad_smul, Band.sp_shifted]
  ugrow [t_rate a h.toRange, h.large, h.outer]

lemma n_near (h : Range l R p) :
    ∃ v : V 3, Near (𝓝 v) (LR.n q) := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp (n_rate a h)
  have hc : Ev (LR.n q ∈ Metric.closedBall 0 C) := by simpa using hC
  obtain ⟨v, _, hv⟩ := near_of_isCompact (isCompact_closedBall _ _) hc
  exact ⟨v, hv⟩

lemma jet_frozen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Range l R p) {v : V 3} (hv : Near (𝓝 v) (LR.n q))
    {F : V 3 × V 4 → E} (hF : ContDiffAt ℝ ∞ F (v, 0)) :
    AllJetAt .base 1 (fun z => F (LR.n q, z)) 0 := by
  have hj : AllJetAt .base 1 (fun z : V 4 => (LR.n q, z)) 0 :=
    (AllJetAt.const (by ugrow [n_rate a h])).prodMk
      (AllJetAt.id (by simp; ugrow []))
  exact hj.comp_left (AllJetAt.of_near hF (hv.tendsto.prodMk_nhds tendsto_const_nhds))

lemma jet_section (h : Range l R p) :
    AllJetAt .base 1 (sectionMap (LR.n q)) 0 := by
  obtain ⟨v, hv⟩ := n_near a h
  exact jet_frozen a h hv (cd_section v)

lemma jet_clock (h : Light l R p) :
    AllJetAt .base 1 (clock (LR.n q)) 0 := by
  obtain ⟨v, hv⟩ := n_near a h.toRange
  apply jet_frozen a h.toRange hv (cd_clock v _)
  rintro rfl
  have hr := hv.map continuous_rad.continuousAt
  rw [rad_zero, near_zero_iff] at hr
  exact hr (rad_rate a h)

lemma jet_nav (h : Range l R p) :
    AllJetAt .base R (nav a p) 0 := by
  have t := (jet_section a h).const_smul (c := LR.t q) .rfl
  have k : AllJetAt .base R (LR.chart q) 0 :=
    ((t.mono (by ugrow [t_rate a h]))).congr
      (Eventually.of_forall fun _ => Eventually.of_forall fun _ => chart_formula ..)
  exact k.add (AllJetAt.const (by ugrow [h.large]))

lemma jet_nav_body (h : Range l R p) :
    AllJetAt .base 1 (fun z => R⁻¹ • nav a p z) 0 :=
  ((jet_nav a h).const_smul (c := R⁻¹) .rfl).mono (by ugrow [])

lemma jet_scale (h : Light l R p) :
    AllJetAt .base (scale l p) (fun z => scale l (nav a p z)) 0 := by
  have t : slip q ≲ scale l p := by
    have low := h.scale_lower
    change 1 ≲ Exit.ret p - l.early + 1 at low
    change Exit.ret q ≲ Exit.ret p - l.early + 1
    simp only [Band.ret_shifted]
    ugrow [low]
  have j := (jet_clock a h).const_smul (c := slip q) .rfl
  have k : AllJetAt .base (scale l p) (fun _ : V 4 => 1 - l.early - a.shift) 0 :=
    .const (by ugrow [h.scale_lower])
  refine ((j.mono (by ugrow [t])).add k).congr ?_
  filter_upwards [nav_pos a h.toRange] with i ht
  filter_upwards [chart_slip ht] with z hz
  dsimp only [nav, Function.comp_apply, scale, smul_eq_mul]
  rw [← hz, slip, slip, Band.sp_unshifted, Band.time_unshifted]
  ring

lemma jet_out (h : Light l R p) :
    AllJetAt .base 1 (out l R (scale l p) ∘ nav a p) 0 := by
  intro n
  have js := (jet_scale a h).const_smul (c := (scale l p)⁻¹) .rfl
  have jp : JetAt .base n 1 (fun z => R⁻¹ • sp (nav a p z)) 0 :=
    ((jet_nav_body a h.toRange n).map
      (ContinuousLinearMap.snd ℝ ℝ (V 3) |>.comp ((txCLE 3).symm).toContinuousLinearMap))
  refine (jet_tx (js.mono (by ugrow []) n) jp).congr ?_
  exact Eventually.of_forall fun _ => Eventually.of_forall fun z => by
    simp only [Function.comp_apply, out, div_eq_inv_mul, smul_eq_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} {n : ℕ} {A : Hy ℝ} {f : Hy (V 4 → E)}

/-- Convert panel prices to (time shifted) LR charts. -/
public theorem nav_cone (h : Light l R p)
    (hf : JetAt b n A (f ∘ into l R (scale l p)) (center R p)) :
    JetAt b n A (f ∘ nav a p) 0 := by
  have j := (jet_out a h n).mono_budget (Budget.base_le b)
  refine (j.comp_left (hf.congr_point ?_) (.const n)).congr ?_
  · filter_upwards [nav_pos a h.toRange, h.scale_pos] with i ht hs
    rw [Function.comp_apply, nav_zero ht.ne', out_eq_center _ _ hs.ne']
  · filter_upwards [h.nz, h.scale_pos] with i t s
    exact Eventually.of_forall fun z => by simp only [Function.comp_apply,
      into_out _ t s.ne']

/-- Isotropic to LR. -/
public theorem nav_body (h : Range l R p)
    (hf : JetAt b n A (fun y => f (R • y)) (R⁻¹ • p)) :
    JetAt b n A (f ∘ nav a p) 0 := by
  have j := (jet_nav_body a h n).mono_budget (Budget.base_le b)
  refine (j.comp_left (hf.congr_point ?_) (.const n)).congr ?_
  · filter_upwards [nav_pos a h] with i ht
    rw [nav_zero ht.ne']
  · filter_upwards [h.nz] with i t
    exact Eventually.of_forall fun z => by simp only [Function.comp_apply,
      smul_inv_smul₀ t]

end

/-! ### LR chart prices: vocabulary and germ rules -/

lemma H_shift (a : Band) (g : Rep) :
    LR.H (Canvas.shift (-a.shift) g) = LR.H g ∘ a.unshifted := by
  funext p
  have e : grad (Canvas.shift (-a.shift) g) p = grad g (a.unshifted p) := by
    funext i
    unfold Canvas.shift grad pd
    rw [fderiv_comp_add_right]
    rfl
  rw [LR.H, e]
  rfl

variable {g g' : Hy Rep} {a : Band} {R : Hy ℝ} {k : ℕ∞ω} {p : Hy (V 4)}
    {news news' : V 4 → Mat 3 3}

section
variable [Request] [Design] [Scene]

public theorem bounds_iff :
    ExitBounds k a R g p ↔
      ∀ n : ℕ, (n : ℕ∞ω) + 1 ≤ k →
        JetAt (.poly 0 h⁻¹) n R⁻¹ (offset g ∘ nav a p) 0 ∧
        JetAt (.poly 0 h⁻¹) n (R⁻¹ ^ 2) (LR.H g ∘ nav a p) 0 := by
  simp only [ExitBounds, H_shift]
  rfl

public theorem bounds_congr (hf : ExitBounds k a R g p)
    (ht : Ev (LR.t (a.shifted p) ≠ 0)) (h : Ev (g' =ᶠ[𝓝 p] g)) :
    ExitBounds k a R g' p := by
  apply bounds_iff.mpr
  intro n hn
  obtain ⟨h₁, h₂⟩ := bounds_iff.mp hf n hn
  refine ⟨h₁.congr ?_, h₂.congr ?_⟩
  · filter_upwards [h, ht] with i e t
    apply EventuallyEq.comp_tendsto _ (continuousAt_nav a p)
    rw [nav_zero t]
    exact e.mono fun _ e => congrArg (· - eta 4) e
  · filter_upwards [h, ht] with i e t
    apply EventuallyEq.comp_tendsto _ (continuousAt_nav a p)
    rw [nav_zero t]
    filter_upwards [e.eventually_nhds] with q hq
    change g' =ᶠ[𝓝 q] g at hq
    have d : grad g' q = grad g q := funext fun j => hq.pd_eq
    rw [LR.H, LR.H, d, hq.self_of_nhds]

end

public theorem clear_iff :
    ClearSignal k a g news p ↔
      ∀ n : ℕ, (n : ℕ∞ω) + 1 ≤ k → ∃ A : Hy ℝ, A ≺ 1 ∧
        JetAt .base n A (signalError g news ∘ nav a p) 0 :=
  Iff.rfl

public lemma screenSignal_eq {f g : Rep} {q : V 4} (h : f =ᶠ[𝓝 q] g) :
    screenSignal f q = screenSignal g q := by rw [screenSignal, screenSignal, h.pd_eq]

public theorem clear_congr (hf : ClearSignal k a g news p)
    (ht : Ev (LR.t (a.shifted p) ≠ 0)) (h : Ev (g' =ᶠ[𝓝 p] g))
    (he : Ev (∀ᶠ q in 𝓝 p, news' (tx (slip q) (angle q)) = news (tx (slip q) (angle q)))) :
    ClearSignal k a g' news' p := by
  apply clear_iff.mpr
  intro n hn
  obtain ⟨A, hA, j⟩ := clear_iff.mp hf n hn
  refine ⟨A, hA, j.congr ?_⟩
  filter_upwards [h, ht, he] with i e t f
  apply EventuallyEq.comp_tendsto _ (continuousAt_nav a p)
  rw [nav_zero t]
  filter_upwards [e.eventually_nhds, f] with q hq hh
  exact congrArg₂ (· - ·) (screenSignal_eq hq) hh

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Span
