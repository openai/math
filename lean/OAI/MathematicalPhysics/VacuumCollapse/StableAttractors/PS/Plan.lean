module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Local
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Local -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Hidden.Gaussian -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Local stencil calculus

Formal Gaussian stencil for PDO composition (EPacket, QLine).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Plan

set_option autoImplicit false
open scoped Accelerate FastAdditive
noncomputable section

open Hidden Finset -- internal

variable {n : ℕ} [Dim n] {P : Plan}
variable {z : ℋ (Z n)} {h : ℋ ℝ}
variable {c x k x' k' m m' : ℝ}

-- begin internal

/-! ## Rescaling

If the relevant slope restrictions hold, sampling at normalized
offsets gives slow tests.
-/

section
variable {K : Scale}
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]

theorem fit_affine {r d : ℝ} {y : ℋ E}
    {F κ : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes F κ]
    (x : ℋ F) (L : ℋ (E →L[ℝ] F))
    (h : ∀ i, K.Bd (d - r) (L (axis E i))) :
    K.g.Fits ⊤ (fun t => x + L t) y (fun _ => K.val ^ d) (fun _ => K.val ^ r) := by
  refine ((Gauge.Drift.const x).add (.of_linear L ?_)).fits (s := K.val ^ (-r)) ?_
  · intro i
    simp only [← fun [Cur] => Real.rpow_add K.pos, neg_add_eq_sub]
    exact (h i).dom
  · intro i
    simp only [← fun [Cur] => Real.rpow_add K.pos, add_neg_cancel, Real.rpow_zero]
    exact .refl

theorem fit_s (L : E →L[ℝ] X 3) {d : ℝ} (hd : x - P.d ≤ d) (y : ℋ E) :
    P.K.g.Fits ⊤ (fun t => (P.right z (L t)).1) y
      (fun _ => P.K.val ^ d) (fun _ => P.K.val ^ x) := by
  refine fit_affine z.1 (Dim.liftL.comp (P.K.val ^ (-P.d) • L)) ?_
  intro i
  exact (((P.K.pow_mag (-P.d)).bd.smul (P.K.const_bd (L (axis E i)))).mono
    (by linarith only [hd])).fixL Dim.liftL

omit [Dim n] in
theorem fit_t (L : E →L[ℝ] X 3) {d : ℝ} (hd : k + P.d + c ≤ d) (y : ℋ E)
    (hh : P.K.Bd c h) :
    P.K.g.Fits ⊤ (fun t => (P.left h z (L t)).2) y
      (fun _ => P.K.val ^ d) (fun _ => P.K.val ^ k) := by
  refine fit_affine z.2 ((P.K.val ^ P.d * h) • L) ?_
  intro i
  have hc := ((P.K.pow_mag P.d).bd.mul hh).smul (P.K.const_bd (L (axis E i)))
  exact hc.mono (by linarith only [hd])

end

-- end internal

section
variable {A B C : Type}
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup C] [NormedSpace ℂ C]
  [Join A B C] [Join.OK A B C]
variable {a : ℋ (Z n → A)} {b : ℋ (Z n → B)}

-- begin internal

theorem slow_s (ha : P.S c a z x k m) (hx : x < P.d) :
    Slow P.K (fun s => a (P.right z s)) := by
  refine ⟨_, m, sub_neg.mpr hx, fun s hs => ?_⟩
  exact (ha _ (P.inBox_right c z hs)).comp (f := P.right z) (x := s)
    ((fit_s (z := z) (.id ..) le_rfl s).prodMk (.const _))

theorem slow_t (ha : P.S c a z x k m) (hh : P.K.Bd c h) (hk : k < -(P.d + c)) :
    Slow P.K (fun t => a (P.left h z t)) := by
  refine ⟨k + P.d + c, m, by linarith only [hk], fun t ht => ?_⟩
  exact (ha _ (P.inBox_left z hh ht)).comp (f := P.left h z) (x := t)
    ((Gauge.Fits.const z.1).prodMk (fit_t (z := z) (.id ..) le_rfl t hh))

theorem slow_st (ha : P.S c a z x k m) (hh : P.K.Bd c h)
    (hx : x < P.d) (hk : k < -(P.d + c)) :
    Slow P.K (fun w : Pair => a (P.right (P.left h z w.2) w.1)) := by
  refine ⟨max (x - P.d) (k + P.d + c), m,
    max_lt (sub_neg.mpr hx) (by linarith only [hk]), fun w hw => ?_⟩
  have hu := (P.inBox_left z hh hw.snd).trans (P.inBox_right c _ hw.fst)
  exact (ha _ hu).comp (f := fun w => P.right (P.left h z w.2) w.1) (x := w)
    ((fit_s (z := z) (.fst ..) (le_max_left ..) w).prodMk
      (fit_t (z := z) (.snd ..) (le_max_right ..) w hh))

theorem pd_s (ha : P.S c a z x k m) {s : ℋ (X 3)} (hs : P.K.Bd 0 s) (i : Fin 3) :
    Ev (pd i (fun r => a (P.right z r)) s =
      ((P.K.val ^ (-P.d) : ℝ) : ℂ) • pd (.inl (sp i)) a (P.right z s)) := by
  evt [(ha _ (P.inBox_right c z hs)).uc.diff le_top] with h
  let L : X 3 →L[ℝ] X n :=
    Dim.liftL.comp (P.K.val ^ (-P.d) • ContinuousLinearMap.id ℝ (X 3))
  have hd : HasFDerivAt (P.right z) (L.prod 0) s :=
    (L.hasFDerivAt.const_add z.1).prodMk (hasFDerivAt_const z.2 s)
  rw [pd_chain _ h hd.differentiableAt, pd_of _ hd, Complex.coe_smul, pd, ← map_smul]
  simp [L, Dim.liftL_apply, Dim.lift_axis]

theorem pd_t (ha : P.S c a z x k m) (hh : P.K.Bd c h)
    {t : ℋ (X 3)} (ht : P.K.Bd 0 t) (i : Fin 3) :
    Ev (pd i (fun r => a (P.left h z r)) t =
      ((P.K.val ^ P.d * h : ℝ) : ℂ) • pd (.inr i) a (P.left h z t)) := by
  evt [(ha _ (P.inBox_left z hh ht)).uc.diff le_top] with e
  let L := (P.K.val ^ P.d * h) • ContinuousLinearMap.id ℝ (X 3)
  have hd : HasFDerivAt (P.left h z) (ContinuousLinearMap.prod 0 L) t :=
    (hasFDerivAt_const z.1 t).prodMk (L.hasFDerivAt.const_add z.2)
  rw [pd_chain _ e hd.differentiableAt, pd_of _ hd, Complex.coe_smul, pd, ← map_smul]
  simp [L]

-- end internal

/-! ## Constant symbols -/

-- Keep the standard h-budget hypothesis for uniformity with other rules.

set_option linter.unusedVariables false in
public theorem S.const_left (hb : P.S c b z x k m)
    (hh : P.K.Bd c h) (hx : x < P.d) {u : ℋ A} (hu : P.K.Modt u) :
    P.K.Negl (P.prod h (fun _ => u) b z - Join.m u (b z)) := /-impl-/ by
  simpa [prod_eq, right, Dim.lift_zero, spatial] using
    spatial.marginal ((slow_const hu).join (slow_s hb hx))

public theorem S.const_right (ha : P.S c a z x k m)
    (hh : P.K.Bd c h) (hk : k < -(P.d + c)) {v : ℋ B} (hv : P.K.Modt v) :
    P.K.Negl (P.prod h a (fun _ => v) z - Join.m (a z) v) := /-impl-/ by
  simpa [prod_eq, left, frequency] using
    frequency.marginal ((slow_t ha hh hk).join (slow_const hv))

/-! ## Product expansion

Differentiate in `t` with `h` replaced by `th`. Both the true and approximate
products obey the same rule (modulo negligible errors): to take one
derivative, apply a contraction (the true product keeps using itself; the
truncated expansion uses the one-shorter expansion). Both start at pointwise
product (up to negligible errors; positive truncation orders). Thus, a
cost bound for one order of expansion bootstraps to the next. -/

-- begin internal

theorem widths [Cur] (P : Plan) (h : ℝ) :
    P.K.val ^ P.d * h * P.K.val ^ (-P.d) = h := by
  rw [mul_right_comm, ← Real.rpow_add P.K.pos, add_neg_cancel, Real.rpow_zero, one_mul]

omit [Dim n] in
theorem left_mul [Cur] (r h : ℝ) (z : Z n) (t : X 3) :
    P.left (r * h) z t = P.left h z (r • t) := by
  simp only [Plan.left, smul_smul, mul_comm r h, mul_assoc]

/-- Through all orders, the derivative in the deformation parameter
equals the deformed product contracted against `-ih`. -/
theorem step (ha : P.S c a z x k m) (hb : P.S c b z x' k' m')
    (hh : P.K.Bd c h) (hx : x' < P.d) (hk : k < -(P.d + c))
    {t : ℋ ℝ} (ht : P.K.Bd 0 t) :
    ∃ d : ℋ C, Ev (HasDerivAt (fun r => P.prod (r * h) a b z) d t) ∧
      P.K.Negl (d - ∑ i : Fin 3, (-Complex.I * h) •
        P.prod (t * h) (pd (.inr i) a) (pd (.inl (sp i)) b) z) := by
  obtain ⟨d, hd, he⟩ := evolve (slow_t ha hh hk) (slow_s hb hx) ht
  simp only [Plan.prod_eq, left_mul, ← E_smul]
  refine ⟨d, hd, he.trans ?_⟩
  simp only [← sum_sub_distrib]
  refine Scale.Negl.fsum fun i => Scale.Negl.zero.congr
    ((E_congr ?_).mono fun h => (sub_eq_zero.mpr h).symm)
  intro w hw
  evt [pd_t ha hh ((ht.smul hw.snd).mono (zero_add _).le) i, pd_s hb hw.fst i] with et es
  rw [et, es, Join.m_smul_left, Join.m_smul_right, smul_smul, smul_smul]
  congr 1
  rw [mul_assoc, ← Complex.ofReal_mul, widths]

omit [Join.OK A B C] in
theorem approx_deriv (N : ℕ) (a : Z n → A) (b : Z n → B) (z : Z n) (h t : ℝ) :
    HasDerivAt (fun r => approx (r * h) (N + 1) a b z)
      (∑ i : Fin 3, (-Complex.I * h) •
        approx (t * h) N (pd (.inr i) a) (pd (.inl (sp i)) b) z) t := by
  simp only [approx, sum_range_succ', pow_zero]
  apply HasDerivAt.add_const
  simp only [smul_sum, smul_smul]
  rw [sum_comm]
  apply HasDerivAt.fun_sum
  intro j _
  rw [← smul_sum, ← contract]
  apply HasDerivAt.smul_const
  apply div_power_deriv
  simp only [Complex.ofReal_mul]
  apply HasDerivAt.const_mul
  exact (Complex.ofRealCLM.hasDerivAt.mul_const _).congr_deriv (one_mul _)

theorem expand_bd (ha : P.S c a z x k m) (hb : P.S c b z x' k' m')
    (hh : P.K.Bd c h) (hx : x' < P.d) (hk : k < -(P.d + c)) (N : ℕ) :
    P.K.Bd (m + m' + N * (c + x' + k)) (P.prod h a b z - approx h N a b z) := by
  induction N generalizing h a b m m' with
  | zero =>
    simp only [approx_zero, sub_zero, Nat.cast_zero, zero_mul, add_zero]
    exact P.prod_bd hh (fun _ h => (ha.move h).bd) (fun _ h => (hb.move h).bd)
  | succ N ih =>
    refine (mvt_bd (f := fun t => P.prod (t * h) a b z - approx (t * h) (N + 1) a b z) ?_ ?_
      (P.K.const_bd 1)).congr (Ev.all (by intro; rw [one_mul]))
    · refine ((hb.const_left hh hx ha.bd.modt) _).congr ?_
      evt []
      simp [Plan.prod_eq, Plan.left, approx, sum_range_succ', contract]
    intro t ht
    obtain ⟨d, hd, he⟩ := step ha hb hh hx hk ht
    refine ⟨_, hd.mono (fun hd => hd.sub (approx_deriv N a b z h t)), ?_⟩
    refine ((he _).add ?_).congr (Ev.all (sub_add_sub_cancel ..))
    simp only [← sum_sub_distrib, ← smul_sub]
    have ht' := (ht.mul hh).mono (zero_add _).le
    apply Scale.Bd.sum
    intro i _
    refine (((P.K.const_bd _).mul hh.ofReal).smul (ih (ha.pdK i) (hb.pdX _) ht')).mono ?_
    push_cast
    exact le_of_eq (by ring)

/-! ### Exact jet bookkeeping -/

/- We use `upgrade` (from Local) to lift the pointwise expansion to the
jets; check the Leibniz rule for the remainder. -/

section
variable {E ι G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {z : E}

theorem commute {f f' : E → G} {i : ι}
    (h : PD i f z f') (hf : CAt 2 f z) (j : ι) :
    PD i (pd j f) z (pd j f') := by
  refine ⟨hf.pd j (by norm_num), ?_⟩
  filter_upwards [hf.eventually (by simp), h.ev.eventuallyEq_nhds] with y hy ey
  exact (pd_comm i j hy).trans (pd_congr j ey)

end

section
open scoped EO

variable {z : Z n} {i : Fin n ⊕ Fin 3} {a a' : Z n → A} {b b' : Z n → B}

theorem contract_rule (N : ℕ)
    (ha : CAt (N + 1) a z) (hb : CAt (N + 1) b z)
    (ea : PD i a z a') (eb : PD i b z b') :
    Rule i z (contract N a b) (contract N a' b) (contract N a b') := by
  induction N generalizing a a' b b' with
  | zero => exact Rule.join ea eb
  | succ N ih =>
    rw [Nat.cast_succ] at ha hb
    have h : 2 ≤ (N : ℕ∞) + 1 + 1 := by enat_omega
    change Rule i z (fun y => contract _ a b y) (fun y => contract _ a' b y)
      (fun y => contract _ a b' y)
    unfold contract
    exact Rule.sum fun j _ => ih (ha.pd _ le_rfl) (hb.pd _ le_rfl)
      (commute ea (ha.lower h) _) (commute eb (hb.lower h) _)

theorem approx_rule (N : ℕ) (h : ℝ)
    (ha : CAt (N + 1) a z) (hb : CAt (N + 1) b z)
    (i : Fin n ⊕ Fin 3) :
    Rule i z (approx h N a b) (approx h N (pd i a) b) (approx h N a (pd i b)) := by
  unfold approx
  refine Rule.sum fun j hj => Rule.smul ?_ _
  have hn : (j : ℕ∞) + 1 ≤ N + 1 := by gcongr; exact (mem_range.mp hj).le
  exact contract_rule j (ha.lower hn) (hb.lower hn)
    (.leaf (ha.lower (by simp))) (.leaf (hb.lower (by simp)))

end

-- end internal

/-- Expansion through `N` orders, `N` itself excluded. -/
public theorem S.expansion' (ha : P.S c a z x k m) (hb : P.S c b z x' k' m')
    (hh : P.K.Bd c h) (hx : x' < P.d) (hk : k < -(P.d + c)) (N : ℕ) :
    P.S c (fun u => P.prod h a b u - approx h N a b u) z
      (max x x') (max k k') (m + m' + N * (c + x' + k)) := /-impl-/ by
  intro y hy
  refine upgrade (fun a b u => P.prod h a b u - approx h N a b u) _ ?_ (ha.move hy) (hb.move hy)
  intro a b m m' ha hb
  refine ⟨expand_bd ha hb hh hx hk N, fun i => ?_⟩
  evt [prod_rule ha hb hh i, ha.sym.uc (N + 1) le_top, hb.sym.uc (N + 1) le_top] with hp ha hb
  rw [Nat.cast_add, Nat.cast_one] at ha hb
  exact hp.sub (approx_rule N h ha hb i)

public theorem S.expansion (ha : P.S c a z x k m) (hb : P.S c b z x k m')
    (hh : P.K.Bd c h) (hx : x < P.d) (hk : k < -(P.d + c)) (N : ℕ) :
    P.S c (fun u => P.prod h a b u - approx h N a b u) z
      x k (m + m' + N * (c + x + k)) := by
  simpa only [max_self] using ha.expansion' hb hh hx hk N

/-- Leading product error. -/
public theorem S.leading (ha : P.S c a z x k m) (hb : P.S c b z x k m')
    (hh : P.K.Bd c h) (hx : x < P.d) (hk : k < -(P.d + c)) :
    P.S c (fun u => P.prod h a b u - Join.m (a u) (b u)) z
      x k (m + m' + (c + x + k)) := by
  simpa only [approx_one, Nat.cast_one, one_mul] using ha.expansion hb hh hx hk 1

/-- Changing stencil width. -/
public theorem S.equiv {Q : Plan} (ha : P.S c a z x k m) (hb : P.S c b z x k m')
    (ha' : Q.S c a z x k m) (hb' : Q.S c b z x k m')
    (hs : P.K = Q.K) (hh : P.K.Bd c h)
    (hx : x < P.d) (hk : k < -(P.d + c))
    (hx' : x < Q.d) (hk' : k < -(Q.d + c)) :
    P.K.Negl (P.prod h a b z - Q.prod h a b z) := /-impl-/ by
  intro d
  have hneg : c + x + k < 0 := by linarith only [hx, hk]
  obtain ⟨N, hN⟩ := exists_nat_gt ((d - (m + m')) / (c + x + k))
  rw [div_lt_iff_of_neg hneg] at hN
  have hP := (ha.expansion hb hh hx hk N).bd
  have hQ := (ha'.expansion hb' (hs ▸ hh) hx' hk' N).bd
  rw [← hs] at hQ
  exact ((hP.sub hQ).mono (by linarith only [hN])).congr (Ev.all (sub_sub_sub_cancel_right ..))

/-! ## Plane waves -/

-- begin internal

theorem plane_right [Cur] (P : Plan) (w : X 3) (z : Z n) (s : X 3) :
    plane w (P.right z s) = plane w z * tone (P.K.val ^ (-P.d) • w) s := by
  simp only [plane, tone, Plan.right, ← Complex.exp_add, Pi.add_apply, Dim.lift_sp,
    add_mul, sum_add_distrib, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add]
  rw [mul_add, mul_comm Complex.I (↑(s ⬝ᵥ (P.K.val ^ (-P.d) • w)) : ℂ) |>.symm]
  simp [dotProduct, mul_assoc, mul_left_comm]

theorem plane_modt (K : Scale) (w : ℋ (X 3)) (z : ℋ (Z n)) : K.Modt (plane w z) := by
  have hu : K.Bd 0 ‖plane w z‖ := by
    refine (K.const_bd 1).congr (Ev.all ?_)
    intro
    simp [plane, Complex.norm_exp]
  exact (Scale.Bd.of_norm hu).modt

omit [Dim n] in
theorem left_shift [Cur] (P : Plan) (h : ℝ) (z : Z n) (t w : X 3) :
    P.left h z (t + -(P.K.val ^ (-P.d) • w)) =
      P.left h (z.1, z.2 - h • w) t := by
  simp [left, smul_add, smul_smul, widths, sub_eq_add_neg, ← add_assoc, add_right_comm]

-- end internal

/-- Right modulation: replacing the second factor by
`(x,ξ) ↦ plane w (x,ξ) • b(x, ξ+h w)` has the effect of
applying the same substitution and modulation to the product.
Here `z` denotes the point *after* frequency translation. -/
public theorem S.modulate (ha : P.S c a z x k m) (hb : P.S c b z x' k' m')
    (hh : P.K.Bd c h) (hx : x' < P.d) (hk : k < -(P.d + c))
    {d' : ℝ} {w : ℋ (X 3)} (hw : P.K.Bd d' w) (hd : d' < P.d) :
    P.K.Negl (P.prod h a (fun u => plane w u • b (u.1, u.2 + h • w)) (z.1, z.2 - h • w) -
      plane w z • P.prod h a b z) := /-impl-/ by
  let F : ℋ (Pair → C) := fun p => Join.m (a (P.left h z p.2)) (b (P.right z p.1))
  have hs : Slow P.K F :=
    ((slow_t ha hh hk).fixed (.snd ℝ (X 3) (X 3))).join ((slow_s hb hx).fixed (.fst ℝ (X 3) (X 3)))
  have sh := expect_shift hs ((P.K.pow_mag (-P.d)).bd.smul hw) (by linarith only [hd])
  refine ((plane_modt P.K w z).smul_negl_sub sh).congr (Ev.all ?_)
  intro
  simp only [prod_eq, F, plane_right, Join.m_smul_right, mul_smul, E_smul]
  unfold shift
  simp only [Prod.fst_add, Prod.snd_add, add_zero, left_shift, right, sub_add_cancel]
  rfl

/-- Frequency shift from testing with a plane wave times a constant vector. -/
public theorem S.plane (ha : P.S c a z x k m)
    (hh : P.K.Bd c h) (hk : k < -(P.d + c))
    {d' : ℝ} {w : ℋ (X 3)} (hw : P.K.Bd d' w) (hd : d' < P.d)
    {v : ℋ B} (hv : P.K.Modt v) :
    P.K.Negl (P.prod h a (fun u => PS.plane w u • v) z -
      PS.plane w z • Join.m (a (z.1, z.2 + h • w)) v) := /-impl-/ by
  have hb : P.inBox c z (z.1, z.2 + h • w) :=
    ⟨(P.inBox_refl c z).1, ((hh.smul hw).mono (by linarith only [hd])).congr
      (Ev.all (add_sub_cancel_left ..).symm)⟩
  have ha := ha.move hb
  obtain ⟨d, hv'⟩ := hv
  have hv : P.S c (fun _ => v) (z.1, z.2 + h • w) d' k d := fun _ _ => Gauge.Sym.const hv'.dom
  have hp := ha.modulate hv hh hd hk hw hd
  have hc := ha.const_right hh hk hv'.modt
  simp only [add_sub_cancel_right, Prod.mk.eta] at hp
  exact hp.trans ((plane_modt P.K w z).smul_negl_sub hc)

/-! ## Associativity -/

variable {D E F : Type}
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [Join B D E] [Join.OK B D E]
  [Join A E F] [Join.OK A E F]
  [Join C D F] [Join.OK C D F]

-- Keep all four continuity hypotheses for symmetry.

set_option linter.unusedSectionVars false in
/-- Associativity wherever all three factors have valid slopes on the box.
The last hypothesis is algebraic (e.g., Matrix.mul_assoc). -/
public theorem S.assoc {f : ℋ (Z n → D)} {m'' : ℝ}
    (ha : P.S c a z x k m) (hb : P.S c b z x k m') (hf : P.S c f z x k m'')
    (hh : P.K.Bd c h) (hx : x < P.d) (hk : k < -(P.d + c))
    (hm : ∀ (u : A) (v : B) (w : D),
      Join.m (Join.m u v) w = Join.m u (Join.m v w)) :
    P.K.Negl (P.prod h (P.prod h a b) f z - P.prod h a (P.prod h b f) z) := /-impl-/ by
  -- The right-associated product is the average of this integrand;
  -- the left-associated product first shears the two sample pairs.
  let integrand : ℋ (Duo → F) := fun p =>
    Join.m (a (P.left h z p.1.2)) (Join.m
      (b (P.right (P.left h z p.2.2) p.1.1))
      (f (P.right z (p.1.1 + p.2.1))))
  have hs : Slow P.K integrand := by
    let w := ContinuousLinearMap.fst ℝ Pair Pair
    let v := ContinuousLinearMap.snd ℝ Pair Pair
    let s := ContinuousLinearMap.fst ℝ (X 3) (X 3)
    let t := ContinuousLinearMap.snd ℝ (X 3) (X 3)
    exact ((slow_t ha hh hk).fixed (t.comp w)).join
      (((slow_st hb hh hx hk).fixed ((s.comp w).prod (t.comp v))).join
        ((slow_s hf hx).fixed (s.comp w + s.comp v)))
  refine (avg_shear hs).congr (Ev.all ?_)
  intro
  simp only [Plan.prod_eq, join_E_left, join_E_right, hm, avg]
  rw [E_comm]
  simp only [integrand, add_sub_cancel]
  simp [left, right, smul_add, Dim.lift_add, ← add_assoc, add_right_comm]

end

/-! ## Affine symbols -/

-- begin internal

variable {K : Scale}

theorem pos_modt (hz : K.Modt z) (i : Fin 3) : K.Modt (pos i z) :=
  (hz.fixL (Axes.coord (.inl (sp i)))).fixL Complex.ofRealCLM

omit [Dim n] in
theorem freq_modt (hz : K.Modt z.2) (i : Fin 3) : K.Modt (freq i z) :=
  (hz.fixL (Axes.coord i)).fixL Complex.ofRealCLM

-- end internal

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
variable {a : ℋ (Z n → A)}

public theorem S.pos_left (ha : P.S c a z x k m)
    (hh : P.K.Bd c h) (hx : x < P.d) (hz : P.K.Modt z) (i : Fin 3) :
    P.K.Negl (P.prod h (pos i) a z - pos i z • a z) := /-impl-/ by
  simpa only [prod_eq, pos, left, Join.m_scalar] using
    ha.const_left hh hx (pos_modt hz i)

/-- In particular, for left multiplication by `ξ_j` we get the
expected differentiation in `x_j`. -/
public theorem S.freq_left (ha : P.S c a z x k m)
    (hh : P.K.Bd c h) (hx : x < P.d) (hz : P.K.Modt z.2) (i : Fin 3) :
    P.K.Negl (P.prod h (freq i) a z -
      (freq i z • a z - (Complex.I * (h : ℂ)) • StableAttractors.pd (.inl (sp i)) a z)) := /-impl-/ by
  have hs := slow_s ha hx
  have hd := ((P.K.pow_mag P.d).bd.mul hh).ofReal.modt
  refine (spatial.response hs i (freq_modt (z := z) hz i) hd).congr ?_
  evt [pd_s ha .zero i] with e
  rw [e, smul_smul, mul_assoc, ← Complex.ofReal_mul, widths, prod_eq]
  simp [freq, spatial, right, left, Dim.lift_zero, Join.m_scalar]

variable [Join A ℂ A]

public theorem S.pos_right (ha : P.S c a z x k m)
    (hh : P.K.Bd c h) (hk : k < -(P.d + c)) (hz : P.K.Modt z) (i : Fin 3)
    (hm : ∀ (u : A) (t : ℂ), Join.m u t = t • u := by intro u t; first | rfl | exact mul_comm u t) :
    P.K.Negl (P.prod h a (pos i) z -
      (pos i z • a z - (Complex.I * (h : ℂ)) • StableAttractors.pd (.inr i) a z)) := /-impl-/ by
  have hs := slow_t ha hh hk
  have hd := (P.K.pow_mag (-P.d)).bd.ofReal.modt
  refine (frequency.response hs i (pos_modt hz i) hd).congr ?_
  evt [pd_t ha hh .zero i] with e
  rw [e, smul_smul, mul_assoc, ← Complex.ofReal_mul, mul_comm _ (_ * h), widths, prod_eq]
  simp [pos, frequency, right, left, Dim.lift_sp, hm]

public theorem S.freq_right (ha : P.S c a z x k m)
    (hh : P.K.Bd c h) (hk : k < -(P.d + c)) (hz : P.K.Modt z.2) (i : Fin 3)
    (hm : ∀ (u : A) (t : ℂ), Join.m u t = t • u := by intro u t; first | rfl | exact mul_comm u t) :
    P.K.Negl (P.prod h a (freq i) z - freq i z • a z) := /-impl-/ by
  have h := frequency.marginal (slow_t ha hh hk)
  simpa [prod_eq, freq, right, left, hm, E_smul, frequency, -Complex.coe_smul] using
    (freq_modt (z := z) hz i).smul_negl_sub h

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Plan
