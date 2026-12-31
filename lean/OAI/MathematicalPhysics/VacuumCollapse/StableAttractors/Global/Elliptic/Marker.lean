module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Elliptic

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Set Filter
open scoped ContDiff Topology

open Extensions

/-!
# A local marker for excluding Killing fields

Used in the exterior-background construction (cf. [V] P6.1).
Here we work infinitesimally at coordinate planes for an explicit
polynomial patch.

* `mark_rigid`: Killing covector has zero first jet at patch center.
  Apply `compatibility` on each coordinate plane where the other two
  coordinates are nonzero, to show tangency of the corresponding vector.
  In conjunction with `Killing.zero` (Geo.Tensor.Killing) for prolongation.

## Marker and rigidity
-/

local notation "I" => Fin 3
local notation "E" => X 3

private def t (x : E) := ∏ i, x i -- internal

/-- Euclidean metric plus a rank-one term `(xyz)^4` times all-ones. -/
def mark (x : E) : Mat 3 :=
  fun i j => Mat.one 3 i j + (∏ k, x k)^4

theorem mark_pos (x : E) : (mark x).PosDef := /-impl-/ by
  constructor
  · intro i j
    simp only [mark]
    rw [Mat.PosDef.one.symm]
  intro v hv
  have : (mark x).bil v v = (Mat.one 3).bil v v + t x ^ 4 * (∑ i, v i)^2 := by
    simp only [Mat.bil, mark, t, add_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [this]
  exact add_pos_of_pos_of_nonneg (Mat.PosDef.one.pos _ hv) (by positivity)

-- begin internal

private theorem smooth_t : ContDiff ℝ ∞ t := by
  unfold t
  fun_prop

-- end internal

theorem mark_smooth : ContDiff ℝ ∞ mark := /-impl-/
  contDiff_pi.mpr fun _ => contDiff_pi.mpr fun _ => contDiff_const.add (smooth_t.pow _)

variable {h : E → Mat 3} {Y : E → E} {f : E → ℝ}

-- begin internal

variable {x : E}

/-- First derivative after factoring a power of t. -/
private def lower (r : ℕ) (w : E → ℝ) (i : I) (x : E) : ℝ :=
  (r + 1 : ℝ) * pd i t x * w x + t x * pd i w x

private theorem lower_reg {w : E → ℝ} (r : ℕ) (n : ℕ∞)
    (hw : CAt (n + 1) w x) (i : I) :
    CAt n (lower r w i) x :=
  let ht : CAt ⊤ t x := smooth_t.contDiffAt
  ((contDiffAt_const.mul (ht.pd i le_top)).mul (hw.lower le_self_add)).add
    ((ht.lower le_top).mul (hw.pd i le_rfl))

private theorem lower_eq {w : E → ℝ} (r : ℕ)
    (hw : CAt 1 w x) (i : I) :
    pd i (fun y => t y ^ (r+1) * w y)
      =ᶠ[𝓝 x] fun y => t y ^ r * lower r w i y := by
  filter_upwards [hw.ev (by decide)] with y hy
  have ht : DifferentiableAt ℝ t y := smooth_t.contDiffAt.differentiableAt (by simp)
  rw [pd_mul (f := fun z => t z ^ (r+1)) _ (ht.pow _) hy.diff1, pd_scalar _ (hasDerivAt_pow _ _) ht]
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, lower, pow_succ]
  ring

private theorem triple {w : E → ℝ} (hw : CAt 3 w x) (ht : t x = 0) (a b c : I) :
    pds [a, b, c] (fun y => t y ^ 3 * w y) x =
      6 * pd a t x * pd b t x * pd c t x * w x := by
  have h1 := lower_reg 2 2 hw c
  have h2 := lower_reg 1 1 h1 b
  refine ((pd_congr a ((pd_congr_ev b (lower_eq 2 (hw.lower (by decide)) c)).trans
    (lower_eq 1 (h1.lower (by decide)) b))).trans (lower_eq 0 h2 a).self_of_nhds).trans ?_
  simp only [pow_zero, lower, ht]
  ring

private theorem compatibility_aux {V : I → E → ℝ} (hV : ∀ i, CAt 4 (V i) x)
    (a b c d : I) :
    let D := fun i j k l => pds [d, i, j, k] (V l) x
    (D a a b c + D a a c b) - (D a b a c + D a b c a) -
      (D a c a b + D a c b a) + (D b c a a + D b c a a) = 0 := by
  intro D
  have bc (i j k l : I) : D i j k l = D i k j l :=
    pds_perm (.cons _ (.cons _ (.swap _ _ _))) (hV _)
  have ab (i j k l : I) : D i j k l = D j i k l :=
    pds_perm (.cons _ (.swap _ _ _)) (hV _)
  rw [bc a a b c, bc a a c b, bc a c b a, bc b c a a, ab b a c a]
  ring

/-- Flat compatibility. At a point where `t = 0` and dt is in a single
coordinate direction a and nonzero, a symmetric-gradient-plus-trace
of form t³w must have the transverse mixed component of w zero.

Indeed differentiate the Saint-Venant compatibility identity once.
The trace contributions yield a mixed third derivative that must agree
irrespective of which index is used as the leading derivative. -/
private theorem compatibility {a b c : I} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ht : t x = 0) (ha : pd a t x ≠ 0) (hb : pd b t x = 0) (hc : pd c t x = 0)
    {V : I → E → ℝ} {ψ : E → ℝ} {w : I → I → E → ℝ}
    (hV : ∀ i, CAt 4 (V i) x) (hψ : CAt 3 ψ x) (hw : ∀ i j, CAt 3 (w i j) x)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, pd i (V j) y + pd j (V i) y =
      Mat.one 3 i j * ψ y + t y ^ 3 * w i j y) :
    w b c x = 0 := by
  let D (d i j k l : I) := Mat.one 3 k l * pds [d, i, j] ψ x +
      6 * pd d t x * pd i t x * pd j t x * w k l x
  have eqn (d i j k l : I) :
      D d i j k l = pds [d, i, j, k] (V l) x + pds [d, i, j, l] (V k) x := by
    let L : ℝ →L[ℝ] ℝ := (ContinuousLinearMap.mul ℝ ℝ) (Mat.one 3 k l)
    have ht' : CAt 3 (fun y => t y ^ 3 * w k l y) x :=
      ((CAt.lower smooth_t.contDiffAt le_top).pow _).mul (hw _ _)
    have h : (fun y => L (ψ y) + t y ^ 3 * w k l y)
        =ᶠ[𝓝 x] fun y => pd k (V l) y + pd l (V k) y :=
      he.mono fun _ hy => (hy k l).symm
    have hpd i j : CAt 3 (pd i (V j)) x := (hV j).pd i le_rfl
    have hp := pds_congr [d, i, j] h
    rw [pds_add [d, i, j] (hψ.clm L) ht', pds_add [d, i, j] (hpd _ _) (hpd _ _),
      triple (hw _ _) ht, pds_clm L [d, i, j] hψ] at hp
    exact hp
  have sv (i j k d : I) :
      D d i i j k - D d i j i k - D d i k i j + D d j k i i = 0 := by
    simp only [eqn]
    exact compatibility_aux hV i j k d
  have hy := sv b a c b
  simp only [D, Mat.one, one_mul, hb, ite_eq_right ac, ite_eq_right bc, ite_eq_right ab.symm, ite_true,
    mul_zero, zero_mul, add_zero, sub_zero, zero_add] at hy
  have hy' : pds [a, b, c] ψ x = 0 := (pds_perm (.swap _ _ [c]) hψ).trans hy
  have hx := sv a b c a
  simp only [D, Mat.one, hb, hc, ite_eq_right bc, ite_eq_right ac, ite_eq_right ab, ite_true, hy',
    mul_zero, zero_mul, zero_add, sub_zero, add_zero] at hx
  exact (mul_eq_zero.mp hx).resolve_left (by positivity)

private theorem plane_dt (i : I) (hi : x i = 0) (hx : ∀ j ≠ i, x j ≠ 0) :
    t x = 0 ∧ pd i t x ≠ 0 ∧ ∀ j ≠ i, pd j t x = 0 := by
  let f : E → ℝ := fun y => ∏ j ∈ Finset.univ.erase i, y j
  have hf : DifferentiableAt ℝ f x := by unfold f; fun_prop
  have he : t = fun y => y i * f y := by
    funext y
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hp j : pd j t x = (if i = j then 1 else 0) * f x := by
    rw [he, pd_mul _ (by fun_prop) hf,
      pd_apply _ (f := fun y => y) differentiableAt_id, pd_id, axis_apply, hi, zero_mul, add_zero]
  constructor
  · simp only [he, hi, zero_mul]
  constructor
  · rw [hp, ite_eq_left rfl, one_mul]
    exact Finset.prod_ne_zero_iff.mpr fun j hj => hx j (Finset.mem_erase.mp hj).1
  · intro j hj
    rw [hp, ite_eq_right hj.symm, zero_mul]

private def raise (h : E → Mat 3) (Y : E → E) (k : I) (y : E) : ℝ :=
  (h y).inv.mv (Y y) k

private theorem christ_raise (hs : (h x).Symm) (i j : I) :
    2 * ∑ k, christ h x k i j * Y x k =
    ∑ l, (pd i h x j l + pd j h x i l - pd l h x i j) * raise h Y l x := by
  simp only [christ, Finset.sum_mul, raise, Mat.mv, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hs.inv k l]
  ring

private theorem pd_mark (i j k : I) :
    pd i mark x j k = 4 * t x ^ 3 * pd i t x := by
  have h : DifferentiableAt ℝ mark x := mark_smooth.contDiffAt.differentiableAt (by simp)
  rw [← pd_apply i h j, ← pd_apply i (show DifferentiableAt ℝ (fun x => mark x j) x by fun_prop) k]
  change pd i (fun x => _ + t x ^ 4) x = _
  have ht := smooth_t.contDiffAt (x := x) |>.differentiableAt (by simp)
  rw [pd_add _ (by fun_prop) (by fun_prop), pd_const, zero_add,
      pd_scalar _ (hasDerivAt_pow _ _) ht]
  norm_num

private theorem raise_eq (he : h x = f x • mark x) (hp : 0 < f x) (j : I) :
    Y x j = f x * (∑ k, mark x j k * raise h Y k x) := by
  have hd := (he.symm ▸ (mark_pos x).smul hp : (h x).PosDef).det
  calc
    _ = ∑ k, h x j k * raise h Y k x :=
      congrFun (Mat.mv_inv_mv hd _).symm j
    _ = _ := by simp only [he, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

section
variable (R : I → E → ℝ)

private def ps (f : E → ℝ) (x : E) : ℝ :=
  -(∑ k, pd k f x * R k x) / f x

private def err (ψ : E → ℝ) (i j : I) (x : E) : ℝ :=
  t x * ψ x + ∑ k, (4 * (pd i t x + pd j t x - pd k t x)) * R k x

end

-- The Killing equation forces the flat strain of V = Y/f to be
-- pure trace plus O(t³). Its leading trace-free part detects R.

private theorem rewrite_kill (hf : CAt 1 f x) (hp : 0 < f x)
    (he : h =ᶠ[𝓝 x] fun y => f y • mark y)
    (hY : CAt 1 Y x) (i j : I)
    (hk : pd i Y x j + pd j Y x i = 2 * ∑ k, christ h x k i j * Y x k) :
    let R := raise h Y
    let ψ := ps R f
    let V := fun j y => Y y j / f y
    pd i (V j) x + pd j (V i) x = Mat.one 3 i j * ψ x + t x ^ 3 * err R ψ i j x := by
  intro R ψ V
  have hpos := (he.self_of_nhds.symm ▸ (mark_pos x).smul hp : (h x).PosDef)
  have dm := mark_smooth.contDiffAt (x := x) |>.differentiableAt (by simp)
  have dh (i j k : I) :
      pd i h x j k = pd i f x * mark x j k + f x * (4 * t x ^ 3 * pd i t x) := by
    rw [pd_congr i he, pd_smul i hf.diff1 dm]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pd_mark]
  have dy (i j : I) :
      pd i Y x j = pd i f x * V j x + f x * pd i (V j) x := by
    have eq : (fun y => Y y j) =ᶠ[𝓝 x] fun y => f y * V j y :=
      (hf.continuousAt.eventually_ne hp.ne').mono fun _ h => (mul_div_cancel₀ _ h).symm
    have hv : CAt 1 (V j) x := (CAt.pi_iff.mp hY j).div hf hp.ne'
    rw [← pd_apply i hY.diff1, pd_congr i eq, pd_mul i hf.diff1 hv.diff1]

  apply mul_left_cancel₀ hp.ne'
  calc
    _ = (pd i Y x j + pd j Y x i) - pd i f x * V j x - pd j f x * V i x := by
      rw [dy i j, dy j i]
      ring
    _ = -(∑ k, pd k f x * R k x) * mark x i j +
        f x * t x ^ 3 * ∑ k, (4 * (pd i t x + pd j t x - pd k t x)) * R k x := by
      have v j : V j x = ∑ k, mark x j k * R k x := by
        rw [show V j x = Y x j / f x from rfl, raise_eq (Y := Y) he.self_of_nhds hp,
          mul_div_cancel_left₀ _ hp.ne']
      rw [hk, christ_raise hpos.symm, v, v, neg_mul]
      simp only [dh, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [R]
      ring
    _ = _ := by
      rw [show -(∑ k, pd k f x * R k x) = ψ x * f x from
        (div_mul_cancel₀ _ hp.ne').symm]
      rw [show mark x i j = Mat.one 3 i j + t x ^ 4 from rfl]
      unfold err
      ring

private theorem plane_vanish (a : I) (hi : x a = 0) (hx : ∀ j ≠ a, x j ≠ 0)
    (hf : CAt 4 f x) (hp : 0 < f x) (he : h =ᶠ[𝓝 x] fun y => f y • mark y)
    (hinv : CAt 4 (fun y => (h y).inv) x) (hY : CAt 4 Y x)
    (hk : ∀ᶠ y in 𝓝 x, ∀ i j, pd i Y y j + pd j Y y i =
      2 * ∑ k, christ h y k i j * Y y k) :
    Y x a = 0 := by
  obtain ⟨b, c, hab, hac, hbc⟩ := (show ∀ a : I, ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c by decide) a
  obtain ⟨ht, ha, hbc0⟩ := plane_dt a hi hx
  let R := raise h Y
  let ψ := ps R f
  have hR' k : CAt 3 (R k) x :=
    (show CAt 4 (R k) x from ContDiffAt.sum (s := Finset.univ) fun i _ =>
      (CAt.pi_iff.mp (CAt.pi_iff.mp hinv k) i).mul (CAt.pi_iff.mp hY i)).lower (by decide)
  have hψ : CAt 3 ψ x :=
    (ContDiffAt.sum fun i _ => (hf.pd i le_rfl).mul (hR' i)).neg.div
      (hf.lower (by decide)) hp.ne'
  have ct : CAt 4 t x := CAt.lower smooth_t.contDiffAt le_top
  have ct' i : CAt 3 (pd i t) x := ct.pd i le_rfl

  have hw i j : CAt 3 (err R ψ i j) x := by
    refine ((ct.lower (show (3 : ℕ∞) ≤ 4 by decide)).mul hψ).add (ContDiffAt.sum ?_)
    exact fun k _ => (contDiffAt_const.mul (((ct' i).add (ct' j)).sub (ct' k))).mul (hR' k)
  have ez : err R ψ b c x = 0 := by
    refine compatibility hab hac hbc ht ha (hbc0 _ hab.symm) (hbc0 _ hac.symm)
      (fun j => (CAt.pi_iff.mp hY j).div hf hp.ne') hψ hw ?_
    filter_upwards [hf.ev (by decide), hf.continuousAt.eventually (lt_mem_nhds hp),
      he.eventually_nhds, hY.ev (by decide), hk] with y h1 h2 h3 h4 h5
    exact fun i j => rewrite_kill (h1.lower (by decide)) h2 h3 (h4.lower (by decide)) i j (h5 i j)
  simp only [err, ht, zero_mul, zero_add, hbc0 _ hab.symm, hbc0 _ hac.symm, zero_sub] at ez
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)
    (fun j _ hj => by rw [hbc0 j hj, neg_zero, mul_zero, zero_mul])] at ez
  have hzero : raise h Y a x = 0 :=
    (mul_eq_zero.mp ez).resolve_left (mul_ne_zero (by norm_num) (neg_ne_zero.mpr ha))
  rw [raise_eq (Y := Y) he.self_of_nhds hp]
  unfold t at ht
  simp [mark, Mat.one, ht, hzero]

private theorem plane_completion (a : I) {u : E → ℝ} (hu : CAt 1 u 0)
    (he : ∀ᶠ x in 𝓝 0, x a = 0 → (∀ j ≠ a, x j ≠ 0) → u x = 0) :
    u 0 = 0 ∧ ∀ i ≠ a, pd i u 0 = 0 := by
  have hz : ∀ᶠ x in 𝓝 0, x a = 0 → u x = 0 := by
    filter_upwards [hu.ev (by decide), he.eventually_nhds] with x hx ex z
    have hc : x ∈ closure (Set.pi Set.univ (fun j => if j = a then {0} else {0}ᶜ)) := by
      refine mem_closure_pi.mpr fun j _ => ?_
      split
      · subst j; exact subset_closure z
      · rw [closure_compl_singleton]; exact mem_univ _
    by_contra ne
    apply mem_closure_iff_frequently.mp hc
    filter_upwards [hx.continuousAt.eventually_ne ne, ex] with y ny ey hy
    apply ny
    exact ey (by simpa using hy a trivial) (fun j hj => by simpa [hj] using hy j trivial)
  refine ⟨hz.self_of_nhds rfl, ?_⟩
  intro i hi
  refine (hu.diff1.along_line (axis E i)).unique
    ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq ?_)
  have ht : Tendsto (fun r : ℝ => 0 + r • axis E i) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul, add_zero] using (hasDerivAt_affine 0 (axis E i) 0).continuousAt.tendsto
  filter_upwards [ht.eventually hz] with r hr
  exact hr (by simp [axis_apply, hi.symm])

-- end internal

/-- The first jet at the marker center of any local Killing covector
for any conformal rescaling of the marker metric is zero. -/
theorem mark_rigid
    (hf : CAt 4 f 0) (hp : 0 < f 0) (he : h =ᶠ[𝓝 0] fun y => f y • mark y)
    (hinv : CAt 4 (fun y => (h y).inv) 0) (hY : CAt 4 Y 0)
    (hk : ∀ᶠ y in 𝓝 0, ∀ i j, pd i Y y j + pd j Y y i =
      2 * ∑ k, christ h y k i j * Y y k) :
    Y 0 = 0 ∧ ∀ i, pd i Y 0 = 0 := /-impl-/ by
  have p (a : I) : Y 0 a = 0 ∧ ∀ i ≠ a, pd i (fun y => Y y a) 0 = 0 := by
    refine plane_completion a ((CAt.pi_iff.mp hY a).lower (by decide)) ?_
    filter_upwards [hf.ev (by decide), hf.continuousAt.eventually (lt_mem_nhds hp),
      he.eventually_nhds, hinv.ev (by decide), hY.ev (by decide), hk.eventually_nhds]
      with x h1 h2 h3 h4 h5 h6
    exact fun hi hx => plane_vanish a hi hx h1 h2 h3 h4 h5 h6
  have z : Y 0 = 0 := funext fun a => (p a).1
  refine ⟨z, fun i => funext fun a => ?_⟩
  by_cases w : i = a
  · subst i
    have e := hk.self_of_nhds a a
    simp only [z, Pi.zero_apply, mul_zero, Finset.sum_const_zero, ← two_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  · rw [← pd_apply i (hY.diff (by decide))]
    exact (p a).2 i w

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Elliptic
