module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Focus.Tune
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Hamilton

/-!
# Choosing an exit sector

We want to arrive near the focus station, along its unstable branch, at
a transverse crossing back to the stable manifold. And the crossing must
be in the right sector to be accessible from the gates (matching the two
scales of the growth argument).

Use one more long link, at the *base* parameters. Solve for both position
endpoints at once, with two momentum mismatches, via the scaled limit and
choice of phase. Keep the length k of this link fixed from then on.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Focus
open Filter Set Fold Transmit
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox

namespace Sheet

variable (D : Sheet)

/-- Stable mismatch in the original station. -/
def test (p : Plane) (z : P4) :=
  D.A.v p z.1 - z.2

/-- Arrive on the unstable branch at x, then travel k more iterates (base parameters). -/
def post (k : ℕ) (x : Q) :=
  D.back k D.S.p0 (x, -D.A.v D.S.p0 x)

/-- Crossing from the unstable branch back to the stable manifold in k steps,
with starting position in the right sector and final position still near zero.
(Formulas for this, to be used with U a sufficiently small neighborhood.) -/
structure Crossing (η : ℝ) (U : Set Q) (k : ℕ) (x : Q) : Prop where
  start : x ∈ U
  d : 0 < -x 0
  e : 0 < -x 1
  sector : (-x 1) / (-x 0) < η
  shape : (-x 0) ^ 2 / (-x 1) < η
  finish : (D.post k x).1 ∈ U
  zero : D.test D.S.p0 (D.post k x) = 0
  trans : (fderiv ℝ (D.test D.S.p0 ∘ D.post k) x).IsInvertible

namespace Cross

/-! ## Limit equation -/

def coeff := (quadratic (D.toSlide.gap D.S.p0)) 1

def limit (φ : ℝ) (x : Q) :=
  pair (x 0 ^ 2) (x 0 ^ 2 * coeff D - x 1) + D.echo D.S.p0 φ 0

/-- A simple zero in the right sector, for a suitable phase. -/
private theorem zero {η : ℝ} (hη : 0 < η) :
    ∃ (φ : ℝ) (x : Q), 0 < -x 0 ∧ 0 < -x 1 ∧ (-x 0) ^ 2 < η * (-x 1) ∧
      limit D φ x = 0 := by
  obtain ⟨t, ht, ht'⟩ := exists_between hη
  let y := pair (-t) (-1 - t * coeff D)
  have hy : y ≠ 0 := fun h => ht.ne' (neg_eq_zero.mp (congrArg (fun z : Q => z 0) h))
  obtain ⟨φ, c, hc, hφ⟩ := ellipse D.recv_onto D.send_ne hy
  change D.echo D.S.p0 φ 0 = c • y at hφ
  refine ⟨φ, pair (-√(c * t)) (-c), ?_⟩
  simp only [pair₀, pair₁, neg_neg, Real.sq_sqrt (show 0 ≤ c * t by positivity)]
  refine ⟨by positivity, hc, by est [hc, ht'], ?_⟩
  rw [limit, pair₀, pair₁, neg_sq, Real.sq_sqrt (by positivity), hφ]
  apply eq_two <;> simp only [add_apply, pair₀, pair₁, smul_apply, y, zero_apply] <;> est

def jac (x v : Q) :=
  pair (2 * x 0 * v 0) ((2 * x 0 * v 0) * coeff D - v 1)

private theorem dx_limit (φ : ℝ) (x v : Q) :
    Dx x v (limit D φ) (jac D x v) := by
  have hi := dx_proj (Dx.id x v)
  have h : Dx x v (fun y : Q => y 0 ^ 2) (2 * x 0 * v 0) := by
    simp only [sq]
    exact ((hi 0).mul (hi 0)).congr (by est)
  exact (dx_pair h ((h.mul_const _).sub (hi 1))).add_const _

private theorem kernel {x v : Q} (hx : 0 < -x 0) (h : jac D x v = 0) : v = 0 := by
  have i : 2 * x 0 * v 0 = 0 := congrArg (fun z : Q => z 0) h
  have j : (2 * x 0 * v 0) * coeff D - v 1 = 0 := congrArg (fun z : Q => z 1) h
  rw [i, zero_mul, zero_sub, neg_eq_zero] at j
  exact eq_two ((mul_eq_zero.mp i).resolve_left (by est [hx])) j

def limitPair (φ : ℝ) (z : P4) := (limit D φ z.1, limit D φ z.2)

private theorem invertible (φ : ℝ) {x : Q} (hx : 0 < -x 0) :
    (fderiv ℝ (limitPair D φ) (x, x)).IsInvertible := by
  refine Symp.isInvertible_of_injective ((injective_iff_map_eq_zero _).mpr fun v h => ?_) rfl
  have hi := Dx.id (x, x) v
  have hh : Dx (x, x) v (limitPair D φ) (jac D x v.1, jac D x v.2) :=
    (hi.fst.nextMap (dx_limit ..)).prodMk (hi.snd.nextMap (dx_limit ..))
  rw [hh.eq] at h
  exact Prod.ext (kernel D hx (congrArg Prod.fst h)) (kernel D hx (congrArg Prod.snd h))

/-! ## Scaled mismatches -/

def scale (k : ℕ) := √(D.power k D.S.p0)

def pos (k : ℕ) (x : Q) := diag (scale D k) (scale D k ^ 2) x

def mismatch (k : ℕ) (z : P4) :=
  let x := pos D k z.1
  let y := pos D k z.2
  (D.power k D.S.p0)⁻¹ • (D.A.v D.S.p0 x + D.momentum k D.S.p0 (x, y))

def residual (k : ℕ) (z : P4) :=
  (mismatch D k z, mismatch D k (z.2, z.1))

private theorem positive (k : ℕ) : 0 < scale D k := Real.sqrt_pos.mpr (D.power_pos _ _)

private theorem scale_lim : Tendsto (scale D) atTop (𝓝 0) := by
  have h := D.cv_power.tendsto_center.sqrt
  rw [Real.sqrt_zero] at h
  exact h

private theorem cv_pos (x : Q) : CConv ω atTop x (pos D) (fun _ => 0) := by
  have h := (scale_lim D).pow 2
  rw [zero_pow (by decide)] at h
  exact (cv_diag (scale_lim D) h cConv_id).congr
    (.of_forall fun _ => rfl) (.of_forall fun _ => (diag_null _).symm)

private def nonlinear (k : ℕ) (x : Q) :=
  -(x 1) • e₁ + rem2 (D.toSlide.gap D.S.p0) (scale D k) (diag 1 (scale D k) x)

private theorem gap_scaled (k : ℕ) (x : Q) :
    D.toSlide.gap D.S.p0 (pos D k x) = D.power k D.S.p0 • nonlinear D k x := by
  have ht : scale D k ^ 2 = D.power k D.S.p0 := Real.sq_sqrt (D.power_pos _ _).le
  have hp : scale D k • diag 1 (scale D k) x = pos D k x := by
    rw [pos, smul_diag, mul_one, pow_two]
  rw [← hp, expand (positive D k).ne' (D.toSlide.gap D.S.p0), hp, D.good.jet.linear,
    D.good.jet.value, zero_add, nonlinear, pos, diag₁, ht, smul_add, smul_smul, mul_neg]
  rfl

private theorem split (k : ℕ) (z : P4) :
    mismatch D k z = nonlinear D k z.1 +
      D.normalized k D.S.p0 (pos D k z.1, pos D k z.2) := by
  have he := congrArg ((D.power k D.S.p0)⁻¹ • ·) (gap_scaled D k z.1)
  rw [inv_smul_smul₀ (D.power_pos _ _).ne'] at he
  dsimp only [mismatch, normalized]
  rw [← he, ← smul_add, Slide.gap, two_smul, add_assoc, add_sub_cancel]

private theorem cv_nonlinear (x : Q) :
    CConv ω atTop x (nonlinear D) (fun y => pair (y 0 ^ 2) (y 0 ^ 2 * coeff D - y 1)) := by
  have h₀ : quadratic (D.toSlide.gap D.S.p0) 0 = 1 := by
    rw [quadratic, smul_apply]
    change (2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ (D.toSlide.gap D.S.p0)) 0 ex ex 0 = 1
    rw [D.good.jet.quadratic, inv_mul_cancel₀ (by norm_num)]
  have hh : ContDiffAt ℝ ω (D.toSlide.gap D.S.p0) 0 :=
    ccomp (f := fun y => (D.S.p0, y)) D.smooth_slide_gap (contDiffAt_const.prodMk contDiffAt_id)
  have hc := cv_soft (cConv_fixed (hh.eventually (by simp))) (scale_lim D)
    (fun k => (positive D k).ne') (scale_lim D) x
  refine (((cv_proj cConv_id 1).neg.smul
    (cConv_const (tendsto_const_nhds (x := e₁)))).add hc).congr
      (.of_forall fun _ => rfl) (.of_forall fun y => ?_)
  apply eq_two <;>
    simp only [add_apply, smul_apply, e₁, pair₀, pair₁, h₀, coeff] <;> est

private theorem cv_residual (φ : ℝ) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ z,
      CConv ω atTop z (fun i => residual D (k i)) (limitPair D φ) := by
  obtain ⟨k, a, hk, ha, hr⟩ := dense_phase D.good.irrational φ
  have hc (z : P4) :
      CConv ω atTop z (fun i => mismatch D (k i)) (fun u => limit D φ u.1) := by
    have hi : CConv ω (atTop (α := ℕ)) z (fun _ y => y) (fun y => y) := cConv_id
    have hp := ((hi.fst.post (cv_pos D _)).prodMk (hi.snd.post (cv_pos D _))).reindex hk
    have h := D.cv_normalized hk (cConv_const (tendsto_const_nhds (x := D.S.p0)))
      (cConv_const ha) hp rfl rfl (.of_forall fun i _ => hr i)
    exact (((hi.fst.post (cv_nonlinear D _)).reindex hk).add h).congr
      (.of_forall fun _ => split ..) (.of_forall fun _ => rfl)
  refine ⟨k, hk, fun z => ?_⟩
  have hi : CConv ω (atTop (α := ℕ)) z (fun _ y => y) (fun y => y) := cConv_id
  exact (hc z).prodMk ((hi.snd.prodMk hi.fst).post (hc _))

/-! ## Transversality via the residual

A zero of (R₁,R₂), the two mismatches, is sought. If we feed in an
initial defect (scaled departure from unstable branch) R₁, the final mismatch on
the run taken from there will be R₂, since this is precisely the link.
Here one divides both mismatches by a common factor to get R₁,R₂.
Thus transversality in the pair of position variables is enough:
to see surjectivity to final mismatch from variation on the unstable
branch, in the linearization simply set the initial defect to zero
and prescribe the final mismatch arbitrarily.
-/

private theorem surj_test {X : P4 → Q} {R : P4 → P4} {z : P4} {F : P4 → Q} {a : ℝ}
    (ha : a ≠ 0)
    (hx : DifferentiableAt ℝ X z) (hr : DifferentiableAt ℝ R z)
    (hz : R z = 0) (hd : (fderiv ℝ R z).IsInvertible)
    (hf : DifferentiableAt ℝ F (X z, 0))
    (he : ∀ᶠ y in 𝓝 z, F (X y, a • (R y).1) = a • (R y).2) :
    (fderiv ℝ (fun x => F (x, 0)) (X z)).IsInvertible := by
  refine Symp.isInvertible_of_injective ((LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (fun x => F (x, 0)) (X z)).toLinearMap)).mpr fun v => ?_) rfl
  obtain ⟨u, hu⟩ := hd.surjective (0, a⁻¹ • v)
  refine ⟨fderiv ℝ X z u, ?_⟩
  have h := Dx.mk hr hu
  have hi := (Dx.fderiv hx u).prodMk ((h.fst.const_smul a).congr (smul_zero _))
  have j : Dx z u (fun y => F (X y, a • (R y).1)) v :=
    ((h.snd.const_smul a).congr (smul_inv_smul₀ ha _)).congr_of_eventuallyEq he
  have hdf := Dx.fderiv hf (fderiv ℝ X z u, 0)
  have hgoal := ((Dx.id (X z) (fderiv ℝ X z u)).prodMk
    (Dx.const _ _ (0 : Q))).nextMap hdf
  refine hgoal.eq.trans ?_
  refine (hi.nextMap (g := F) ?_).eq.symm.trans j.eq
  rw [hz, Prod.fst_zero, smul_zero]
  exact hdf

end Cross

/-! Smoothness used here and for the terminal passage. -/

theorem smooth_back (k : ℕ) (z : P4) :
    ContDiffAt ℝ ω (Function.uncurry (D.back k)) (D.S.p0, z) :=
  ((D.good.stable.family.trans (D.good.valid.family.iter k)).trans
    D.good.stable.family.symm).smooth z

theorem smooth_test {z : P4}
    (h : ContDiffAt ℝ ω (Function.uncurry D.A.v) (D.S.p0, z.1)) :
    ContDiffAt ℝ ω (Function.uncurry D.test) (D.S.p0, z) :=
  (ccomp h (contDiffAt_id.fst.prodMk contDiffAt_id.snd.fst)).sub contDiffAt_id.snd.snd

namespace Cross

private def vary (k : ℕ) (z : P4) :=
  D.back k D.S.p0 (z.1, z.2 - D.A.v D.S.p0 z.1)

private theorem vary_zero (k : ℕ) (x : Q) : vary D k (x, 0) = D.post k x := by
  simp only [vary, zero_sub, post]

private def Rel (k : ℕ) (z : P4) : Prop :=
  let w := vary D k (pos D k z.1, D.power k D.S.p0 • (residual D k z).1)
  w.1 = pos D k z.2 ∧ D.test D.S.p0 w = D.power k D.S.p0 • (residual D k z).2

private theorem eventually_rel (z : P4) :
    ∀ᶠ u in atTop ×ˢ 𝓝 z, Rel D u.1 u.2 := by
  have hi : CConv ω (atTop (α := ℕ)) z (fun _ y => y) (fun y => y) := cConv_id
  have hp := ((hi.fst.post (cv_pos D _)).prodMk (hi.snd.post (cv_pos D _))).tendsto
  refine ((tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds hp)).eventually D.spans).mono ?_
  rintro ⟨k, x, y⟩ h
  dsimp only at h
  dsimp only [Rel, vary, residual, mismatch]
  rw [smul_inv_smul₀ (D.power_pos _ _).ne', smul_inv_smul₀ (D.power_pos _ _).ne',
    add_sub_cancel_left, h]
  exact ⟨rfl, sub_neg_eq_add ..⟩

private theorem crossing_of_rel {k : ℕ} {z : P4}
    (hr : residual D k z = 0)
    (hd : (fderiv ℝ (residual D k) z).IsInvertible)
    (hs : ContDiffAt ℝ ω (residual D k) z)
    (hp : ContDiffAt ℝ ω (fun u : P4 => pos D k u.1) z)
    (he : ∀ᶠ u in 𝓝 z, Rel D k u)
    (h₁ : ContDiffAt ℝ ω (Function.uncurry D.A.v) (D.S.p0, pos D k z.1))
    (h₂ : ContDiffAt ℝ ω (Function.uncurry D.A.v) (D.S.p0, pos D k z.2)) :
    let x := pos D k z.1
    (D.post k x).1 = pos D k z.2 ∧ D.test D.S.p0 (D.post k x) = 0 ∧
      (fderiv ℝ (D.test D.S.p0 ∘ D.post k) x).IsInvertible := by
  have h := he.self_of_nhds
  simp only [Rel, hr, Prod.fst_zero, Prod.snd_zero, smul_zero] at h
  rw [← h.1] at h₂
  have hv : ContDiffAt ℝ ω (vary D k) (pos D k z.1, 0) :=
    ccomp (f := fun u : P4 => (D.S.p0, u.1, u.2 - D.A.v D.S.p0 u.1)) (D.smooth_back k _)
      (contDiffAt_const.prodMk (contDiffAt_id.fst.prodMk
        (contDiffAt_id.snd.sub (ccomp (f := fun u : P4 => (D.S.p0, u.1)) h₁
          (contDiffAt_const.prodMk contDiffAt_id.fst)))))
  have hf : ContDiffAt ℝ ω (D.test D.S.p0 ∘ vary D k) (pos D k z.1, 0) :=
    ccomp (f := fun u => (D.S.p0, vary D k u)) (D.smooth_test h₂) (contDiffAt_const.prodMk hv)
  have hi := surj_test (D.power_pos k D.S.p0).ne' (hp.differentiableAt (by simp))
    (hs.differentiableAt (by simp)) hr hd (hf.differentiableAt (by simp))
    (he.mono fun _ u => u.2)
  simp only [Function.comp_apply, vary_zero] at hi h
  exact ⟨h.1, h.2, hi⟩

private theorem geometry {k : ℕ → ℕ} {y : ℕ → Q} {x : Q} {η : ℝ}
    (hk : Tendsto k atTop atTop) (hy : Tendsto y atTop (𝓝 x))
    (h₁ : 0 < -x 0) (h₂ : 0 < -x 1) (hη : 0 < η) (hr : (-x 0) ^ 2 < η * (-x 1)) :
    ∀ᶠ i in atTop,
      let q := pos D (k i) (y i)
      0 < -q 0 ∧ 0 < -q 1 ∧ (-q 1) / (-q 0) < η ∧ (-q 0) ^ 2 / (-q 1) < η := by
  have hc (j : Fin 2) : Tendsto (fun i => -y i j) atTop (𝓝 (-x j)) :=
    ((EuclideanSpace.proj j).continuous.continuousAt.tendsto.comp hy).neg
  have hz := (scale_lim D).comp hk
  filter_upwards [
    (hc 0).eventually_const_lt h₁, (hc 1).eventually_const_lt h₂,
    ((hc 0).pow 2).eventually_lt ((hc 1).const_mul η) hr,
    (hz.mul (hc 1)).eventually_lt ((hc 0).const_mul η)
      (by rw [zero_mul]; exact mul_pos hη h₁)
  ] with i h₁' h₂' hr' hs'
  have hp := positive D (k i)
  simp only [pos, diag₀, diag₁, ← mul_neg]
  have hd := mul_pos hp h₁'
  have he := mul_pos (pow_pos hp 2) h₂'
  refine ⟨hd, he, (div_lt_iff₀ hd).mpr ?_, (div_lt_iff₀ he).mpr ?_⟩
  · rw [pow_two, mul_assoc, mul_left_comm η]
    exact mul_lt_mul_of_pos_left hs' hp
  · rw [mul_pow, mul_left_comm η]
    exact mul_lt_mul_of_pos_left hr' (pow_pos hp _)

private theorem germ {k : ℕ → ℕ} {y : ℕ → P4} {z : P4}
    (hk : Tendsto k atTop atTop) (hy : Tendsto y atTop (𝓝 z)) :
    ∀ᶠ i in atTop, ∀ᶠ u in 𝓝 (y i), Rel D (k i) u := by
  obtain ⟨s, hs, t, ht, h⟩ := mem_prod_iff.mp (eventually_rel D z)
  filter_upwards [hk hs, hy (eventually_eventually_nhds.mpr ht)] with i hi hi'
  exact Eventually.mono hi' fun u hu => @h (k i, u) ⟨hi, hu⟩

end Cross
open Cross

theorem crossing {η : ℝ} {U : Set Q} (hη : 0 < η) (hU : U ∈ 𝓝 0) :
    ∃ k x, D.Crossing η U k x := by
  obtain ⟨φ, x, h₁, h₂, hr, hx⟩ := Cross.zero D hη
  obtain ⟨k, hk, hc⟩ := cv_residual D φ
  specialize hc (x, x)
  let y := fun i => rootNear (residual D (k i)) (x, x)
  have hi := invertible D φ h₁
  obtain ⟨hy, hy'⟩ := root_ready hc (Prod.ext hx hx) hi
  change Tendsto y _ _ at hy
  have hd := (hc.fderiv (k' := ω) le_top).tendsto_apply hy
  have hp := (Cross.cv_pos D x).reindex hk
  have hpos (u : ℕ → Q) (hu : Tendsto u atTop (𝓝 x)) :
      ∀ᶠ i in atTop, pos D (k i) (u i) ∈ U ∧
        ContDiffAt ℝ ω (Function.uncurry D.A.v) (D.S.p0, pos D (k i) (u i)) :=
    (hp.tendsto_apply hu).eventually ((eventually_mem_set.mpr hU).and
      ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
        (D.good.stable.smooth.eventually (by simp))))
  have h : ∀ᶠ i in atTop, D.Crossing η U (k i) (pos D (k i) (y i).1) := by
    have hl : Tendsto (fun i => (y i).1) atTop (𝓝 x) := continuous_fst.continuousAt.tendsto.comp hy
    have hr' : Tendsto (fun i => (y i).2) atTop (𝓝 x) := continuous_snd.continuousAt.tendsto.comp hy
    filter_upwards [hy', hd.eventually (Symp.eventually_isInvertible hi),
      (tendsto_id.prodMk hy).eventually hc.eventually_contDiffAt,
      (tendsto_id.prodMk hl).eventually hp.eventually_contDiffAt,
      germ D hk hy, hpos _ hl, hpos _ hr',
      geometry D hk hl h₁ h₂ hη hr] with i h0 h1 h2 h3 h4 p q h5
    obtain ⟨he, hf, hg⟩ := crossing_of_rel D h0 h1 h2 (h3.comp _ contDiffAt_id.fst) h4 p.2 q.2
    obtain ⟨ha, hb, hc', hd'⟩ := h5
    exact ⟨p.1, ha, hb, hc', hd', he.symm ▸ q.1, hf, hg⟩
  obtain ⟨i, h⟩ := h.exists
  exact ⟨_, _, h⟩


/-! ## Combining tuning, growth and crossing

Apply the abstract gate launch. It's helpful now to express everything for
the actual soft system. Outputs are still in the original station chart.
-/

abbrev system (p : Plane) := Soft.T (D.m p) (D.b p)

def flip (p : Plane) : Bool → PC 2 ≃ PC 2
  | false => Equiv.refl _
  | true => Soft.rev (D.m p)

/-- From soft coordinates, walk (after possibly reversing) then read the endpoint
in original station coordinates. -/
def walk (p : Plane) (b : Bool) (t : ℕ) (z : PC 2) :=
  (D.A.g p).symm (pcIso 2 ((D.system p)^[t] (D.flip p b z)))

def endMap (p : Plane) (C : PC 2 ≃ PC 2) (G : GateTest 2) (b : Bool) (t : ℕ) :=
  D.walk p b t ∘ C ∘ G.box b

/-- The walk ends according to F: second argument is a free variable u,
first is an extra dependence x(d,u) with bounded C¹ norm. -/
def Strip (G : GateTest 2) (ε : ℝ) (p : Plane) (C : PC 2 ≃ PC 2) (F : P4 → P4) : Prop :=
  ∀ b : Bool, ∃ (t : ℕ) (a : Rn 2 × Q → Rn 2) (x : Rn 2 × Q → Q),
    Small 1 (G.D ×ˢ target) ε a ∧
    ∀ y ∈ G.D ×ˢ target, (x y, y.2) ∈ window ∧ DOne x y 1 ∧
      ∀ᶠ z in 𝓝 y, D.endMap p C G b t (z.1, a z) = F (x z, z.2)

/-- Strips with terminal prescription converging to a transverse crossing
(the dependence on x drops out in this limit). -/
structure Approach (G : GateTest 2) (k : ℕ) (ε : ℝ) (U : Set Q)
    (p : ℕ → Plane) (F : ℕ → P4 → P4) (f : Q → P4) : Prop where
  param : Tendsto p atTop (𝓝 D.S.p0)
  conv (x : Q) : CConv ω atTop (x, 0) F (fun z => f z.2)
  mem : (f 0).1 ∈ U
  contact : D.test D.S.p0 (f 0) = 0
  trans : (fderiv ℝ (D.test D.S.p0 ∘ f) 0).IsInvertible
  gates : ∀ᶠ i in atTop, ∃ C : PC 2 ≃ PC 2,
    G.Return k ε (std 2) (D.system (p i)) C ∧ D.Strip G ε (p i) C (F i)

/-- Prescription from the final run rectangle, followed by the extra crossing steps. -/
private def prescription (Z : Zoom) (X : Scale) (w : Vars) (p : Plane) (j : ℕ) (z : P4) :=
  D.back j p (w.frame (Z.targetQ X z.2, -Z.targetP X z.1 z.2))

private theorem walk_more (p : Plane) (b : Bool) (j t : ℕ) (z : PC 2) :
    D.walk p b (j + t) z = D.back j p (D.walk p b t z) := by
  unfold walk back passage
  rw [Function.iterate_add_apply, (D.pc_semiconj p).iterate_right j]
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  rfl

private theorem launched (G : GateTest 2) (k : ℕ) (ε : ℝ) (j : ℕ) :
    ∀ᶠ p in 𝓝 D.S.p0, ∀ (Z : Zoom) (X : Scale) (C₀ : PC 2 ≃ P4)
      (w : Vars) (n : ℕ) (_ : 0 < n) (_ : Z.T = D.raw n p w)
      (_ : G.Return k ε (Symp.canon Q) Z.M C₀ ∧ Z.Launch X G ε C₀),
      ∃ C : PC 2 ≃ PC 2, G.Return k ε (std 2) (D.system p) C ∧
        D.Strip G ε p C (D.prescription Z X w p j) := by
  filter_upwards [D.soft_chart, D.rev_soft] with p hc hr
  intro Z X C₀ w n hn hT h
  let L := Z.K.trans (D.toSoft p w)
  have hs : Function.Semiconj L Z.M ((D.system p)^[n]) := fun z => by
    rw [Equiv.trans_apply, Z.K_M, hT]
    exact D.raw_soft n p w _
  refine ⟨C₀.trans L, h.1.conj (pow_pos Z.pos _) (Z.K_chart.trans_one (hc w)) hn hs, fun b => ?_⟩
  obtain ⟨m, a, x, ha, hx⟩ := h.2 b
  have hflip (z : P4) : D.flip p b (L z) = L (prepare Z.A b z) := by
    cases b
    · rfl
    · change Soft.rev _ _ = D.toSoft p w (Z.K (rev ..))
      rw [Z.K_rev]
      exact hr w _
  refine ⟨j + n * m, a, x, ha, fun y hy => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hx y hy
  refine ⟨h₁, h₂, h₃.mono fun z hz => ?_⟩
  simp only [endMap, Function.comp_apply, Equiv.trans_apply]
  rw [walk_more, walk, hflip, Function.iterate_mul, ← hs.iterate_right m,
    Equiv.trans_apply, pc_toSoft, Equiv.symm_apply_apply, hz]
  rfl

private def cornerMap (d e : ℝ) (z : Q) := diag d e (center z)

private theorem corner_diff (d e : ℝ) (v : Q) :
    Dx 0 v (cornerMap d e) (diag d (e * √2) v) := by
  have hv := dx_proj (Dx.id 0 v)
  rw [diag, mul_assoc]
  exact dx_pair (((hv 0).sub_const 1).const_mul d)
    ((((hv 1).const_mul √2).sub_const 1).const_mul e)

private theorem corner_inv {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    (fderiv ℝ (cornerMap d e) 0).IsInvertible := by
  refine Symp.isInvertible_of_injective (fun x y h => ?_) rfl
  rw [(corner_diff ..).eq, (corner_diff ..).eq] at h
  exact (diagEquiv hd.ne' (mul_ne_zero he.ne' (by positivity))).injective h

theorem diff_of_inv {f : Q → Q} {x : Q} (h : (fderiv ℝ f x).IsInvertible) :
    DifferentiableAt ℝ f x := by
  by_contra hh
  rw [fderiv_zero_of_not_differentiableAt hh] at h
  exact e₀_ne (h.injective rfl)

private theorem via_corner {f : Q → Q} {d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (h : (fderiv ℝ f (cornerMap d e 0)).IsInvertible) :
    (fderiv ℝ (f ∘ cornerMap d e) 0).IsInvertible := by
  rw [fderiv_comp _ (diff_of_inv h) (corner_diff _ _ 0).diff]
  exact h.comp (corner_inv hd he)

private theorem cv_prescription
    {Z : ℕ → Zoom} {X : ℕ → Scale} {w : ℕ → Vars} {p : ℕ → Plane} {φ : ℝ}
    (hw : Tendsto w atTop (𝓝 (mid φ))) (hp : Tendsto p atTop (𝓝 D.S.p0))
    {G k ε C d e} (hr : Run G k ε C Z X d e)
    (hl : CConv ω atTop (pair (-d) (-e), 0) (fun i => (Z i).L)
      (fun z => D.A.v D.S.p0 z.1))
    (j : ℕ) (x : Q) :
    CConv ω atTop (x, 0) (fun i => D.prescription (Z i) (X i) (w i) (p i) j)
      (fun z => D.post j (cornerMap d e z.2)) := by
  have hm := (hr.targetP hl x).neg
  have hq : CConv ω (atTop (α := ℕ)) (x, (0 : Q))
      (fun _ z => cornerMap d e z.2) (fun z => cornerMap d e z.2) :=
    cv_diag tendsto_const_nhds tendsto_const_nhds
      (fixed_cConv (cd_center.comp contDiff_snd) _)
  have hcw : CConv ω atTop (x, (0 : Q)) (fun i _ => w i) (fun _ => mid φ) := cConv_const hw
  have hpos := Focus.cv_pos hcw hq
  have ha : CConv ω atTop (x, (0 : Q)) (fun i _ => (w i).angle) (fun _ => (mid φ).angle) :=
    cv_proj hcw.snd.fst 1
  have hy := (cConv_const hp).prodMk (hpos.prodMk ((cv_rot ha).clm_apply hm))
  simp only [angle_mid, pos_mid, rot_zero] at hy
  unfold prescription
  simp only [Vars.frame_apply, hr.targetQ]
  exact hy.post (cConv_fixed ((D.smooth_back _ _).eventually (by simp)))

theorem approach (hs : Stage.StaggeredSpec)
    (G : GateTest 2) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hA : Metric.closedBall 0 ε ⊆ G.A)
    {U : Set Q} (hU : U ∈ 𝓝 0) :
    ∃ p F f, D.Approach G k ε U p F f := by
  obtain ⟨r⟩ := D.resonance
  obtain ⟨η, hη, A, B, C, hR⟩ := r.tuning.reach hs G k hε hA
  have hv : ∀ᶠ x in 𝓝 0,
      CConv ω atTop (x, 0) (fun n => (r.zoom A B n).L) (fun z => D.A.v D.S.p0 z.1) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (r.link_lim A B).eventually
  obtain ⟨j, x, hx⟩ := D.crossing hη (inter_mem hU hv)
  obtain ⟨n, X, hn, hr⟩ := hR _ _ hx.d hx.e hx.sector hx.shape
  have hpair : pair (- -x 0) (- -x 1) = x := by rw [neg_neg, neg_neg, pair_eta]
  have hc : cornerMap (-x 0) (-x 1) 0 = x := (Run.corner ..).trans hpair
  let p := r.parameter A B ∘ n
  let w := r.solution A B ∘ n
  let Z := r.zoom A B ∘ n
  have hp : Tendsto p atTop (𝓝 D.S.p0) := (r.parameter_lim A B).comp hn
  have hw : Tendsto w atTop (𝓝 (mid r.φ)) := (r.solution_lim A B).comp hn
  refine ⟨p, fun i => D.prescription (Z i) (X i) (w i) (p i) j,
    D.post j ∘ cornerMap (-x 0) (-x 1),
    hp, D.cv_prescription hw hp hr ?_ j, ?_, ?_, ?_, ?_⟩
  · rw [hpair]
    exact hx.start.2.reindex hn
  · rw [Function.comp_apply, hc]
    exact hx.finish.1
  · rw [Function.comp_apply, hc]
    exact hx.zero
  · rw [← Function.comp_assoc]
    apply via_corner hx.d hx.e
    rw [hc]
    exact hx.trans
  · filter_upwards [hp.eventually (D.launched G k ε j), hr.success,
      hn.eventually (eventually_gt_atTop 0)] with i hl h hn'
    exact hl (Z i) (X i) C (w i) (n i) hn' (r.zoom_T ..) h

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Focus.Sheet
