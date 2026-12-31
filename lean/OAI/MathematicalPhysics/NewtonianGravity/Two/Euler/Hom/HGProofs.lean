module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Hom.HGSpec
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Hom.Projection
import OAI.MathematicalPhysics.NewtonianGravity.Two.Hyp.Hyperbolic
import OAI.MathematicalPhysics.NewtonianGravity.Est

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Hom
open Real Filter Set
open scoped Topology

section

def kepler (v s x y : ℝ) : ℝ :=
  v*(x^2 - y^2) + 2*s*x*y

def boundary (r v s : ℝ) (z : W) : ℝ :=
  2 * (z.2.1*z.2.2 + z.1.1*z.1.2)
  + r * kepler v s z.2.1 z.1.1

/-! ## Monotonicity -/

lemma d_kepler {v s x y : ℝ → ℝ} {t k l : ℝ}
    (hv : HasDerivAt v ((s t)^2) t) (hs : HasDerivAt s (-(s t) * v t) t)
    (h : (v t)^2 + (s t)^2 = 1)
    (hx : HasDerivAt x ((-(3/2 * v t) * x t + 2*k) + 2*s t*y t) t)
    (hy : HasDerivAt y ((-(3/2 * v t) * y t + 2*l) - 2*s t*x t) t) :
    HasDerivAt (fun z => kepler (v z) (s z) (x z) (y z))
      (-3*((x t)^2 - (y t)^2) +
        4 * (k * (v t*x t+s t*y t) + l * (s t*x t-v t*y t))) t := by
  refine ((hv.fun_mul ((hx.fun_pow 2).sub (hy.fun_pow 2))).add
    (((hs.const_mul 2).fun_mul hx).fun_mul hy)).congr_deriv ?_
  simp only [Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [← one_mul (-3), ← h]
  est

lemma d_kepler_total {v s x y k l : ℝ → ℝ} {t r k₁ k₂ : ℝ}
    (hv : HasDerivAt v ((s t)^2) t) (hs : HasDerivAt s (-(s t) * v t) t)
    (h : (v t)^2 + (s t)^2 = 1)
    (hx : HasDerivAt x ((-(3/2 * v t) * x t + 2*k t) + 2*s t*y t) t)
    (hy : HasDerivAt y ((-(3/2 * v t) * y t + 2*l t) - 2*s t*x t) t)
    (hk : HasDerivAt k (((k₁-1)*x t + 3/2 * v t * k t) + 2*s t*l t) t)
    (hl : HasDerivAt l (((k₂-1)*y t + 3/2 * v t * l t) - 2*s t*k t) t)
    (e₁ : k₁ = 3/2 * (1+r)) (e₂ : k₂ = 3/2 * (1-r)) :
    HasDerivAt (fun z => 2 * (x z*k z + y z*l z) + r*kepler (v z) (s z) (x z) (y z))
      (4*((k t)^2 + (l t)^2) + ((x t)^2 + (y t)^2) +
        4*r*(k t*(v t*x t+s t*y t) + l t*(s t*x t-v t*y t))) t := by
  have d := d_kepler hv hs h hx hy
  refine ((((hx.fun_mul hk).add (hy.fun_mul hl)).const_mul 2).add (d.const_mul r)).congr_deriv ?_
  rw [e₁, e₂]
  est

lemma interpol (r k x : ℝ) (hp : 0 ≤ (1+r)/2) (hm : 0 ≤ (1-r)/2) :
    0 ≤ 4*k^2 + x^2 + 4*r*(k*x) := by
  have e : 4*k^2 + x^2 + 4*r*(k*x) = (1+r)/2 * (2*k+x)^2 + (1-r)/2 * (2*k-x)^2 := by est
  rw [e]
  exact add_nonneg (mul_nonneg hp (sq_nonneg _)) (mul_nonneg hm (sq_nonneg _))

lemma nonneg_total (r k l x y v s : ℝ) (hp : 0 ≤ (1+r)/2) (hm : 0 ≤ (1-r)/2)
    (h : v^2 + s^2 = 1) :
    0 ≤ 4*(k^2+l^2) + (x^2+y^2) + 4*r*(k*(v*x+s*y)+l*(s*x-v*y)) := by
  have e : (v*x+s*y)^2 + (s*x-v*y)^2 = x^2+y^2 := by
    rw [← one_mul (x^2+y^2), ← h]
    est
  rw [← e, mul_add 4, mul_add (4*r), add_add_add_comm (4*k^2), add_add_add_comm]
  exact add_nonneg (interpol _ _ _ hp hm) (interpol _ _ _ hp hm)

structure Ell (o : PFrame) (r : ℝ) : Prop where
  good : o.Good
  p : 0 < o.k₁
  q : 0 < o.k₂
  left : o.k₁ = 3/2 * (1+r)
  right : o.k₂ = 3/2 * (1-r)

variable {o : PFrame} {r j : ℝ} (e : Ell o r)

include e in
lemma mono {z : ℝ → W} (hz : (Track.turn o.b j).Solution o z) :
    Monotone (fun t => boundary r (tanh t) (cosh t)⁻¹ (z t)) := by
  have h t := Hyp.tanh_sq_add_sech_sq t
  have hd t := d_kepler_total
    (x := fun u => (z u).2.1) (y := fun u => (z u).1.1)
    (k := fun u => (z u).2.2) (l := fun u => (z u).1.2)
    (k₁ := o.k₁) (k₂ := o.k₂)
    (Hyp.hasDerivAt_tanh t) (Hyp.hasDerivAt_sech t) (h t)
    (hz t).snd.fst (hz t).fst.fst (hz t).snd.snd (hz t).fst.snd e.left e.right
  refine monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => ?_
  unfold boundary
  rw [(hd t).deriv]
  exact nonneg_total _ _ _ _ _ _ _ (by est [e.p, e.left]) (by est [e.q, e.right]) (h t)

/-! ## Limiting signs -/

def normW (b : ℝ) (z : W) : W := (normPair b z.1, normPair b z.2)

lemma gap {k u : ℝ} (hp : 0 < k) (hl : k < 3) (hu : k = 3/2 * (1+u)) :
    (3/2 - μ k) + u < 0 := by
  have h : 3/2 + u < μ k := by
    apply lt_sqrt_of_sq_lt
    est [hp, hl, hu]
  est [h]

/-- Decaying pair at sign s. -/
lemma decaying {s : Side} {k b : ℝ} (hb : 0 < b) (hp : 0 < k)
    {z : Pair} (hz : (saddle s b k z).1 = 0) :
    (normPair b z).2 = s.time 1 / 2 * ((3/2 - μ k) * (normPair b z).1) ∧
    ((normPair b z).1 = 0 → z = 0) := by
  have hk : -1/8 < k := by est [hp]
  let x := saddle s b k z
  have hz' : x.1 = 0 := hz
  have h : normPair b z = (saddle s 1 k).symm x := by
    unfold x
    rw [← saddle_normPair _ hb hk, ContinuousLinearEquiv.symm_apply_apply]
  rw [h, saddle_symm_apply s zero_lt_one hk, hz', zero_add]
  dsimp only
  refine ⟨by est, fun h2 => (saddle s b k).injective ?_⟩
  rw [map_zero]
  exact Prod.ext hz h2

lemma signs {p x y g f : ℝ} (hsq : p^2 = 1)
    (h : g+r < 0) (k : f-r < 0) (hne : x = 0 → y ≠ 0) :
    p * boundary r p 0 ((y, p/2*(f*y)), (x, p/2*(g*x))) < 0 := by
  have he : p * boundary r p 0 ((y, p/2*(f*y)), (x, p/2*(g*x))) =
      (g+r)*x^2 + (f-r)*y^2 := by
    rw [← one_mul ((g+r)*x^2 + _), ← hsq]
    dsimp only [boundary, kepler]
    est
  rw [he]
  by_cases hx : x = 0
  · rw [hx, sq (0 : ℝ), mul_zero, mul_zero, zero_add]
    exact mul_neg_of_neg_of_pos k (sq_pos_of_ne_zero (hne hx))
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos h (sq_pos_of_ne_zero hx))
      (mul_nonpos_of_nonpos_of_nonneg k.le (sq_nonneg y))

include e in
lemma end_sign {s : Side} {z : W} (nz : z ≠ 0) (hz : Cone o s 0 z) :
    s.time 1 * boundary r (s.time 1) 0 (normW o.b z) < 0 := by
  rw [Cone, zero_mul, norm_le_zero_iff, groups_apply] at hz
  obtain ⟨h, hx⟩ := decaying (z := z.2) e.good.b_pos e.p (congrArg Prod.snd hz)
  obtain ⟨k, hy⟩ := decaying (z := z.1) e.good.b_pos e.q (congrArg Prod.fst hz)
  have h1 := gap e.p (by est [e.left, e.right, e.q]) e.left
  have h2 := gap (u := -r) e.q (by est [e.left, e.right, e.p])
    (by rw [e.right, sub_eq_add_neg])
  have g := signs ((time_sq s 1).trans (one_pow _)) h1 h2
    (fun a b => nz (Prod.ext (hy b) (hx a)))
  rw [← h, ← k] at g
  exact g

/-! ## Persisting signs by compactness -/

lemma boundary_smul (r v s c : ℝ) (z : W) :
    boundary r v s (c • z) = c^2 * boundary r v s z := by
  simp only [boundary, kepler, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  est

lemma normPair_smul (b c : ℝ) (z : Pair) :
    normPair b (c • z) = c • normPair b z :=
  Prod.ext rfl (mul_div_assoc _ _ _)

lemma normW_smul (b c : ℝ) (z : W) :
    normW b (c • z) = c • normW b z :=
  Prod.ext (normPair_smul ..) (normPair_smul ..)

lemma cone_smul {s : Side} {ε : ℝ} {z : W} (hz : Cone o s ε z) (c : ℝ) :
    Cone o s ε (c • z) := by
  rw [Cone, map_smul, Prod.smul_fst, Prod.smul_snd, norm_smul, norm_smul, mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)

lemma normPair_cont (b : ℝ) : Continuous (normPair b) :=
  continuous_fst.prodMk (continuous_snd.div_const b)

lemma normW_cont (b : ℝ) : Continuous (normW b) :=
  ((normPair_cont b).comp continuous_fst).prodMk ((normPair_cont b).comp continuous_snd)

lemma boundary_cont {X : Type*} [TopologicalSpace X]
    (r : ℝ) {v l : X → ℝ} {z : X → W}
    (hv : Continuous v) (hl : Continuous l) (hz : Continuous z) :
    Continuous (fun x => boundary r (v x) (l x) (z x)) :=
  (((hz.snd.fst.mul hz.snd.snd).add (hz.fst.fst.mul hz.fst.snd)).const_mul 2).add
    (((hv.mul ((hz.snd.fst.pow 2).sub (hz.fst.fst.pow 2))).add
      (((hl.const_mul 2).mul hz.snd.fst).mul hz.fst.fst)).const_mul r)

include e in
lemma persist (s : Side) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), s.time 1, (0 : ℝ)),
      ∀ z, z ≠ 0 → Cone o s p.1 z →
      s.time 1 * boundary r p.2.1 p.2.2 (normW o.b z) < 0 := by
  let D := {p : (ℝ × ℝ × ℝ) × W | Cone o s p.1.1 p.2}
  let G := {p : (ℝ × ℝ × ℝ) × W |
    s.time 1 * boundary r p.1.2.1 p.1.2.2 (normW o.b p.2) < 0}
  have hd : IsClosed D := by
    have c := (groups o s).continuous.comp
      (continuous_snd (X := ℝ × ℝ × ℝ))
    exact isClosed_le c.fst.norm (continuous_fst.fst.mul c.snd.norm)
  have hg : IsOpen G :=
    isOpen_lt ((boundary_cont r continuous_fst.snd.fst continuous_fst.snd.snd
      ((normW_cont o.b).comp continuous_snd)).const_mul _) continuous_const
  have hi : {(0, s.time 1, 0)} ×ˢ Metric.sphere 0 1 ⊆ Dᶜ ∪ G := by
    rintro ⟨p, z⟩ ⟨hp, hz⟩
    rcases mem_singleton_iff.mp hp with rfl
    exact imp_iff_not_or.mp (end_sign e (by
      intro h
      rw [h, Metric.mem_sphere, dist_self] at hz
      exact zero_ne_one hz))
  obtain ⟨u, v, ou, _, pu, hv, hu⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) (hd.isOpen_compl.union hg) hi
  filter_upwards [ou.mem_nhds (pu (mem_singleton _))] with p hp z nz hz
  have hm : ‖z‖⁻¹ • z ∈ v := by
    apply hv
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) nz
  have hj := hu (mk_mem_prod hp hm)
  rcases hj with hj | hj
  · exact False.elim (hj (cone_smul hz _))
  · simp only [G, mem_ofPred] at hj
    rw [normW_smul, boundary_smul, mul_left_comm] at hj
    exact neg_of_mul_neg_right hj (sq_nonneg _)

lemma profile_limit (s : Side) :
    Tendsto (fun t => (tanh (s.time t), (cosh (s.time t))⁻¹))
      atTop (𝓝 (s.time 1, 0)) := by
  cases s
  · exact Hyp.tendsto_tanh_atTop.prodMk_nhds Hyp.tendsto_cosh_atTop.inv_tendsto_atTop
  · have h := Hyp.tendsto_tanh_atBot.prodMk_nhds Hyp.tendsto_cosh_atBot.inv_tendsto_atTop
    exact h.comp tendsto_neg_atTop_atBot

lemma arcosh_limit : Tendsto arcosh atTop atTop := by
  refine tendsto_atTop.2 fun b => (eventually_ge_atTop (cosh (max b 0))).mono fun x hx => ?_
  refine (le_max_left b 0).trans ?_
  have h := cosh_pos (max b 0)
  exact (arcosh_cosh (le_max_right b 0)).symm.trans_le
    ((arcosh_le_arcosh h (h.trans_le hx)).mpr hx)

include e in
lemma signs_large (hj : 0 < j) (s : Side) :
    ∀ᶠ ε in 𝓝 0, ∀ᶠ ρ in atTop,
      ∀ z, z ≠ 0 → Cone o s ε z →
        let t := s.time (turnTime o.b j ρ)
        s.time 1 * boundary r (tanh t) (cosh t)⁻¹ (weightedW o.b ρ z) < 0 := by
  have h := persist e s
  rw [nhds_prod_eq] at h
  refine h.curry.mono fun ε he => ?_
  have ht : Tendsto (turnTime o.b j) atTop atTop :=
    arcosh_limit.comp (tendsto_id.atTop_div_const (div_pos hj e.good.b_pos))
  filter_upwards [((profile_limit s).comp ht).eventually he, eventually_gt_atTop 0]
    with ρ H hρ z nz hz
  intro t
  rw [show weightedW o.b ρ z = √ρ • normW o.b z from rfl,
    boundary_smul, mul_left_comm, sq_sqrt hρ.le]
  exact mul_neg_of_pos_of_neg hρ (H z nz hz)

lemma at_zero (r v s b ρ : ℝ) :
    boundary r v s (weightedW b ρ 0) = 0 := by
  simp only [boundary, weightedW, weighted, normPair, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_zero, Prod.snd_zero, smul_zero, zero_div, kepler]
  est

/-! ## Transversality -/

include e in
lemma separation (hj : 0 < j) :
    ∃ ε, 0 < ε ∧ ∃ R, j/o.b < R ∧
      ∀ {ρ σ}, R ≤ ρ → R ≤ σ → ∀ {F δ},
        Transition o .past .future 0 j ρ σ (turnFee o.b j ρ σ) F δ →
        ∀ {z}, Cone o .past ε z → Cone o .future ε (fderiv ℝ F 0 z) → z = 0 := by
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, lp, lf⟩ := (hpos.and
    (((signs_large e hj .past).and (signs_large e hj .future)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨R, u⟩ := eventually_atTop.1 ((eventually_gt_atTop (j/o.b)).and (lp.and lf))
  refine ⟨ε, hε, R, (u R le_rfl).1, ?_⟩
  intro ρ σ hρ hσ F δ hF z cp cf
  have hb := e.good.b_pos
  obtain ⟨hr, lp, -⟩ := u ρ hρ
  obtain ⟨hs, -, lf⟩ := u σ hσ
  obtain ⟨y, hy, yp, yf⟩ := Track.transition (Track.turn_complete hb hj) e.good
    (Track.turn_span hb hj hr hs) hF z
  have m := mono e hy
    ((neg_nonpos.mpr (turnTime_pos hb hj hr).le).trans (turnTime_pos hb hj hs).le)
  dsimp only at m
  rw [yp, yf] at m
  by_contra nz
  have hp := lp z nz cp
  simp only [Side.time_past, neg_mul, one_mul, neg_lt_zero] at hp
  refine (hp.trans_le m).not_ge ?_
  by_cases hz : fderiv ℝ F 0 z = 0
  · rw [hz, at_zero]
  · have hf := lf _ hz cf
    simp only [Side.time_future, one_mul] at hf
    exact hf.le

end

/-! ## Assembly -/

public theorem hgSpec : HGSpec where
  radial ho s _ _ _ _ hρ hσ := (Track.direct_span s ho.b_pos hρ hσ).hop ho
  linear ho _ _ _ _ hρ hσ _ _ hF z := hF.linear ho hρ hσ z
  turn ho _ _ _ hj hρ hσ := (Track.turn_span ho.b_pos hj hρ hσ).hop ho
  separation {o} ho h₁ h₂ hs _ hj :=
    separation (r := 2*o.k₁/3-1) ⟨ho, h₁, h₂, by est, by est [hs]⟩ hj

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Hom
