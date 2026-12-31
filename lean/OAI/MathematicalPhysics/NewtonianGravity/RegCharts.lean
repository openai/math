module

public import OAI.MathematicalPhysics.NewtonianGravity.RegAnalytic
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic

/-!
# Regularization charts

* This file imports `RegAlgebra` (chart identities), `RegAnalytic`
  (analyticity of charts including parameter families).
* Here: Hamiltonian dynamics and symplectic forms in the charts.
* See also `RegFlow` (flow existence and uniqueness), `RegPass`
  (continuation of passage, including preservation of symplectic forms).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set Filter Symp
open scoped RealInnerProductSpace Topology

variable {ι Z : Type} {d : ℕ}

theorem Kepler.preserves_invert {u : V d × V d} (hu : u.2 ≠ 0) :
    Preserves (canon (V d)) (canon (V d)) (fderiv ℝ Kepler.invert u) := by
  intro v w
  unfold Kepler.invert
  fd
  · rw [canon_apply, canon_apply]
    vector [real_inner_self_eq_norm_sq u.2, norm_ne_zero_iff.mpr hu]
  · exact pow_ne_zero _ (norm_ne_zero_iff.mpr hu)

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem RegPoint.isSkew_form [Fintype ι] {Ω : Bil Z} (hΩ : IsSkew Ω)
    (x : RegPoint ι Z) : IsSkew (form Ω x) := by
  apply IsSkew.smul
  intro v w
  simp only [sum_apply, pull_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => hΩ _ _

namespace RegPoint

variable [Fintype ι] {c : Option ι} {x : RegPoint ι Z}

omit [Fintype ι] in
theorem readNum_apply (c : Option ι) (x y : RegPoint ι Z) :
    readNum c x y = wt c x • (y c).2 - (y c).1 • (x c).2 := rfl

theorem readNum_deriv (hc : x.Has c) (y : RegPoint ι Z) :
    readNum c x y = wt c x ^ 2 • (fderiv ℝ (read c) x y) := by
  rw [readNum_apply]
  unfold read wt
  unfold Has wt at hc
  fd
  · vector [hc]
  · exact hc.ne'

private theorem preserves_form {Ω : Bil Z} (hc : x.Has c)
    (hx : ∀ j, ¬x.Has j → x j = 0) {A : Z →L[ℝ] RegPoint ι Z}
    (hA : ∀ j, x.Has j → Preserves Ω Ω ((fderiv ℝ (read j) x).comp A)) :
    Preserves Ω (form Ω x) A := by
  intro v w
  have term (j : Option ι) :
      (pull Ω (readNum j x)) (A v) (A w) = wt j x ^ 4 * Ω v w := by
    rw [pull_apply]
    by_cases hj : x.Has j
    · have he := hA j hj v w
      simp only [ContinuousLinearMap.comp_apply] at he
      rw [readNum_deriv hj, readNum_deriv hj, ← he]
      vector
    · simp [readNum_apply, wt, hx j hj]
  simp only [form, smul_apply, sum_apply, term, ← Finset.sum_mul]
  exact inv_mul_cancel_left₀ (sum_wt_pos hc).ne' _

end RegPoint

namespace RegSys

variable {R : RegSys ι d Z} {h : ℝ}
variable {i j : ι} {c : Option ι} {x y : RegPoint ι Z} {z : Z}

theorem fderiv_invert (hp : R.p i z ≠ 0) (dz : Z) :
    fderiv ℝ (R.invert i) z dz = R.put i dz
      (fderiv ℝ Kepler.invert (R.proj i z) (R.proj i dz)) := by
  unfold invert put rest
  fd lhs [Kepler.analyticAt_invert hp]

namespace Valid

variable (hR : R.Valid)
include hR

theorem proj_pois (i : ι) (a : Z →L[ℝ] ℝ) (u : V d × V d) :
    canon (V d) (R.proj i (R.pois a)) u = a (R.inj i u) := by
  rw [← hR.canonical, hR.skew]
  exact (isSymp_canon (V d)).skew ..

-- A symplectic change on one Jacobi pair preserves the full Poisson tensor.
private theorem lift_pois (i : ι) {T : V d × V d →L[ℝ] V d × V d}
    (hT : Preserves (canon (V d)) (canon (V d)) T) {L : Z →L[ℝ] Z}
    (hL : ∀ v, L v = R.put i v (T (R.proj i v))) (a : Z →L[ℝ] ℝ) :
    L (R.pois (a.comp L)) = R.pois a := by
  let W := canon (V d)
  obtain ⟨y, hy⟩ := (hT.isInvertible (isSymp_canon (V d))).surjective (R.proj i (R.pois a))
  have he : a.comp L =
      a - (W (R.proj i (R.pois a))).comp (R.proj i) + (W y).comp (R.proj i) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, W]
    rw [hL, put, rest, map_add, map_sub, ← hR.proj_pois, ← hR.proj_pois, ← hy, hT]
  have ha : R.pois (a.comp L) = R.put i (R.pois a) y := by
    rw [he]
    dsimp only [W]
    rw [map_add, map_sub, hR.canonical, hR.canonical]; rfl
  rw [ha, hL, hR.proj_put, hR.put_put, hy, put_proj]

variable [Fintype ι]

theorem q_vec (hz : z ∈ R.ordinary) (i : ι) :
    R.q i (R.vec z) = R.p i z := by
  refine ext_inner_right ℝ fun v => ?_
  have hp := hR.proj_pois i (fderiv ℝ R.H z) (0, v)
  simp only [canon_apply, inner_zero_left, sub_zero] at hp
  refine hp.trans ?_
  have he : (fun w => R.H (z + R.inj i (0, w))) =ᶠ[𝓝 0]
      (fun w => R.H z + ⟪R.p i z, w⟫ + ‖w‖ ^ 2 / 2) :=
    Eventually.of_forall fun w => hR.kinetic_H hz.1 i w
  have hd := AutoDiff.diffEq ℝ he v
  fd [hR.analyticAt_H hz] at hd
  · simpa using hd
  · rw [Prod.mk_zero_zero, map_zero, add_zero]

theorem fderiv_K (hz : z ∈ R.chartDom c) (h dh : ℝ) (dz : Z) :
    fderiv ℝ (fun p : ℝ × Z => R.K c p.1 p.2) (h, z) (dh, dz) =
      fderiv ℝ (R.K c h) z dz - R.clock c z * dh := by
  have he : (fun p : ℝ × Z => R.K c p.1 p.2) =
      (fun p => R.K c h p.2 - R.clock c p.2 * (p.1 - h)) := by
    funext p
    cases c <;> simp only [K, clock] <;> vector
  rw [he]
  fd lhs [hR.analyticAt_K h hz, analyticAt_clock hz]
  vector

/-- At a contact, `P = 0`, the regularized derivative of `P` is `-Q/(2 ‖Q‖)`;
all other coordinates are stationary in the `(rest, Q, P)` description. -/
theorem XK_of_zero (hz : z ∈ R.chartDom (some i)) (hp : R.p i z = 0) (h : ℝ) :
    R.XK (some i) h z =
      R.inj i (0, -(2 * ‖R.q i z‖)⁻¹ • R.q i z) := by
  rw [← hR.canonical]
  unfold XK
  apply congrArg
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.comp_apply, canon_apply]
  rw [show R.K (some i) h = (fun y => R.K (some i) h y) from rfl]
  simp only [K, clock, p, q]
  fd [hR.analyticAt_Hrest hz.2.1 hz.2.2, R.analyticAt_base i z]
  · unfold p at hp
    rw [hp, norm_zero]
    vector
  · exact hz.1

theorem p_XK_ne (hz : z ∈ R.chartDom (some i)) (hp : R.p i z = 0) (h : ℝ) :
    R.p i (R.XK (some i) h z) ≠ 0 := by
  rw [hR.XK_of_zero hz hp, p, hR.proj_inj]
  exact smul_ne_zero (neg_ne_zero.mpr
    (inv_ne_zero (mul_ne_zero two_ne_zero (norm_ne_zero_iff.mpr hz.1)))) hz.1

theorem XK_clock_ne_zero (hz : z ∈ R.chartDom c) (h : ℝ) :
    (R.XK c h z, R.clock c z) ≠ (0, 0) := by
  rw [Ne, Prod.mk.injEq]
  rintro ⟨hx, hc⟩
  cases c with
  | none => exact one_ne_zero hc
  | some i =>
    have hp : R.p i z = 0 := by
      by_contra hp
      exact ((clock_pos_iff hz).mpr hp).ne' hc
    apply hR.p_XK_ne hz hp h
    rw [hx, p, map_zero]; rfl

private theorem H_inv (hz : z ∈ R.chartDom (some i)) (hp : R.p i z ≠ 0)
    (hk : R.K (some i) h z = 0) :
    R.H (R.invert i z) = h := by
  have hc := ((clock_pos_iff hz).mpr hp).ne'
  rwa [hR.K_eq hz hp, mul_eq_zero_iff_left hc, sub_eq_zero] at hk

/-- On the `K=0` shell the canonical regularized flow matches the ordinary flow,
off contact and up to time change. -/
theorem intertwine (hz : z ∈ R.chartDom (some i)) (hp : R.p i z ≠ 0)
    (hk : R.K (some i) h z = 0) :
    fderiv ℝ (R.invert i) z (R.XK (some i) h z) =
      R.clock (some i) z • R.vec (R.invert i z) := by
  have hc := analyticAt_clock hz
  have he : R.K (some i) h =ᶠ[𝓝 z]
      fun y => R.clock (some i) y * (R.H (R.invert i y) - h) := by
    have hc' := hc.continuousAt.eventually (lt_mem_nhds ((clock_pos_iff hz).mpr hp))
    filter_upwards [(hR.isOpen_chartDom _).mem_nhds hz, hc'] with y hy hcy
    exact hR.K_eq hy ((clock_pos_iff hy).mp hcy) h
  have hd : fderiv ℝ (R.K (some i) h) z = R.clock (some i) z •
      (fderiv ℝ R.H (R.invert i z)).comp (fderiv ℝ (R.invert i) z) := by
    rw [he.fderiv_eq]
    refine ContinuousLinearMap.ext fun v => ?_
    fd lhs [hc, hR.analyticAt_H (hR.ordinary_invert hz hp), analyticAt_invert hp]
    rw [hR.H_inv hz hp hk, sub_self, mul_zero, zero_add]
    rfl
  rw [XK, hd, map_smul, map_smul,
    hR.lift_pois i (Kepler.preserves_invert hp) (fderiv_invert hp)]
  rfl

end Valid

theorem XK_none [Fintype ι] (R : RegSys ι d Z) (h : ℝ) (z : Z) :
    R.XK none h z = R.vec z := by
  unfold XK vec
  change R.pois (fderiv ℝ (fun z => R.H z - h) z) = _
  rw [fderiv_sub_const]

theorem Valid.XK_ne_zero [Fintype ι] (hR : R.Valid)
    (hvec : ∀ z ∈ R.ordinary, R.H z = h → R.vec z ≠ 0)
    (hz : z ∈ R.chartDom c) (hk : R.K c h z = 0) :
    R.XK c h z ≠ 0 := by
  cases c with
  | none =>
    rw [XK_none]
    exact hvec z hz (sub_eq_zero.mp hk)
  | some i =>
    intro he
    have hc : 0 < R.clock (some i) z := lt_of_le_of_ne (clock_nonneg ..)
      (fun hc => hR.XK_clock_ne_zero hz h (Prod.ext he hc.symm))
    have hp := (clock_pos_iff hz).mp hc
    have hv := hvec _ (hR.ordinary_invert hz hp) (hR.H_inv hz hp hk)
    apply smul_ne_zero hc.ne' hv
    rw [← hR.intertwine hz hp hk, he, map_zero]

/-! ## Symplectic case -/

variable [FiniteDimensional ℝ Z] {Ω : Bil Z}

theorem Compatible.apply_pois (hΩ : R.Compatible Ω) (a : Z →L[ℝ] ℝ) (z : Z) :
    Ω (R.pois a) z = a z := by
  rw [hΩ.pois_eq, hΩ.symp.apply_inverse]

theorem Compatible.apply_XK [Fintype ι] (hΩ : R.Compatible Ω) (c : Option ι)
    (h : ℝ) (z dz : Z) : Ω (R.XK c h z) dz = fderiv ℝ (R.K c h) z dz :=
  hΩ.apply_pois ..

namespace Valid

variable (hR : R.Valid) (hΩ : R.Compatible Ω)
include hR hΩ

theorem apply_inj (i : ι) (u : V d × V d) (z : Z) :
    Ω (R.inj i u) z = canon (V d) u (R.proj i z) := by
  rw [← hR.canonical, hΩ.apply_pois]; rfl

theorem apply_put (i : ι) (z z' : Z) (u u' : V d × V d) :
    Ω (R.put i z u) (R.put i z' u') =
      Ω (R.rest i z) (R.rest i z') + canon (V d) u u' := by
  rw [put, map_add, add_apply, hR.apply_inj hΩ, hR.proj_put]
  rw [put, map_add, hΩ.symp.skew _ (R.inj _ _), hR.apply_inj hΩ,
    hR.proj_rest, map_zero, neg_zero, add_zero]

theorem preserves_invert (hp : R.p i z ≠ 0) :
    Preserves Ω Ω (fderiv ℝ (R.invert i) z) := by
  intro v w
  rw [fderiv_invert hp, fderiv_invert hp, hR.apply_put hΩ,
    Kepler.preserves_invert hp, ← hR.apply_put hΩ, put_proj, put_proj]

variable [Fintype ι]

omit hΩ [FiniteDimensional ℝ Z] in
private theorem read_self_deriv (hz : z ∈ R.chartDom c) :
    (fderiv ℝ (RegPoint.read c) (R.write c z)).comp (fderiv ℝ (R.write c) z) =
      ContinuousLinearMap.id ℝ Z := by
  have he : RegPoint.read c ∘ R.write c =ᶠ[𝓝 z] id := by
    filter_upwards [(hR.isOpen_chartDom c).mem_nhds hz] with u hu
    exact hR.read_write hu
  rw [← fderiv_comp _
    (RegPoint.analyticAt_read (hR.has_write hz)).differentiableAt
    (hR.analyticAt_write hz).differentiableAt, he.fderiv_eq, fderiv_id]

omit hR hΩ [FiniteDimensional ℝ Z] [Fintype ι] in
private theorem p_eventually (hp : R.p i z ≠ 0) : ∀ᶠ y in 𝓝 z, R.p i y ≠ 0 :=
  (R.proj i).continuous.snd.continuousAt.eventually_ne hp

private theorem read_ofOrd_deriv (hz : z ∈ R.ordinary) (hc : (R.ofOrd z).Has c) :
    Preserves Ω Ω ((fderiv ℝ (RegPoint.read c) (R.ofOrd z)).comp
      (fderiv ℝ R.ofOrd z)) := by
  rcases c with _ | i
  · rw [← R.write_none, hR.read_self_deriv hz]
    exact preserves_id Ω
  have hp := (has_ofOrd hz).mp hc
  have he : RegPoint.read (some i) ∘ R.ofOrd =ᶠ[𝓝 z] R.invert i := by
    filter_upwards [hR.isOpen_ordinary.mem_nhds hz, p_eventually hp] with u hu hpu
    exact read_some_ofOrd hu hpu
  rw [← fderiv_comp _ (RegPoint.analyticAt_read hc).differentiableAt
    (hR.analyticAt_ofOrd hz).differentiableAt, he.fderiv_eq]
  exact hR.preserves_invert hΩ hp

/-- Pulling back the ambient two-form to a chart gives the ordinary symplectic
form (off-shell as well). -/
theorem pull2_write (hz : z ∈ R.chartDom c) :
    pull2 (RegPoint.form Ω) (R.write c) z = Ω := by
  refine Preserves.pull_eq (RegPoint.preserves_form (hR.has_write hz)
    (fun _ => slot_zero_write) (fun j hj => ?_))
  rcases c with _ | i
  · exact hR.read_ofOrd_deriv hΩ hz hj
  by_cases hp : R.p i z = 0
  · rw [has_write_of_zero hp hj, hR.read_self_deriv hz]
    exact preserves_id Ω
  have he : R.write (some i) =ᶠ[𝓝 z] R.ofOrd ∘ R.invert i :=
    (p_eventually hp).mono fun u hpu => R.write_some_ne i u hpu
  have ho := hR.ordinary_invert hz hp
  rw [R.write_some_ne i z hp] at hj ⊢
  rw [he.fderiv_eq, fderiv_comp _ (hR.analyticAt_ofOrd ho).differentiableAt
    (analyticAt_invert hp).differentiableAt, ← ContinuousLinearMap.comp_assoc]
  exact (hR.read_ofOrd_deriv hΩ ho hj).comp (hR.preserves_invert hΩ hp)

theorem pull2_ofOrd (hz : z ∈ R.ordinary) :
    pull2 (RegPoint.form Ω) R.ofOrd z = Ω :=
  hR.pull2_write hΩ (c := none) hz

/-- Reading chart coordinates on a smooth family of actual points. -/
theorem pull_read {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → RegPoint ι Z} {a : E} (hf : DifferentiableAt ℝ f a)
    (hg : ∀ᶠ b in 𝓝 a, ∃ h, R.Good h (f b)) (hc : (f a).Has c) :
    pull Ω (fderiv ℝ (fun b => (f b).read c) a) =
      pull2 (RegPoint.form Ω) f a := by
  let g := fun b => (f b).read c
  have hd : DifferentiableAt ℝ g a :=
    (RegPoint.analyticAt_read hc).differentiableAt.comp _ hf
  have he : R.write c ∘ g =ᶠ[𝓝 a] f := by
    filter_upwards [hg, hf.continuousAt ((RegPoint.isOpen_has c).mem_nhds hc)] with b hb hc'
    obtain ⟨_, hb⟩ := hb
    exact hb.write_read hR hc'
  obtain ⟨_, hx⟩ := hg.self_of_nhds
  have hz : g a ∈ R.chartDom c := hx.mem hR hc
  have hp := hR.pull2_write hΩ hz
  unfold pull2 at hp ⊢
  rw [← he.eq_of_nhds, ← he.fderiv_eq,
    fderiv_comp _ (hR.analyticAt_write hz).differentiableAt hd,
    Function.comp_apply, pull_comp, hp]

end Valid

end RegSys
end OAI.MathematicalPhysics.NewtonianGravity
