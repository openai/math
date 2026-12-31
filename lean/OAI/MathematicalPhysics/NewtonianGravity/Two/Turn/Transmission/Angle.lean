module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Turn.Transmission.Series
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Est
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Turn.Transmission

open Filter Set
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.Pair

/-! ## Dense powers from rich tangent cones -/

section General
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
  [SecondCountableTopology G]

variable (q : E →+ G)

/-- A tangent lies (modulo periods) in the closure of all large multiples of curve
points, locally. Use recurrence at its base point. -/
private theorem hit_of_tangent (hq : Continuous q)
    {f : ℝ → E} {v : E} (hf : HasDerivAt f v 0)
    {W : Set G} (hW : W ∈ 𝓝 (q v)) (N : ℕ)
    {S : Set ℝ} (hS : S ∈ 𝓝 0) :
    ∃ t ∈ S, ∃ n ≥ N, q (n • f t) ∈ W := by
  obtain ⟨n, hrec, hn⟩ :=
    (mapClusterPt_zero_atTop_nsmul (q (f 0))).exists_seq_tendsto
  have hsmall : Tendsto (fun i => (n i : ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hlim : Tendsto (fun i => q (n i • f (n i : ℝ)⁻¹)) atTop (𝓝 (q v)) := by
    have hslope := hf.tendsto_slope_zero_right.comp hsmall
    simpa only [Function.comp_def, zero_add, inv_inv, Nat.cast_smul_eq_nsmul,
      smul_sub, map_sub, map_nsmul, sub_add_cancel, add_zero] using
      ((hq.tendsto v).comp hslope).add hrec
  obtain ⟨i, hi, hN, hw⟩ := (hsmall.eventually (mem_nhdsWithin_of_mem_nhds hS) |>.and
    ((hn.eventually (eventually_ge_atTop N)).and (hlim.eventually hW))).exists
  exact ⟨_, hi, _, hN, hw⟩

private theorem hit_open (hq : Continuous q) (hq' : Function.Surjective q)
    {V : Set ℝ} (hV : IsOpen V)
    {f v : ℝ → E} (hf : ∀ x ∈ V, HasDerivAt f (v x) x)
    (hcone : ∃ z, ∀ᶠ w in 𝓝 z, ∃ x ∈ V, ∃ c : ℝ, c • v x = w)
    {W : Set G} (hW : IsOpen W) (hne : W.Nonempty) (N : ℕ) :
    ∃ x ∈ V, ∃ n ≥ N, q (n • f x) ∈ W := by
  obtain ⟨z, hz⟩ := hcone
  obtain ⟨a, ha⟩ := hne
  obtain ⟨y, rfl⟩ := hq' a
  have hd : HasDerivAt (fun t : ℝ => z + t • y) y 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const y).const_add z
  have hl := hd.continuousAt.tendsto
  rw [zero_smul, add_zero] at hl
  obtain ⟨t, ⟨x, hx, c, e⟩, m, -, hw⟩ :=
    hit_of_tangent q hq hd (hW.mem_nhds ha) 0 (hl.eventually hz)
  rw [← e, ← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul] at hw
  let b := (m : ℝ) * c
  have hline : HasDerivAt (fun t => x + b * t) b 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_mul b).const_add x
  have he : x = x + b * 0 := by rw [mul_zero, add_zero]
  obtain ⟨s, hs, hs'⟩ := hit_of_tangent q hq ((hf _ hx).scomp_of_eq _ hline he)
    (hW.mem_nhds hw) N (hline.continuousAt (he ▸ hV.mem_nhds hx))
  exact ⟨_, hs, hs'⟩

private theorem some_dense (hq : Continuous q) (hq' : Function.Surjective q)
    {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty)
    {f v : ℝ → E} (hf : ∀ x ∈ U, HasDerivAt f (v x) x)
    (hcone : ∀ V ⊆ U, IsOpen V → V.Nonempty →
      ∃ z, ∀ᶠ w in 𝓝 z, ∃ x ∈ V, ∃ c : ℝ, c • v x = w) :
    ∃ x ∈ U, ∀ y, MapClusterPt y atTop (fun n : ℕ => q (n • f x)) := by
  obtain ⟨B, hc, he, hB⟩ := TopologicalSpace.exists_countable_basis G
  let S (i : B × ℕ) : Set U := {x | ∃ n ≥ i.2, q (n • f x) ∈ i.1.val}
  have hopen (i) : IsOpen (S i) := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro x ⟨n, hn, hx⟩
    have hc' : Continuous (U.domRestrict f) :=
      ContinuousOn.domRestrict (fun z hz => (hf z hz).continuousAt.continuousWithinAt)
    exact ⟨_, fun _ h => ⟨n, hn, h⟩,
      (hB.isOpen i.1.property).preimage (hq.comp (hc'.nsmul n)), hx⟩
  have hdense (i) : Dense (S i) := by
    refine dense_iff_inter_open.mpr fun T hT hneT => ?_
    have hv := hU.isOpenMap_subtype_val _ hT
    have hsub : Subtype.val '' T ⊆ U := image_subset_iff.mpr fun x _ => x.property
    have hw : i.1.val.Nonempty := nonempty_iff_ne_empty.mpr fun h => he (h ▸ i.1.property)
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := hit_open q hq hq' hv (fun x hx => hf x (hsub hx))
      (hcone _ hsub hv (hneT.image _)) (hB.isOpen i.1.property) hw i.2
    exact ⟨x, hx, h⟩
  have := hU.baireSpace
  have := hne.coe_sort
  have := hc.to_subtype
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen hopen hdense).nonempty
  refine ⟨x, x.property, fun y => mapClusterPt_iff_frequently.mpr fun W hw =>
    frequently_atTop.mpr fun N => ?_⟩
  obtain ⟨T, hT, -, hsub⟩ := hB.mem_nhds_iff.mp hw
  obtain ⟨n, hn, h⟩ := mem_iInter.mp hx (⟨T, hT⟩, N)
  exact ⟨n, hn, hsub h⟩

end General

private theorem cone_of_curvature {v : ℝ → Pair} {x : ℝ} {a : Pair}
    (hv : HasStrictDerivAt v a x) (ha : Pair.area (v x) a ≠ 0)
    {V : Set ℝ} (hx : V ∈ 𝓝 x) :
    ∃ z, ∀ᶠ w in 𝓝 z, ∃ x ∈ V, ∃ c : ℝ, c • v x = w := by
  let F (p : Pair) := p.1 • v p.2
  have hf : HasStrictFDerivAt F (Pair.cols (v x, a)) (1, x) := by
    refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt.smul
      (hv.hasStrictFDerivAt.comp (1, x)
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt)).congr_fderiv
          (ContinuousLinearMap.ext fun p => ?_)
    change (1 : ℝ) • p.2 • a + p.1 • v x = p.1 • v x + p.2 • a
    rw [one_smul, add_comm]
  have hi : (Pair.cols (v x, a)).IsInvertible := by
    rwa [Pair.isInvertible_iff, Pair.det_cols]
  obtain ⟨e, he⟩ := hi
  rw [← he] at hf
  refine ⟨F (1, x), ?_⟩
  rw [← hf.map_nhds_eq_of_equiv, eventually_map]
  exact ((continuous_snd.tendsto (1, x)).eventually hx).mono fun p hp => ⟨_, hp, p.1, rfl⟩

open Real

private structure Curved (f v : ℝ → ℝ) (x : ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ f x
  deriv : HasDerivAt f (v x) x
  accel : ∃ a > 0, HasStrictDerivAt v a x

private theorem choose_of_curvature {f g v w : ℝ → ℝ} {P : ℝ → Prop} {d₀ : ℝ}
    (h : ∀ᶠ x in 𝓝 d₀, Curved f v x ∧ Curved g w x ∧ 0 < v x ∧ w x < 0 ∧ P x) :
    ∃ d, Phases (fun u => (f (d - log u), g (d - log u))) ∧
      (∀ᶠ u in 𝓝 1, P (d - log u)) := by
  obtain ⟨U, hcur, hU, hne⟩ := eventually_nhds_iff.mp h
  let C := AddCircle (2 * π)
  let q : ℝ →+ C := QuotientAddGroup.mk' _
  have hc : Continuous q := AddCircle.continuous_mk' _
  have hs : Function.Surjective q := QuotientAddGroup.mk'_surjective _
  have hd (x) (hx : x ∈ U) := (hcur x hx).1.deriv.prodMk (hcur x hx).2.1.deriv
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  obtain ⟨d, hdU, hdense⟩ := some_dense (q.prodMap q) (hc.prodMap hc) (hs.prodMap hs)
    hU ⟨_, hne⟩ hd (by
      rintro V hsub hV ⟨x, hx⟩
      obtain ⟨h₁, h₂, hv, hw, -⟩ := hcur x (hsub hx)
      obtain ⟨_, ha, ha'⟩ := h₁.accel
      obtain ⟨_, hb, hb'⟩ := h₂.accel
      refine cone_of_curvature (ha'.prodMk hb') ?_ (hV.mem_nhds hx)
      rw [Pair.area_apply]
      exact (sub_pos.mpr ((mul_neg_of_pos_of_neg ha hw).trans (mul_pos hv hb))).ne')
  have h1 : d - log 1 = d := by rw [log_one, sub_zero]
  have hd1 : HasDerivAt (fun u => d - log u) (-1) 1 := by
    simpa only [inv_one] using (hasDerivAt_log one_ne_zero).const_sub d
  have hev : ∀ᶠ u in 𝓝 1, d - log u ∈ U :=
    hd1.continuousAt (hU.mem_nhds (h1.symm ▸ hdU))
  obtain ⟨hf, hg, hv, hw, -⟩ := hcur d hdU
  refine ⟨d, ⟨?_, ?_, ?_, ?_⟩, hev.mono fun _ hu => (hcur _ hu).2.2.2.2⟩
  · refine (hev.and (eventually_ne_nhds one_ne_zero)).mono fun u ⟨hu, hu0⟩ => ?_
    exact ((hcur _ hu).1.smooth.prodMk (hcur _ hu).2.1.smooth).comp u
      (contDiffAt_const.sub (contDiffAt_log.mpr hu0))
  · exact ((hf.deriv.comp_of_eq 1 hd1 h1.symm).deriv.trans_ne
      (mul_ne_zero hv.ne' (neg_ne_zero.mpr one_ne_zero)))
  · exact ((hg.deriv.comp_of_eq 1 hd1 h1.symm).deriv.trans_ne
      (mul_ne_zero hw.ne (neg_ne_zero.mpr one_ne_zero)))
  · intro a b
    let r : C → Pair.End := Pair.rot_periodic.lift
    have hr : Continuous r :=
      (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
        (Pair.contDiff_rot (n := 0)).continuous
    obtain ⟨φ, hφ, ht⟩ := (hdense (q a, q b)).exists_seq_tendsto
    rw [h1]
    simp only [← nsmul_eq_mul]
    have hf' := (hr.tendsto (q a)).comp hφ.fst_nhds
    have hg' := (hr.tendsto (q b)).comp hφ.snd_nhds
    exact ⟨φ, ht, hf', hg'⟩

/-! ## Angle curvature

In each plane the turn followed by recollapse has half trace

  `t = Z.re - c²`,  with `Z = conj H * spin ν F d`.

As `d` varies, `Z` runs around a circle of radius `1+c²` at angular speed `k=2*freq`.
We will work near the midpoint where the two traces agree, and the imaginary parts
of `Z` have opposite signs. On either side's elliptic arc, with angle `θ = arccos t`,
we have

  `sin θ * θ' = k * Z.im`,   `sin³ θ * θ'' = k² * c² * (1-t)²`.

Thus both angle accelerations are positive.
-/

open scoped ComplexConjugate

private def halfTr (c : ℝ) (z : ℂ) := z.re - c^2

private def angle (c : ℝ) (z : ℂ) := arccos (halfTr c z)

private def vel (c k : ℝ) (z : ℂ) := k * z.im / sin (angle c z)

variable {ν c k : ℝ} {H F E N : ℂ}

private def Ell (c : ℝ) (z : ℂ) : Prop := halfTr c z ∈ Ioo (-1) 1

private theorem Ell.cos_eq {z : ℂ} (h : Ell c z) :
    cos (angle c z) = halfTr c z :=
  cos_arccos h.1.le h.2.le

private theorem Ell.sin_pos {z : ℂ} (h : Ell c z) :
    0 < sin (angle c z) := by
  rw [angle, sin_arccos]
  est [h.1, h.2]

private theorem angle_curved (hc : 0 < c) (hk : 0 < k) {Z : ℝ → ℂ} {x : ℝ}
    (hs : ContDiffAt ℝ ∞ Z x)
    (hd : HasDerivAt Z ⟨-k * (Z x).im, k * (Z x).re⟩ x)
    (hm : (Z x).re ^ 2 + (Z x).im ^ 2 = (1+c^2)^2)
    (he : Ell c (Z x)) :
    Curved (angle c ∘ Z) (vel c k ∘ Z) x := by
  have hv := hs.hasStrictDerivAt' hd (by simp)
  have ht : HasStrictDerivAt (halfTr c ∘ Z) (-k * (Z x).im) x :=
    (Complex.reCLM.hasStrictFDerivAt.comp_hasStrictDerivAt x hv).sub_const _
  have hi : HasStrictDerivAt (fun d => (Z d).im) (k * (Z x).re) x :=
    Complex.imCLM.hasStrictFDerivAt.comp_hasStrictDerivAt x hv
  have ha : HasStrictDerivAt (angle c ∘ Z) (vel c k (Z x)) x := by
    refine ((hasStrictDerivAt_arccos he.1.ne' he.2.ne).comp x ht).congr_deriv ?_
    rw [vel, angle, sin_arccos]
    vector
  refine ⟨?_, ha.hasDerivAt,
    k^2 * c^2 * (1 - halfTr c (Z x))^2 / sin (angle c (Z x))^3, ?_, ?_⟩
  · have ht' : ContDiffAt ℝ ∞ (halfTr c ∘ Z) x :=
      (Complex.reCLM.contDiff.contDiffAt.comp x hs).sub contDiffAt_const
    exact (contDiffAt_arccos he.1.ne' he.2.ne).comp (f := halfTr c ∘ Z) x ht'
  · exact div_pos (mul_pos (mul_pos (pow_pos hk _) (pow_pos hc _))
      (pow_pos (sub_pos.mpr he.2) _)) (pow_pos he.sin_pos _)
  · refine ((hi.const_mul k).div ha.sin he.sin_pos.ne').congr_deriv ?_
    dsimp only [Function.comp_apply, vel]
    vector [he.sin_pos, sin_sq_add_cos_sq (angle c (Z x)), he.cos_eq, hm,
      show halfTr c (Z x) = (Z x).re - c^2 from rfl]

private theorem spin_smooth (ν : ℝ) (F : ℂ) : ContDiff ℝ ∞ (spin ν F) := by
  have hw : ContDiff ℝ ∞ (wave ν) := by
    rw [funext (wave_eq ν)]
    exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  exact (hw.pow 2).mul contDiff_const

private theorem Mag.spin (hf : Mag c F) (ν d : ℝ) : Mag c (spin ν F d) := by
  unfold Mag Transmission.spin
  rw [map_mul, map_pow, mul_mul_mul_comm, hf, ← mul_pow, wave_unit, one_pow, one_mul]

private def vec (ν : ℝ) (H F : ℂ) (x : ℝ) := conj H * spin ν F x

private theorem vec_smooth (ν : ℝ) (H F : ℂ) : ContDiff ℝ ∞ (vec ν H F) :=
  contDiff_const.mul (spin_smooth ν F)

private theorem mag_pair (hH : Mag c H) (hf : Mag c F) :
    (conj H * F).re ^ 2 + (conj H * F).im ^ 2 = (1+c^2)^2 := by
  unfold Mag at *
  vector [hH, hf]

private theorem vec_sq (hH : Mag c H) (hf : Mag c F) (x : ℝ) :
    (vec ν H F x).re ^ 2 + (vec ν H F x).im ^ 2 = (1+c^2)^2 :=
  mag_pair hH (hf.spin ν x)

private theorem vec_curved (hc : 0 < c) (hw : 0 < freq ν) (hH : Mag c H) (hf : Mag c F)
    {x : ℝ} (he : Ell c (vec ν H F x)) :
    Curved (angle c ∘ vec ν H F) (vel c (2*freq ν) ∘ vec ν H F) x := by
  refine angle_curved hc (mul_pos two_pos hw) (vec_smooth ν H F).contDiffAt ?_
    (vec_sq hH hf x) he
  refine ((((wave_hasDerivAt ν x).pow 2).mul_const F).const_mul (conj H)).congr_deriv ?_
  unfold vec spin iw
  vector

private theorem align (hw : 0 < freq ν) (z : ℂ) :
    ∃ x, wave ν x ^ 2 * z = ‖z‖ := by
  let t := z.arg / freq ν / 2
  have h : wave ν (t+t) = Complex.exp (z.arg * Complex.I) := by
    rw [wave, show freq ν * (t+t) = z.arg by unfold t; est [hw]]
  refine ⟨-t, ?_⟩
  have he := Complex.norm_mul_exp_arg_mul_I z
  rw [← h, mul_comm] at he
  calc
    _ = wave ν (-t) ^ 2 * (wave ν (t+t) * ‖z‖) := congrArg _ he.symm
    _ = _ := by
      rw [sq, ← wave_add, ← mul_assoc, ← wave_add,
        show -t + -t + (t+t) = 0 by est, wave_zero, one_mul]

private theorem ell_of_positive {z : ℂ} (hc : c ∈ Ioo 0 1)
    (hm : z.re ^ 2 + z.im ^ 2 = (1+c^2)^2) (hr : 0 < z.re) (hi : z.im ≠ 0) :
    Ell c z := by
  have hlt : z.re ^ 2 < (1+c^2)^2 := by rw [← hm]; exact lt_add_of_pos_right _ (sq_pos_of_ne_zero hi)
  unfold Ell halfTr
  constructor
  · est [hc.1, hc.2, hr]
  · est [hlt]

private theorem midpoint (T : Transport ν c H E N) :
    ∃ x, Ell c (vec ν H E x) ∧ Ell c (vec ν H N x) ∧
      0 < (vec ν H E x).im ∧ (vec ν H N x).im < 0 := by
  obtain ⟨m, hr, hi, hsep⟩ := T.sep
  have hm : m ≠ 0 := fun h => hr.ne' (h ▸ rfl)
  obtain ⟨x, hx⟩ := align T.freq_pos (conj H * N / m)
  let r := ‖conj H * N / m‖
  have hn : vec ν H N x = r • m := by
    rw [← mul_div_assoc, mul_left_comm _ (conj H), div_eq_iff hm] at hx
    exact hx
  have he : vec ν H E x = r • conj m := by
    apply mul_left_cancel₀ hm
    calc
      _ = conj m * vec ν H N x := by
        unfold vec spin
        rw [mul_left_comm m, mul_left_comm m, hsep, mul_left_comm (conj m),
          mul_left_comm (conj m)]
      _ = _ := by rw [hn, mul_smul_comm, mul_smul_comm, mul_comm (conj m)]
  have hns := vec_sq (ν := ν) T.magH T.magN x
  have hes := vec_sq (ν := ν) T.magH T.magE x
  rw [hn] at hns
  rw [he] at hes
  have hp : 0 < r := by
    refine (norm_nonneg _).lt_of_ne ?_
    intro h
    rw [show r = 0 from h.symm, zero_smul, Complex.zero_re, Complex.zero_im] at hns
    est [hns]
  refine ⟨x, ?_⟩
  rw [he, hn]
  have hr1 : 0 < (r • m).re := by rw [Complex.smul_re]; exact mul_pos hp hr
  have hi1 : (r • m).im < 0 := by rw [Complex.smul_im]; exact mul_neg_of_pos_of_neg hp hi
  have hr2 : 0 < (r • conj m).re := by
    rw [Complex.smul_re]; exact mul_pos hp hr
  have hi2 : 0 < (r • conj m).im := by
    rw [Complex.smul_im]; exact mul_pos hp (neg_pos.mpr hi)
  exact ⟨ell_of_positive T.small hes hr2 hi2.ne',
    ell_of_positive T.small hns hr1 hi1.ne, hi2, hi1⟩

private def angles (ν c : ℝ) (H E N : ℂ) (x : ℝ) : Pair :=
  (angle c (vec ν H E x), angle c (vec ν H N x))

private theorem choose_phase (T : Transport ν c H E N) :
    ∃ d, Phases (fun u => angles ν c H E N (d - log u)) ∧
      (∀ᶠ u in 𝓝 1, Ell c (vec ν H E (d-log u)) ∧ Ell c (vec ν H N (d-log u))) := by
  obtain ⟨x, he, hn, he', hn'⟩ := midpoint T
  have ht : Continuous (halfTr c) := Complex.continuous_re.sub continuous_const
  have hxe := (vec_smooth ν H E).continuous.tendsto x
  have hxn := (vec_smooth ν H N).continuous.tendsto x
  exact choose_of_curvature (d₀ := x) (f := angle c ∘ vec ν H E)
    (P := fun y => Ell c (vec ν H E y) ∧ Ell c (vec ν H N y))
    (g := angle c ∘ vec ν H N) (v := vel c (2*freq ν) ∘ vec ν H E)
    (w := vel c (2*freq ν) ∘ vec ν H N) (by
      filter_upwards [hxe (ht.continuousAt (isOpen_Ioo.mem_nhds he)),
        hxn (ht.continuousAt (isOpen_Ioo.mem_nhds hn)),
        hxe (Complex.continuous_im.continuousAt (Ioi_mem_nhds he')),
        hxn (Complex.continuous_im.continuousAt (Iio_mem_nhds hn'))]
        with y hue hun hve hvn
      have hk := mul_pos two_pos T.freq_pos
      exact ⟨vec_curved T.small.1 T.freq_pos T.magH T.magE hue,
        vec_curved T.small.1 T.freq_pos T.magH T.magN hun,
        div_pos (mul_pos hk hve) (Ell.sin_pos hue),
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk hvn) (Ell.sin_pos hun), hue, hun⟩)

/-! ## Frames for an elliptic pair

Here S = skew(c,F), T = skew(c,H) are the two reflections in one complex plane.
Their anticommutator is twice the half trace of TS. Use a vector p (here 1) and TSp
to build a basis conjugating TS to rotation. With `s=sin θ` and `t=cos θ`, the
columns of the past frame are

    s p, TSp - t p

and those of the future frame are their images by S, i.e.

    s Sp, t Sp - T p.
-/

open ContinuousLinearMap

private def cols : (ℂ × ℂ) →L[ℝ] (Pair →L[ℝ] ℂ) :=
  (smulRightL ℝ Pair ℂ (fst ℝ ℝ ℝ)).coprod (smulRightL ℝ Pair ℂ (snd ℝ ℝ ℝ))

private def frame (c : ℝ) (H F : ℂ) (θ : ℝ) (s : Side) : Pair →L[ℝ] ℂ :=
  cols (match s with
    | .past => (sin θ • (1:ℂ), skew c H (skew c F 1) - cos θ • (1:ℂ))
    | .future => (sin θ • skew c F 1, cos θ • skew c F 1 - skew c H 1))

private theorem frame_smooth {f : ℝ → ℂ} {θ : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (ht : ContDiffAt ℝ ∞ θ x) (s : Side) :
    ContDiffAt ℝ ∞ (fun u => frame c H (f u) (θ u) s) x := by
  have hv : ContDiffAt ℝ ∞ (fun u => skew c (f u) 1) x :=
    contDiffAt_const.add (hf.mul contDiffAt_const)
  have hw : ContDiffAt ℝ ∞ (fun u => skew c H (skew c (f u) 1)) x :=
    (contDiffAt_const.mul hv).add
      (contDiffAt_const.mul (Complex.conjCLE.contDiff.contDiffAt.comp x hv))
  unfold frame
  refine cols.contDiff.contDiffAt.comp x ?_
  cases s with
  | past => exact (ht.sin.smul contDiffAt_const).prodMk (hw.sub (ht.cos.smul contDiffAt_const))
  | future => exact (ht.sin.smul hv).prodMk ((ht.cos.smul hv).sub contDiffAt_const)

private theorem bijective_of_rot {θ : ℝ} (hs : 0 < sin θ)
    (p : Pair →L[ℝ] ℂ) (hp : p Pair.e₁ ≠ 0)
    (h : ∀ x, p x = 0 → p (Pair.rot θ x) = 0) :
    Function.Bijective p := by
  suffices Function.Injective p from
    ⟨this, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := p.toLinearMap) Complex.equivRealProdCLM.symm.toLinearEquiv.finrank_eq).mp this⟩
  refine (injective_iff_map_eq_zero p).mpr fun x hx => ?_
  -- Nonzero x and its rotation would span, contradicting hp.
  have hz : x.1 ^ 2 + x.2 ^ 2 = 0 := by
    have hr := h x hx
    rw [Pair.rot_apply] at hr
    unfold Pair.e₁ at hp
    vector [hx, hr, hs, hp]
  exact Prod.ext (show x.1 = 0 by est [hz]) (show x.2 = 0 by est [hz])

private theorem cols_apply (a b : ℂ) (x : Pair) :
    cols (a,b) x = x.1 • a + x.2 • b := rfl

private structure Model (c : ℝ) (H F : ℂ) (θ : ℝ) (p : Side → (Pair →L[ℝ] ℂ)) : Prop where
  bij (s : Side) : Function.Bijective (p s)
  turn (x : Pair) : skew c F (p .past x) = p .future x
  recollapse (x : Pair) : skew c H (p .future x) = p .past (Pair.rot θ x)

private theorem skew_zero (c : ℝ) (F : ℂ) : skew c F 0 = 0 := by
  rw [skew, map_zero, mul_zero, mul_zero, add_zero]

private theorem frame_model (hH : Mag c H) (hf : Mag c F) {θ : ℝ}
    (ht : cos θ = halfTr c (conj H * F)) (hs : 0 < sin θ) :
    Model c H F θ (frame c H F θ) := by
  let p := frame c H F θ
  unfold halfTr at ht
  unfold Mag at hH hf
  have ht' (x) : skew c F (p .past x) = p .future x := by
    unfold p
    rw [frame, frame, cols_apply, cols_apply]
    unfold skew
    vector [hf, ht]
  have hr (x) : skew c H (p .future x) = p .past (Pair.rot θ x) := by
    unfold p
    rw [frame, frame, cols_apply, cols_apply, Pair.rot_apply]
    unfold skew
    vector [hH, sin_sq_add_cos_sq θ]
  have hp : Function.Bijective (p .past) := by
    apply bijective_of_rot hs
    · unfold p
      rw [frame, cols_apply, Pair.fst_e₁, Pair.snd_e₁, zero_smul, add_zero, one_smul]
      exact smul_ne_zero hs.ne' one_ne_zero
    · intro x hx
      rw [← hr, ← ht', hx, skew_zero, skew_zero]
  refine ⟨?_, ht', hr⟩
  have hi : Function.Involutive (skew c F) := by
    intro x
    unfold skew
    vector [hf]
  intro s
  cases s with
  | past => exact hp
  | future =>
    rw [show ⇑(p .future) = skew c F ∘ (p .past) from (funext ht').symm]
    exact hi.bijective.comp hp

/-! ## Putting the models and phase together -/

private theorem read_zero (A : Frames) : read A 0 = 0 :=
  Prod.ext (map_zero A.1) (map_zero A.2)

private theorem good (T : Transport ν c H E N) {d u : ℝ} {θ : Pair}
    {p q : Side → (Pair →L[ℝ] ℂ)}
    (hp : Model c H (spin ν E (d-log u)) θ.1 p)
    (hq : Model c H (spin ν N (d-log u)) θ.2 q) :
    GoodAt ν d u θ (fun s => (p s, q s)) where
  east := hp.bij
  north := hq.bij
  turn L _ hz x hs := by
    obtain ⟨he, hn, h⟩ := T.east_north_turn (d-log u) L hz _ hs
    exact ⟨Prod.ext
      ((hp.bij .future).1 (he.trans (hp.turn _)))
      ((hq.bij .future).1 (hn.trans (hq.turn _))),
      fun h0 => h (by rw [h0, read_zero])⟩
  recollapse L _ hz x hs := by
    obtain ⟨he, hn, h⟩ := T.recollapse L hz _ hs
    exact ⟨Prod.ext
      ((hp.bij .past).1 (he.trans (hp.recollapse _)))
      ((hq.bij .past).1 (hn.trans (hq.recollapse _))),
      fun h0 => h (by rw [h0, read_zero])⟩

/-- The linear transmission theorem follows from the transport data. -/
public theorem linearSpec_of_transport
    (h : ∀ ν : ℝ, 11/8 ≤ ν → ∃ c H E N, Transport ν c H E N) : LinearSpec := by
  intro ν hν
  obtain ⟨c, H, E, N, T⟩ := h ν hν
  obtain ⟨d, phase, hell⟩ := choose_phase T
  let D (u : ℝ) := d - log u
  let θ (u : ℝ) := angles ν c H E N (D u)
  exact ⟨d, θ,
    fun s u => (frame c H (spin ν E (D u)) (θ u).1 s,
      frame c H (spin ν N (D u)) (θ u).2 s),
    phase, by
      filter_upwards [hell, phase.smooth, eventually_ne_nhds one_ne_zero]
        with u hu hs hu0
      refine ⟨?_, good T
        (frame_model T.magH (T.magE.spin _ _) hu.1.cos_eq hu.1.sin_pos)
        (frame_model T.magH (T.magN.spin _ _) hu.2.cos_eq hu.2.sin_pos)⟩
      have hd : ContDiffAt ℝ ∞ D u := contDiffAt_const.sub (contDiffAt_log.mpr hu0)
      intro s
      exact (frame_smooth ((spin_smooth ν E).contDiffAt.comp u hd) hs.fst s).prodMk
        (frame_smooth ((spin_smooth ν N).contDiffAt.comp u hd) hs.snd s)
  ⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Turn.Transmission
