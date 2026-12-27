module
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Exact.Encode
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpAnalytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.StandardEtaleTopology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Endpoint
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Exact

open BSD.Common Filter Topology Set
open scoped BSD.Common.Analytic

namespace Geometry

variable {G : GS ℚ}

open Arch

section differential
/- The next two jet calculations adapt
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Velocity`, AffChart.exists_curve and
AffChart.hasDeriv_coord, to a translated curve. -/

variable (c : G.space.AffChart)
  {x : G.pts ℝ} {u : G.LieOver ℝ}

local notation "σ" => algebraMap ℚ ℝ

lemma translated (hx : c.contains x) {y : ℝ → G.pts ℝ}
    (hy : (G.bc σ).HasVelocity y u) :
    ∃ p : (G.bc σ).pt (curvesConst ℝ),
      c.contains (f := (curvesConst ℝ).comp σ) p ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), (G.bc σ).map (g := .id ℝ) (curvesEval ℝ t) rfl p = y t + x) ∧
      (G.bc σ).map _ (curvesJet_const ℝ) p = ((G.tangentLie x).symm u).val := by
  have hz := hy.at_zero
  obtain ⟨q,hq,kq⟩ := hy
  let p := q + (G.bc σ).map (f := .id ℝ) (curvesConst ℝ) rfl x
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), (G.bc σ).map (g := .id ℝ) (curvesEval ℝ t) rfl p = y t + x := by
    filter_upwards [hq] with t ht
    rw [map_add, ht]
    congr 1
    trans (G.bc σ).map (f := .id ℝ) (.id ℝ) rfl x
    · exact (G.bc σ).map_map_eq (f := .id ℝ) (g := curvesConst ℝ) (k := .id ℝ)
        (i := curvesConst ℝ) (j := curvesEval ℝ t) (ij := .id ℝ)
        (hi := rfl) (hj := rfl) (hij := rfl) rfl x
    · exact (G.bc σ).map_id _
  have k : (G.bc σ).map _ (curvesJet_const ℝ) p = Sch.Split.gval ((G.tangentLie x).symm u) := by
    rw [G.tangentLie_symm_gval, map_add, kq]
    congr 1
    exact (G.bc σ).map_map_eq (curvesJet_const ℝ) (hij := rfl) _
  have e : G.space.map (g := σ) (f := (curvesConst ℝ).comp σ) (curvesEval ℝ 0) rfl p = x :=
    h.self_of_nhds.trans (by rw [hz,zero_add])
  obtain ⟨g,hg,he⟩ := c.hom.exists_unit (a := (curvesConst ℝ).comp σ) (f := σ)
    p (curvesEval ℝ 0) rfl (by rw [e]; exact (c.contains_iff_range _).mp hx)
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), g.val t ≠ 0 :=
    (DifferentiableAt.continuousAt g.property).eventually_ne hg.ne_zero
  obtain ⟨m,hm,hall⟩ := Sch.exists_modify hn
  refine ⟨(G.bc σ).map (g := curvesConst ℝ) (curvesModify hm) rfl p,
    (c.contains_iff_range _).mpr (he (curvesModify hm) rfl (curves_isUnit hall)), ?_, ?_⟩
  · filter_upwards [hm,h] with t ht ht'
    rw [GS.map_map, ← ht']
    exact GS.map_congr _ (congrArg (curvesEval ℝ) ht) _
  · exact ((G.bc σ).map_map_eq (curvesJet_modify hm) _).trans k

lemma coord_deriv (hx : c.contains x) {y : ℝ → G.pts ℝ}
    (hy : (G.bc σ).HasVelocity y u) (s : c.S) :
    HasDerivAt (fun t => c.coord s (y t + x))
      (c.dcoord hx s ((G.tangentLie x).symm u)) 0 := by
  obtain ⟨p,hp,h,k⟩ := translated c hx hy
  let g := c.coord (f := (curvesConst ℝ).comp σ) s p
  have e : c.dcoord hx s ((G.tangentLie x).symm u) = deriv g.val 0 := by
    have he : (curvesJet ℝ).comp ((curvesConst ℝ).comp σ) =
        (SplitSq.incl ℝ ℝ).comp σ :=
      congrArg (RingHom.comp · σ) (curvesJet_const ℝ)
    rw [c.dcoord_apply, ← k]
    exact congrArg TrivSqZeroExt.snd (c.coord_map hp _ he s)
  rw [e]
  apply (DifferentiableAt.hasDerivAt g.property).congr_of_eventuallyEq
  filter_upwards [h] with t ht
  rw [← ht]
  exact c.coord_map hp (curvesEval ℝ t) rfl s

end differential

structure Chart (G : GS ℚ) where
  c : G.space.AffChart
  center : c.contains (0 : G.pt (.id ℚ))
  n : ℕ
  z : Fin n → c.S
  std : Sch.StandardEtale (MvPolynomial.eval₂Hom c.a z)

lemma chart (G : GS ℚ) [G.IsSmooth] : Nonempty (Chart G) := by
  obtain ⟨c,n,z,h,he⟩ := G.space.exists_etale_chart (0 : G.pt (.id ℚ))
  obtain ⟨s,hs,hst⟩ := Sch.exists_standardEtale _ ((c.etale_toAffine_iff z).mp he) (c.lift h)
  rw [MvPolynomial.comp_eval₂Hom] at hst
  exact ⟨⟨c.away s, (c.contains_away_iff s h).mpr hs, n, _, hst⟩⟩

namespace Chart

variable (C : Chart G)

abbrev I := Fin C.n
abbrev M := MvPolynomial C.I ℚ
abbrev D := C.I → ℝ

lemma etale : AlgebraicGeometry.Etale (C.c.toAffine C.z).scheme.left := by
  apply (C.c.etale_toAffine_iff C.z).mpr
  let := (MvPolynomial.eval₂Hom C.c.a C.z).toAlgebra
  have : Algebra.IsStandardEtale C.M C.c.S := C.std
  exact inferInstanceAs (Algebra.Etale C.M C.c.S)

variable [G.IsSmooth]

def coords (x : G.pts ℝ) : C.D := fun i => C.c.coord (C.z i) x

def chartExp (u : G.LieOver ℝ) : C.D :=
  C.coords (G.expOver ℝ u) - C.coords 0

def frame {R : Type} [CommRing R] {f : ℚ →+* R} {x : G.pt f}
    (hx : C.c.contains x) :
    (G.bc f).Lie ≃ₗ[R] (C.I → R) :=
  (G.tangentLie x).symm.trans (C.c.etaleEquiv hx C.z C.etale R)

def jac {u : G.LieOver ℝ} (hx : C.c.contains (G.expOver ℝ u)) :
    G.LieOver ℝ ≃L[ℝ] C.D :=
  (C.frame hx).toContinuousLinearEquiv

lemma deriv {u : G.LieOver ℝ} (hx : C.c.contains (G.expOver ℝ u)) :
    HasStrictFDerivAt C.chartExp (C.jac hx).toContinuousLinearMap u := by
  have ha : AnalyticAt ℝ C.chartExp u := by
    refine AnalyticAt.sub (AnalyticAt.pi ?_) analyticAt_const
    exact fun _ => (G.analyticPtAt_expOver u).coord _ hx _
  suffices fderiv ℝ C.chartExp u = (C.jac hx).toContinuousLinearMap by
    rw [← this]
    exact ha.hasStrictFDerivAt
  ext v i
  have h : HasDerivAt (fun t : ℝ => t • v + u) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).add_const u
  have h' := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ h (by simp)
  have h'' := hasDerivAt_pi.mp h' i
  simp only [Function.comp_apply, chartExp, map_add, Pi.sub_apply] at h''
  exact h''.unique ((coord_deriv _ hx
    ((G.bc (algebraMap ℚ ℝ)).isExp_exp v) _).sub_const _)

omit [G.IsSmooth] in
lemma center₀ : C.c.contains (G.expOver ℝ 0) := by
  rw [map_zero]
  exact C.c.contains_zero C.center _

def ph : OpenPartialHomeomorph (G.LieOver ℝ) C.D :=
  (C.deriv C.center₀).toOpenPartialHomeomorph _

lemma src : 0 ∈ C.ph.source := (C.deriv C.center₀).mem_toOpenPartialHomeomorph_source

lemma ph_zero : C.ph 0 = 0 := by
  change C.chartExp _ = _
  rw [chartExp, map_zero, sub_self]

lemma tgt : 0 ∈ C.ph.target := C.ph_zero ▸ C.ph.map_source C.src

def x (d : C.D) : G.pts ℝ := G.expOver ℝ (C.ph.symm d)

lemma log_zero : C.ph.symm 0 = 0 := by
  rw [← C.ph_zero, C.ph.left_inv C.src]

lemma x_zero : C.x 0 = 0 := by rw [x,C.log_zero,map_zero]

def Good (d : C.D) : Prop := d ∈ C.ph.target ∧ C.c.contains (C.x d)

lemma continuousAt {d : C.D} (hd : d ∈ C.ph.target) :
    ContinuousAt C.x d :=
  G.continuous_expOver.continuousAt.comp (C.ph.symm.continuousAt hd)

lemma good : ∀ᶠ d in 𝓝 (0 : C.D), C.Good d :=
  (C.ph.open_target.eventually_mem C.tgt).and <|
    (C.continuousAt C.tgt).eventually <| C.c.eventually_contains <| by
      rw [C.x_zero]; exact C.c.contains_zero C.center _

/- See also invariant differential expansion in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.Ribbon`. -/

variable (ℓ : G.Lie →ₗ[ℚ] ℚ)

def spool (i : C.I) : C.c.S :=
  G.lieDualBC _ ℓ ((C.frame C.c.contains_pt).symm (Pi.single i 1))

lemma coord_spool {p : G.pts ℝ} (hp : C.c.contains p) (i : C.I) :
    G.lieDualOver ℝ ℓ ((C.frame hp).symm (Pi.single i 1)) =
      C.c.coord (C.spool ℓ i) p := by
  rw [C.c.coord_of_contains hp, spool, ← G.lieDualBC_lieMap ℓ _ (C.c.lift_a hp)]
  congr 1
  apply (C.frame hp).injective
  rw [LinearEquiv.apply_symm_apply]
  ext j
  change _ = C.c.dcoord hp (C.z j) ((G.tangentLie p).symm _)
  rw [G.tangentLie_symm_map _ _ _ (C.c.map_lift hp), C.c.dcoord_map C.c.contains_pt hp]
  change _ = C.c.lift hp (C.frame C.c.contains_pt (_ : (G.bc C.c.a).Lie) j)
  rw [LinearEquiv.apply_symm_apply]
  simp [Pi.single_apply]

lemma expansion {p : G.pts ℝ} (hp : C.c.contains p) (v : C.D) :
    G.lieDualOver ℝ ℓ ((C.frame hp).symm v) =
      ∑ i, v i * C.c.coord (C.spool ℓ i) p := by
  conv_lhs =>
    rw [show v = ∑ i, v i • Pi.single i 1 from by
      ext; simp [Finset.sum_apply, Pi.single_apply]]
  simp only [map_sum, map_smul, C.coord_spool, smul_eq_mul]

lemma along {v : C.D} {t : ℝ} (ht : C.Good (t • v)) :
    HasDerivAt (fun s : ℝ => G.lieDualOver ℝ ℓ (C.ph.symm (s • v)))
      (∑ i, v i * C.c.coord (C.spool ℓ i) (C.x (t • v))) t := by
  have hf := C.ph.hasFDerivAt_symm ht.1 (C.deriv ht.2).hasFDerivAt
  have hv : HasDerivAt (fun s : ℝ => s • v) v t := by
    simpa using (hasDerivAt_id' t).smul_const v
  rw [← C.expansion ℓ ht.2 v]
  have hr := hf.comp_hasDerivAt t hv
  exact (G.lieDualOver ℝ ℓ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _
    hr

open Encoding Polynomial

omit [G.IsSmooth] in
lemma alg_zero (s : C.c.S) : C.c.coord s (0 : G.pts ℝ) ∈ A := by
  rw [C.c.coord_zero C.center]
  exact A.algebraMap_mem _

local instance : Algebra C.M C.c.S :=
  (MvPolynomial.eval₂Hom C.c.a C.z).toAlgebra

lemma ev_good {d : C.D} (hd : C.Good d) (s : C.c.S) (q : Pol C.I) :
    ev q (C.coords 0 + d) (C.c.coord s (C.x d)) = C.c.lift hd.2 (aeval s q) := by
  have e : C.coords (C.x d) = C.coords 0 + d := by
    rw [add_comm]
    exact (sub_eq_iff_eq_add).mp (C.ph.right_inv hd.1)
  have e' : (C.c.lift hd.2).comp (MvPolynomial.eval₂Hom C.c.a C.z) =
      (MvPolynomial.aeval (C.coords (C.x d))).toRingHom := by
    rw [MvPolynomial.comp_eval₂Hom, C.c.lift_a]
    change MvPolynomial.eval₂Hom _ _ = MvPolynomial.eval₂Hom _ _
    congr 1
    exact funext fun i => (C.c.coord_of_contains hd.2 (C.z i)).symm
  rw [ev, ← e, C.c.coord_of_contains hd.2, ← e', ← Polynomial.hom_eval₂]
  rfl

lemma clear (P : StandardEtalePresentation C.M C.c.S) :
    ∃ (V : Pol C.I) (H : C.I → Pol C.I),
      IsUnit (aeval P.x V) ∧ ∀ i, C.spool ℓ i * aeval P.x V = aeval P.x (H i) := by
  choose p n h using fun i =>
    P.exists_mul_aeval_x_g_pow_eq_aeval_x (C.spool ℓ i)
  let N := Finset.univ.sup n
  refine ⟨P.g ^ N, fun i => p i * P.g ^ (N - n i), ?_, ?_⟩
  · rw [map_pow]; exact P.hasMap.2.pow N
  intro i
  rw [map_mul, ← h, map_pow, map_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le]
  exact Finset.le_sup (f := n) (Finset.mem_univ i)

lemma branchAlong (v : ℕ → C.D) (hv : Tendsto v atTop (𝓝 0)) (ha : ∀ n i, v n i ∈ A) :
    ∀ᶠ (n : ℕ) in atTop, ∃ b : Branch, ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun s : ℝ => (n:ℝ) * G.lieDualOver ℝ ℓ (C.ph.symm (s • v n)))
        (b.fn t).re t := by
  obtain ⟨⟨P⟩⟩ : Algebra.IsStandardEtale C.M C.c.S := C.std
  obtain ⟨V,H,hV,hH⟩ := C.clear ℓ P
  have g := C.good.self_of_nhds
  have unit (q : Pol C.I) (hq : IsUnit (aeval P.x q)) :
      ev q (C.coords 0) (C.c.coord P.x (C.x 0)) ≠ 0 := by
    have e := C.ev_good g P.x q
    rw [add_zero] at e
    rw [e]
    exact (hq.map _).ne_zero
  have he := realize (C.coords 0) (fun i => C.alg_zero (C.z i)) P.f V H
    (fun d => C.c.coord P.x (C.x d))
    ((C.c.continuousAt_coord g.2 P.x).comp (C.continuousAt g.1))
    (by rw [x_zero]; exact C.alg_zero P.x)
    (C.good.mono fun d hd => by rw [C.ev_good hd, P.hasMap.1, map_zero])
    (unit _ P.hasMap.isUnit_derivative_f) (unit V hV) v (fun n i => n * v n i)
    hv ha (fun n i => A.mul_mem (A.natCast_mem n) (ha n i))
  filter_upwards [he, segment hv C.good] with n hb hg
  obtain ⟨b,hb⟩ := hb
  refine ⟨b, fun t ht => ?_⟩
  have gt := hg t ht
  convert! (C.along ℓ gt).const_mul (n:ℝ) using 1
  rw [hb t ht, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C.ev_good gt, C.ev_good gt, ← hH, map_mul,
    mul_div_cancel_right₀ _ ((hV.map _).ne_zero),
    mul_assoc, C.c.coord_of_contains gt.2]

variable [G.GeomConnected]

lemma alg_division (p : G.pts ℝ) {n : ℕ} (hn : n ≠ 0)
    (h : n • p ∈ (G.extend ℚ ℝ).range) (s : C.c.S) :
    C.c.coord s p ∈ A := by
  by_cases hp : C.c.contains p
  · let K := algebraicClosure ℚ ℂ
    let i : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ..
    let j := K.val
    have hs : G.mapPts i p ∈ (G.mapPts j).range := by
      have : IsAlgClosed K := @IsAlgClosure.isAlgClosed ℚ K _ _ _ _ (algebraicClosure.isAlgClosure ..)
      have := G.finite_ntors_of_complex j hn
      apply G.mem_range_map_division _ j.comp_algebraMap n
      obtain ⟨q,hq⟩ := h
      rw [← map_nsmul, ← hq, G.mapPts_extend]
      exact ⟨_, G.mapPts_extend j q⟩
    obtain ⟨q,hq⟩ := hs
    change G.space.map _ j.comp_algebraMap q = G.space.map _ i.comp_algebraMap p at hq
    have hq' : C.c.contains q := (C.c.contains_map_local_iff _ _ j.comp_algebraMap).mp (by
      rw [hq]
      exact C.c.contains_map hp _ _)
    apply (map_mem_algebraicClosure_iff i).mp
    rw [← AlgHom.coe_toRingHom, ← C.c.coord_map hp _ i.comp_algebraMap, ← hq, C.c.coord_map hq']
    exact (C.c.coord s q).property
  · rw [Sch.AffChart.coord,_root_.dite_eq_right hp]
    exact A.zero_mem

end Chart

theorem log [G.IsSmooth] [G.GeomConnected] (ℓ : G.Lie →ₗ[ℚ] ℚ)
    (v : G.LieOver ℝ) (h : G.expOver ℝ v ∈ (G.extend ℚ ℝ).range) :
    ∃ b : Branch, b.integral = G.lieDualOver ℝ ℓ v := by
  obtain ⟨C⟩ := chart G
  let u (n : ℕ) := (n:ℝ)⁻¹ • v
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v
  have hv : Tendsto (fun n => C.ph (u n)) atTop (𝓝 0) :=
    C.ph_zero ▸ (C.ph.continuousAt C.src).tendsto.comp hu
  have ha (n : ℕ) (i : C.I) : C.ph (u n) i ∈ Encoding.A := by
    by_cases hn : n = 0
    · rw [hn, show u 0 = 0 by simp [u], C.ph_zero]
      exact Encoding.A.zero_mem
    have hr : n • G.expOver ℝ (u n) ∈ (G.extend ℚ ℝ).range := by
      rwa [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn)]
    exact Encoding.A.sub_mem (C.alg_division _ hn hr (C.z i)) (C.alg_zero _)
  obtain ⟨n,hn,he,b,hb⟩ := ((eventually_gt_atTop 0).and
    ((hu.eventually (C.ph.eventually_left_inverse C.src)).and
      (C.branchAlong ℓ _ hv ha))).exists
  rw [← uIcc_of_le zero_le_one] at hb
  refine ⟨b, ?_⟩
  rw [Branch.integral, intervalIntegral.integral_eq_sub_of_hasDerivAt hb]
  · rw [one_smul, zero_smul, C.log_zero, map_zero, mul_zero, sub_zero, he]
    rw [show u n = (n:ℝ)⁻¹ • v from rfl, map_smul, smul_eq_mul, mul_inv_cancel_left₀]
    exact Nat.cast_ne_zero.mpr hn.ne'
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have hh : ‖(t : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ht.2.trans (by norm_num)
    exact (Complex.continuous_re.continuousAt.comp
      ((b.sound.analytic _ hh).continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt

end Geometry
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Exact
