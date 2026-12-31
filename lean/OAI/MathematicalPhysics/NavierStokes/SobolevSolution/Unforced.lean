module

public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.ClassicalEquation
public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Smoothing
public import OAI.Analysis.VectorCalculus.Solenoidal
public import OAI.Analysis.VectorCalculus.Identities

/-!
# Vorticity formulation and classical regularity: proofs

As in Paper I "Rapid displacements of a viscous fluid": curl
the projected equation; in the converse direction, its residual
is solenoidal and square integrable and has zero curl. We use
`PDE` for the passage between mild and differential.

For the unforced case (`UnforcedBridge`) we also explicitly give
classical guarantees, using `Smoothing` to lift to all orders.
-/

open OAI.Analysis OAI.Analysis.Fourier.WeightedSobolev HeatKernel
open NormEstimates VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

/-! ## Vorticity -/

namespace SobolevSolution
open scoped FastNormed FastVector FastLp FastSob ContDiff
open Set

namespace CurlProof

local notation "p₀" => Weight.polynomial 0
local notation "p₁" => Weight.polynomial 1
local notation "p₂" => Weight.polynomial 2
local notation "p₃" => Weight.polynomial 3
local notation "H₁" => Sobolev 1 R3
local notation "H₂" => Sobolev 2 R3
local notation "H₃" => Sobolev 3 R3

lemma h3 : 2 ≤ (p₃).order := by decide
lemma h2 : 2 ≤ (p₂).order := le_rfl
lemma h23 : (p₂).up 1 ≤ p₃ := le_rfl
lemma h01 : (p₀).up 1 ≤ p₁ := le_rfl
lemma h13 : (p₁).up 2 ≤ p₃ := le_rfl
lemma le23 : p₂ ≤ p₃ := (p₂).le_up 1
lemma le12 : p₁ ≤ p₂ := (p₁).le_up 1
lemma le13 : p₁ ≤ p₃ := (p₁).le_up 2

variable {f : H₃} {ν c T : ℝ} {h : ℝ → R3 → R3}

lemma cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (g : Sobolev 3 E) : ContDiff ℝ 1 g :=
  HartleySpace.contDiff (k := 1) le_rfl g

lemma curl_coordLaplacian (f : H₃) : HartleySpace.curl p₀ (HartleySpace.coordLaplacian p₁ f) =
    HartleySpace.coordLaplacian p₀ (HartleySpace.curl p₂ f) := by
  have h02 : (p₀).up 2 ≤ p₂ := le_rfl
  refine ((f.hasHart.coordLaplacian h13).curl h01).eq
    ((f.hasHart.curl h23).coordLaplacian h02) fun _ => ?_
  rw [norm_neg, map_smul]

lemma leray_coordLaplacian (f : H₃) : HartleySpace.leray (HartleySpace.coordLaplacian p₁ f) =
    HartleySpace.coordLaplacian p₁ (HartleySpace.leray f) :=
  (f.hasHart.coordLaplacian h13).leray.eq (f.hasHart.leray.coordLaplacian h13) fun _ => map_smul ..

lemma curl_toWeight {w v : Weight} (hle : v ≤ w) (h0 : (p₀).up 1 ≤ v)
    (g : HartleySpace w R3) :
    HartleySpace.curl p₀ (HartleySpace.toWeight v g) = HartleySpace.curl p₀ g :=
  ((g.hasHart.toWeight hle).curl h0).eq (g.hasHart.curl (h0.trans hle)) fun _ => rfl

lemma curl_of_low (f : H₃) :
    HartleySpace.curl p₀ (HartleySpace.toWeight p₁ f) =
      HartleySpace.toWeight p₀ (HartleySpace.curl p₂ f) :=
  ((f.hasHart.toWeight le13).curl h01).eq ((f.hasHart.curl h23).toWeight ((p₀).le_up 2))
    fun _ => rfl

lemma matrixDivergence_lower (g : Sobolev 3 (Mat 3 3)) :
    HartleySpace.toWeight p₁ (HartleySpace.matrixDivergence p₂ g) =
      HartleySpace.matrixDivergence p₁ g := by
  have h12 : (p₁).up 1 ≤ p₂ := le_rfl
  exact ((g.hasHart.matrixDivergence h23).toWeight le12).eq
    (g.hasHart.matrixDivergence (h12.trans le23))
    fun _ => rfl

lemma advect_eq {u v : R3 → R3} (hu : ContDiff ℝ 1 u)
    (hv : ContDiff ℝ 1 v) (hs : Solenoidal v) :
    advect v u = matrixDivergence (fun y => outer (u y) (v y)) := by
  funext x
  exact (matrixDivergence_outer_zero (hu.differentiable one_ne_zero x)
    (hv.differentiable one_ne_zero x) (congrFun ((solenoidal_iff_coordDivergence hv).mp hs) x)).symm

/-! The elementary gradient identity. -/

lemma grad_dot_hartleySpace (u v : H₃) (x : R3) :
    HartleySpace.grad p₂ (HartleySpace.bilinear (dotCLM ℝ) u v) x =
      transp (jacobian u x) (v x) + transp (jacobian v x) (u x) := by
  have e : (HartleySpace.bilinear (dotCLM ℝ) u v : R3 → ℝ) = fun y => dot (u y) (v y) :=
    funext (HartleySpace.bilinear_apply h3 _ _ _)
  rw [HartleySpace.grad_apply h23 (cd _), e]
  exact grad_dot ((cd u).differentiable one_ne_zero x) ((cd v).differentiable one_ne_zero x)

lemma potential (c : ℝ) (u d : H₃) :
    ∃ q : Sobolev 3 ℝ, ∀ x, HartleySpace.grad p₂ q x =
      transp (jacobian u x) ((c • u + d) x) + transp (jacobian d x) (u x) := by
  refine ⟨(c / 2) • HartleySpace.bilinear (dotCLM ℝ) u u +
    HartleySpace.bilinear (dotCLM ℝ) u d, fun x => ?_⟩
  rw [map_add, map_smul, HartleySpace.add_apply h2,
    HartleySpace.smul_apply h2, grad_dot_hartleySpace, grad_dot_hartleySpace,
    HartleySpace.add_apply h3, HartleySpace.smul_apply h3, map_add, map_smul,
    smul_add, ← add_smul, add_halves, add_assoc]

lemma cross_formula_hartleySpace (u v : H₃) (hv : Solenoidal v) (x : R3) :
    cross (v x) (HartleySpace.curl p₂ u x) =
      transp (jacobian u x) (v x) - HartleySpace.matrixDivergence p₂ (HartleySpace.outer u v) x := by
  rw [HartleySpace.curl_apply h23 (cd u), cross_skew, cross_curl, neg_sub,
    HartleySpace.matrixDivergence_apply h23 (cd _), funext (HartleySpace.outer_apply h3 u v),
    ← advect_eq (cd u) (cd v) hv, advect_eq_jacobian]

lemma solution_combo (c : ℝ) (u d : H₃) (hu : Solenoidal u) (hd : Solenoidal d) :
    Solenoidal (c • u + d) := by
  rw [HartleySpace.solenoidal_iff] at *
  rw [map_add, map_smul, hu, hd]

lemma leray_rhs (ν c t : ℝ) (h : ℝ → R3 → R3) (hf : Solenoidal f) :
    HartleySpace.leray (rhs p₁ ν c h t f) = rhs p₁ ν c h t f := by
  rw [HartleySpace.solenoidal_iff] at hf
  rw [rhs, map_sub, HartleySpace.leray_leray, map_smul, leray_coordLaplacian, hf]

/-- `B` will be gradient minus the nonlinear transport source. -/
lemma curl_rhs_aux (ν c t : ℝ) (h : ℝ → R3 → R3) (f : H₃)
    (q : Sobolev 3 ℝ) (B : H₂)
    (he : B = HartleySpace.grad p₂ q - (HartleySpace.matrixDivergence p₂ (flux c h t f).1 +
      HartleySpace.toWeight p₂ (flux c h t f).2)) :
    HartleySpace.curl p₀ (rhs p₁ ν c h t f) = HartleySpace.curl p₀ B +
      ν • HartleySpace.coordLaplacian p₀ (HartleySpace.curl p₂ f) := by
  have gz : HartleySpace.curl p₀ (HartleySpace.grad p₂ q) = 0 :=
    (HartleySpace.curl_eq_zero_iff (h01.trans le12) _).mpr (HartleySpace.leray_grad h23 q)
  rw [rhs, map_sub, map_smul, curl_coordLaplacian, HartleySpace.curl_leray h01,
    he, map_sub, gz, zero_sub, ← curl_toWeight le12 h01,
    map_add (HartleySpace.toWeight p₁), matrixDivergence_lower,
      HartleySpace.toWeight_toWeight le12 le23]
  exact sub_eq_neg_add _ _

/-- Rewrite the advective source as gradient minus velocity cross vorticity.
This identifies the vorticity RHS as the curl of the velocity RHS. -/
lemma curl_rhs (ν c t : ℝ) (hd : IsDrift p₃ h) (hs : Solenoidal (h t))
    (hf : Solenoidal f) :
    ∃ B : H₂, (∀ x, B x = cross (c • f x + h t x) (HartleySpace.curl p₂ f x)) ∧
      HartleySpace.curl p₀ (rhs p₁ ν c h t f) = HartleySpace.curl p₀ B +
        ν • HartleySpace.coordLaplacian p₀ (HartleySpace.curl p₂ f) := by
  let d := HartleySpace.toWeight p₃ (liftDrift p₃ h t)
  have deco : (d : R3 → R3) = liftDrift p₃ h t := HartleySpace.coe_toWeight ((p₃).le_up 1) _
  have de := deco.trans (funext (hd.eq t))
  have hv := solution_combo c f d hf (by rwa [de])
  obtain ⟨q, hq⟩ := potential c f d
  refine ⟨_, fun x => ?_, curl_rhs_aux ν c t h f q _ rfl⟩
  have e : c • f x + h t x = (c • f + d) x := by
    rw [HartleySpace.add_apply h3, HartleySpace.smul_apply h3, de]
  rw [HartleySpace.sub_apply h2, hq, HartleySpace.add_apply h2, HartleySpace.coe_toWeight le23,
    e, cross_formula_hartleySpace _ _ hv, deco]
  simp only [flux]
  rw [stretch_apply h3, add_sub_add_right_eq_sub]

variable {u : ℝ → H₃} {t : ℝ} {v : H₁}

lemma curl_deriv (h : HasDerivWithinAt (fun s => HartleySpace.toWeight p₁ (u s)) v (Icc 0 T) t) :
    HasDerivWithinAt (fun s => HartleySpace.toWeight p₀ (HartleySpace.curl p₂ (u s)))
      (HartleySpace.curl p₀ v) (Icc 0 T) t := by
  simp only [← curl_of_low]
  exact (HartleySpace.curl p₀).hasFDerivAt.comp_hasDerivWithinAt t h

lemma leray_deriv (h : HasDerivWithinAt (fun s => HartleySpace.toWeight p₁ (u s)) v (Icc 0 T) t)
    (hu : ∀ t ∈ Icc 0 T, Solenoidal (u t)) (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    HartleySpace.leray v = v := by
  have e := HartleySpace.leray.hasFDerivAt.comp_hasDerivWithinAt t h
  refine (uniqueDiffOn_Icc hT t ht).eq_deriv _ (e.congr_of_mem (fun s hs => ?_) ht) h
  rw [Function.comp_apply, HartleySpace.leray_toWeight le13,
    (HartleySpace.solenoidal_iff _).mp (hu s hs)]

lemma residual {w : H₁} (hv : HartleySpace.leray v = v) (hw : HartleySpace.leray w = w)
    (h : HartleySpace.curl p₀ v = HartleySpace.curl p₀ w) : v = w := by
  rw [← sub_eq_zero, ← map_sub, HartleySpace.curl_eq_zero_iff h01, map_sub, hv, hw, sub_eq_zero] at h
  exact h

lemma toSolves (hν : 0 < ν) (hd : IsDrift p₃ h) (hs : ∀ t, Solenoidal (h t))
    (hT : 0 < T) (hu : CurlSolves ν c h f T u) : SolvesWithDrift ν c h f T u := by
  have sol : ∀ t ∈ Icc 0 T, Solenoidal (u t) :=
    fun t ht => (solenoidal_iff_coordDivergence (cd _)).mpr (funext (hu.div t ht))
  refine (lwpD h3 hν c hd).of_deriv h13 hu.continuous hu.init (fun t hto => ?_)
  have ht := Ioo_subset_Icc_self hto
  obtain ⟨-, b, hb, hb'⟩ := hu.equation t ht
  obtain ⟨B, hB, hB'⟩ := curl_rhs ν c t hd (hs t) (sol t ht)
  have e : b = B := HartleySpace.ext fun x => (hb x).trans (hB x).symm
  rw [e, ← hB'] at hb'
  have d := (hu.c1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have eq := residual (leray_deriv d sol hT ht) (leray_rhs ν c t h (sol t ht))
    ((uniqueDiffOn_Icc hT t ht).eq_deriv _ (curl_deriv d) hb')
  rw [eq] at d
  exact d.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hto.1 hto.2))

lemma toCurl (hν : 0 < ν) (hd : IsDrift p₃ h) (hs : ∀ t, Solenoidal (h t))
    (hf : Solenoidal f) (hT : 0 < T) (hu : SolvesWithDrift ν c h f T u) :
    CurlSolves ν c h f T u := by
  have p := lwpD h3 hν c hd
  obtain ⟨hl, he⟩ := p.maximal hu
  have uc := p.cont_solves hu
  have sol (t) (ht : t ∈ Icc 0 T) : Solenoidal (u t) := by
    rw [he ht]
    exact p.solenoidal hf ht.1 ((EReal.coe_le_coe ht.2).trans_lt hl)
  have d {t} (ht : t ∈ Icc 0 T) := p.hasDerivWithinAt h13 hu ht
  refine ⟨(he (left_mem_Icc.mpr hT.le)).trans (p.solution_zero f), uc, ?_, ?_, ?_⟩
  · refine (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT)).mpr
      ⟨fun _ ht => (d ht).differentiableWithinAt, ?_⟩
    have c' := (continuous_rhs p₁ ν c hd).comp_continuousOn (continuousOn_id.prodMk uc)
    exact c'.congr fun _ ht => (d ht).derivWithin (uniqueDiffOn_Icc hT _ ht)
  · exact fun t ht => congrFun ((solenoidal_iff_coordDivergence (cd _)).mp (sol t ht))
  · intro vort t ht
    obtain ⟨B, hB, he⟩ := curl_rhs ν c t hd (hs t) (sol t ht)
    refine ⟨HartleySpace.curl_apply h23 (cd _), B, hB, ?_⟩
    exact he ▸ (curl_deriv (d ht))

end CurlProof

/-- Equivalence of the vorticity formulation and the Sobolev mild equation. -/
public theorem curlSolves_iff : CurlBridge := by
  intro _ _ hν _ hd hs _ hf _ hT _
  exact ⟨CurlProof.toSolves hν hd hs hT, CurlProof.toCurl hν hd hs hf hT⟩

/-! ## Unforced -/

variable {ν c a b T : ℝ}

lemma ClassicalOn.shift {s r : Set ℝ} {u v : ℝ → R3 → R3} {p q : ℝ → R3 → ℝ}
    (h : ClassicalOn ν c s u p) (hm : MapsTo (· - a) r s)
    (ev : ∀ t ∈ r, v t = u (t - a)) (eq : ∀ t ∈ r, q t = p (t - a)) :
    ClassicalOn ν c r v q := by
  let g (z : ℝ × R3) := (z.1 - a, z.2)
  have cg : ContDiffOn ℝ ∞ g (r ×ˢ univ) :=
    (contDiffOn_fst.sub contDiffOn_const).prodMk contDiffOn_snd
  have mg : MapsTo g (r ×ˢ univ) (s ×ˢ univ) := fun _ hz => ⟨hm hz.1, hz.2⟩
  refine ⟨(h.smooth.comp cg mg).congr (fun z hz => congrFun (ev _ hz.1) z.2),
    (h.smooth_p.comp cg mg).congr (fun z hz => congrFun (eq _ hz.1) z.2),
    fun t ht => by rw [ev _ ht]; exact h.div _ (hm ht), fun t ht x => ?_⟩
  rw [ev t ht, eq t ht]
  have d : HasDerivWithinAt (· - a) 1 r t := (hasDerivWithinAt_id _ _).sub_const a
  have h' := (h.equation _ (hm ht) x).scomp (h := (· - a)) t d hm
  rw [one_smul] at h'
  exact h'.congr_of_mem (fun _ hs => congrFun (ev _ hs) x) ht

namespace UnforcedProof

variable {k l : ℕ} {f : Sobolev k R3}

lemma pressure_eq (hk : 2 ≤ (Weight.polynomial k).order) (hkl : k ≤ l) {g : Sobolev l R3}
    (he : (f : R3 → R3) = g) : (pressure f : R3 → ℝ) = pressure g := by
  have hl : 2 ≤ (Weight.polynomial l).order := hk.trans hkl
  have hle := Weight.polynomial_mono hkl
  have e : HartleySpace.outer f f = HartleySpace.toWeight
    (.polynomial k) (HartleySpace.outer g g) := by
    refine HartleySpace.ext fun x => ?_
    rw [HartleySpace.outer_apply hk, HartleySpace.coe_toWeight hle, HartleySpace.outer_apply hl, he]
  rw [pressure, e, HartleySpace.pressure_toWeight hle, HartleySpace.coe_toWeight hle]
  rfl

/-- Classical equations for data in all orders. Use persistence to view solution at levels
as high as needed. Pressure from projection is compatible across levels, so inherits
joint regularity from velocity. -/
lemma classical_start (hk : 3 ≤ k) (hν : 0 < ν) (hf : Solenoidal f) (hall : AllOrders f)
    (hT : 0 < T) (hl : T < lifespan ν c f) :
    ClassicalOn ν c (Icc 0 T) (fun t => solution ν c f t)
      (fun t => pressure (solution ν c f t)) := by
  have h2 : 2 ≤ (Weight.polynomial k).order := le_trans (by decide : 2 ≤ 3) hk
  let u := solution ν c f
  have l := lwp ℝ h2 hν c
  have hs (t) (ht : t ∈ Icc 0 T) : Solenoidal (u t) :=
    l.solenoidal hf ht.1 ((EReal.coe_le_coe ht.2).trans_lt hl)
  have hc (t) : ContDiff ℝ 1 (u t) := HartleySpace.contDiff (k := 1) hk _
  have hd : ∀ k : ℕ, 2 ≤ k → IsDrift (.polynomial k) (𝕜 := ℝ) 0 := fun _ _ => isDrift_zero ..
  have lift (j) (hkj : k ≤ j) :
      ∃ (g : Sobolev j R3) (v : ℝ → Sobolev j R3),
        Solves ν c g T v ∧ ∀ t ∈ Icc 0 T, ∀ x, v t x = u t x := by
    have hj : 2 ≤ (Weight.polynomial j).order := h2.trans hkj
    have q := lwp ℝ hj hν c
    obtain ⟨g, eg⟩ := hall j hj
    have hle := Weight.polynomial_mono hkj
    have e : HartleySpace.toWeight (.polynomial k) g = f := HartleySpace.ext fun x => by
      rw [HartleySpace.coe_toWeight hle, eg]
    change ↑T < lifespanWithDrift ν c 0 f at hl
    rw [← e, lifespan_polynomial (k := k) h2 hkj hν c (hd _ hj)] at hl
    refine ⟨g, _, q.solves hl, fun t ht x => ?_⟩
    rw [← HartleySpace.coe_toWeight hle (solutionWithDrift ν c 0 g t),
      q.solution_toWeight h2 hle ht.1 ((EReal.coe_le_coe ht.2).trans_lt hl), e]
  obtain ⟨hr, hr'⟩ := smooth_of_solves hν c hT (fun t => u t) hd
    (fun _ _ => by rw [liftDrift_zero]; exact contDiffOn_const)
    k (fun j hj => lift j (le_max_right _ _ |>.trans hj))
  change ClassicalOn ν c _ (fun t => u t) (fun t => pressure (u t))
  refine ⟨hr', joint_smooth k ?_,
    fun t ht => congrFun ((solenoidal_iff_coordDivergence (hc t)).mp (hs t ht)), fun t ht x => ?_⟩
  · intro j hkj
    obtain ⟨_, v, -, he⟩ := lift j hkj
    have cv := hr j v he
    exact ⟨fun t => pressure (v t),
      contDiffOn_const.clm_apply ((contDiffOn_const.clm_apply cv).clm_apply cv),
      fun t ht => congrFun (pressure_eq h2 hkj (funext (he t ht)).symm).symm⟩
  · have hk' : k ≤ k + 4 := Nat.le_add_right ..
    obtain ⟨g, v, hv, he⟩ := lift _ hk'
    have h4 : 4 ≤ (Weight.polynomial (k + 4)).order := Nat.le_add_left ..
    have e (t) (ht : t ∈ Icc 0 T) : (u t : R3 → R3) = v t := (funext (he t ht)).symm
    rw [CurlProof.advect_eq (hc _) (hc _) (hs t ht), pressure_eq h2 hk' (e t ht), e t ht]
    exact (solves_hasDeriv_eval h4 hν hv ht x).congr_of_mem
      (fun _ hs => congrFun (e _ hs) x) ht

/-- Shift to positive times by restarting; data in all orders by smoothing. -/
lemma classical_flow (hk : 3 ≤ k) (hν : 0 < ν) (hf : Solenoidal f)
    (ha : 0 ≤ a) (hab : a < b) (hl : b < lifespan ν c f) (hs : 0 < a ∨ AllOrders f) :
    ClassicalOn ν c (Icc a b) (fun t => solution ν c f t)
      (fun t => pressure (solution ν c f t)) := by
  have h2 : 2 ≤ (Weight.polynomial k).order := le_trans (by decide : 2 ≤ 3) hk
  have p := lwp ℝ h2 hν c
  have hl' := (EReal.coe_le_coe hab.le).trans_lt hl
  have hall : AllOrders (solution ν c f a) := by
    rcases eq_or_lt_of_le ha with he | he
    · rw [← he, solution, p.solution_zero]
      exact hs.resolve_left (not_lt.mpr he.ge)
    · intro j hj
      exact ⟨_, funext (solLift_apply (good_polynomial (k := k) h2) (good_polynomial hj) hν he hl')⟩
  have pos := sub_pos.mpr hab
  have L : ↑(b - a : ℝ) < lifespan ν c (solution ν c f a) := by
    rwa [← restart_lifespan h2 hν ha hl' pos.le, add_sub_cancel]
  have map : MapsTo (· - a) (Icc a b) (Icc 0 (b - a)) :=
    fun _ ht => ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩
  have e (t) (ht : t ∈ Icc a b) : solution ν c f t = solution ν c (solution ν c f a) (t - a) := by
    rw [← restart h2 hν ha (map ht).1, add_sub_cancel]
    rw [add_sub_cancel]
    exact (EReal.coe_le_coe ht.2).trans_lt hl
  exact (classical_start hk hν (p.solenoidal hf ha hl') hall pos L).shift map
    (fun t ht => by rw [e t ht]) (fun t ht => by rw [e t ht])

end UnforcedProof

/-- Maximality in the unforced case, with classical and curl guarantees. -/
public theorem unforced_bridge : UnforcedBridge := by
  intro k hk ν hν c f hf
  let v := Weight.polynomial 3
  let g := HartleySpace.toWeight v f
  have h3 : 2 ≤ v.order := by decide
  have h2 : 2 ≤ (Weight.polynomial k).order := h3.trans hk
  have p := lwp ℝ h2 hν c
  have q := lwp ℝ h3 hν c
  have hle : v ≤ Weight.polynomial k := Weight.polynomial_mono hk
  have hg : Solenoidal g := by rwa [show (g : R3 → R3) = f from HartleySpace.coe_toWeight hle f]
  have iff {T} (hT : 0 < T) {u} : CurlSolves ν c 0 g T u ↔ Solves ν c g T u :=
    curlSolves_iff hν (isDrift_zero ..) (fun _ => Solenoidal.zero) hg hT
  have life_eq : lifespan ν c g = lifespan ν c f :=
    lifespan_polynomial (k := 3) h3 hk hν c (isDrift_zero ..) f
  have down {T : ℝ} (hl : T < lifespan ν c f) :
      EqOn (fun t => HartleySpace.toWeight v (solution ν c f t)) (solution ν c g) (Icc 0 T) :=
    fun _ ht => p.solution_toWeight h3 hle ht.1 ((EReal.coe_le_coe ht.2).trans_lt hl)
  refine ⟨p.lifespan_pos _, p.solution_zero _, fun h => p.continuous h,
    UnforcedProof.classical_flow hk hν hf, ?_, ?_⟩
  · intro T hT hl
    apply (iff hT).mpr
    exact Volterra.Solves.congr (q.solves (hl.trans_eq life_eq.symm)) (down hl)
  · intro T hT u hu
    obtain ⟨hl, e⟩ := q.maximal ((iff hT).mp hu)
    have hL := hl.trans_eq life_eq
    refine ⟨hL, fun t ht x => ?_⟩
    rw [(e ht).trans (down hL ht).symm, HartleySpace.coe_toWeight hle]

end SobolevSolution

end

end OAI.MathematicalPhysics.NavierStokes
