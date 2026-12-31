module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Linear Volterra solves with quantitative jet bounds

`Volterra.solve` solves a linear zero-data ODE. We estimate the jets of its terminal
value for parameter families. By time rescaling (`compress`) one also gets the
full joint jets. The hypothesis that the exponential of the coefficient norm stays
within the budget controls the Gronwall loss.

* Work on continuous paths to reduce solving the ODE to inverting a bounded linear
  map (`pathVolterra`). Jets of families of paths can be estimated via evaluation.
* Composing with inversion preserves normalized jets if the inverse itself is
  bounded in-budget (`JetAt.clm_inverse`). Translate to a computation at the identity.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Set Filter ContinuousLinearMap
open scoped unitInterval Topology ContDiff
open scoped FastInstances FastInstances.Normed

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Ultra.JetAt

variable {b : Budget} {x : Hy X}

lemma clm_inverse [CompleteSpace E] {A : Hy (X → E →L[ℝ] F)} {k : ℕ}
    (h : JetAt b k 1 A x) (hi : Ev ((A x).IsInvertible))
    (hb : ‖(A x).inverse‖ ≲[b] 1) :
    JetAt b k 1 (fun y => (A y).inverse) x := by
  have h₀ : JetAt b k 1 (fun _ => (A x).inverse) x := const hb
  let B : Hy (X → E →L[ℝ] E) := fun y => (A x).inverse ∘L A y
  have h₁ : JetAt b k 1 B x :=
    (h₀.bilinear (compL ℝ E F E) h (.const _)).mono (by rw [one_mul])
  have he : (ContinuousLinearMap.id ℝ E).IsInvertible := ⟨.refl .., rfl⟩
  have h₂ : JetAt b k 1 inverse (B x) :=
    (of_near he.contDiffAt_map_inverse tendsto_const_nhds).congr_point
      (hi.mono fun h => h.inverse_comp_self.symm)
  have h₃ : JetAt b k 1 (fun y => (B y).inverse ∘L (A x).inverse) x :=
    ((h₁.comp_left h₂ (.const _)).bilinear (compL ℝ F E E) h₀ (.const _)).mono
      (by rw [one_mul])
  refine h₃.congr ?_
  filter_upwards [hi] with i hi
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [← hi.inverse_comp_of_left]
  congr 1
  ext z
  exact (hi.self_apply_inverse _).symm

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
  {f : Hy (X → C(T, E))} {k : Hy ℕ} {A : Hy ℝ}

lemma of_eval [Nonempty T] (hf : Ev (ContDiffAt ℝ k f x))
    (h : ∀ t : Hy T, JetAt b k A (fun y => f y t) x) : JetAt b k A f x := by
  obtain ⟨C, hb, hp, hC⟩ := jetAt_uniform b (fun _ : T => True) (fun _ => k)
    (fun _ => A) (fun t y => f y t) (fun _ => x) (fun t _ => h t)
  refine ⟨hf, C, b.bound_one.mp hb, hp, ?_⟩
  filter_upwards [hf, hp, hC] with i hf hp hC
  rw [abs_of_nonneg (jnorm_nonneg ..)]
  apply jnorm_le_iff.mpr
  intro j hj
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  let L : C(T, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ t
  change ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ j f x) v‖ ≤ _
  rw [← L.iteratedFDeriv_comp_left hf (by exact_mod_cast hj)]
  exact ((iteratedFDeriv ℝ j (L ∘ f) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right
      ((iteratedFDeriv_le_jnorm hj).trans (hC t trivial).2) (by positivity))

lemma eval (hf : JetAt b k A f x) (t : Hy T) : JetAt b k A (fun y => f y t) x := by
  have h : ‖(ContinuousMap.evalCLM ℝ t : C(T, E) →L[ℝ] E)‖ ≲[b] 1 :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_evalCLM_le t))
  simpa only [ContinuousMap.evalCLM_apply, one_mul] using hf.clm_comp h

end Ultra.JetAt

open Ultra

namespace Volterra
variable [CompleteSpace E]

/-- Solve `v' = A v + f`, `v(0) = 0`, for continuous coefficients. -/
def solve (A : ℝ → E →L[ℝ] E) (f : ℝ → E) : ℝ → E :=
  Classical.epsilon fun v => v 0 = 0 ∧ ∀ t, HasDerivAt v (A t (v t) + f t) t

variable {A : ℝ → E →L[ℝ] E} {f : ℝ → E}

private lemma spec (ha : Continuous A) (hf : Continuous f) :
    solve A f 0 = 0 ∧ ∀ t, HasDerivAt (solve A f) (A t (solve A f t) + f t) t := by
  apply Classical.epsilon_spec (p :=
    fun v => v 0 = 0 ∧ ∀ t, HasDerivAt v (A t (v t) + f t) t)
  obtain ⟨v, hz, hd⟩ := exists_linear_ode isPreconnected_univ ha.continuousOn
    hf.continuousOn (mem_univ 0) 0
  exact ⟨v, hz, fun t => (hd t trivial).hasDerivAt Filter.univ_mem⟩

lemma zero (ha : Continuous A) (hf : Continuous f) : solve A f 0 = 0 :=
  (spec ha hf).1

lemma deriv (ha : Continuous A) (hf : Continuous f) (t : ℝ) :
    HasDerivAt (solve A f) (A t (solve A f t) + f t) t :=
  (spec ha hf).2 t

lemma eq (ha : Continuous A) (hf : Continuous f) {v : ℝ → E} (hz : v 0 = 0)
    (hd : ∀ t, HasDerivAt v (A t (v t) + f t) t) (t : ℝ) :
    solve A f t = v t :=
  unique_linear_ode isPreconnected_univ ha.continuousOn
    (fun s _ => (deriv ha hf s).hasDerivWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt)
    trivial ((zero ha hf).trans hz.symm) (mem_univ t)

lemma smul (ha : Continuous A) (hf : Continuous f) (c t : ℝ) :
    solve A (fun s => c • f s) t = c • solve A f t := by
  refine eq ha (show Continuous (fun s => c • f s) by fun_prop) (v := fun u => c • solve A f u)
    (by rw [zero ha hf, smul_zero]) (fun u => ?_) t
  rw [map_smul, ← smul_add]
  exact (deriv ha hf u).const_smul c

/-- Factor off the simple zero at 0. -/
lemma compress (ha : Continuous A) (hf : Continuous f) (t : ℝ) :
    solve A f t = t • solve (fun s => t • A (t * s)) (fun s => f (t * s)) 1 := by
  have hc : Continuous (fun s => t • A (t * s)) :=
    by fun_prop
  have hd : Continuous (fun s => f (t * s)) := hf.comp (continuous_const.mul continuous_id)
  rw [← smul hc hd t, eq hc (show Continuous (fun s => t • f (t * s)) by fun_prop)
    (v := fun s => solve A f (t * s)) (by rw [mul_zero, zero ha hf]), mul_one]
  intro s
  rw [smul_apply, ← smul_add]
  exact (deriv ha hf _).scomp s (by simpa using (hasDerivAt_id' s).const_mul t)

private def trace (g : ℝ → F) : C(I, F) := ContinuousMap.mkD (fun t => g t) 0

omit [NormedSpace ℝ F] in
private lemma trace_apply {g : ℝ → F} (hg : Continuous g) (t : I) : trace g t = g t := by
  have h : Continuous (fun t : I => g t) := hg.comp continuous_subtype_val
  rw [trace, ContinuousMap.mkD_of_continuous h]
  rfl

lemma continuous (ha : Continuous A) (hf : Continuous f) :
    Continuous (solve A f) :=
  continuous_iff_continuousAt.mpr fun t => (deriv ha hf t).continuousAt

private lemma residual (ha : Continuous A) (hf : Continuous f) :
    pathVolterra (nemCLM (trace A)) (trace (solve A f)) = pathPrimitive (trace f) := by
  let v := trace (solve A f)
  let g := nemCLM (trace A) v
  change v - pathPrimitive g = _
  rw [sub_eq_iff_eq_add', ← map_add]
  have hd : PathDeriv v ⇑(g + trace f) := by
    apply pathDeriv_mk _ (trace_apply (continuous ha hf))
    intro t
    change HasDerivWithinAt _ (trace A t (v t) + trace f t) _ _
    unfold v
    rw [trace_apply ha, trace_apply hf, trace_apply (continuous ha hf)]
    exact (deriv ha hf t).hasDerivWithinAt
  have hz : v 0 = 0 := (trace_apply (continuous ha hf) _).trans (zero ha hf)
  exact (eq_pathPrimitive_iff.mpr ⟨hd, hz⟩).trans (zero_add _)

open intervalIntegral in
lemma norm_le (ha : Continuous A) (hf : Continuous f) {K : ℝ}
    (hK : ∀ t ∈ I, ‖A t‖ ≤ K) {t : ℝ} (ht : t ∈ I) :
    ‖solve A f t‖ ≤ Real.exp K * ∫ s in (0 : ℝ)..1, ‖f s‖ := by
  have h0 : 0 ≤ K := (norm_nonneg _).trans (hK t ht)
  rw [show t = (⟨t, ht⟩ : I) by rfl, ← trace_apply (continuous ha hf)]
  refine (ContinuousMap.norm_coe_le_norm ..).trans ?_
  refine (norm_le_pathVolterra (L := nemCLM (trace A)) h0 (fun g u => ?_) _).trans ?_
  · rw [nemCLM_apply, trace_apply ha]
    exact (A u).le_of_opNorm_le_of_le (hK u u.2) le_rfl
  rw [residual ha hf]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (ContinuousMap.norm_le _
    (integral_nonneg zero_le_one fun s _ => norm_nonneg (f s))).mpr
  intro u
  have huv : EqOn (fun s => trace f (pathProj s)) f (uIcc 0 u) := by
    rw [uIcc_of_le u.2.1]
    intro s hs
    have hp : s ∈ I := ⟨hs.1, hs.2.trans u.2.2⟩
    simp only [trace_apply hf, pathProj, projIcc_of_mem _ hp]
  rw [pathPrimitive_apply, integral_congr huv]
  exact (norm_integral_le_integral_norm u.2.1).trans
    (integral_mono_interval le_rfl u.2.1 u.2.2 (.of_forall fun _ => norm_nonneg _)
      (hf.norm.intervalIntegrable ..))

section Jets

variable {b : Budget} {k : ℕ} {x : Hy X} {G : Hy ℝ}

private lemma jet_aux {a : Hy (X → F)} {f v : Hy (X → E)}
    (D : E →L[ℝ] E) (L : F →L[ℝ] E →L[ℝ] E) (P : E →L[ℝ] E)
    (hu : ∀ z, (D - L z).IsInvertible ∧ ‖(D - L z).inverse‖ ≤ Real.exp ‖z‖)
    (ha : JetAt b k 1 a x) (hb : Real.exp ‖a x‖ ≲[b] 1) (hf : JetAt b k G f x)
    (he : Ev (∀ y, (D - L (a y)) (v y) = P (f y))) : JetAt b k G v x := by
  have h : JetAt b k 1 (fun y => (D - L (a y)).inverse) x :=
    ((JetAt.const (.const _)).sub (ha.map L)).clm_inverse
      (.of_forall (hu _).1)
      (.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (hu _).2)) hb)
  refine ((h.clm_apply (hf.map P) (.const _)).mono (.of_ev_eq (.of_forall (one_mul _)))).congr ?_
  filter_upwards [he] with i he
  exact Eventually.of_forall fun y => by
    dsimp only
    rw [← he, (hu _).1.inverse_apply_self]

private lemma jet_trace {f : Hy (X × ℝ → F)} (hc : Ev (ContDiff ℝ k f))
    (hj : ∀ t : Hy ℝ, Ev (t ∈ I) → JetAt b k G (fun y => f (y, t)) x) :
    JetAt b k G (fun y => trace fun s => f (y, s)) x := by
  apply JetAt.of_eval
  · filter_upwards [hc] with i hi
    exact contDiffAt_mkD (γ := ⟨Subtype.val, continuous_subtype_val⟩)
      (fun _ => hi.contDiffAt) (by simp)
  · intro t
    refine (hj t (.of_forall t.2)).congr ?_
    filter_upwards [hc] with i hi
    exact Eventually.of_forall fun y =>
      trace_apply (hi.continuous.comp (continuous_const.prodMk continuous_id)) t

omit [NormedSpace ℝ F] in
private lemma exp_trace {a : Hy (ℝ → F)} (hc : Ev (Continuous a))
    (hb : ∀ t : Hy ℝ, Ev (t ∈ I) → Real.exp ‖a t‖ ≲[b] 1) :
    Real.exp ‖trace a‖ ≲[b] 1 := by
  have he : Ev (∃ t : I, ‖trace a‖ = ‖a t‖) := by
    filter_upwards [hc] with i hi
    obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      (trace a).continuous.norm.continuousOn
    refine ⟨t, ?_⟩
    rw [← trace_apply hi]
    exact le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      fun u => ht (mem_univ u)) ((trace a).norm_coe_le_norm t)
  obtain ⟨t, ht⟩ := ev_exists.mp he
  exact .trans (.of_ev_eq (ht.mono fun h => congrArg Real.exp h))
    (hb t (.of_forall t.2))

/-- Parameter derivatives of the zero-data solve up to time 1.
The exponential bound pays for the inverse of the Volterra operator. -/
lemma jetAt {a : Hy (X × ℝ → E →L[ℝ] E)} {g : Hy (X × ℝ → E)}
    (ha : Ev (ContDiff ℝ k a)) (hg : Ev (ContDiff ℝ k g))
    (haj : ∀ t : Hy ℝ, Ev (t ∈ I) → JetAt b k 1 (fun y => a (y, t)) x)
    (hgj : ∀ t : Hy ℝ, Ev (t ∈ I) → JetAt b k G (fun y => g (y, t)) x)
    (hb : ∀ t : Hy ℝ, Ev (t ∈ I) → Real.exp ‖a (x, t)‖ ≲[b] 1) :
    JetAt b k G (fun y => solve (fun t => a (y, t)) (fun t => g (y, t)) 1) x := by
  let v : Hy (X → C(I, E)) := fun y => trace (solve (fun t => a (y, t)) (fun t => g (y, t)))
  have h : JetAt b k G v x := by
    refine jet_aux (ContinuousLinearMap.id ℝ _)
      ((compL ℝ C(I, E) C(I, E) C(I, E) pathPrimitive).comp nemCLM) pathPrimitive
      (fun z => pathVolterra_inverse (L := nemCLM z) z.continuous (fun _ _ => rfl)
        z.norm_coe_le_norm)
      (jet_trace ha haj) (exp_trace ?_ hb) (jet_trace hg hgj) ?_
    · exact ha.mono fun hc => hc.continuous.comp (continuous_const.prodMk continuous_id)
    · filter_upwards [ha, hg] with i ha hg
      exact fun _ => residual (by fun_prop) (by fun_prop)
  refine (h.eval 1).congr ?_
  filter_upwards [ha, hg] with i ha hg
  exact Eventually.of_forall fun _ => (trace_apply (continuous (by fun_prop) (by fun_prop)) 1).symm

private lemma jet_slice {g : X × ℝ → F} (x : X) (hg : ContDiff ℝ k g)
    (t : Hy ℝ) (ht : Ev (t ∈ I)) :
    JetAt Budget.base k 1 (fun y => g (y, t)) x := by
  have h : ‖t‖ ≲[Budget.base] 1 :=
    .of_le (.of_forall (norm_nonneg _)) (ht.mono fun h => by
      rw [Real.norm_of_nonneg h.1]; exact h.2)
  exact ((JetAt.id (.const _)).prodMk (.const h)).comp_left
    (.of_compact (isCompact_singleton (x := x) |>.prod isCompact_Icc)
      (fun _ _ => hg.contDiffAt) (ht.mono fun ht => ⟨rfl, ht⟩)) (.const _)

lemma contDiff {a : X × ℝ → E →L[ℝ] E} {g : X × ℝ → E}
    (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun y => solve (fun t => a (y, t)) (fun t => g (y, t)) 1) := by
  refine contDiff_infty.mpr fun k => contDiff_iff_contDiffAt.mpr fun x => ?_
  have ac := contDiff_infty.mp ha k
  have gc := contDiff_infty.mp hg k
  refine ev_const.mp (jetAt (.of_forall ac) (.of_forall gc) (jet_slice x ac)
    (jet_slice x gc) ?_).cd
  obtain ⟨M, hM⟩ := isCompact_Icc (a := 0) (b := 1) |>.exists_bound_of_continuousOn
    (ac.continuous.comp (continuous_const (y := x) |>.prodMk continuous_id)).continuousOn
  exact fun _ ht => .trans (.of_le (.of_forall (Real.exp_pos _).le)
    (ht.mono fun h => Real.exp_le_exp.mpr (hM _ h))) (.const _)

end Jets

end Volterra

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
