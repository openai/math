module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Shoot.Rotate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Shoot

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ax Filter Set
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-!
# Elementary shooting tools

Rank-nullity for shooting (exact, and with small errors in a linear
problem), estimates for finite-dimensional readings, and radial ODEs.
-/

section

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Estimate for a linear relation unique in the second component. -/
lemma reading (R : E → F → Prop)
    (zero : R 0 0)
    (add : ∀ {x y u v}, R x u → R y v → R (x+y) (u+v))
    (smul : ∀ (c : ℝ) {x u}, R x u → R (c • x) (c • u))
    (uniq : ∀ u, R 0 u → u = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x u}, R x u → ‖u‖ ≤ C * ‖x‖ := by
  let G : Submodule ℝ (E × F) := {
    carrier := {x | R x.1 x.2}
    zero_mem' := zero
    add_mem' := fun h g => add h g
    smul_mem' := fun c _ h => smul c h
  }
  let p := (LinearMap.fst ℝ E F).comp G.subtype
  have hp : LinearMap.ker p = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr ?_
    rintro ⟨⟨x, u⟩, h⟩ (e : x=0)
    subst x
    exact Subtype.ext (Prod.ext rfl (uniq u h))
  obtain ⟨L, h⟩ := p.exists_leftInverse_of_injective hp
  let T := ((LinearMap.snd ℝ E F).comp (G.subtype.comp L)).toContinuousLinearMap
  refine ⟨‖T‖+1, by positivity, fun {x u} hx => ?_⟩
  have hu : T x = u := congrArg (fun z : G => z.1.2)
    (LinearMap.congr_fun h (⟨⟨x, u⟩, hx⟩ : G))
  rw [← hu]
  exact (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (norm_nonneg x))

private lemma approx_map (R : E → F → ℝ → Prop)
    (add : ∀ {x y u v c d}, R x u c → R y v d → R (x+y) (u+v) (c+d))
    (smul : ∀ (a : ℝ) {x u c}, R x u c → R (a • x) (a • u) (|a| * c))
    (total : ∀ x ε, 0 < ε → ∃ u, R x u ε) (η : ℝ) (hη : 0 < η) :
    ∃ L : E →ₗ[ℝ] F, ∀ x, ∃ c, 0 ≤ c ∧ c ≤ η * ‖x‖ ∧ R x (L x) c := by
  classical
  let b := Module.finBasis ℝ E
  let v i := (b.coord i).toContinuousLinearMap
  let K := ∑ i, ‖v i‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let δ := η/(K+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδη : δ * K ≤ η := by
    have e : δ * (K+1) = η := div_mul_cancel₀ _ (by positivity)
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq e
  choose u hu using fun i => total (b i) δ hδ
  refine ⟨b.constr ℝ u, fun x => ?_⟩
  rw [Module.Basis.constr_apply_fintype]
  let a i := b.equivFun x i
  refine ⟨∑ i, |a i| * δ, Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) hδ.le, ?_, ?_⟩
  · have h : ∑ i, |a i| ≤ K * ‖x‖ := by
      unfold K
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => (v i).le_opNorm x
    rw [← Finset.sum_mul, mul_comm]
    refine (mul_le_mul_of_nonneg_left h hδ.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδη (norm_nonneg x)
  · change R x (∑ i, a i • u i) _
    have e : ∑ i, a i • b i = x := b.sum_repr x
    rw [← e]
    generalize (Finset.univ : Finset (Fin (Module.finrank ℝ E))) = s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      obtain ⟨_, h⟩ := total x 1 zero_lt_one
      simpa using smul 0 h
    | insert i _ hi ih =>
      simp only [Finset.sum_insert hi]
      exact add (smul _ (hu i)) ih

private lemma singular (L : ℝ × E →ₗ[ℝ] E) :
    ∃ x, L x = 0 ∧ x ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
    (f := L) (by simp))

/-- Exact shooting, using initial data and output test spaces of the same
dimension, with an extra scalar to turn on the forcing terms. `R (z, h) y`
means a trial solution with parameters z (forcing scalar), h (initial data)
and output y. Seek `R (1, h) 0`. -/
lemma shoot_exact (R : ℝ × E → E → Prop)
    (add : ∀ {x y u v}, R x u → R y v → R (x+y) (u+v))
    (smul : ∀ (a : ℝ) {x u}, R x u → R (a • x) (a • u))
    (total : ∀ x, ∃ u, R x u)
    (ker : ∀ h, R (0, h) 0 → h = 0) :
    ∃ h, R (1, h) 0 := by
  obtain ⟨L, h⟩ := approx_map (fun x u _ => R x u)
    (fun h g => add h g) (fun a {_ _ _} h => smul a h) (fun x _ _ => total x) 1 zero_lt_one
  obtain ⟨⟨z, e⟩, hz, nz⟩ := singular L
  obtain ⟨_, _, _, he⟩ := h (z, e)
  rw [hz] at he
  have ne : z ≠ 0 := by
    rintro rfl
    exact nz (Prod.ext rfl (ker _ he))
  refine ⟨z⁻¹ • e, ?_⟩
  simpa [inv_mul_cancel₀ ne] using smul z⁻¹ he

/-- Shooting with arbitrarily small errors, given a quantitative estimate
in the kernel. The last parameter is a bound on the error. -/
lemma shoot_approx (R : ℝ × E → E → ℝ → Prop)
    (add : ∀ {x y u v c d}, R x u c → R y v d → R (x+y) (u+v) (c+d))
    (smul : ∀ (a : ℝ) {x u c}, R x u c → R (a • x) (a • u) (|a| * c))
    (total : ∀ x ε, 0 < ε → ∃ u, R x u ε)
    (ker : ∃ C, 0 < C ∧ ∀ {z h c}, 0 ≤ c → R (z, h) 0 c → ‖h‖ ≤ C * (|z|+c))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ h c, 0 ≤ c ∧ c ≤ ε ∧ R (1, h) 0 c := by
  obtain ⟨C, hC, k⟩ := ker
  let η := ε / ((1+C)*(1+ε))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨L, h⟩ := approx_map R add smul total η hη
  obtain ⟨⟨z, e⟩, hz, nz⟩ := singular L
  obtain ⟨c, hc, hc', he⟩ := h (z, e)
  rw [hz] at he
  have hb := k hc he
  have hp : ‖(z, e)‖ ≤ (1+C) * (|z|+c) := by
    rw [Prod.norm_def]
    have n : 0 ≤ |z|+c := by positivity
    refine max_le ?_ (hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) n))
    rw [Real.norm_eq_abs]
    exact (le_add_of_nonneg_right hc).trans (le_mul_of_one_le_left n (le_add_of_nonneg_right hC.le))
  have cs : c ≤ ε * |z| := by
    have h' := hc'.trans (mul_le_mul_of_nonneg_left hp hη.le)
    have h'' : c ≤ ε * (|z|+c) / (1+ε) := h'.trans_eq (by
      unfold η; field_simp)
    linarith only [(le_div_iff₀ (show 0 < 1+ε by positivity)).mp h'']
  have ne : z ≠ 0 := by
    intro h0
    rw [h0, abs_zero, mul_zero] at cs
    rw [h0, abs_zero, zero_add, le_antisymm cs hc, mul_zero] at hb
    exact nz (Prod.ext h0 (norm_le_zero_iff.mp hb))
  refine ⟨z⁻¹ • e, |z⁻¹| * c, mul_nonneg (abs_nonneg _) hc, ?_, ?_⟩
  · rw [abs_inv, ← div_eq_inv_mul]
    exact (div_le_iff₀ (abs_pos.mpr ne)).mpr cs
  · simpa [inv_mul_cancel₀ ne] using smul z⁻¹ he

end

section ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma ode_first [CompleteSpace E] {a s : ℝ}
    {A : ℝ → E →L[ℝ] E} {f : ℝ → E}
    (hA : ContDiffOn ℝ ∞ A (Ioi a))
    (hf : ContDiffOn ℝ ∞ f (Ioi a)) (hs : a < s) (x : E) :
    ∃ u, u s = x ∧ ContDiffOn ℝ ∞ u (Ioi a) ∧
      (∀ r, a < r → HasDerivAt u (A r (u r) + f r) r) ∧
      (x = 0 → EqOn f 0 (Ioc a s) → EqOn u 0 (Ioc a s)) := by
  obtain ⟨u, init, h⟩ := exists_linear_ode isPreconnected_Ioi hA.continuousOn hf.continuousOn hs x
  have hd r (hr : r ∈ Ioi a) : HasDerivAt u (A r (u r) + f r) r :=
    (h r hr).hasDerivAt (isOpen_Ioi.mem_nhds hr)
  refine ⟨u, init, ?_, hd, ?_⟩
  · have dif : DifferentiableOn ℝ u (Ioi a) := fun r hr => (h r hr).differentiableWithinAt
    rw [contDiffOn_infty]
    intro n
    induction n with
    | zero => exact contDiffOn_zero.mpr dif.continuousOn
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨dif, by simp, ?_⟩
      exact (((contDiffOn_infty.mp hA n).clm_apply ih).add
        (contDiffOn_infty.mp hf n)).congr fun r hr => (hd _ hr).deriv
  · intro hx hf0
    have sub : Ioc a s ⊆ Ioi a := fun _ h' => h'.1
    refine unique_linear_ode (b := f) isPreconnected_Ioc (hA.continuousOn.mono sub)
      (fun r hr => (h r (sub hr)).mono sub) ?_ (right_mem_Ioc.mpr hs) (init.trans hx)
    intro r hr
    rw [Pi.zero_apply, map_zero, hf0 hr, zero_add]
    exact hasDerivWithinAt_const ..

/-- Smooth second-order block form `c u'' + D(u, u') = f` on r>a. -/
lemma ode [CompleteSpace E] {a s : ℝ}
    {D : ℝ → E × E →L[ℝ] E} {f : ℝ → E} {c : ℝ → ℝ}
    (hc : ContDiffOn ℝ ∞ c (Ioi a)) (hne : ∀ r ∈ Ioi a, c r ≠ 0)
    (hD : ContDiffOn ℝ ∞ D (Ioi a)) (hf : ContDiffOn ℝ ∞ f (Ioi a))
    (hs : a < s) (x v : E) :
    ∃ u, u s = x ∧ deriv u s = v ∧ ContDiffOn ℝ ∞ u (Ioi a) ∧
      (∀ r, a < r → c r • deriv (deriv u) r + D r (u r, deriv u r) = f r) ∧
      (x = 0 → v = 0 → EqOn f 0 (Ioc a s) → EqOn u 0 (Ioc a s)) := by
  let A (r : ℝ) := ((ContinuousLinearMap.inl ℝ E E).comp (.snd ℝ E E)) -
    ((ContinuousLinearMap.inr ℝ E E).comp ((c r)⁻¹ • D r))
  let b (r : ℝ) := ((0:E), (c r)⁻¹ • f r)
  have hA : ContDiffOn ℝ ∞ A (Ioi a) :=
    contDiffOn_const.sub (contDiffOn_const.clm_comp ((hc.inv hne).smul hD))
  have hb : ContDiffOn ℝ ∞ b (Ioi a) :=
    contDiffOn_const.prodMk ((hc.inv hne).smul hf)
  obtain ⟨U, h0, hr, hd, hz⟩ := ode_first hA hb hs (x, v)
  let u := fun r => (U r).1
  let w := fun r => (U r).2
  have dw r (h : a < r) : deriv u r = w r := by
    have t := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt _ (hd r h)
    refine t.deriv.trans ?_
    simp [A, b, w]
  refine ⟨u, congrArg Prod.fst h0, (dw s hs).trans (congrArg Prod.snd h0), hr.fst, ?_, ?_⟩
  · intro r h
    have t := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt _ (hd r h)
    have dw' : deriv w r = -((c r)⁻¹ • D r (U r)) + (c r)⁻¹ • f r := by
      refine t.deriv.trans ?_
      simp [A, b]
    have e : deriv u =ᶠ[𝓝 r] w := (lt_mem_nhds h).mono dw
    rw [dw r h, e.deriv_eq, dw', smul_add, smul_neg, smul_inv_smul₀ (hne _ h),
      smul_inv_smul₀ (hne _ h)]
    change -D r (U r) + f r + D r (U r) = _
    abel
  · intro hx hv hf0 r h
    refine congrArg Prod.fst (hz (Prod.ext hx hv) ?_ h)
    intro q hq
    simp only [b, hf0 hq, Pi.zero_apply, smul_zero]
    rfl

end ODE

end

/-!
# The ODE on traces

Reduction is possible since the operator preserves angular bands.
Its principal radial coefficient is scalar. To find the lower-order
coefficients, apply the operator to affine trace curves.
-/

section
open SmoothBranching.Extensions

open Chart Engine Kerr

variable {k : Rank} {b : Band} {x : V 4} {u f : V 4 → k.R} {a r : ℝ}

lemma positive (h : 2 < r) : 0 < r := lt_trans (by norm_num) h

lemma Angular.good (h : Angular k b u x) : GoodTwo k false u x :=
  ⟨h.cd.of_le (by decide), h.symm, True.intro⟩

def Above (k : Rank) (b : Band) (a : ℝ) (u : V 4 → k.R) : Prop :=
  ∀ x, a < srad x → Angular k b u x

lemma above_event (hx : a < srad x) : ∀ᶠ y in 𝓝 x, a < srad y :=
  continuous_srad.continuousAt.eventually (lt_mem_nhds hx)

lemma Mode.derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : G → V 4 → E} (h : ∀ᶠ y in 𝓝 x, Mode b (fun g => v g y))
    (d : ∀ g, ContDiffAt ℝ ∞ (v g) x) (i : Fin 4) :
    Mode b (fun g => pd i (v g) x) :=
  (Mode.diff h (fun g => (d g).differentiableAt (by decide))).map
    ((ContinuousLinearMap.apply ℝ E (Pi.single i 1)).toLinearMap)

namespace Above

variable (h : Above k b a u)
include h

lemma jet (hx : a < srad x) :
    Mode b (fun g => jetTwo (rotate k g u) x) := by
  let v := fun g => rotate k g u
  have d y (hy : a < srad y) g : ContDiffAt ℝ ∞ (v g) y :=
    cd_rotate g (h _ (by rwa [g.radius])).cd
  have once y (hy : a < srad y) j : Mode b (fun g => pd j (v g) y) :=
    Mode.derivative ((above_event hy).mono fun _ hz => (h _ hz).mode) (d y hy) j
  have twice i j : Mode b (fun g => pd i (pd j (v g)) x) :=
    Mode.derivative ((above_event hx).mono fun _ hy => once _ hy j)
      (fun g => (d x hx g).pd j le_rfl) i
  exact (h _ hx).mode.pair ((Mode.pi (once x hx)).pair (Mode.pi fun i => Mode.pi (twice i)))

variable [BLTheory] [ReductionTheory]

lemma time_op (ha : 2 ≤ a) (hx : a < srad x) : StationaryAt (schwarzOp k u) x := by
  intro t
  have ch : IsChange (shiftT t) x :=
    ⟨(contDiff_shiftT t).contDiffAt, by rw [jacmat_shiftT, Matrix.det_one]; simp⟩
  have hy : a < srad (shiftT t x) := by rwa [srad_shiftT]
  have e := (ReductionTheory.natural_L k).real_back ch (good_schwarz (ha.trans_lt hy)) (h _ hy).good
  rw [back_real, jacmat_shiftT, Rank.pull_one] at e
  refine e.symm.trans (L_congr ?_ ?_)
  · exact Eventually.of_forall fun _ => by
      rw [back_real, jacmat_shiftT, Rank.pull_one]; exact (both_bl ..).time _
  · exact (above_event hx).mono fun y hz => by
      rw [back_real, jacmat_shiftT, Rank.pull_one]; exact (h y hz).time _

lemma op (ha : 2 ≤ a) : Above k b a (schwarzOp k u) :=
  fun x hx => {
    symm := (above_event hx).mono fun _ hy =>
      (ReductionTheory.natural_L k).real_symm (good_schwarz (ha.trans_lt hy)) (h _ hy).good
    near := (above_event hx).mono fun _ hy =>
      have m := metric_schwarz (ha.trans_lt hy)
      cd_L (m.contDiffAt.of_le le_top) m.det_ne (h _ hy).cd le_rfl
    time := h.time_op ha hx
    mode := ((h.jet hx).map (LC k (jetTwo (bl 0) x)).toLinearMap).cong fun g =>
      (L_rotate g (ha.trans_lt hx) (h _ (by rwa [g.radius])).good).symm }

end Above

/-! ## Comparing Hessian terms -/

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Zero first jet with given second derivatives. -/
structure Pure (x : V 4) (u : V 4 → E) (H : Fin 4 → Fin 4 → E) : Prop where
  cd : ContDiffAt ℝ 2 u x
  zero : u x = 0
  first : ∀ i, pd i u x = 0
  second : ∀ i j, pd i (pd j u) x = H i j

private lemma diff {z : E} {f : E → F} (h : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ f z := h.differentiableAt (by decide)

private lemma dp {v : V 4 → E} (h : ContDiffAt ℝ 2 v x) (i) :
    DifferentiableAt ℝ (pd i v) x :=
  (h.pd (m := 1) i le_rfl).differentiableAt (by decide)

namespace Pure
variable {v : V 4 → E} {H : Fin 4 → Fin 4 → E}

lemma jet (h : Pure x v H) : jetTwo v x = (0, 0, H) :=
  Prod.ext h.zero (Prod.ext (funext h.first) (funext fun i => funext (h.second i)))

lemma operator {𝕜 : Type} [RCLike 𝕜] {v : V 4 → k.Ten 𝕜} {H} (h : Pure x v H)
    (g : V 4 → Reduced.Mx (Fin 4) 𝕜) :
    L k g v x = Reduced.tr (g x)⁻¹ H := by
  rw [L_eq, h.jet, LC_top]; rfl

lemma apply {A : V 4 → E →L[ℝ] F} (h : Pure x v H) (c : ContDiffAt ℝ 2 A x) :
    Pure x (fun y => A y (v y)) (fun i j => A x (H i j)) where
  cd := c.clm_apply h.cd
  zero := by rw [h.zero, map_zero]
  first i := by rw [pd_clm_apply (diff c) (diff h.cd), h.zero, h.first, map_zero, map_zero, zero_add]
  second i j := by
    have e : pd j (fun y => A y (v y)) =ᶠ[𝓝 x]
        fun y => pd j A y (v y) + A y (pd j v y) := by
      filter_upwards [c.eventually (by decide), h.cd.eventually (by decide)] with y c' h'
      exact pd_clm_apply (diff c') (diff h')
    rw [e.pd_eq, pd_fun_add ((dp c j).clm_apply (diff h.cd)) ((diff c).clm_apply (dp h.cd j)),
      pd_clm_apply (dp c j) (diff h.cd), pd_clm_apply (diff c) (dp h.cd j)]
    simp only [h.zero, h.first, h.second, map_zero, zero_add]

lemma curve {r : V 4 → ℝ} (cr : ContDiffAt ℝ 2 r x)
    {w : ℝ → E} (c : ContDiffAt ℝ 2 w (r x)) (h0 : w (r x) = 0) (h1 : deriv w (r x) = 0) :
    Pure x (w ∘ r) (fun i j => (pd i r x * pd j r x) • deriv (deriv w) (r x)) where
  cd := c.comp x cr
  zero := h0
  first i := by rw [pd_comp (diff c) (diff cr), fderiv_eq_smul_deriv, h1, smul_zero]
  second i j := by
    have e : pd j (w ∘ r) =ᶠ[𝓝 x] fun y => pd j r y • (deriv w ∘ r) y := by
      filter_upwards [cr.eventually (by decide), cr.continuousAt.eventually (c.eventually (by decide))]
        with y cr' c'
      rw [pd_comp (diff c') (diff cr'), fderiv_eq_smul_deriv]; rfl
    have dd := (c.derivWithin (m := 1) le_rfl).differentiableAt (by decide)
    rw [e.pd_eq, pd_fun_smul (dp cr j) (dd.comp x (diff cr)), Function.comp_apply,
      h1, smul_zero, zero_add, pd_comp dd (diff cr), fderiv_eq_smul_deriv, smul_smul, mul_comm]

end Pure

def lead (r : ℝ) := (r - 2) / r

lemma lead_pos (hr : 2 < r) : 0 < lead r := div_pos (sub_pos.mpr hr) (positive hr)

lemma dr_unit (hx : 0 < srad x) : dr x ⬝ᵥ dr x = 1 := by
  rw [dr, G.dot_tx, ← rad_sq, rad_smul, abs_of_pos (inv_pos.mpr hx), inv_mul_cancel₀ hx.ne', one_pow]

lemma eta_dr (x : V 4) : eta 4 *ᵥ dr x = dr x := by
  funext i
  rw [eta, Matrix.mulVec_diagonal]
  split
  · have : i = 0 := Fin.ext (by assumption)
    rw [this, dr, tx_zero, mul_zero]
  · rw [one_mul]

lemma coeff [BLTheory] (hx : 2 < srad x) :
    quad (bl 0 x)⁻¹ (dr x) (dr x) = lead (srad x) := by
  have c : (1 + 2 / (srad x - 2)) * lead (srad x) = 1 := by
    unfold lead
    field_simp [(positive hx).ne', (sub_pos.mpr hx).ne']
    ring
  have dt : Ax.dt ⬝ᵥ dr x = 0 := by rw [dt_dotProduct, dr, tx_zero]
  have h : bl 0 x *ᵥ dr x = (1 + 2 / (srad x - 2)) • dr x := by
    rw [bl_zero hx, Matrix.add_mulVec, Matrix.add_mulVec, eta_dr, Matrix.smul_mulVec,
      Matrix.smul_mulVec, square, square, G.vmv, G.vmv, dt, zero_smul, smul_zero, add_zero,
      dr_unit (positive hx), add_smul, one_smul]
  have inv : (bl 0 x)⁻¹ *ᵥ dr x = lead (srad x) • dr x := by
    have t : bl 0 x *ᵥ (lead (srad x) • dr x) = dr x := by
      rw [Matrix.mulVec_smul, h, smul_smul, mul_comm, c, one_smul]
    conv_lhs => rw [← t]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (metric_schwarz hx).det_ne.isUnit,
      Matrix.one_mulVec]
  rw [quad, inv, dotProduct_smul, dr_unit (positive hx), smul_eq_mul, mul_one]

lemma tr_rank_one {E : Type} [AddCommGroup E] [Module ℝ E]
    (m : M) (v : V 4) (z : E) :
    Reduced.tr m (fun i j => (v i * v j) • z) = quad m v v • z := by
  simp only [Reduced.tr, quad, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_left_comm]

lemma leading [BLTheory] (hx : 2 < srad x) {w : ℝ → Slice k b} (h : ContDiffAt ℝ 2 w (srad x))
    (h0 : w (srad x) = 0) (h1 : deriv w (srad x) = 0) :
    schwarzOp k (radial w) x =
      lead (srad x) • (deriv (deriv w) (srad x)).val (dirn x) := by
  have p := Pure.curve (contDiffAt_srad (positive hx)) h h0 h1
  have e := Slice.nice_eval (k := k) (b := b) |>.dir (positive hx)
  refine ((p.apply (e.of_le (by decide))).operator _).trans ?_
  simp only [pd_srad (positive hx), map_smul]
  rw [tr_rank_one, coeff hx]
  rfl

/-! ## Coefficients -/

namespace Coeff

def line (z : E × E) (s : ℝ) := z.1 + s • z.2

def center (r : ℝ) : E × E →L[ℝ] E × E :=
  .prod (.fst ℝ E E - r • ContinuousLinearMap.snd ℝ E E) (.snd ℝ E E)

lemma center_val (z : E × E) : line (center r z) r = z.1 := sub_add_cancel _ _

lemma cd_line (z : E × E) : ContDiff ℝ ∞ (line z) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

lemma deriv_line (z : E × E) : deriv (line z) r = z.2 := by
  have h := ((hasDerivAt_const r z.1).add ((hasDerivAt_id' r).smul_const z.2)).deriv
  rwa [one_smul, zero_add] at h

lemma line_add (z w : E × E) : line (z + w) = line z + line w := by
  funext s; simp only [line, Prod.fst_add, Prod.snd_add, smul_add, Pi.add_apply]
  exact add_add_add_comm ..

lemma line_smul (c : ℝ) (z : E × E) : line (c • z) = c • line z := by
  funext s; simp only [line, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_add]
  rw [smul_comm s]

lemma difference {w : ℝ → E} (h : ContDiffAt ℝ 2 w r) :
    let d := w - line (center r (w r, deriv w r))
    d r = 0 ∧ deriv d r = 0 ∧ deriv (deriv d) r = deriv (deriv w) r := by
  let z := center r (w r, deriv w r)
  have e : deriv (w - line z) =ᶠ[𝓝 r] fun t => deriv w t - z.2 := by
    filter_upwards [h.eventually (by decide)] with t ht
    rw [deriv_sub (diff ht) ((cd_line z).contDiffAt.differentiableAt (by decide)), deriv_line]
  exact ⟨sub_eq_zero.mpr (center_val (w r, deriv w r)).symm, e.eq_of_nhds.trans (sub_self _),
    e.deriv_eq.trans (deriv_sub_const _)⟩

abbrev Z (k : Rank) (b : Band) := Slice k b × Slice k b

lemma above (z : Z k b) : Above k b 2 (radial (line z)) :=
  fun _ hx => angular_radial (positive hx) (.of_forall fun _ => (cd_line z).contDiffAt)

def out (z : Z k b) := schwarzOp k (radial (line z))

lemma out_add (z w : Z k b) (hx : 2 < srad x) : out (z+w) x = out z x + out w x := by
  rw [out, line_add]
  exact L_add _ (above z x hx).good.cd (above w x hx).good.cd

lemma out_smul (c : ℝ) (z : Z k b) : out (c • z) = c • out z := by
  rw [out, line_smul]
  exact L_smul _ c (radial (line z))

def prePos (k : Rank) (b : Band) (hr : 2 < r) : Z k b →L[ℝ] Slice k b :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => trace k b (out z) r
    map_add' := by
      intro z w
      have e : slice (out (z+w)) r = slice (out z) r + slice (out w) r :=
        funext fun n => out_add z w (by rwa [rad_ray (positive hr) n])
      rw [trace, e, map_add]; rfl
    map_smul' := by
      intro c z
      rw [out_smul]
      exact map_smul (Slice.proj k b) c (slice (out z) r) }

def pre (k : Rank) (b : Band) (r : ℝ) : Z k b →L[ℝ] Slice k b :=
  if h : 2 < r then prePos k b h else 0

lemma pre_val (hr : 2 < r) (z : Z k b) :
    pre k b r z = trace k b (out z) r := by rw [pre, dite_eq_left hr]; rfl

def D (k : Rank) (b : Band) (r : ℝ) : Z k b →L[ℝ] Slice k b :=
  (pre k b r).comp (center r)

variable [BLTheory] [ReductionTheory]

lemma above_out (z : Z k b) : Above k b 2 (out z) := (above z).op le_rfl

lemma smooth_pre : ContDiffOn ℝ ∞ (pre k b) (Ioi 2) := by
  refine contDiffOn_clm_apply.mpr fun z => ?_
  have h : ContDiffOn ℝ ∞ (trace k b (out z)) (Ioi 2) :=
    fun _ hr => (trace_around (positive hr) (fun x eq => above_out z x (eq.symm ▸ hr))).self_of_nhds.contDiffWithinAt
  exact h.congr (fun _ hr => pre_val hr z)

lemma smooth : ContDiffOn ℝ ∞ (D k b) (Ioi 2) :=
  contDiffOn_clm_apply.mpr fun z =>
    have h : ContDiffOn ℝ ∞ (fun r => center r z) (Ioi 2) :=
      (contDiffOn_const.sub (contDiffOn_id.smul contDiffOn_const)).prodMk contDiffOn_const
    smooth_pre.clm_apply h

lemma eval (hx : 2 < srad x) (z : Z k b) :
    (D k b (srad x) z).val (dirn x) = out (center (srad x) z) x := by
  rw [D, ContinuousLinearMap.comp_apply, pre_val hx,
    trace_val (positive hx) (fun _ eq => above_out _ _ (eq.symm ▸ hx))]
  exact slice_dirn (above_out _ _ hx).time

lemma formula (hx : 2 < srad x) {w : ℝ → Slice k b} (h : Around w (srad x)) :
    schwarzOp k (radial w) x =
      (lead (srad x) • deriv (deriv w) (srad x) +
        D k b (srad x) (w (srad x), deriv w (srad x))).val (dirn x) := by
  let z := (w (srad x), deriv w (srad x))
  let c := center (srad x) z
  have l : schwarzOp k (radial w) x - out c x =
      schwarzOp k (radial (w - line c)) x :=
    (L_sub _ (angular_radial (positive hx) h).good.cd (above c x hx).good.cd).symm
  have cw : ContDiffAt ℝ 2 w (srad x) := h.self_of_nhds.of_le (by decide)
  obtain ⟨e0, e1, e2⟩ := difference cw
  rw [leading (w := w - line c) hx (cw.sub ((cd_line c).contDiffAt.of_le (by decide))) e0 e1, e2, ← eval hx z] at l
  exact (sub_eq_iff_eq_add.mp l)

end Coeff

/-! ## Propagation -/

variable {s : ℝ}

structure Cauchy (s : ℝ) (u : V 4 → k.R) (h v : Slice k b) : Prop where
  pos : slice u s = h.val
  vel : ∀ n, HasDerivAt (fun r => slice u r n) (v.val n) s

lemma cauchy_radial (hs : 0 < s) (w : ℝ → Slice k b) {v : Slice k b}
    (hw : HasDerivAt w v s) :
    Cauchy s (radial w) (w s) v where
  pos := radial_slice w hs
  vel n := ((Slice.eval k b n).hasFDerivAt.comp_hasDerivAt s hw).congr_of_eventuallyEq
    ((lt_mem_nhds hs).mono fun _ hr => congrFun (radial_slice w hr) n)

def Off (a s : ℝ) (u : V 4 → E) : Prop :=
  ∀ x, srad x ∈ Ioc a s → u x = 0

variable [BLTheory] [ReductionTheory]

private lemma propagate (ha : 2 ≤ a) (hs : a < s)
    (hf : ContDiffOn ℝ ∞ (trace k b f) (Ioi a)) (h v : Slice k b) :
    ∃ u, Above k b a u ∧ Cauchy s u h v ∧
      (∀ x, a < srad x → (∀ y, srad y = srad x → Angular k b f y) →
        schwarzOp k u x = f x) ∧
      (h = 0 → v = 0 → Off a s f → Off a s u) := by
  have hc : ContDiffOn ℝ ∞ lead (Ioi a) :=
    (contDiffOn_id.sub contDiffOn_const).div contDiffOn_id
      (fun _ hr => (positive (ha.trans_lt hr)).ne')
  obtain ⟨w, h0, h1, cw, eq, sp⟩ := ode hc (fun _ hr => (lead_pos (ha.trans_lt hr)).ne')
    (Coeff.smooth.mono (Ioi_subset_Ioi ha)) hf hs h v
  have aw r (hr : a < r) : Around w r :=
    (lt_mem_nhds hr).mono fun _ ht => cw.contDiffAt (Ioi_mem_nhds ht)
  refine ⟨radial w, fun _ hx => angular_radial (positive (ha.trans_lt hx)) (aw _ hx), ?_, ?_, ?_⟩
  · rw [← h0, ← h1]
    exact cauchy_radial (positive (ha.trans_lt hs)) w
      (((aw _ hs).self_of_nhds.differentiableAt (by decide)).hasDerivAt)
  · intro x hx hh
    rw [Coeff.formula (ha.trans_lt hx) (aw _ hx), eq _ hx,
      trace_val (positive (ha.trans_lt hx)) hh, slice_dirn (hh x rfl).time]
  · intro z0 z1 zf x hx
    have : EqOn (trace k b f) 0 (Ioc a s) := by
      intro r hr
      have : slice f r = 0 := funext fun n => zf _ (by rwa [rad_ray (positive (ha.trans_lt hr.1)) n])
      rw [trace, this, map_zero]; rfl
    rw [radial, sp z0 z1 this hx]; rfl

lemma propagate_screen (hf : ∀ x, 3 ≤ srad x → Angular k b f x)
    (h v : Slice k b) :
    ∃ u a, 2 ≤ a ∧ a < 3 ∧ Above k b a u ∧ Cauchy 3 u h v ∧ SEq k 0 u f := by
  have ar r (hr : 3 ≤ r) : Around (trace k b f) r :=
    trace_around ((by norm_num : (0:ℝ)<3).trans_le hr) fun _ eq => hf _ (eq.symm ▸ hr)
  obtain ⟨l, t, hlt, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ar 3 le_rfl)
  let a := max l 2
  have ha : 2 ≤ a := le_max_right ..
  have ha' : a < 3 := max_lt hlt.1 (by norm_num)
  have cd : ContDiffOn ℝ ∞ (trace k b f) (Ioi a) := by
    intro r hr
    apply ContDiffAt.contDiffWithinAt
    rcases lt_or_ge r 3 with h|h
    · exact hsub ⟨(max_lt_iff.mp hr).1, h.trans hlt.2⟩
    · exact (ar r h).self_of_nhds
  obtain ⟨u, hu, cu, eq, _⟩ := propagate ha ha' cd h v
  exact ⟨u, a, ha, ha', hu, cu, fun x hx => eq x (ha'.trans_le hx.1) (fun _ e => hf _ (e.symm ▸ hx.1))⟩

lemma propagate_bolt (hs : 2 < s) (hf : Above k b 2 f) (off : Off 2 s f) :
    ∃ u, Above k b 2 u ∧ EqOn (schwarzOp k u) f extDom ∧ Off 2 s u := by
  have cd : ContDiffOn ℝ ∞ (trace k b f) (Ioi 2) :=
    fun _ hr => (trace_around (positive hr) (fun _ e => hf _ (e.symm ▸ hr))).self_of_nhds.contDiffWithinAt
  obtain ⟨u, hu, _, eq, sp⟩ := propagate le_rfl hs cd 0 0
  exact ⟨u, hu, fun x hx => eq x hx (fun _ e => hf _ (by rw [e]; exact hx)), sp rfl rfl off⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Shoot
