module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spin.CalcSphereModeDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereCasimir
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereHarmonic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereIBP

-- internal

/-!
# Mode calculus

Finite dimensionality, invariance under rotations and generators,
Casimir identity and angular energy.

An orbit on a single direction x determines the field by transitivity
(`orbit_ext`): the pullback value at x determines the original field at
the rotated x. Combined with harmonic interpolation this gives
`finiteDimensional_modes`. With local sections it gives `Mode.smooth`,
since the orbit is smooth on the spin group by harmonicity.

`derive_eq` computes the generators in terms of angular derivatives of
the fields; as expected they are skew (`integral_derive_dot`). The Casimir
eigenvalue (`Mode.casimir`) follows directly from applying the Spin result
to the orbit, since `rightDeriv` of the orbit is the orbit of the derived
field. Hence `Mode.derive_energy`.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spin

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Extensions

open MeasureTheory _root_.Filter Topology

variable {f g : X 3 → X 4} {l : ℕ} {p : X 4} {x : X 3}

lemma IsField.orbit (hf : IsField f) (hp : p ∈ shell 4) : IsField (orbit p f) := /-impl-/ by
  refine ⟨?_, fun x => ?_, fun x hx => ?_⟩
  · simp only [Spin.orbit, act_zero, hf.at_zero, actT_zero]
  · have : act p (ang x) = ang (act p x) := by rw [ang, ang, act_smul, len_act_of_mem hp]
    rw [Spin.orbit, Spin.orbit, this, hf.radial]
  · rw [Spin.orbit, actT_tail, ← dot_act_of_mem hp, ← act_mul, mul_conj_of_mem hp, act_one]
    exact hf.tan _ (act_mem hp hx)

lemma Mode.orbit (hf : Mode l f) (hp : p ∈ shell 4) : Mode l (orbit p f) := /-impl-/ by
  refine ⟨hf.toIsField.orbit hp, ?_⟩
  simp only [← orbit_mul]
  exact hf.harm.comp_map (leftL p) (len_leftL hp)

lemma orbit_ext (hf : IsField f) (hg : IsField g) (hx : x ∈ shell 3)
    (h : ∀ p ∈ shell 4, orbit p f x = orbit p g x) : f = g := /-impl-/ by
  funext y
  by_cases hy : y = 0
  · rw [hy, hf.at_zero, hg.at_zero]
  obtain ⟨p, hp, e⟩ := act_transitive hx (ang_mem hy)
  have := congrArg (actT p) (h p hp)
  simpa only [orbit, e, hf.radial, hg.radial, ← actT_mul, mul_conj_of_mem hp, actT_one] using this

instance finiteDimensional_modes (l : ℕ) : FiniteDimensional ℝ (modes l) := /-impl-/ by
  obtain ⟨n, p, z, _, _, hz⟩ := Harm.exists_samples (d := 4) (by decide) (2*l)
  obtain ⟨x, hx⟩ := nonempty_shell (d := 3) (by decide)
  let S : modes l →ₗ[ℝ] (Fin n → X 4) :=
    .pi fun i => (LinearMap.proj x).comp ((orbitL (p i)).comp (modes l).subtype)
  refine FiniteDimensional.of_injective S (fun f g h => ?_)
  have hf := mem_modes.mp f.2
  have hg := mem_modes.mp g.2
  refine Subtype.ext (orbit_ext hf.toIsField hg.toIsField hx fun q hq => ?_)
  rw [← hz (isHarm_pi.mp hf.harm x) q hq, ← hz (isHarm_pi.mp hg.harm x) q hq]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (congrFun h i)

lemma Mode.smooth (hf : Mode l f) (hx : x ≠ 0) : CAt ⊤ f x := /-impl-/ by
  have h := ang_mem hx
  obtain ⟨s, hs, e⟩ := exists_section h h
  have h' : ang x ≠ -ang x :=
    fun he => ne_zero_of_mem_shell h (neg_eq_self.mp he.symm)
  have ds : ContDiffAt ℝ ⊤ (fun y => s (ang y)) x :=
    (hs _ h').1.comp x (contDiffAt_ang hx)
  have db : ContDiffAt ℝ ⊤ (fun y => Spin.orbit (ang (s (ang y))) f (ang x)) x :=
    ((isHarm_pi.mp hf.harm (ang x)).smooth_ang (by decide)
      (ne_zero_of_mem_shell (hs _ h').2)).comp (g := fun p => Spin.orbit (ang p) f (ang x)) x ds
  have da : ContDiffAt ℝ ⊤ (fun y =>
      actT (s (ang y)) (Spin.orbit (ang (s (ang y))) f (ang x))) x :=
    smooth_actT.contDiffAt.comp x (ds.prodMk db)
  refine ContDiffAt.of_le (da.congr_of_eventuallyEq ?_) le_top
  filter_upwards [eventually_ne_nhds hx, (continuousAt_ang hx).eventually_ne h'] with y hy hy'
  rw [ang_of_mem (hs _ hy').2, Spin.orbit, e _ (ang_mem hy) hy', hf.radial,
    ← actT_mul, mul_conj_of_mem (hs _ hy').2, actT_one]

lemma Mode.smoothOn (hf : Mode l f) : COn ⊤ f (shell 3) := /-impl-/
  fun _ h => hf.smooth (ne_zero_of_mem_shell h)

lemma smooth_high {L : ℕ} (hf : f ∈ high L) (hx : x ≠ 0) : CAt ⊤ f x := /-impl-/ by
  unfold high at hf
  rw [iSup_subtype'] at hf
  exact Submodule.iSup_induction _ (motive := fun f => CAt ⊤ f x) hf
    (fun _ _ h => (mem_modes.mp h).smooth hx) (.const _) fun _ _ a b => a.add b

lemma Mode.orbit_smooth (hf : Mode l f) (x : X 3) :
    COn ⊤ (fun p => Spin.orbit p f x) (shell 4) := /-impl-/ by
  intro p hp
  have h : CAt ⊤ (fun q => f (act q x)) p := by
    by_cases hx : x = 0
    · simp only [hx, act_zero]; exact .const _
    · have : act p x ≠ 0 := by
        rwa [← len_pos, len_act_of_mem hp, len_pos]
      exact (hf.smooth this).chain (f := fun q => act q x) (by unfold CAt; fun_prop)
  exact smooth_actT.contDiffAt.comp p (smooth_conj.contDiffAt.prodMk h)

lemma Mode.orbit_eigen (hf : Mode l f) (x : X 3) :
    IsAngEig (2*l) (fun p => Spin.orbit p f x) := /-impl-/
  (isHarm_pi.mp hf.harm x).eigen (by decide) ((hf.orbit_smooth x).lower le_top)

lemma derive_eq (i : Fin 3) (hf : DifferentiableAt ℝ f x) :
    derive i f x =
      rot (nextAxis i) (prevAxis i) f x -
      rotVec (nextAxis i).succ (prevAxis i).succ (f x) := /-impl-/ by
  have ha : DifferentiableAt ℝ (fun p => act p x) one := by fun_prop
  have hh : DifferentiableAt ℝ f (act one x) := by rwa [act_one]
  have hb : DifferentiableAt ℝ (fun p => f (act p x)) one := hh.comp (f := fun p => act p x) one ha
  have hc : fderiv ℝ conj one (gen i) = -gen i :=
    (conjL.hasFDerivAt.fderiv_apply _).trans (conj_gen i)
  unfold derive orbit
  rw [fderiv_comp₂ actT (diff_actT _) (diff_conj _) hb,
    fderiv_chain (a := fun p => act p x) hh ha, conj_one',
    hc, map_neg, fderiv_actT_gen, fderiv_act_gen, act_one, rot_eq,
    show actT one = id from funext actT_one, fderiv_id]
  rw [ContinuousLinearMap.id_apply, add_comm]; rfl

lemma Mode.rightDeriv_orbit (hf : Mode l f) (i : Fin 3) (hp : p ∈ shell 4) (x : X 3) :
    rightDeriv i (fun q => Spin.orbit q f x) p = Spin.orbit p (derive i f) x := /-impl-/ by
  rw [rightDeriv_eq i ((hf.orbit_smooth x _ hp).diff le_top)]
  simp only [orbit_mul]
  exact fderiv_clm (actTL (conj p)) ((hf.orbit_smooth (act p x) _ one_mem).diff le_top) _

/-- Invariance under differentiation: the mode space contains the difference
quotients and is closed (finite-dimensional). -/
lemma Mode.derive (hf : Mode l f) (i : Fin 3) : Mode l (derive i f) := /-impl-/ by
  let O t := Spin.orbit (step i t) f
  have h (x) : HasDerivAt (fun t => O t x) (Spin.derive i f x) 0 :=
    ((hf.orbit_smooth x _ one_mem).diff le_top).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (hasDerivAt_step_zero i) (step_zero i).symm
  have ht : Tendsto (fun t => t⁻¹ • (O (0+t) - O 0)) (𝓝[≠] 0) (𝓝 (Spin.derive i f)) :=
    tendsto_pi_nhds.mpr fun x => (h x).tendsto_slope_zero
  have hm (t) : O t ∈ modes l := hf.orbit (step_mem i t)
  exact (modes l).closed_of_finiteDimensional.mem_of_tendsto ht (.of_forall fun _ =>
    (modes l).smul_mem _ ((modes l).sub_mem (hm _) (hm _)))

lemma Mode.casimir (hf : Mode l f) (x : X 3) :
    ∑ i, Spin.derive i (Spin.derive i f) x = (-angEig 3 l) • f x := /-impl-/ by
  have h := hf.orbit_eigen x
  calc
    _ = ∑ i, rightDeriv i (rightDeriv i (fun q => Spin.orbit q f x)) one := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Spin.derive, ← rightDeriv_one]
      exact rightDeriv_congr i one_mem
        (((hf.derive i).orbit_smooth x _ one_mem).diff le_top)
        (cAt_rightDeriv i (h.reg _ one_mem) le_rfl).diff1
        (eventually_nhdsWithin_of_forall fun p hp => (hf.rightDeriv_orbit i hp x).symm)
    _ = _ := by
      rw [casimir_one (h.reg _ one_mem), h.lap _ one_mem, orbit_one, angEig_four, smul_smul]
      congr 1
      ring

lemma integral_orbit_dot (hp : p ∈ shell 4) (f g : X 3 → X 4) :
    ∫ x, orbit p f x ⬝ᵥ orbit p g x ∂(area 3) = ∫ x, f x ⬝ᵥ g x ∂(area 3) := /-impl-/ by
  simp only [orbit, dot_actT_of_mem (conj_mem hp)]
  exact integral_area_comp (actL p) (len_act_of_mem hp) (fun x => f x ⬝ᵥ g x)

-- begin internal

private lemma int_dot (hf : ContinuousOn f (shell 3)) (hg : ContinuousOn g (shell 3)) :
    Integrable (fun x => f x ⬝ᵥ g x) (area 3) :=
  integrable_area (by unfold dotProduct; fun_prop)

private lemma derive_cont (i) (hf : COn 1 f (shell 3)) : ContinuousOn (derive i f) (shell 3) :=
  ((hf.rot (nextAxis i) (prevAxis i) (l := 0) le_rfl).continuousOn.sub
    ((rotVecL (nextAxis i).succ (prevAxis i).succ).continuous.comp_continuousOn
      hf.continuousOn)).congr fun x h => derive_eq i (hf x h).diff1

-- end internal

lemma integral_derive_dot (i : Fin 3) (hf : COn 1 f (shell 3)) (hg : COn 1 g (shell 3)) :
    ∫ x, derive i f x ⬝ᵥ g x ∂(area 3) = -∫ x, f x ⬝ᵥ derive i g x ∂(area 3) := /-impl-/ by
  have hc : COn 1 (fun x => f x ⬝ᵥ g x) (shell 3) :=
    fun x h => contDiff_dot.contDiffAt.comp x ((hf x h).prodMk (hg x h))
  rw [eq_neg_iff_add_eq_zero, ← integral_add
    (int_dot (derive_cont i hf) hg.continuousOn) (int_dot hf.continuousOn (derive_cont i hg)),
    ← integral_rot (nextAxis i) (prevAxis i) hc]
  apply integral_congr_ae
  filter_upwards [ae_area 3] with x h
  rw [rot_eq, fderiv_dot (hf x h).diff1 (hg x h).diff1, derive_eq i (hf x h).diff1,
    derive_eq i (hg x h).diff1, rot_eq, rot_eq]
  simp only [rotVec, dotProduct_sub, sub_dotProduct, smul_dotProduct, dotProduct_smul,
    axis_dot, dot_axis, smul_eq_mul]
  ring

lemma Mode.derive_energy (hf : Mode l f) :
    ∑ i, ∫ x, len (Spin.derive i f x) ^ 2 ∂(area 3) =
      angEig 3 l * ∫ x, len (f x) ^ 2 ∂(area 3) := /-impl-/ by
  simp only [len_sq_dot]
  have e (i) := integral_derive_dot i (hf.smoothOn.lower le_top)
    ((hf.derive i).smoothOn.lower le_top)
  simp_rw [e, Finset.sum_neg_distrib]
  rw [← integral_finsetSum]
  · simp only [← dotProduct_sum, hf.casimir, dotProduct_smul, smul_eq_mul, integral_const_mul]
    ring
  · exact fun i _ => int_dot hf.smoothOn.continuousOn
      (((hf.derive i).derive i).smoothOn.continuousOn)

lemma Mode.derive_energy_le (hf : Mode l f) (i : Fin 3) :
    ∫ x, len (Spin.derive i f x) ^ 2 ∂(area 3) ≤
      angEig 3 l * ∫ x, len (f x) ^ 2 ∂(area 3) := /-impl-/ by
  rw [← hf.derive_energy]
  exact Finset.single_le_sum (f := fun i => ∫ x, len (Spin.derive i f x)^2 ∂(area 3))
    (fun _ _ => integral_nonneg (fun _ => sq_nonneg _)) (Finset.mem_univ i)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spin
