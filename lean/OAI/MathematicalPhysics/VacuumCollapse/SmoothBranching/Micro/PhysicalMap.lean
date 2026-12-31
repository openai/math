module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Physical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Physical lifts and reality

Physical lifts of real (flip-commuting) Fourier operators commute with scalar
projections, and hence with vector-space maps in general. These are purely
algebraic identities, not requiring regularity of the fields.

Also product rules for physical gauges: finite products with the sup
norm satisfy torus ball conditions exactly componentwise, via duality.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

section
namespace Physical

open scoped FastInstances FastInstances.Normed

variable {n : ℕ} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {T : Op (Λ n) (Λ n)} (hT : ∀ g, flipConj (T g) = T (flipConj g))
include hT

private theorem star_aux (g : V n → ℂ) :
    star ((synth ∘ₗ T ∘ₗ analyze) g) = (synth ∘ₗ T ∘ₗ analyze) (star g) := by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← synth_flipConj, hT, flipConj_analyze]
  rfl

theorem lift_project (L : E →L[ℝ] ℂ) (f : V n → E) :
    L ∘ lift T f = synth (T (analyze (L ∘ f))) := by
  rw [lift_eq]
  exact act_project (star_aux hT) L.toLinearMap f

theorem lift_natural (L : E →L[ℝ] F) (f : V n → E) :
    L ∘ lift T f = lift T (L ∘ f) := by
  rw [lift_eq, lift_eq]
  exact act_natural (star_aux hT) L.toLinearMap f

theorem lift_complex (f : V n → ℂ) :
    lift T f = synth (T (analyze f)) :=
  lift_project hT (ContinuousLinearMap.id _ _) f

end Physical
end

open scoped FastInstances FastInstances.Normed

open ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, NormedSpace ℝ (G i)]

private theorem normFun_le (L : E →L[ℝ] ℝ) (c : ℝ)
    (h : ∀ x, ‖x‖ ≤ 1 → L x ≤ c) : ‖L‖ ≤ c := by
  have hc : 0 ≤ c := by simpa using h 0 (by simp)
  refine opNorm_le_of_unit_norm hc fun x hx => abs_le.mpr ⟨neg_le.mp ?_, h x hx.le⟩
  simpa only [map_neg] using h (-x) (by simp [hx])

private theorem fun_le (L : E →L[ℝ] ℝ) (x : E) (hx : ‖x‖ ≤ 1) : L x ≤ ‖L‖ :=
  (le_abs_self _).trans ((L.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) hx))

private theorem normPair_le (L : (E × F) →L[ℝ] ℝ) :
    ‖L.comp (inl ..)‖ + ‖L.comp (inr ..)‖ ≤ ‖L‖ := by
  refine le_sub_iff_add_le.mp (normFun_le _ _ fun x hx => (le_sub_comm).mpr ?_)
  refine normFun_le _ _ fun y hy => le_sub_iff_add_le'.mpr ?_
  rw [comp_apply, comp_apply, ← map_add]
  exact fun_le L _ (by simpa [Prod.norm_def] using And.intro hx hy)

open Filter Topology in
private theorem normPi_le [DecidableEq ι] (L : ((i : ι) → G i) →L[ℝ] ℝ) :
    ∑ i, ‖L.comp (single ℝ G i)‖ ≤ ‖L‖ := by
  let J i := L.comp (single ℝ G i)
  have h : Tendsto (fun ε => ∑ i, (‖J i‖ - ε)) (𝓝[>] 0) (𝓝 (∑ i, ‖J i‖)) :=
    tendsto_finsetSum _ fun i _ => by
      simpa only [sub_zero, id_eq] using (tendsto_const_nhds (x := ‖J i‖)).sub
        (tendsto_id.mono_left (nhdsWithin_le_nhds (a := 0) (s := Set.Ioi (0 : ℝ))))
  refine le_of_tendsto h (mem_of_superset self_mem_nhdsWithin fun ε (hε : 0 < ε) => ?_)
  have H i : ∃ x, ‖x‖ ≤ 1 ∧ ‖J i‖ - ε ≤ J i x := by
    by_contra! hz
    exact not_le_of_gt (sub_lt_self _ hε) (normFun_le _ _ fun x hx => (hz x hx).le)
  choose x hx hx' using H
  calc
    _ ≤ ∑ i, J i (x i) := Finset.sum_le_sum fun i _ => hx' i
    _ = L x := by simp only [J, comp_apply, ← map_sum, single_apply, Finset.univ_sum_single]
    _ ≤ ‖L‖ := fun_le L x ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hx)

variable {n : ℕ} {w : Wt (Λ n)} {r : ℝ}

private theorem tor_proj {u : V n → E} (hu : TorBall w u r)
    (L : E →L[ℝ] F) (h : ∀ x, ‖L x‖ ≤ ‖x‖) : TorBall w (fun x => L (u x)) r :=
  (hu.clm L).mono (mul_le_of_le_one_left hu.nonneg
    (opNorm_le_of_unit_norm zero_le_one fun x hx => (h x).trans_eq hx))

theorem tor_prod_exact {u : V n → E × F} :
    TorBall w u r ↔ TorBall w (fun x => (u x).1) r ∧ TorBall w (fun x => (u x).2) r := by
  refine ⟨fun h => ⟨tor_proj h (fst ..) norm_fst_le, tor_proj h (snd ..) norm_snd_le⟩, ?_⟩
  rintro ⟨h,g⟩
  refine ⟨fun x k => Prod.ext (h.per x k) (g.per x k), h.continuous.prodMk g.continuous,
    h.nonneg, fun L => ?_⟩
  have hz := (h.bound (L.comp (inl ..))).add (g.bound (L.comp (inr ..)))
  rw [← map_add, ← add_mul] at hz
  have e : (fun x => (L.comp (inl ..) (u x).1 : ℂ)) +
      (fun x => (L.comp (inr ..) (u x).2 : ℂ)) = (fun x => (L (u x) : ℂ)) := by
    funext x
    rw [Pi.add_apply, ← Complex.ofReal_add, comp_apply, comp_apply, ← map_add]
    simp
  rw [e] at hz
  exact hz.mono (mul_le_mul_of_nonneg_right (normPair_le L) h.nonneg)

theorem tor_pi_exact {u : V n → (i : ι) → G i} :
    TorBall w u r ↔ 0 ≤ r ∧ ∀ i, TorBall w (fun x => u x i) r := by
  refine ⟨fun h => ⟨h.nonneg, fun i => tor_proj h (proj i) fun x => norm_le_pi_norm x i⟩, ?_⟩
  rintro ⟨hr, h⟩
  refine ⟨fun x k => funext fun i => (h i).per x k,
    continuous_pi fun i => (h i).continuous, hr, fun L => ?_⟩
  classical
  have hz := Ball.sum (fun i (_ : i ∈ Finset.univ) => (h i).bound (L.comp (single ℝ G i)))
  rw [← map_sum, ← Finset.sum_mul] at hz
  have e : ∑ i, (fun x => (L.comp (single ℝ G i) (u x i) : ℂ)) =
      fun x => (L (u x) : ℂ) := by
    funext x
    simp only [Finset.sum_apply, comp_apply, ← Complex.ofReal_sum, ← map_sum, single_apply,
      Finset.univ_sum_single]
  rw [e] at hz
  exact hz.mono (mul_le_mul_of_nonneg_right (normPi_le L) hr)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
