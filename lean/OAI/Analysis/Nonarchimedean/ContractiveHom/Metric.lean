module

public import OAI.Analysis.Nonarchimedean.ContractiveHom.Completion
public import Mathlib.Analysis.Normed.Group.Hom

/-!
# Operator metric on contractive ring homomorphisms

The distance between two homomorphisms is the operator norm of their
difference as bounded additive homomorphisms. This metric is complete when
the target is complete, and ultrametric when the target is ultrametric.
Extending a homomorphism to the completion preserves operator distance.
-/

@[expose] public section
noncomputable section

namespace OAI.Analysis.Nonarchimedean.ContractiveHom

variable {R S T A : Type*} [SeminormedRing R] [SeminormedRing S] [SeminormedRing T] [NormedRing A]

/-- The underlying bounded additive homomorphism. -/
def toNormedAddGroupHom (f : R →+*₁ S) : NormedAddGroupHom R S :=
  .ofLipschitz f.toAddMonoidHom f.lipschitz

@[simp] theorem coe_toNormedAddGroupHom (f : R →+*₁ S) : ⇑f.toNormedAddGroupHom = f :=
  rfl

instance : PseudoMetricSpace (R →+*₁ S) :=
  .induced toNormedAddGroupHom inferInstance

theorem dist_def (f g : R →+*₁ S) :
    dist f g = ‖f.toNormedAddGroupHom - g.toNormedAddGroupHom‖ :=
  dist_eq_norm_sub f.toNormedAddGroupHom g.toNormedAddGroupHom

theorem dist_le_iff {f g : R →+*₁ S} {d : ℝ} (hd : 0 ≤ d) :
    dist f g ≤ d ↔ ∀ x : R, ‖f x - g x‖ ≤ d * ‖x‖ := by
  rw [dist_def]
  exact ⟨NormedAddGroupHom.le_of_opNorm_le _,
    (f.toNormedAddGroupHom - g.toNormedAddGroupHom).opNorm_le_bound hd⟩

protected theorem norm_sub_le (f g : R →+*₁ S) (x : R) :
    ‖f x - g x‖ ≤ dist f g * ‖x‖ :=
  (dist_le_iff dist_nonneg).mp le_rfl x

theorem dist_apply_le (f g : R →+*₁ S) (x : R) :
    dist (f x) (g x) ≤ dist f g * ‖x‖ := by
  rw [dist_eq_norm_sub]; exact f.norm_sub_le g x

theorem dist_le_iff_dist_apply_le {f g : R →+*₁ S} {d : ℝ} (hd : 0 ≤ d) :
    dist f g ≤ d ↔ ∀ x : R, dist (f x) (g x) ≤ d * ‖x‖ := by
  simp only [dist_le_iff hd, dist_eq_norm_sub]

instance : MetricSpace (R →+*₁ A) :=
  ⟨fun {f g} h => ext fun x => by simpa [h] using f.dist_apply_le g x⟩

theorem lipschitz_eval (x : R) : LipschitzWith ‖x‖₊ (fun f : R →+*₁ S => f x) :=
  LipschitzWith.of_dist_le_mul fun f g => by
    rw [mul_comm]; exact f.dist_apply_le g x

open Filter Topology

instance : ContinuousEval (R →+*₁ S) R S where
  continuous_eval := by
    refine continuous_iff_continuousAt.mpr fun fx => ?_
    have h : Tendsto (fun p => p.1 fx.2) (𝓝 fx) (𝓝 (fx.1 fx.2)) :=
      ((lipschitz_eval fx.2).continuous.comp continuous_fst).tendsto fx
    have h' : Tendsto (fun p => dist fx.2 p.2) (𝓝 fx) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := fx.2)).dist (continuous_snd.tendsto fx)
    exact h.congr_dist (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
      (fun _ => dist_nonneg) (fun p => p.1.dist_le ..))

/-- Pointwise limit of contractive ring homomorphisms as such a homomorphism. -/
def ofTendsto {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → R →+*₁ A}
    (g : R → A) (h : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x))) : R →+*₁ A where
  toFun := g
  map_one' := tendsto_nhds_unique (h 1) (by simp)
  map_mul' x y := tendsto_nhds_unique (h _) (by simpa using (h x).mul (h y))
  map_zero' := tendsto_nhds_unique (h 0) (by simp)
  map_add' x y := tendsto_nhds_unique (h _) (by simpa using (h x).add (h y))
  norm_le' x := le_of_tendsto' (h x).norm fun i => (f i).norm_le x

@[simp] theorem coe_ofTendsto {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → R →+*₁ A}
    (g : R → A) (h : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x))) : ⇑(ofTendsto g h) = g :=
  rfl

instance [CompleteSpace A] : CompleteSpace (R →+*₁ A) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf => ?_
  have (x : R) : ∃ y, Tendsto (fun n => f n x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete ((lipschitz_eval x).uniformContinuous.comp_cauchySeq hf)
  choose g hg using this
  refine ⟨ofTendsto g hg, Metric.tendsto_atTop.mpr fun ε he => ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf _ (half_pos he)
  refine ⟨N, fun n hn => lt_of_le_of_lt ?_ (half_lt_self he)⟩
  refine (dist_le_iff_dist_apply_le (half_pos he).le).mpr fun x => ?_
  refine le_of_tendsto (tendsto_const_nhds.dist (hg x)) ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  exact (dist_le_iff_dist_apply_le (half_pos he).le).mp (hN n hn m hm).le x

instance [IsUltrametricDist S] : IsUltrametricDist (R →+*₁ S) where
  dist_triangle_max f g h := (dist_le_iff_dist_apply_le (by positivity)).mpr fun x =>
    (IsUltrametricDist.dist_triangle_max _ (g x) _).trans (max_le
      ((dist_le_iff_dist_apply_le (by positivity)).mp (le_max_left ..) x)
      ((dist_le_iff_dist_apply_le (by positivity)).mp (le_max_right ..) x))

theorem dist_le_one [IsUltrametricDist S] (f g : R →+*₁ S) : dist f g ≤ 1 := by
  refine (dist_le_iff_dist_apply_le zero_le_one).mpr fun x => ?_
  rw [one_mul]
  refine (IsUltrametricDist.dist_triangle_max _ 0 _).trans ?_
  simpa using max_le (f.norm_le x) (g.norm_le x)

theorem dist_postcomp_le (h : S →+*₁ T) (f g : R →+*₁ S) :
    dist (h.comp f) (h.comp g) ≤ dist f g :=
  (dist_le_iff_dist_apply_le dist_nonneg).mpr fun x => (h.dist_le ..).trans (f.dist_apply_le g x)

theorem dist_precomp_le (h : R →+*₁ S) (f g : S →+*₁ T) :
    dist (f.comp h) (g.comp h) ≤ dist f g :=
  (dist_le_iff_dist_apply_le dist_nonneg).mpr fun x =>
    (f.dist_apply_le g (h x)).trans (mul_le_mul_of_nonneg_left (h.norm_le _) dist_nonneg)

theorem lipschitz_postcomp (h : S →+*₁ T) :
    LipschitzWith 1 (fun f : R →+*₁ S => h.comp f) :=
  LipschitzWith.mk_one h.dist_postcomp_le

theorem lipschitz_precomp (h : R →+*₁ S) :
    LipschitzWith 1 (fun f : S →+*₁ T => f.comp h) :=
  LipschitzWith.mk_one h.dist_precomp_le

theorem dist_comp_le [IsUltrametricDist T] (f g : S →+*₁ T) (h k : R →+*₁ S) :
    dist (f.comp h) (g.comp k) ≤ max (dist f g) (dist h k) :=
  (IsUltrametricDist.dist_triangle_max _ (g.comp h) _).trans
    (max_le_max (dist_precomp_le ..) (dist_postcomp_le ..))

theorem lipschitz_comp [IsUltrametricDist T] :
    LipschitzWith 1 (fun fg : (S →+*₁ T) × (R →+*₁ S) => fg.1.comp fg.2) :=
  LipschitzWith.mk_one fun _ _ => dist_comp_le ..

theorem dist_postcomp {h : S →+*₁ T} (hi : Isometry h) (f g : R →+*₁ S) :
    dist (h.comp f) (h.comp g) = dist f g := by
  refine (dist_postcomp_le ..).antisymm ((dist_le_iff_dist_apply_le dist_nonneg).mpr fun x => ?_)
  rw [← hi.dist_eq]
  exact (h.comp f).dist_apply_le (h.comp g) x

theorem dist_precomp {h : R →+*₁ S} (hi : Isometry h) (hd : DenseRange h) (f g : S →+*₁ T) :
    dist (f.comp h) (g.comp h) = dist f g := by
  refine (dist_precomp_le ..).antisymm ((dist_le_iff_dist_apply_le dist_nonneg).mpr ?_)
  intro y
  induction y using hd.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x =>
    rw [(AddMonoidHomClass.isometry_iff_norm h).mp hi x]
    exact (f.comp h).dist_apply_le (g.comp h) x

theorem isometry_extension_operator [CompleteSpace A] :
    Isometry (fun f : R →+*₁ A => f.extension) := by
  have e (f : R →+*₁ A) : f.extension.comp (toCompletion R) = f := ext (by simp)
  refine Isometry.of_dist_eq fun f g => ?_
  rw [← dist_precomp isometry_toCompletion denseRange_toCompletion, e, e]

theorem isometry_completion_operator :
    Isometry (fun f : R →+*₁ S => f.completion) :=
  isometry_extension_operator.comp (Isometry.of_dist_eq (dist_postcomp isometry_toCompletion))

end OAI.Analysis.Nonarchimedean.ContractiveHom
