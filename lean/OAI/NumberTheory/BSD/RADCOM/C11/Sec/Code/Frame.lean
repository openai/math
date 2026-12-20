module
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Code.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Finite sampling and chosen scalar interpolation matrices. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.SectCode

variable {K W T : Type} [Field K] {J : Type} [Fintype J]

/-- Restriction to sampled coordinates. -/
def sample (d : Submodule K (T → K)) (e : J → T) : d →ₗ[K] (J → K) where
  toFun v i := v.val (e i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype J] in
theorem sample_apply (d : Submodule K (T → K)) (e : J → T) (v : d) (i : J) :
    sample d e v i = v.val (e i) := rfl

variable {D : W → Submodule K (T → K)} {e : J → T}

omit [Fintype J] in
theorem Separates.sample_injective (h : Separates D (Set.range e)) (w : W) :
    Function.Injective (sample (D w) e) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  apply Subtype.ext
  refine h w _ u.property ?_
  rintro _ ⟨i, rfl⟩
  exact congrFun hu i

/-- Reconstruct a function from e-samples of input. -/
def replay (u : J → W → T → K) (e : J → T) (w : W) (v : T → K) : T → K :=
  ∑ j, v (e j) • u j w

theorem replay_apply (u : J → W → T → K) (e : J → T) (w : W) (v : T → K) (t) :
    replay u e w v t = ∑ j, u j w t * v (e j) := by
  simp only [replay, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

structure Frame (D : W → Submodule K (T → K)) (e : J → T)
    (u : J → W → T → K) : Prop where
  mem (j w) : u j w ∈ D w
  replay_site (w v) (hv : v ∈ D w) (j) : replay u e w v (e j) = v (e j)

variable {u : J → W → T → K}

theorem Frame.replay_mem (h : Frame D e u) (w v) :
    replay u e w v ∈ D w :=
  (D w).sum_mem (fun j _ ↦ (D w).smul_mem _ (h.mem j w))

theorem Frame.replay_eq (h : Frame D e u) (hd : Separates D (Set.range e))
    (w v) (hv : v ∈ D w) : replay u e w v = v := by
  apply sub_eq_zero.mp
  apply hd w _ ((D w).sub_mem (h.replay_mem w v) hv)
  rintro _ ⟨j, rfl⟩
  exact sub_eq_zero.mpr (h.replay_site w v hv j)

private theorem exists_columns {M : Type} [AddCommGroup M] [Module K M]
    (f : M →ₗ[K] (J → K)) :
    ∃ u : J → M, ∀ v : M, f (∑ j, f v j • u j) = f v := by
  classical
  let z (j : J) : J → K := Pi.single j 1
  obtain ⟨r, hr⟩ := (LinearMap.id : f.range →ₗ[K] f.range).exists_extend
  let p := f.range.subtype.comp r
  have he (j) : ∃ a, f a = p (z j) := (r (z j)).property
  choose u hu using he
  refine ⟨u, fun v ↦ ?_⟩
  have heq : (∑ j, f v j • z j) = f v := by
    funext i
    simp [Finset.sum_apply, z, Pi.single_apply]
  rw [map_sum]
  simp_rw [map_smul, hu, ← map_smul p]
  rw [← map_sum, heq]
  exact congrArg Subtype.val (LinearMap.congr_fun hr (f.rangeRestrict v))

theorem exists_frame (D : W → Submodule K (T → K)) (e : J → T) :
    ∃ u, Frame D e u := by
  choose z hz using fun w ↦ exists_columns (sample (D w) e)
  refine ⟨fun j w ↦ (z w j).val, (fun j w ↦ (z w j).property), ?_⟩
  intro w v hv j
  have h := congrFun (hz w ⟨v, hv⟩) j
  rw [sample_apply, Submodule.coe_sum] at h
  exact h

end OAI.NumberTheory.BSD.RADCOM.C11.SectCode
