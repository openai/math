module

public import OAI.NumberTheory.Langlands.FRep.FRepInductionBasic

/-!
# Frobenius reciprocity (left adjunction)

We construct canonical inclusions indexed by group elements. These have a
covariance relation which at once implies the universal property and makes
the dependence on choices of sections disappear.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open RepresentationTheory.Langlands

variable {k : Type} [Field k] {G H : Type*} [Group G] [Group H]
variable (X : FRep k H) (V : FRep k G)
variable {f : H →* G} [f.range.FiniteIndex] (hf : Function.Injective f)

open Classical in
private def fiber (f : H →* G) (g : G) : X →ₗ[k] X :=
  if h : g ∈ f.range then X.ρ h.choose else 0

omit [f.range.FiniteIndex] in
private theorem fiber_of_notMem {g : G} (h : g ∉ f.range) : X.fiber f g = 0 := dite_eq_right h

omit [f.range.FiniteIndex] in
include hf in
private theorem fiber_apply (h : H) : X.fiber f (f h) = X.ρ h := by
  have h' : f h ∈ f.range := ⟨h, rfl⟩
  rw [fiber, dite_eq_left h', hf h'.choose_spec]

omit [f.range.FiniteIndex] in
include hf in
private theorem fiber_cov (a : H) (g : G) (x : X) :
    X.fiber f (f a * g) x = X.ρ a (X.fiber f g x) ∧
      X.fiber f (g * f a) x = X.fiber f g (X.ρ a x) := by
  by_cases h : g ∈ f.range
  · obtain ⟨b, rfl⟩ := h
    rw [← map_mul, ← map_mul, fiber_apply X hf, fiber_apply X hf, fiber_apply X hf,
      map_mul, map_mul]
    exact ⟨rfl, rfl⟩
  · have ha : f a ∈ f.range := ⟨a, rfl⟩
    rw [fiber_of_notMem _ (mt (f.range.mul_mem_cancel_left ha).mp h),
      fiber_of_notMem _ (mt (f.range.mul_mem_cancel_right ha).mp h), fiber_of_notMem _ h]
    simp only [LinearMap.zero_apply, map_zero, and_self]

/-- Unit of the left adjunction: inclusion on the identity coset. -/
def indUnit (hf : Function.Injective f) : X.Hom ((X.ind f).comp f) where
  toFun x := indMk (fun g => X.fiber f g x) (fun a g => (X.fiber_cov hf a g x).1)
  map_add' x y := ind_ext fun g => by rw [map_add, indEval_mk, indEval_mk, indEval_mk, map_add]
  map_smul' c x := ind_ext fun g => by rw [map_smul, indEval_mk, indEval_mk, map_smul]; rfl
  isIntertwining' a := LinearMap.ext fun x => ind_ext fun g => by
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      ρ_comp, indEval_mk]
    rw [indEval_ρ, indEval_mk, (X.fiber_cov hf a g x).2]

private theorem eval_unit (g : G) (x : X) :
    X.indEval f g (X.indUnit hf x) = X.fiber f g x :=
  indEval_mk ..

theorem indEval_unit_apply (h : H) (x : X) :
    X.indEval f (f h) (X.indUnit hf x) = X.ρ h x := by
  rw [eval_unit, fiber_apply X hf]

theorem indEval_unit_of_notMem {g : G} (hg : g ∉ f.range) (x : X) :
    X.indEval f g (X.indUnit hf x) = 0 := by
  rw [eval_unit, fiber_of_notMem X hg, LinearMap.zero_apply]

@[simp]
theorem indEval_unit_one (x : X) : X.indEval f 1 (X.indUnit hf x) = x := by
  simpa using X.indEval_unit_apply hf 1 x

theorem indCounit_unit (x : X) : X.indCounit f (X.indUnit hf x) = x :=
  X.indEval_unit_one hf x

theorem indUnit_injective : Function.Injective (X.indUnit hf) :=
  Function.LeftInverse.injective (X.indCounit_unit hf)

include hf in
theorem embeds_ind_comp : X.Embeds ((X.ind f).comp f) :=
  ⟨X.indUnit hf, X.indUnit_injective hf⟩

/-- Canonical inclusions at all group elements. -/
@[expose]
def indIn (hf : Function.Injective f) (g : G) : X →ₗ[k] X.ind f :=
  (X.ind f).ρ g ∘ₗ (X.indUnit hf).toLinearMap

theorem indIn_apply (g : G) (x : X) :
    X.indIn hf g x = (X.ind f).ρ g (X.indUnit hf x) := rfl

@[simp]
theorem indIn_one (x : X) : X.indIn hf 1 x = X.indUnit hf x := by
  rw [indIn_apply, map_one, Module.End.one_apply]

theorem indIn_mul (g z : G) (x : X) :
    X.indIn hf (g * z) x = (X.ind f).ρ g (X.indIn hf z x) := by
  rw [indIn_apply, indIn_apply, map_mul, Module.End.mul_apply]

@[simp]
theorem indIn_mul_apply (g : G) (h : H) (x : X) :
    X.indIn hf (g * f h) x = X.indIn hf g (X.ρ h x) := by
  rw [indIn_mul, indIn_apply, indIn_apply,
    (X.indUnit hf).isIntertwining X.ρ ((X.ind f).comp f).ρ, ρ_comp]

@[simp]
theorem indEval_in (g : G) (x : X) :
    X.indEval f g⁻¹ (X.indIn hf g x) = x := by
  rw [indIn_apply, indEval_ρ, inv_mul_cancel, indEval_unit_one]

theorem indIn_injective (g : G) : Function.Injective (X.indIn hf g) :=
  Function.LeftInverse.injective (X.indEval_in hf g)

theorem indEval_in_zero {g z : G} (h : (z : G ⧸ f.range) ≠ ↑g) (x : X) :
    X.indEval f z⁻¹ (X.indIn hf g x) = 0 := by
  rw [indIn_apply, indEval_ρ]
  exact X.indEval_unit_of_notMem hf (mt QuotientGroup.eq.mpr h) _

theorem indCoords_in_zero (s : CosetSection f) {i j : G ⧸ f.range} (h : i ≠ j) (x : X) :
    X.indCoords f s (X.indIn hf (s j) x) i = 0 := by
  rw [indCoords_apply, indEval_in_zero]
  rwa [s.mk_apply, s.mk_apply]

@[simp]
theorem indCoords_in (s : CosetSection f) (i : G ⧸ f.range) (x : X) :
    X.indCoords f s (X.indIn hf (s i) x) i = x := X.indEval_in hf _ _

theorem sum_indIn [Fintype (G ⧸ f.range)] (s : CosetSection f) (x : X.ind f) :
    ∑ i, X.indIn hf (s i) (X.indCoords f s x i) = x := by
  apply X.indCoords_injective f s
  funext i
  rw [map_sum, Finset.sum_apply, Fintype.sum_eq_single i, indCoords_in]
  exact fun j h => X.indCoords_in_zero hf s (Ne.symm h) _

variable {W : Type*} [AddCommGroup W] [Module k W]

theorem indIn_ext {m n : X.ind f →ₗ[k] W}
    (h : ∀ (g : G) (x : X), m (X.indIn hf g x) = n (X.indIn hf g x)) : m = n := by
  apply LinearMap.ext
  intro y
  let := Fintype.ofFinite (G ⧸ f.range)
  rw [← X.sum_indIn hf default y, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => h _ _

variable {X V}

/-- A linear map from a family of maps at all group elements.
For the characteristic formula one needs covariance. -/
def indLift (f : H →* G) [f.range.FiniteIndex] (m : G → X →ₗ[k] W) :
    X.ind f →ₗ[k] W :=
  letI := Fintype.ofFinite (G ⧸ f.range)
  let s : CosetSection f := default
  ∑ i, m (s i) ∘ₗ X.indEval f (s i)⁻¹

theorem indLift_in (m : G → X →ₗ[k] W)
    (hm : ∀ g a x, m (g * f a) x = m g (X.ρ a x)) (g : G) (x : X) :
    indLift f m (X.indIn hf g x) = m g x := by
  let s : CosetSection f := default
  obtain ⟨i, a, rfl⟩ : ∃ i a, s i * f a = g := ⟨_, _, s.mul_tail g⟩
  rw [indIn_mul_apply, hm]
  let := Fintype.ofFinite (G ⧸ f.range)
  change (∑ j, m (s j) ∘ₗ X.indEval f (s j)⁻¹) _ = _
  rw [LinearMap.sum_apply, Fintype.sum_eq_single i, LinearMap.comp_apply, indEval_in]
  intro j h
  rw [LinearMap.comp_apply, indEval_in_zero, map_zero]
  rwa [s.mk_apply, s.mk_apply]

theorem indUnit_ext {m n : (X.ind f).Hom V}
    (h : ∀ x, m (X.indUnit hf x) = n (X.indUnit hf x)) : m = n := by
  have : m.toLinearMap = n.toLinearMap := by
    apply X.indIn_ext hf
    intro g x
    change m _ = n _
    rw [indIn_apply, m.isIntertwining (X.ind f).ρ V.ρ, n.isIntertwining (X.ind f).ρ V.ρ, h]
  exact DFunLike.ext _ _ (LinearMap.congr_fun this)

/-! ## Left adjunction -/

private def fam (m : X.Hom (V.comp f)) (g : G) : X →ₗ[k] V :=
  V.ρ g ∘ₗ m.toLinearMap

private theorem fam_in (m : X.Hom (V.comp f)) (g : G) (x : X) :
    indLift f (fam m) (X.indIn hf g x) = V.ρ g (m x) := by
  apply indLift_in
  intro g a x
  change V.ρ (g * f a) (m x) = V.ρ g (m _)
  rw [map_mul, Module.End.mul_apply, m.isIntertwining X.ρ (V.comp f).ρ, ρ_comp]

private def fromInd (hf : Function.Injective f) (m : X.Hom (V.comp f)) : (X.ind f).Hom V :=
  ⟨indLift f (fam m), fun z => X.indIn_ext hf fun g x => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← indIn_mul, fam_in,
      fam_in, map_mul, Module.End.mul_apply]⟩

private theorem fromInd_unit (m : X.Hom (V.comp f)) (x : X) :
    fromInd hf m (X.indUnit hf x) = m x := by
  change indLift f (fam m) _ = _
  rw [← indIn_one, fam_in, map_one, Module.End.one_apply]

variable (X V)

/-- Frobenius reciprocity, left adjoint version. -/
def indLeftAdj (hf : Function.Injective f) : X.Hom (V.comp f) ≃ₗ[k] (X.ind f).Hom V where
  toFun := fromInd hf
  map_add' m n := indUnit_ext hf fun x => by
    change _ = fromInd hf m (X.indUnit hf x) + fromInd hf n (X.indUnit hf x)
    rw [fromInd_unit, fromInd_unit, fromInd_unit]
    rfl
  map_smul' c m := indUnit_ext hf fun x => by
    change _ = c • fromInd hf m (X.indUnit hf x)
    rw [fromInd_unit, fromInd_unit]
    rfl
  invFun m := Representation.IntertwiningMap.comp
    ⟨m.toLinearMap, fun h => m.isIntertwining' (f h)⟩ (X.indUnit hf)
  left_inv m := DFunLike.ext _ _ (fromInd_unit hf m)
  right_inv m := indUnit_ext hf fun x => fromInd_unit hf _ x

@[simp]
theorem indLeftAdj_unit (m : X.Hom (V.comp f)) (x : X) :
    X.indLeftAdj V hf m (X.indUnit hf x) = m x :=
  fromInd_unit hf m x

@[simp]
theorem indLeftAdj_in (m : X.Hom (V.comp f)) (g : G) (x : X) :
    X.indLeftAdj V hf m (X.indIn hf g x) = V.ρ g (m x) :=
  fam_in hf m g x

@[simp]
theorem indLeftAdj_symm (m : (X.ind f).Hom V) (x : X) :
    (X.indLeftAdj V hf).symm m x = m (X.indUnit hf x) := by
  unfold indLeftAdj
  rfl

include hf in
theorem homDim_ind_left : (X.ind f).homDim V = X.homDim (V.comp f) :=
  (X.indLeftAdj V hf).finrank_eq.symm

variable {X} {Y : FRep k H}

@[simp]
theorem Hom.ind_unit (m : X.Hom Y) (x : X) :
    m.ind f (X.indUnit hf x) = Y.indUnit hf (m x) := by
  apply ind_ext
  intro g
  rw [indEval_ind]
  by_cases h : g ∈ f.range
  · obtain ⟨a, rfl⟩ := h
    rw [indEval_unit_apply, indEval_unit_apply, m.isIntertwining X.ρ Y.ρ]
  · rw [indEval_unit_of_notMem _ hf h, indEval_unit_of_notMem _ hf h, map_zero]

@[simp]
theorem Hom.ind_in (m : X.Hom Y) (g : G) (x : X) :
    m.ind f (X.indIn hf g x) = Y.indIn hf g (m x) := by
  rw [indIn_apply, indIn_apply, (m.ind f).isIntertwining (X.ind f).ρ (Y.ind f).ρ, Hom.ind_unit]

end OAI.NumberTheory.Langlands.FRep
