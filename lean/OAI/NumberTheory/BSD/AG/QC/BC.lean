module
public import Mathlib.RingTheory.IsTensorProduct

/-!
# Semilinear base change

Repackage `IsBaseChange` on semilinear instead of linear maps. The
semilinear version doesn't require scalar towers, e.g. for composition.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG
universe r s t m n p

variable {R : Type r} {S : Type s} {T : Type t}
variable [CommSemiring R] [CommSemiring S] [CommSemiring T]
variable {M : Type m} {N : Type n} {P : Type p}
variable [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
variable [Module R M] [Module S N]
variable {σ : R →+* S}

/-- The semilinear map presents base change along `σ`. -/
def BC (f : M →ₛₗ[σ] N) : Prop :=
  ∀ ⦃Q : Type (max m n s)⦄ [AddCommMonoid Q] [Module S Q]
    (g : M →ₛₗ[σ] Q), ∃! h : N →ₗ[S] Q, ∀ x, h (f x) = g x

namespace BC

section towers

variable [Algebra R S] [Module R N] [IsScalarTower R S N]

def linearize (f : M →ₛₗ[algebraMap R S] N) : M →ₗ[R] N where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := by rw [f.map_smulₛₗ, IsScalarTower.algebraMap_smul]; rfl

@[simp] theorem linearize_apply (f : M →ₛₗ[algebraMap R S] N) (x) :
    linearize f x = f x := rfl

variable (S) in
def semilin (f : M →ₗ[R] N) : M →ₛₗ[algebraMap R S] N where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := by rw [f.map_smul, IsScalarTower.algebraMap_smul]

@[simp] theorem semilin_apply (f : M →ₗ[R] N) (x) :
    semilin S f x = f x := rfl

theorem isBaseChange {f : M →ₛₗ[algebraMap R S] N} (hf : BC f) :
    IsBaseChange S (linearize f) := by
  apply IsBaseChange.of_lift_unique
  intro Q _ _ _ _ g
  obtain ⟨h, hh, hu⟩ := hf (semilin S g)
  exact ⟨h, LinearMap.ext hh, fun h' hh' => hu h' (LinearMap.congr_fun hh')⟩

private theorem fromBC {f : M →ₛₗ[algebraMap R S] N}
    (hf : IsBaseChange S (linearize f)) [Module S P] (g : M →ₛₗ[algebraMap R S] P) :
    ∃! h : N →ₗ[S] P, ∀ x, h (f x) = g x := by
  let := Module.compHom P (algebraMap R S)
  have : IsScalarTower R S P := ⟨fun r s x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  refine ⟨hf.lift (linearize g), hf.lift_eq _, ?_⟩
  intro h hh
  exact hf.algHom_ext _ _ (fun x => (hh x).trans (hf.lift_eq (linearize g) x).symm)

theorem iff_isBaseChange (f : M →ₛₗ[algebraMap R S] N) :
    BC f ↔ IsBaseChange S (linearize f) :=
  ⟨isBaseChange, by intro h Q _ _ g; exact fromBC h g⟩

theorem semilin_iff (f : M →ₗ[R] N) :
    BC (semilin S f) ↔ IsBaseChange S f :=
  iff_isBaseChange _

end towers

variable {f : M →ₛₗ[σ] N}

theorem lift_unique (hf : BC f) [Module S P] (g : M →ₛₗ[σ] P) :
    ∃! h : N →ₗ[S] P, ∀ x, h (f x) = g x := by
  let := σ.toAlgebra
  let := Module.compHom N (algebraMap R S)
  have : IsScalarTower R S N := ⟨fun r s x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  exact fromBC (isBaseChange (S := S) (f := f) hf) g

@[elab_as_elim]
theorem inductionOn (hf : BC f) (y : N) (motive : N → Prop)
    (image : ∀ x, motive (f x))
    (smul : ∀ (s : S) (x : N), motive x → motive (s • x))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive y := by
  let := σ.toAlgebra
  let := Module.compHom N (algebraMap R S)
  have : IsScalarTower R S N := ⟨fun r s x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  exact IsBaseChange.inductionOn (motive := motive) (isBaseChange (S := S) (f := f) hf)
    y image smul add

theorem congr {σ' : R →+* S} {f' : M →ₛₗ[σ'] N}
    (hf : BC f) (he : ∀ r, σ r = σ' r) (he' : ∀ x, f x = f' x) :
    BC f' := by
  obtain rfl := RingHom.ext he
  obtain rfl := LinearMap.ext he'
  exact hf

variable [Module T P] {τ : S →+* T}

theorem hom_ext (hf : BC f) {g h : N →ₛₗ[τ] P}
    (e : ∀ x, g (f x) = h (f x)) : g = h := by
  apply LinearMap.ext
  intro y
  induction y using hf.inductionOn <;> simp [*]

theorem extend (hf : BC f) (τ : S →+* T) {ρ : R →+* T}
    (g : M →ₛₗ[ρ] P) (hρ : ∀ r, τ (σ r) = ρ r) :
    ∃! h : N →ₛₗ[τ] P, ∀ x, h (f x) = g x := by
  let := Module.compHom P τ
  let g' : M →ₛₗ[σ] P :=
    ⟨⟨g, g.map_add⟩, fun r x => by
      change g (r • x) = τ (σ r) • g x
      rw [g.map_smulₛₗ, hρ]⟩
  obtain ⟨h, hh, _⟩ := hf.lift_unique g'
  refine ⟨⟨⟨h, h.map_add⟩, h.map_smul⟩, hh, fun k hk => hf.hom_ext ?_⟩
  intro x
  exact (hk x).trans (hh x).symm

variable {g : N →ₛₗ[τ] P}

theorem comp_iff_of (hf : BC f) (g : N →ₛₗ[τ] P)
    {ρ : R →+* T} (h : M →ₛₗ[ρ] P) (hρ : ∀ r, τ (σ r) = ρ r)
    (eh : ∀ x, g (f x) = h x) : BC h ↔ BC g := by
  obtain rfl : τ.comp σ = ρ := RingHom.ext hρ
  constructor
  · intro hh Q _ _ k
    have : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
    let k' : M →ₛₗ[τ.comp σ] Q := k.comp f
    obtain ⟨l, el, hl⟩ := hh.lift_unique k'
    refine ⟨l, ?_, fun u eu => hl u (fun x => by rw [← eh]; exact eu _)⟩
    have : (l.comp g : N →ₛₗ[τ] Q) = k :=
      hf.hom_ext fun x => show l (g (f x)) = k (f x) from (congrArg l (eh x)).trans (el x)
    exact LinearMap.congr_fun this
  · intro hg Q _ _ k
    obtain ⟨l, el, hl⟩ := hf.extend τ k (fun _ => rfl)
    obtain ⟨u, eu, hu⟩ := hg.lift_unique l
    refine ⟨u, fun x => ?_, fun v ev => hu v ?_⟩
    · rw [← eh, eu, el]
    · exact LinearMap.congr_fun (hl (v.comp g) fun x =>
        show v (g (f x)) = _ from (congrArg v (eh x)).trans (ev x))

theorem comp_iff {ρ : R →+* T} [RingHomCompTriple σ τ ρ]
    (hf : BC f) (g : N →ₛₗ[τ] P) : BC (g.comp f) ↔ BC g :=
  hf.comp_iff_of _ _ (fun _ => RingHomCompTriple.comp_apply) (fun _ => rfl)

theorem comp {ρ : R →+* T} [RingHomCompTriple σ τ ρ]
    (hg : BC g) (hf : BC f) : BC (g.comp f) :=
  (hf.comp_iff _).mpr hg

theorem surjective (hf : BC f) (hσ : Function.Surjective σ) :
    Function.Surjective f := by
  intro y
  induction y using hf.inductionOn with
  | image x => exact ⟨x, rfl⟩
  | smul s y ih =>
    obtain ⟨r, rfl⟩ := hσ s
    obtain ⟨x, rfl⟩ := ih
    exact ⟨r • x, f.map_smulₛₗ _ _⟩
  | add y y' ih ih' =>
    obtain ⟨x, rfl⟩ := ih
    obtain ⟨x', rfl⟩ := ih'
    exact ⟨x + x', f.map_add _ _⟩

theorem iff_bijective (hσ : Function.Bijective σ) :
    BC f ↔ Function.Bijective f := by
  constructor
  · intro hf
    refine ⟨?_, hf.surjective hσ.2⟩
    let e := RingEquiv.ofBijective σ hσ
    obtain ⟨l, el, -⟩ := hf.extend e.symm.toRingHom LinearMap.id
      (fun r => e.symm_apply_apply r)
    exact Function.LeftInverse.injective (show Function.LeftInverse l f from el)

  · intro hf Q _ _ g
    let e := Equiv.ofBijective f hf
    let h (y) := g (e.symm y)
    have eh (x) : h (f x) = g x := congrArg g (e.symm_apply_apply x)
    refine ⟨⟨⟨h, ?_⟩, ?_⟩, eh, ?_⟩
    · intro y z
      obtain ⟨a, rfl⟩ := hf.2 y
      obtain ⟨b, rfl⟩ := hf.2 z
      rw [← f.map_add, eh, eh, eh, g.map_add]
    · intro s y
      obtain ⟨a, rfl⟩ := hf.2 y
      obtain ⟨r, rfl⟩ := hσ.2 s
      change h _ = σ r • h (f a)
      rw [← f.map_smulₛₗ, eh, eh, g.map_smulₛₗ]
    · intro k hk
      apply LinearMap.ext
      intro y
      obtain ⟨a, rfl⟩ := hf.2 y
      exact (hk a).trans (eh a).symm

theorem linear_iff [Module R P] (h : M →ₗ[R] P) :
    BC h ↔ Function.Bijective h :=
  iff_bijective Function.bijective_id

theorem id : BC (LinearMap.id : M →ₗ[R] M) :=
  (linear_iff _).mpr Function.bijective_id

theorem equiv [Module R P] (e : M ≃ₗ[R] P) : BC e.toLinearMap :=
  (linear_iff _).mpr e.bijective

theorem ring (σ : R →+* S) :
    BC (⟨⟨σ, map_add σ⟩, map_mul σ⟩ : R →ₛₗ[σ] S) := by
  let := σ.toAlgebra
  exact (semilin_iff (S := S) (Algebra.linearMap R S)).mpr (IsBaseChange.linearMap _ _)

/-- It is enough to check lift existence and spanning. -/
theorem mk_of_span
    (hspan : Submodule.span S (Set.range f) = ⊤)
    (h : ∀ ⦃Q : Type (max m n s)⦄ [AddCommMonoid Q] [Module S Q]
      (g : M →ₛₗ[σ] Q), ∃ h : N →ₗ[S] Q, ∀ x, h (f x) = g x) :
    BC f := by
  intro Q _ _ g
  obtain ⟨k, hk⟩ := h g
  refine ⟨k, hk, fun l hl => LinearMap.ext ?_⟩
  intro y
  have hy : y ∈ Submodule.span S (Set.range f) := by rw [hspan]; trivial
  induction hy using Submodule.span_induction with
  | mem _ hm => obtain ⟨a, rfl⟩ := hm; rw [hl, hk]
  | zero => simp
  | add _ _ _ _ ih ih' => simp only [map_add, ih, ih']
  | smul _ _ _ ih => simp only [map_smul, ih]

theorem span (hf : BC f) : Submodule.span S (Set.range f) = ⊤ := by
  refine top_unique fun y hy => ?_
  clear hy
  induction y using hf.inductionOn with
  | image x => exact Submodule.subset_span ⟨x, rfl⟩
  | add _ _ h k => exact Submodule.add_mem _ h k
  | smul _ _ h => exact Submodule.smul_mem _ _ h

/-! ### Tensor product with no algebra instance required -/

open scoped TensorProduct

@[implicit_reducible] def Tensor (σ : R →+* S) (M : Type m) [AddCommMonoid M] [Module R M] : Type (max s m) :=
  letI := σ.toAlgebra
  S ⊗[R] M

instance : AddCommMonoid (Tensor σ M) :=
  letI := σ.toAlgebra
  (inferInstance : AddCommMonoid (S ⊗[R] M))

instance : Module S (Tensor σ M) :=
  letI := σ.toAlgebra
  (inferInstance : Module S (S ⊗[R] M))

variable (σ M)

def tensor : M →ₛₗ[σ] Tensor σ M := by
  letI := σ.toAlgebra
  change M →ₛₗ[σ] (S ⊗[R] M)
  exact semilin S (TensorProduct.mk R S M 1)

theorem bc_tensor : BC (tensor M σ) := by
  let := σ.toAlgebra
  exact (semilin_iff (S := S) (TensorProduct.mk R S M 1)).mpr
    (TensorProduct.isBaseChange _ _ _)

section

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] {σ : R →+* S}
variable {M : Type*} [AddCommGroup M] [Module R M]

instance : AddCommGroup (Tensor σ M) :=
  letI := σ.toAlgebra
  (inferInstance : AddCommGroup (S ⊗[R] M))

end
end BC
end OAI.NumberTheory.BSD.AG
