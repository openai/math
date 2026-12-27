module

public import Mathlib.RingTheory.IsTensorProduct

/-!
# Semilinear base change

Along a ring morphism, with no existing algebra structure on the target required.
Predicates on functions, compatible with mathlib `IsBaseChange`.

* `IsSL σ f` — `f` is `σ`-semilinear.
* `IsBC σ f` — in addition `f` displays its target as a base change.
* `Extend σ M` — convenient model as tensor product; `IsSL.extend`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Function
open scoped TensorProduct

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {σ : R →+* S} {τ : S →+* T}
  {M M' : Type}
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  {N N' : Type}
  [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N']
  {P P' : Type}
  [AddCommGroup P] [Module T P] [AddCommGroup P'] [Module T P']
  {f : M → N} {f' : M' → N'} {g : N → P}

/-- Semilinearity, as a predicate on the underlying function. -/
structure IsSL (σ : R →+* S) (f : M → N) : Prop where
  map_add (x y) : f (x + y) = f x + f y
  map_smul (r x) : f (r • x) = σ r • f x

namespace IsSL

def map (h : IsSL σ f) : M →ₛₗ[σ] N where
  toFun := f
  map_add' := h.map_add
  map_smul' := h.map_smul

@[simp] theorem map_apply (h : IsSL σ f) (x) : h.map x = f x := rfl

theorem map_zero (h : IsSL σ f) : f 0 = 0 := _root_.map_zero h.map

theorem of_map (f : M →ₛₗ[σ] N) : IsSL σ f := ⟨_root_.map_add f, f.map_smulₛₗ⟩

theorem of_linear (f : M →ₗ[R] M') : IsSL (.id R) f := of_map f

theorem id : IsSL (.id R) (id : M → M) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem comp (hg : IsSL τ g) (hf : IsSL σ f) : IsSL (τ.comp σ) (g ∘ f) where
  map_add _ _ := by simp [hf.map_add, hg.map_add]
  map_smul _ _ := by simp [hf.map_smul, hg.map_smul]

theorem of_tower [Algebra R S] [Module R N] [IsScalarTower R S N] (f : M →ₗ[R] N) :
    IsSL (algebraMap R S) f where
  map_add := _root_.map_add f
  map_smul := fun _ _ => by rw [IsScalarTower.algebraMap_smul, _root_.map_smul]

end IsSL

/-- Displays the target as base change. -/
structure IsBC (σ : R →+* S) (f : M → N) : Prop extends IsSL σ f where
  gen {p : N → Prop} (smul : ∀ (s : S) x, p (s • f x))
    (add : ∀ x y, p x → p y → p (x + y)) : ∀ y, p y
  liftable {Q : Type} [AddCommGroup Q] [Module S Q] (g : M →ₛₗ[σ] Q) :
    ∃ h : N →ₗ[S] Q, ∀ x, h (f x) = g x

namespace IsBC

theorem sl (hf : IsBC σ f) : IsSL σ f := hf.toIsSL

theorem congr (hf : IsBC σ f) {g : M → N} (e : ∀ x, f x = g x) : IsBC σ g :=
  funext e ▸ hf

@[elab_as_elim]
theorem induction (hf : IsBC σ f) {p : N → Prop} (smul : ∀ (s : S) x, p (s • f x))
    (add : ∀ x y, p x → p y → p (x + y)) (y) : p y :=
  hf.gen smul add y

theorem span (hf : IsBC σ f) : Submodule.span S (Set.range f) = ⊤ :=
  top_unique fun y _ => hf.induction
    (fun _ x => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x,rfl⟩))
    (fun _ _ => Submodule.add_mem _) y

def lift (hf : IsBC σ f) (g : M →ₛₗ[σ] N') : N →ₗ[S] N' :=
  (hf.liftable g).choose

@[simp] theorem lift_apply (hf : IsBC σ f) (g : M →ₛₗ[σ] N') (x) :
    hf.lift g (f x) = g x := (hf.liftable g).choose_spec x

theorem ext_sl (hf : IsBC σ f) {g₁ g₂ : N → P} (h₁ : IsSL τ g₁) (h₂ : IsSL τ g₂)
    (e : ∀ x, g₁ (f x) = g₂ (f x)) : ∀ y, g₁ y = g₂ y := by
  intro y
  induction y using hf.induction with
  | smul => rw [h₁.map_smul, h₂.map_smul, e]
  | add _ _ h k => rw [h₁.map_add, h₂.map_add, h, k]

theorem ext (hf : IsBC σ f) (g₁ g₂ : N →ₗ[S] N') (e : ∀ x, g₁ (f x) = g₂ (f x)) :
    g₁ = g₂ :=
  LinearMap.ext (hf.ext_sl (.of_linear g₁) (.of_linear g₂) e)

section

variable (τ) in
theorem liftableₛₗ (hf : IsBC σ f) (g : M →ₛₗ[τ.comp σ] P) :
    ∃ h : N →ₛₗ[τ] P, ∀ x, h (f x) = g x := by
  let := Module.compHom P τ
  let g' : M →ₛₗ[σ] P := { g with map_smul' := g.map_smulₛₗ }
  exact ⟨{ hf.lift g' with map_smul' := (hf.lift g').map_smul }, hf.lift_apply g'⟩

def liftₛₗ (hf : IsBC σ f) (τ : S →+* T) (g : M →ₛₗ[τ.comp σ] P) :=
  (hf.liftableₛₗ τ g).choose

@[simp] theorem liftₛₗ_apply (hf : IsBC σ f) (τ : S →+* T) (g : M →ₛₗ[τ.comp σ] P) (x) :
    hf.liftₛₗ τ g (f x) = g x := (hf.liftableₛₗ τ g).choose_spec x

end

theorem comp (hg : IsBC τ g) (hf : IsBC σ f) : IsBC (τ.comp σ) (g ∘ f) where
  toIsSL := hg.sl.comp hf.sl
  gen smul add := hg.gen (fun t y => by
    induction y using hf.induction with
    | smul => rw [hg.map_smul, ← mul_smul]; exact smul ..
    | add _ _ h k => rw [hg.map_add, smul_add]; exact add _ _ h k) add
  liftable u := ⟨hg.lift (hf.liftₛₗ τ u), by simp⟩

theorem of_comp (hf : IsBC σ f) (hg : IsSL τ g) (he : IsBC (τ.comp σ) (g ∘ f)) :
    IsBC τ g where
  toIsSL := hg
  gen smul add := he.gen (fun s x => smul s (f x)) add
  liftable u := by
    obtain ⟨v,h⟩ := he.liftable ((IsSL.of_map u).comp hf.sl).map
    exact ⟨v,hf.ext_sl ((IsSL.of_linear v).comp hg) (.of_map u) h⟩

theorem comp_iff (hf : IsBC σ f) (hg : IsSL τ g) :
    IsBC (τ.comp σ) (g ∘ f) ↔ IsBC τ g :=
  ⟨hf.of_comp hg, fun h => h.comp hf⟩

theorem surjective (hf : IsBC σ f) (hσ : Surjective σ) : Surjective f := by
  intro y
  induction y using hf.induction with
  | smul s x =>
    obtain ⟨r,rfl⟩ := hσ s
    exact ⟨_,hf.map_smul r x⟩
  | add _ _ hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨_,hf.map_add x y⟩

theorem injective_of_retract (hf : IsBC σ f) (τ : S →+* R) (h : LeftInverse τ σ) :
    Injective f := by
  let g : M →ₛₗ[τ.comp σ] M := { LinearMap.id (R := R) with
    map_smul' := by simp [h _] }
  exact LeftInverse.injective (g := hf.liftₛₗ τ g) (hf.liftₛₗ_apply τ g)

theorem bijective (hf : IsBC σ f) (hσ : Bijective σ) : Bijective f :=
  let e := RingEquiv.ofBijective σ hσ
  ⟨hf.injective_of_retract e.symm e.symm_apply_apply, hf.surjective hσ.2⟩

theorem of_bijective (hσ : Surjective σ) (hf : IsSL σ f) (hb : Bijective f) :
    IsBC σ f where
  toIsSL := hf
  gen smul _ y := by
    obtain ⟨x,rfl⟩ := hb.2 y
    simpa using smul 1 x
  liftable g := by
    let e := Equiv.ofBijective f hb
    have hi (x) : e.symm (f x) = x := e.symm_apply_apply x
    refine ⟨⟨⟨g ∘ e.symm,?_⟩,?_⟩, fun x => congrArg g (hi x)⟩
    · intro x y
      obtain ⟨x,rfl⟩ := hb.2 x
      obtain ⟨y,rfl⟩ := hb.2 y
      rw [← hf.map_add]
      simp [hi]
    · intro s x
      obtain ⟨r,rfl⟩ := hσ s
      obtain ⟨x,rfl⟩ := hb.2 x
      rw [← hf.map_smul]
      simp [hi]

theorem id_iff {f : M → M'} (hf : IsSL (.id R) f) :
    IsBC (.id R) f ↔ Bijective f :=
  ⟨fun h => h.bijective bijective_id, of_bijective surjective_id hf⟩

theorem of_linear {f : M → M'} (hf : IsSL (.id R) f) (hb : Bijective f) :
    IsBC (.id R) f :=
  (id_iff hf).2 hb

theorem id : IsBC (.id R) (id : M → M) := of_linear .id bijective_id

theorem post_iff (hf : IsBC σ f) {g : N → N'} (hg : IsSL (.id S) g) :
    IsBC σ (g ∘ f) ↔ Bijective g :=
  (hf.comp_iff hg).trans (id_iff hg)

theorem post (hf : IsBC σ f) {g : N → N'} (hg : IsSL (.id S) g) (hb : Bijective g) :
    IsBC σ (g ∘ f) :=
  (hf.post_iff hg).mpr hb

theorem pre (hf : IsBC σ f) {g : M' → M} (hg : IsSL (.id R) g) (hb : Bijective g) :
    IsBC σ (f ∘ g) := hf.comp (of_linear hg hb)

theorem iff_bijective (hf : IsBC σ f) {g : M → N'} (u : N →ₗ[S] N')
    (e : ∀ x, u (f x) = g x) : IsBC σ g ↔ Bijective u :=
  (show u ∘ f = g from funext e) ▸ hf.post_iff (.of_linear u)

theorem iff_bijective_lift (hf : IsBC σ f) (g : M →ₛₗ[σ] N') :
    IsBC σ g ↔ Bijective (hf.lift g) := hf.iff_bijective _ (hf.lift_apply g)

/-- Any two base changes are isomorphic. -/
def equiv (hf : IsBC σ f) {g : M → N'} (hg : IsBC σ g) : N ≃ₗ[S] N' :=
  LinearEquiv.ofBijective _ ((hf.iff_bijective_lift hg.map).1 hg)

@[simp] theorem equiv_apply (hf : IsBC σ f) {g : M → N'} (hg : IsBC σ g) (x) :
    hf.equiv hg (f x) = g x := hf.lift_apply hg.map x

@[simp] theorem equiv_symm_apply (hf : IsBC σ f) {g : M → N'} (hg : IsBC σ g) (x) :
    (hf.equiv hg).symm (g x) = f x :=
  (hf.equiv hg).symm_apply_eq.mpr (hf.equiv_apply hg x).symm

theorem of_equiv (hf : IsBC σ f) {g : M → N'} (e : N ≃ₗ[S] N')
    (h : ∀ x, e (f x) = g x) : IsBC σ g :=
  (hf.iff_bijective e.toLinearMap h).mpr e.bijective

theorem transport (hf : IsBC σ f) {u : M → M'} {v : N → N'}
    (hu : IsSL (.id R) u) (hv : IsSL (.id S) v)
    (bu : Bijective u) (bv : Bijective v) (e : ∀ x, v (f x) = f' (u x)) :
    IsBC σ f' := by
  let i := (LinearEquiv.ofBijective hu.map bu).symm
  apply ((hf.post hv bv).pre (.of_linear i.toLinearMap) i.bijective).congr
  exact fun x => (e _).trans (congrArg f' (i.symm_apply_apply x))

theorem of_subsingleton (σ : R →+* S) [Subsingleton M] [Subsingleton N]
    (f : M → N) : IsBC σ f where
  map_add _ _ := Subsingleton.elim ..
  map_smul _ _ := Subsingleton.elim ..
  gen smul _ y := Subsingleton.elim ((1 : S) • f 0) y ▸ smul 1 0
  liftable g := ⟨0,fun x => by rw [Subsingleton.elim x 0, map_zero]; rfl⟩

section Tower

variable [Algebra R S]

theorem of_isBaseChange [Module R N] [IsScalarTower R S N] {f : M →ₗ[R] N}
    (hf : IsBaseChange S f) : IsBC (algebraMap R S) f where
  toIsSL := .of_tower f
  gen smul add y := by
    obtain ⟨x,rfl⟩ := hf.equiv.surjective y
    induction x with
    | add _ _ h k => rw [map_add]; exact add _ _ h k
    | tmul => rw [hf.equiv_tmul]; exact smul ..
  liftable := by
    intro Q _ _ g
    let := Module.restrictScalars R S Q
    let := IsScalarTower.restrictScalars R S Q
    let g' : M →ₗ[R] Q := { g with map_smul' := g.map_smulₛₗ }
    exact ⟨hf.lift g',hf.lift_eq g'⟩

theorem one_tmul (R S M : Type) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] :
    IsBC (algebraMap R S) (fun x : M => (1 : S) ⊗ₜ[R] x) :=
  of_isBaseChange (TensorProduct.isBaseChange R M S)

def tensorEquiv (hf : IsBC (algebraMap R S) f) : S ⊗[R] M ≃ₗ[S] N :=
  (one_tmul ..).equiv hf

theorem tensorEquiv_one_tmul (hf : IsBC (algebraMap R S) f) (x) :
    hf.tensorEquiv (1 ⊗ₜ x) = f x := (one_tmul ..).equiv_apply hf x

@[simp] theorem tensorEquiv_symm_apply (hf : IsBC (algebraMap R S) f) (x) :
    hf.tensorEquiv.symm (f x) = 1 ⊗ₜ x := (one_tmul ..).equiv_symm_apply hf x

@[simp] theorem tensorEquiv_tmul (hf : IsBC (algebraMap R S) f) (s x) :
    hf.tensorEquiv (s ⊗ₜ x) = s • f x := by
  rw [← hf.tensorEquiv_one_tmul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem of_tensorEquiv (e : S ⊗[R] M ≃ₗ[S] N)
    (h : ∀ x, e (1 ⊗ₜ x) = f x) : IsBC (algebraMap R S) f :=
  (one_tmul ..).of_equiv e h

variable [Module R N] [IsScalarTower R S N] {u : M →ₗ[R] N}

theorem isBaseChange (hf : IsBC (algebraMap R S) u) : IsBaseChange S u :=
  IsBaseChange.of_equiv hf.tensorEquiv hf.tensorEquiv_one_tmul

theorem iff_isBaseChange : IsBC (algebraMap R S) u ↔ IsBaseChange S u :=
  ⟨isBaseChange, of_isBaseChange⟩

end Tower

theorem ring (σ : R →+* S) : IsBC σ σ := by
  let := σ.toAlgebra
  exact of_isBaseChange (IsBaseChange.linearMap R S)

end IsBC

/-- Base change at an arbitrary ring morphism. -/
@[instance_reducible]
def Extend (σ : R →+* S) (M : Type) [AddCommGroup M] [Module R M] :=
  letI := σ.toAlgebra
  S ⊗[R] M

namespace Extend

instance : AddCommGroup (Extend σ M) :=
  letI := σ.toAlgebra
  (inferInstance : AddCommGroup (S ⊗[R] M))

instance : Module S (Extend σ M) :=
  letI := σ.toAlgebra
  (inferInstance : Module S (S ⊗[R] M))

variable (σ M) in
theorem bcAux : IsBC σ (fun x : M =>
    (letI := σ.toAlgebra; (1 : S) ⊗ₜ[R] x : Extend σ M)) :=
  letI := σ.toAlgebra
  IsBC.one_tmul R S M

def unit (σ : R →+* S) : M →ₛₗ[σ] Extend σ M :=
  (bcAux σ M).map

theorem unit_eq (σ : R →+* S) (x : M) :
    unit σ x = (letI := σ.toAlgebra; (1 : S) ⊗ₜ[R] x : Extend σ M) := rfl

variable (σ M) in
theorem bc : IsBC σ (unit σ (M := M)) := bcAux σ M

/-- Extend a linear map. -/
def map (σ : R →+* S) (f : M →ₗ[R] M') : Extend σ M →ₗ[S] Extend σ M' :=
  letI := σ.toAlgebra
  f.baseChange S

@[simp] theorem map_unit (σ : R →+* S) (f : M →ₗ[R] M') (x) :
    map σ f (unit σ x) = unit σ (f x) :=
  letI := σ.toAlgebra
  f.baseChange_tmul (1:S) x

theorem ext {g₁ g₂ : Extend σ M →ₗ[S] N}
    (h : ∀ x, g₁ (unit σ x) = g₂ (unit σ x)) : g₁ = g₂ :=
  (bc σ M).ext _ _ h

end Extend

def IsSL.extend (hf : IsSL σ f) : Extend σ M →ₗ[S] N :=
  (Extend.bc σ M).lift hf.map

@[simp] theorem IsSL.extend_unit (hf : IsSL σ f) (x) :
    hf.extend (Extend.unit σ x) = f x := (Extend.bc σ M).lift_apply hf.map x

theorem IsSL.extend_naturality (hf : IsSL σ f) (hf' : IsSL σ f')
    (u : M →ₗ[R] M') (v : N →ₗ[S] N') (h : ∀ x, v (f x) = f' (u x))
    (x : Extend σ M) :
    v (hf.extend x) = hf'.extend (Extend.map σ u x) := by
  suffices v ∘ₗ hf.extend = hf'.extend ∘ₗ Extend.map σ u from LinearMap.congr_fun this x
  exact Extend.ext (by simp [h])

namespace IsBC

theorem iff_extend (hf : IsSL σ f) : IsBC σ f ↔ Bijective hf.extend :=
  (Extend.bc σ M).iff_bijective_lift hf.map

theorem extend_bijective (hf : IsBC σ f) : Bijective hf.extend :=
  (iff_extend hf.sl).mp hf

theorem of_lift_unique (hf : IsSL σ f)
    (h : ∀ (Q : Type) [AddCommGroup Q] [Module S Q] (g : M →ₛₗ[σ] Q),
      ∃! u : N →ₗ[S] Q, ∀ x, u (f x) = g x) :
    IsBC σ f := by
  obtain ⟨u,hu,-⟩ := h _ (Extend.unit σ)
  have e₁ : u ∘ₗ hf.extend = .id := Extend.ext (by simp [hu])
  have e₂ : hf.extend ∘ₗ u = .id := (h N hf.map).unique (by simp [hu]) (fun _ => rfl)
  exact (iff_extend hf).mpr (_root_.LinearEquiv.ofLinearMap _ _ e₂ e₁ : _ ≃ₗ[S] _).bijective

theorem of_retract (hf : IsBC σ f)
    (i : M' →ₗ[R] M) (p : M →ₗ[R] M') (j : N' →ₗ[S] N) (q : N →ₗ[S] N')
    (hi : LeftInverse p i) (hj : LeftInverse q j)
    (h : ∀ x, j (f' x) = f (i x)) (k : ∀ x, q (f x) = f' (p x)) :
    IsBC σ f' where
  map_add x y := hj.injective (by simp [h, hf.map_add])
  map_smul r x := hj.injective (by simp [h, hf.map_smul])
  gen {r} smul add y := by
    rw [← hj y]
    generalize j y = z
    induction z using hf.induction with
    | smul => rw [map_smul, k]; apply smul
    | add _ _ u v => rw [map_add]; exact add _ _ u v
  liftable g := by
    refine ⟨hf.lift (g.comp p) ∘ₗ j, ?_⟩
    simp [h, hi _]

end IsBC
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
