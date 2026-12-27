module

public import Mathlib.RingTheory.Length

/-!
# Index calculus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length

open Function

variable {R : Type*} [CommRing R]
    {A : Type*} [AddCommGroup A] [Module R A]
    {B : Type*} [AddCommGroup B] [Module R B]
    {C : Type*} [AddCommGroup C] [Module R C]
    {D : Type*} [AddCommGroup D] [Module R D]
    {E : Type*} [AddCommGroup E] [Module R E]
    {F : Type*} [AddCommGroup F] [Module R F]

/-- Length of cokernel. -/
def idx (f : A →ₗ[R] B) : ℕ∞ :=
  Module.length R (B ⧸ LinearMap.range f)

/-- Explicit cokernel module. -/
abbrev Cok (f : A →ₗ[R] B) := B ⧸ LinearMap.range f

namespace Cok

def mk (f : A →ₗ[R] B) : B →ₗ[R] Cok f := (LinearMap.range f).mkQ

theorem onto (f : A →ₗ[R] B) : Surjective (mk f) :=
  (LinearMap.range f).mkQ_surjective

theorem zero_iff (f : A →ₗ[R] B) (x : B) : mk f x = 0 ↔ x ∈ LinearMap.range f :=
  Submodule.Quotient.mk_eq_zero ..

@[simp] theorem zero (f : A →ₗ[R] B) (a : A) : mk f (f a) = 0 :=
  (zero_iff ..).mpr ⟨_,rfl⟩

def lift (f : A →ₗ[R] B) (i : B →ₗ[R] C) (h : ∀ a, i (f a) = 0) :
    Cok f →ₗ[R] C :=
  (LinearMap.range f).liftQ i (by rintro _ ⟨_,rfl⟩; exact h _)

@[simp] theorem lift_mk (f : A →ₗ[R] B) (i : B →ₗ[R] C) (h : ∀ a, i (f a) = 0)
    (x : B) : lift f i h (mk f x) = i x := rfl

def descended {f : A →ₗ[R] B} {i : B →ₗ[R] C} (h : Exact f i) :
    Cok f →ₗ[R] C :=
  lift f i h.apply_apply_eq_zero

theorem inject_descended {f : A →ₗ[R] B} {i : B →ₗ[R] C} (h : Exact f i) :
    Injective (descended h) := by
  rw [injective_iff_map_eq_zero]
  rintro x
  obtain ⟨b,rfl⟩ := onto f x
  exact fun hx => (zero_iff ..).mpr ((h b).mp hx)

def equiv {f : A →ₗ[R] B} {i : B →ₗ[R] C} (h : Exact f i) (hi : Surjective i) :
    Cok f ≃ₗ[R] C :=
  LinearEquiv.ofBijective (descended h) ⟨inject_descended h, fun c => by
    obtain ⟨b,rfl⟩ := hi c; exact ⟨mk f b, rfl⟩⟩

end Cok

theorem idx_exact {f : A →ₗ[R] B} {i : B →ₗ[R] C}
    (h : Exact f i) (hi : Surjective i) : idx f = Module.length R C :=
  (Cok.equiv h hi).length_eq

theorem idx_subquot (f : A →ₗ[R] B) (g : C →ₗ[R] D) (i : B →ₗ[R] D) (j : D →ₗ[R] E)
    (hi : ∀ b, i b ∈ LinearMap.range g ↔ b ∈ LinearMap.range f)
    (ex : ∀ d, j d = 0 ↔ ∃ (b : B) (c : C), i b + g c = d)
    (hj : Surjective j) :
    idx g = idx f + Module.length R E := by
  have e : Exact f ((Cok.mk g).comp i) := fun b =>
    (Cok.zero_iff ..).trans (hi b)
  have k (c : C) : j (g c) = 0 := (ex _).mpr ⟨0,c,by simp⟩
  apply Module.length_eq_add_of_exact (Cok.descended e) (Cok.lift g j k)
    (Cok.inject_descended e)
  · intro x
    obtain ⟨d,rfl⟩ := hj x
    exact ⟨_, Cok.lift_mk g j k d⟩
  · intro x
    constructor
    · obtain ⟨d,rfl⟩ := Cok.onto g x
      rw [Cok.lift_mk, ex]
      rintro ⟨b,c,rfl⟩
      rw [map_add, Cok.zero, add_zero]
      exact ⟨Cok.mk f b, rfl⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨b,rfl⟩ := Cok.onto f y
      exact (ex (i b)).mpr ⟨b,0,by simp⟩

theorem idx_comp (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hg : Injective g) :
    idx (g.comp f) = idx f + idx g := by
  refine idx_subquot f _ g (Cok.mk g) (fun b => ?_) (fun d => ?_) (Cok.onto g)
  · constructor <;> rintro ⟨a,h⟩
    · exact ⟨a,hg h⟩
    · exact ⟨a,congrArg g h⟩
  · rw [Cok.zero_iff]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x,0,by simp⟩
    · rintro ⟨x,y,rfl⟩
      exact ⟨x + f y,map_add _ _ _⟩

theorem idx_extension (f : A →ₗ[R] B) (g : C →ₗ[R] D) (i : B →ₗ[R] D) (j : D →ₗ[R] E)
    (hi : ∀ b, i b ∈ LinearMap.range g ↔ b ∈ LinearMap.range f)
    (ex : Exact i j) (hj : Surjective j) :
    idx g = idx f + idx (j.comp g) := by
  refine idx_subquot f g i ((Cok.mk (j.comp g)).comp j) hi (fun d => ?_)
    ((Cok.onto _).comp hj)
  rw [LinearMap.comp_apply, Cok.zero_iff]
  constructor
  · rintro ⟨c,h⟩
    change j (g c) = j d at h
    obtain ⟨b,hb⟩ := (ex (d - g c)).mp (by rw [map_sub, h, sub_self])
    exact ⟨b,c,eq_sub_iff_add_eq.mp hb⟩
  · rintro ⟨b,c,rfl⟩
    rw [map_add, ex.apply_apply_eq_zero, zero_add]
    exact ⟨_,rfl⟩

theorem idx_pre (g : B →ₗ[R] C) (f : A →ₗ[R] B) (hf : Surjective f) :
    idx (g.comp f) = idx g := by
  unfold idx
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hf)]

theorem idx_zero_iff (f : A →ₗ[R] B) : idx f = 0 ↔ Surjective f := by
  rw [idx, Module.length_eq_zero_iff, ← LinearMap.range_eq_top]
  exact Submodule.Quotient.subsingleton_iff

theorem idx_post (f : A →ₗ[R] B) (e : B ≃ₗ[R] C) :
    idx (e.toLinearMap.comp f) = idx f := by
  rw [idx_comp f _ e.injective, (idx_zero_iff _).mpr e.surjective, add_zero]

theorem idx_square (f : A →ₗ[R] B) (g : C →ₗ[R] D) (i : A →ₗ[R] C) (j : B ≃ₗ[R] D)
    (hi : Surjective i) (sq : ∀ a, j (f a) = g (i a)) : idx f = idx g := by
  rw [← idx_post f j, ← idx_pre g i hi]
  congr 1; exact LinearMap.ext sq

section pi

variable {I : Type*}
    {M : I → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {N : I → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    {O : I → Type*} [∀ i, AddCommGroup (O i)] [∀ i, Module R (O i)]

open LinearMap (piMap)

theorem exact_piMap (f : ∀ i, M i →ₗ[R] N i) (g : ∀ i, N i →ₗ[R] O i)
    (ex : ∀ i, Exact (f i) (g i)) : Exact (piMap f) (piMap g) := by
  intro x
  constructor
  · intro hx
    choose y hy using fun i => (ex i (x i)).mp (congrFun hx i)
    exact ⟨y,funext hy⟩
  · rintro ⟨y,rfl⟩
    exact funext fun i => (ex i).apply_apply_eq_zero _

theorem idx_pi [Fintype I] (f : ∀ i, M i →ₗ[R] N i) :
    idx (piMap f) = ∑ i, idx (f i) := by
  have ex := exact_piMap f (fun i => Cok.mk (f i)) (fun _ _ => Cok.zero_iff ..)
  rw [idx_exact ex (Surjective.piMap fun i => Cok.onto (f i)),
    Module.length_pi_of_fintype]
  rfl

theorem injective_piMap (f : ∀ i, M i →ₗ[R] N i) :
    Injective (piMap f) ↔ ∀ i, Injective (f i) :=
  Pi.map_injective

end pi

open Fintype (linearCombination)

section lc
variable {I : Type*} [Fintype I]

theorem free_ext [DecidableEq I] {f g : (I → R) →ₗ[R] A}
    (eq : ∀ i, f (Pi.single i 1) = g (Pi.single i 1)) : f = g :=
  LinearMap.pi_ext' fun i => LinearMap.ext_ring (eq i)

theorem lc_single [DecidableEq I] (z : I → A) (i : I) :
    linearCombination R z (Pi.single i 1) = z i := by
  simp [Fintype.linearCombination_apply, Pi.single_apply]

theorem lc_post (z : I → A) (f : A →ₗ[R] B) :
    linearCombination R (f ∘ z) = f.comp (linearCombination R z) := by
  classical
  exact free_ext fun i => by rw [lc_single, LinearMap.comp_apply, lc_single]; rfl

theorem idx_lc (z : I → A) :
    idx (linearCombination R z) =
      Module.length R (A ⧸ Submodule.span R (Set.range z)) := by
  rw [idx,Fintype.range_linearCombination]

theorem idx_lc_post (z : I → A) (e : A ≃ₗ[R] B) :
    idx (linearCombination R (e ∘ z)) = idx (linearCombination R z) := by
  change idx (linearCombination R (e.toLinearMap ∘ z)) = _
  rw [lc_post z e.toLinearMap, idx_post]

end lc

namespace Cok

variable (f : A →ₗ[R] B) (g : C →ₗ[R] D) (h : E →ₗ[R] F)

/-- Functoriality in commuting squares. -/
def map (i : A →ₗ[R] C) (j : B →ₗ[R] D) (sq : ∀ a, j (f a) = g (i a)) :
    Cok f →ₗ[R] Cok g :=
  lift f ((mk g).comp j) (fun a => by rw [LinearMap.comp_apply, sq, zero])

theorem map_mk (i : A →ₗ[R] C) (j : B →ₗ[R] D) (sq : ∀ a, j (f a) = g (i a)) (x : B) :
    map f g i j sq (mk f x) = mk g (j x) := rfl

theorem map_surj (i : A →ₗ[R] C) (j : B →ₗ[R] D) (sq : ∀ a, j (f a) = g (i a))
    (hj : Surjective j) :
    Surjective (map f g i j sq) := by
  rintro x
  obtain ⟨d,rfl⟩ := onto g x
  obtain ⟨b,rfl⟩ := hj d
  exact ⟨mk f b,rfl⟩

end Cok

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length
