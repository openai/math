module

public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.End

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lens.Burst

/-!
# Functoriality of Lens
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lens

open DC

variable {R M N P : Type} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

lemma tap_ext {C : DC R} {f g : T R M ⟶d C}
    (h : ∀ (n) (i : Dot n) x, f.f (tap R M i x) = g.f (tap R M i x)) : f = g := by
  ext x; obtain ⟨n,x,rfl⟩ := burst_exists x
  rw [burst_taps]; simp [h]

/-- Functoriality on coefficient maps. -/
def map (f : M →ₗ[R] N) : T R M ⟶d T R N :=
  desc (fun n => (flash R N n).comp (coeff f n)) (by
    intro n x; rw [Hom.comp_f, LinearMap.comp_apply, coeff_step, flash_step]; rfl)

@[simp] lemma map_burst (f : M →ₗ[R] N) (n) (x) :
    (map f).f (burst R M n x) = burst R N n (fun i => f (x i)) := by
  rw [map, desc_burst]; rfl

@[simp] lemma map_tap (f : M →ₗ[R] N) {n} (i : Dot n) (x) :
    (map f).f (tap R M i x) = tap R N i (f x) := by
  rw [←burst_single,map_burst,←burst_single]
  congr 1; funext j; by_cases h : j = i <;> simp [h]

@[simp] lemma map_eta (f : M →ₗ[R] N) (x) :
    (map f).f (eta R M x) = eta R N (f x) := map_tap ..

lemma map_inj {f : M →ₗ[R] N} (hi : Function.Injective f) :
    Function.Injective (map f).f := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨n,x,rfl⟩ := burst_exists x
  rw [LinearMap.mem_ker,map_burst,←map_zero (burst R N n)] at hx
  have : x = 0 := funext fun i => hi (by rw [Pi.zero_apply,map_zero]; exact congrFun (burst_inj _ _ _ hx) i)
  simp [this]

lemma map_surj {f : M →ₗ[R] N} (hi : Function.Surjective f) :
    Function.Surjective (map f).f := by
  intro y; obtain ⟨n,y,rfl⟩ := burst_exists y
  choose x hx using fun i => hi (y i)
  exact ⟨burst R M n x, by simp [hx]⟩

@[simp] lemma map_id : map (.id : M →ₗ[R] M) = (T R M).id := tap_ext (by simp)

lemma map_comp (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    map (g.comp f) = (map g).comp (map f) := tap_ext (by simp)

@[simp] lemma map_zero_hom : map (0 : M →ₗ[R] N) = 0 := tap_ext (by simp)

@[simp] lemma map_add_hom (f g : M →ₗ[R] N) : map (f+g) = map f + map g :=
  tap_ext (by simp)

def mapAdd : (M →ₗ[R] N) →+ (T R M ⟶d T R N) where
  toFun := map
  map_zero' := map_zero_hom
  map_add' := map_add_hom

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lens
