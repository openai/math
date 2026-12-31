module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Composite

/-! # Constant model API -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace TanShift

variable {E : Point} (T : TanShift E)

theorem le_size (E : Point) : Cardinal.mk E.M ≤ size E := by
  refine Cardinal.mk_le_of_injective (f := fun m : E.M => ({{{((0:ℚ),m)}}} : Set (Set (Set _)))) ?_
  intro x y
  simp

section

variable {X : Type} [MulAction E.M X] [Nonempty X]

theorem stone_copy (h : E.Stone X) : T.target.Stone (T.copy X) :=
  T.stone _ (Eventually.of_forall fun _ => (Composite.stone_small h).trans (le_size _))

theorem mem_cset {x : T.copy X} {s : Set X} :
    x ∈ T.cset s ↔ ∀ᶠ σ in T.env, T.rep x σ ∈ s := Iff.rfl

theorem cset_univ : T.cset (univ : Set X) = univ := T.set_univ

theorem cset_mono {s t : Set X} (h : s ⊆ t) : T.cset s ⊆ T.cset t :=
  T.set_mono (Eventually.of_forall fun _ => h)

end

variable {X : Type} [AddCommGroup X] [Module E.R X]
variable {Y : Type} [AddCommGroup Y] [Module E.R Y]
variable {Z : Type} [AddCommGroup Z] [Module E.R Z]

theorem rep_extend (f : X →ₗ[E.R] Y) (x : T.copy X) :
    ∀ᶠ σ in T.env, T.rep (T.extend f x) σ = f (T.rep x σ) :=
  T.rep_lin _ x

theorem extend_eq_iff (f : X →ₗ[E.R] Y) (x : T.copy X) (y : T.copy Y) :
    T.extend f x = y ↔ ∀ᶠ σ in T.env, f (T.rep x σ) = T.rep y σ := by
  constructor
  · rintro rfl
    exact (T.rep_extend f x).mono fun _ => Eq.symm
  · intro h
    exact T.ext (((T.rep_extend f x).and h).mono fun _ h => h.1.trans h.2)

theorem extend_comp_apply (f : Y →ₗ[E.R] Z) (g : X →ₗ[E.R] Y) (x : T.copy X) :
    T.extend (f.comp g) x = T.extend f (T.extend g x) := by
  rw [extend_eq_iff]
  filter_upwards [T.rep_extend g x,T.rep_extend f (T.extend g x)] with _ a b
  rw [b,a]; rfl

theorem extend_injective {f : X →ₗ[E.R] Y} (h : Function.Injective f) :
    Function.Injective (T.extend f) :=
  T.injective_map (Point.Transfer.linearStable _) (Eventually.of_forall fun _ => h)

theorem extend_surjective {f : X →ₗ[E.R] Y} (h : Function.Surjective f) :
    Function.Surjective (T.extend f) :=
  T.surjective_map (Point.Transfer.linearStable _) (Eventually.of_forall fun _ => h)

theorem cset_preimage (f : X →ₗ[E.R] Y) (s : Set Y) :
    T.cset (f ⁻¹' s) = T.extend f ⁻¹' T.cset s :=
  T.set_preimage (Point.Transfer.linearStable _) _

theorem cset_image (f : X →ₗ[E.R] Y) {s : Set X} (h : E.Stable s) :
    T.cset (f '' s) = T.extend f '' T.cset s :=
  T.set_image (Point.Transfer.linearStable _) (Eventually.of_forall fun _ => h)

end TanShift
end OAI.NumberTheory.Langlands.BlochKato.TP
