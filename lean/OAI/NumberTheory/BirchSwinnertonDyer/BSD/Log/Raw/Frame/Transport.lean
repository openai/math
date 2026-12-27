module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.Realize
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Exactness of frame transport
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.Frame

open CategoryTheory Limits

variable {R : Type*} [Ring R]
variable {C : Type*} [Category* C]
section
variable [Preadditive C]
variable {W W' W'' : C}
   {ρ : R →+* End W} {ρ' : R →+* End W'} {ρ'' : R →+* End W''}
   {X : Raw R} (S : Frame ρ X) (T : Frame ρ' X) (U : Frame ρ'' X)
   {u : W ⟶ W'} {v : W' ⟶ W''}

def transportHom : (W ⟶ W') →+ (S.obj ⟶ T.obj) where
  toFun := S.transport T
  map_zero' := by simp [transport]
  map_add' := by intros; simp [transport, Finset.sum_add_distrib]

lemma transport_zero : S.transport T 0 = 0 := map_zero (transportHom S T)

lemma transport_nsmul (m : ℕ) (u) : S.transport T (m • u) = m • (S.transport T u) :=
  map_nsmul (transportHom S T) _ _

lemma transport_mono (h : Compatible ρ ρ' X u) [Mono u] : Mono (S.transport T u) := by
  constructor
  intro _ f g fg
  apply S.proj_ext
  intro i
  rw [← cancel_mono u, Category.assoc, Category.assoc, ← transport_proj S T u h,
    ← Category.assoc, ← Category.assoc, fg]

lemma transport_epi (h : Compatible ρ ρ' X u) [Epi u] : Epi (S.transport T u) := by
  constructor
  intro _ f g fg
  apply T.incl_ext
  intro i
  rw [← cancel_epi u, ← incl_transport_assoc S T u h, ← incl_transport_assoc S T u h, fg]

lemma transport_comp_zero (hv : Compatible ρ' ρ'' X v) (w : u ≫ v = 0) :
    S.transport T u ≫ T.transport U v = 0 := by
  rw [← transport_comp _ _ _ _ _ hv, w, transport_zero]

end

variable [Abelian C] {W W' W'' : C}
   {ρ : R →+* End W} {ρ' : R →+* End W'} {ρ'' : R →+* End W''}
   {X : Raw R} (S : Frame ρ X) (T : Frame ρ' X) (U : Frame ρ'' X)
   {u : W ⟶ W'} {v : W' ⟶ W''}

lemma transport_exact (hu : Compatible ρ ρ' X u) (hv : Compatible ρ' ρ'' X v)
    {w : u ≫ v = 0} (hex : (ShortComplex.mk _ _ w).Exact) :
    (ShortComplex.mk _ _ (transport_comp_zero S T U hv w)).Exact := by
  rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
  dsimp
  rw [T.comp_eq_sum]
  apply Finset.sum_eq_zero
  intro i _
  apply hex.comp_eq_zero
  · dsimp
    rw [Category.assoc, ← transport_proj T U _ hv, kernel.condition_assoc, zero_comp]
  · dsimp
    rw [← incl_transport_assoc S T _ hu, cokernel.condition, comp_zero]

lemma transport_shortExact (hu : Compatible ρ ρ' X u) (hv : Compatible ρ' ρ'' X v)
    {w : u ≫ v = 0} (hex : (ShortComplex.mk _ _ w).ShortExact) :
    (ShortComplex.mk _ _ (transport_comp_zero S T U hv w)).ShortExact :=
  have : Mono u := hex.mono_f
  have : Epi v := hex.epi_g
  { exact := transport_exact S T U hu hv hex.exact
    mono_f := transport_mono S T hu
    epi_g := transport_epi T U hv }

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.Frame
