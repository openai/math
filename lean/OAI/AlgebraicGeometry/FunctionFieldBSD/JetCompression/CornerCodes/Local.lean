module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Codes
public import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# The geometric code at one corner

Mod out a module by t ^ B, viewing the result as a vector space with two
distinguished actions.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier

open Coding Function
open scoped Pointwise

variable {k R : Type} [Field k] [CommRing R]

/-- The linear-algebra relevant data at a site. -/
structure Spot (k R : Type) [Field k] [CommRing R] where
  α : k →+* R
  x : R
  t : R

namespace Spot

variable (s : Spot k R) (B : ℕ) (M : Type) [AddCommGroup M] [Module R M]

abbrev modK : Module k M := Module.compHom M s.α

def corner : Corner k where
  J := QuotSMulTop (s.t ^ B) M
  mod := s.modK _
  x := letI := s.modK (QuotSMulTop (s.t ^ B) M)
       { toFun := (s.x • ·)
         map_add' := smul_add _
         map_smul' := fun a m => smul_comm s.x (s.α a) m }
  t := letI := s.modK (QuotSMulTop (s.t ^ B) M)
       { toFun := (s.t • ·)
         map_add' := smul_add _
         map_smul' := fun a m => smul_comm s.t (s.α a) m }

def proj : letI := s.modK M; M →ₗ[k] (s.corner B M).J :=
  letI := s.modK M
  let f := (s.t ^ B • (⊤ : Submodule R M)).mkQ
  { toFun := f
    map_add' := f.map_add
    map_smul' := fun a => f.map_smul (s.α a) }

theorem surj_proj : Surjective (s.proj B M) :=
  Submodule.mkQ_surjective (s.t ^ B • (⊤ : Submodule R M))

theorem proj_zero (v : M) :
    s.proj B M v = 0 ↔ ∃ w, s.t ^ B • w = v := by
  refine (Submodule.Quotient.mk_eq_zero (s.t ^ B • (⊤ : Submodule R M)) (x := v)).trans ?_
  exact ⟨fun ⟨w, _, e⟩ => ⟨w,e⟩, fun ⟨w,e⟩ => ⟨w,trivial,e⟩⟩

theorem x_proj (v : M) :
    (s.corner B M).x (s.proj B M v) = s.proj B M (s.x • v) := rfl

theorem t_proj (v : M) :
    (s.corner B M).t (s.proj B M v) = s.proj B M (s.t • v) := rfl

theorem x_pow_proj (a : ℕ) (v : M) :
    ((s.corner B M).x ^ a) (s.proj B M v) = s.proj B M (s.x ^ a • v) := by
  induction a with
  | zero => rw [pow_zero, pow_zero, one_smul]; rfl
  | succ a ih => rw [pow_succ', Module.End.mul_apply, ih, x_proj, ← mul_smul, ← pow_succ']

theorem t_pow_proj (b : ℕ) (v : M) :
    ((s.corner B M).t ^ b) (s.proj B M v) = s.proj B M (s.t ^ b • v) := by
  induction b with
  | zero => rw [pow_zero, pow_zero, one_smul]; rfl
  | succ b ih => rw [pow_succ', Module.End.mul_apply, ih, t_proj, ← mul_smul, ← pow_succ']

theorem mon_proj (a b : ℕ) (v : M) :
    (s.corner B M).mon a b (s.proj B M v) =
      s.proj B M ((s.x ^ a * s.t ^ b) • v) := by
  rw [Corner.mon, Module.End.mul_apply, t_pow_proj, x_pow_proj, mul_smul]

theorem laws {m : ℕ} (hx : s.x ^ m = 0) : (s.corner B M).Laws m B := by
  let := s.modK M
  constructor
  · apply LinearMap.ext; intro v
    obtain ⟨v,rfl⟩ := s.surj_proj B M v
    rw [Module.End.mul_apply, Module.End.mul_apply, t_proj, x_proj, x_proj, t_proj, smul_comm]
  · apply LinearMap.ext; intro v
    obtain ⟨v,rfl⟩ := s.surj_proj B M v
    rw [x_pow_proj, hx, zero_smul, map_zero, LinearMap.zero_apply]
  · apply LinearMap.ext; intro v
    obtain ⟨v,rfl⟩ := s.surj_proj B M v
    rw [t_pow_proj, LinearMap.zero_apply]
    exact (s.proj_zero ..).mpr ⟨v,rfl⟩

/-! ### Maps between corners -/

variable {M}

section Change

variable {S N : Type} [CommRing S] [AddCommGroup N] [Module S N]

structure Compatible (u : Spot k S) (σ : R →+* S) : Prop where
  scalar : ∀ a, σ (s.α a) = u.α a
  x : σ s.x = u.x
  t : σ s.t = u.t

theorem compatible_id : s.Compatible s (RingHom.id R) :=
  ⟨fun _ => rfl, rfl, rfl⟩

variable {s} {u : Spot k S} {σ : R →+* S}
  (h : s.Compatible u σ) (f : M →ₛₗ[σ] N)

include h in
def qmap : QuotSMulTop (s.t ^ B) M →ₛₗ[σ] QuotSMulTop (u.t ^ B) N :=
  Submodule.mapQ _ _ f (by
    rintro v ⟨w, _, rfl⟩
    refine ⟨f w, trivial, ?_⟩
    change u.t ^ B • f w = f (s.t ^ B • w)
    rw [f.map_smulₛₗ, map_pow, h.t])

def baseMap : (s.corner B M).Hom (u.corner B N) where
  f := {
    (qmap B h f).toAddMonoidHom with
    map_smul' := fun a v => by
      change qmap B h f (s.α a • _) = u.α a • qmap B h f v
      exact ((qmap B h f).map_smulₛₗ (s.α a) v).trans (by rw [h.scalar])
  }
  x v := by
    exact ((qmap B h f).map_smulₛₗ s.x v).trans (by rw [h.x]; rfl)
  t v := by
    exact ((qmap B h f).map_smulₛₗ s.t v).trans (by rw [h.t]; rfl)

theorem baseMap_proj (v : M) :
    (baseMap B h f).f (s.proj B M v) = u.proj B N (f v) := rfl

theorem baseMap_bijective (hf : Bijective f) : Bijective (baseMap B h f).f := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro v
    obtain ⟨v,rfl⟩ := s.surj_proj B M v
    rw [baseMap_proj, proj_zero, proj_zero]
    rintro ⟨w,e⟩
    obtain ⟨w,rfl⟩ := hf.2 w
    exact ⟨w, hf.1 (by rw [f.map_smulₛₗ, map_pow, h.t, e])⟩
  · intro w
    obtain ⟨w,rfl⟩ := u.surj_proj B N w
    obtain ⟨w,rfl⟩ := hf.2 w
    exact ⟨_, baseMap_proj B h f w⟩

end Change

section

variable {N T : Type} [AddCommGroup N] [Module R N] [AddCommGroup T] [Module R T]

abbrev map (f : M →ₗ[R] N) := baseMap B s.compatible_id f

theorem map_proj (f : M →ₗ[R] N) (v : M) :
    (s.map B f).f (s.proj B M v) = s.proj B N (f v) := rfl

theorem short (f : M →ₗ[R] N) (g : N →ₗ[R] T)
    (hf : Injective f) (hg : Surjective g) (he : Exact f g)
    (hr : IsSMulRegular T s.t) :
    Code.Short (s.map B f).f (s.map B g).f := by
  have hfg : Exact (s.map B f).f (s.map B g).f :=
    QuotSMulTop.map_exact (s.t ^ B) he hg
  refine ⟨?_, QuotSMulTop.map_surjective (s.t ^ B) hg, hfg.linearMap_ker_eq⟩
  change Injective (QuotSMulTop.map (s.t ^ B) f)
  have h := QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last
    ((LinearMap.exact_zero_iff_injective M f).mpr hf) he (hr.pow B)
  rwa [map_zero, LinearMap.exact_zero_iff_injective] at h

end
end Spot
end OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier
