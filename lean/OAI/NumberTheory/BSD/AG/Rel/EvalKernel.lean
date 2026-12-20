module
public import OAI.NumberTheory.BSD.AG.Rel.EvalBox
public import OAI.NumberTheory.BSD.AG.Rel.Relative
import OAI.NumberTheory.BSD.AG.VB.Detect

/-!
# Kernel construction of relative evaluations

The inputs are a short exact sequence of bundles on Y×X, and:

* constant dimension of vertical sections of the first term
* a relative evaluation already known for the middle term
* uniform detection for the last term.

Then we get a relative evaluation for the first term — under a
constant-rank kernel hypothesis on Y.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.AuxGeom

open AG
open scoped AuxFast
local notation "k" => Kalg
local notation "𝕜" => LR.of k

variable {X Y : Shape}


namespace Direct

open Function


/-- Bundle kernels for constant-nullity maps. -/
def Kernels (Y : Shape) : Prop :=
  ∀ {E F : VB Y.sp} (f : E ⟶ᵥ F) (d : ℤ),
    (∀ y, (Module.finrank k (LinearMap.ker (fib f y)) : ℤ) = d) →
    ∃ (B : VB Y.sp) (i : B ⟶ᵥ E),
      i.Inj ∧ ∀ y, Exact (fib i y) (fib f y)

variable [Basic] [Good X]

variable {E : VB Y.sp} {V W U : VB (Y ×ₛ X).sp}

/-- Finite tests for vanishing of vertical sections, bundled as
a map detecting zeros. -/
theorem Uniform.tests (h : Uniform U) (φ : E.pull Map.fst.hom ⟶ᵥ U) :
    ∃ (F : VB Y.sp) (t : E ⟶ᵥ F), ∀ y v, fib t y v = 0 ↔ spec φ y v = 0 := by
  classical
  obtain ⟨A,hA⟩ := h
  refine ⟨_,VB.Hom.pi (fun a : A => atX φ (X.pt a)),fun y v => ?_⟩
  have he (a) : fib (atX φ a) y v = ev a (spec φ y v) := by rw [fib_atX, ev_spec]
  constructor
  · intro hz
    refine hA y _ fun a ha => ?_
    rw [← he]
    exact funext fun i => congrFun hz ⟨⟨a,ha⟩,i⟩
  · intro hz
    funext ai
    change fib (atX φ _) y v _ = 0
    rw [he,hz,map_zero]; rfl

theorem spec_post (φ : E.pull Map.fst.hom ⟶ᵥ W) (g : W ⟶ᵥ U) (y : Y.K) (v : Fib E) :
    spec (g.comp φ) y v = (g.pull (vert y).hom).Γ (spec φ y v) :=
  ev_ext fun x => by rw [ev_spec,fib_comp_apply,ev_Γ,ev_spec,fib_pull_apply,vert_apply]

theorem spec_pre (φ : E.pull Map.fst.hom ⟶ᵥ W) {B : VB Y.sp}
    (i : B ⟶ᵥ E) (y : Y.K) (b : Fib B) :
    spec (φ.comp (i.pull Map.fst.hom)) y b = spec φ y (fib i y b) :=
  ev_ext fun x => by rw [ev_spec,ev_spec,fib_comp_apply,fib_pull_apply]; rfl

variable {φ : E.pull Map.fst.hom ⟶ᵥ W} {f : V ⟶ᵥ W} {g : W ⟶ᵥ U}

/-- The condition on Fib E to belong, under `spec φ`, to the
image of vertical sections of V is a bundle kernel condition. -/
theorem Uniform.rel (h : Uniform U) (hes : VB.SES f g) (φ : E.pull Map.fst.hom ⟶ᵥ W) :
    ∃ (F : VB Y.sp) (t : E ⟶ᵥ F), ∀ y v, fib t y v = 0 ↔
      ∃ s, (f.pull (vert y).hom).Γ s = spec φ y v := by
  obtain ⟨F,t,ht⟩ := h.tests (g.comp φ)
  refine ⟨F,t,fun y v => ?_⟩
  rw [ht,spec_post]
  exact (hes.pull _).Γ_exact _

/-- Subbundle of a complete evaluation representing exactly
the vertical sections of V. -/
theorem Complete.sub (h : Complete φ) (hes : VB.SES f g)
    (hu : Uniform U) (hY : Kernels Y)
    (d : ℤ) (hd : ∀ y, (Module.finrank k (Vertical V y) : ℤ) = d) :
    ∃ (B : VB Y.sp) (i : B ⟶ᵥ E),
      i.Inj ∧ ∀ y v, (∃ b, fib i y b = v) ↔ ∃ s, (f.pull (vert y).hom).Γ s = spec φ y v := by
  obtain ⟨F,t,ht⟩ := hu.rel hes φ
  have hd' (y) : (Module.finrank k (LinearMap.ker (fib t y)) : ℤ) = d := by
    let e := LinearEquiv.ofBijective _ (h y)
    let l : Vertical V y →ₗ[k] Fib E :=
      e.symm.toLinearMap.comp ((f.pull (vert y).hom).Γ.restrictScalars k)
    have hl : Injective l := e.symm.injective.comp (hes.inj.pull _).Γ
    have hr : LinearMap.range l = LinearMap.ker (fib t y) := by
      ext v
      rw [LinearMap.mem_range,LinearMap.mem_ker,ht]
      exact exists_congr fun s => e.symm_apply_eq
    rw [← hr, ← (LinearEquiv.ofInjective l hl).finrank_eq, hd y]
  obtain ⟨B,i,hi,h⟩ := hY t d hd'
  exact ⟨B,i,hi,fun y v => (h y v).symm.trans (ht y v)⟩

variable [Good Y] [FibAPI]

/-- Lift an evaluation landing in the subbundle, checked vertically. -/
theorem lift_eval (hf : f.Inj)
    (h : ∀ y v, ∃ s, (f.pull (vert y).hom).Γ s = spec φ y v) :
    ∃ ψ, f.comp ψ = φ := by
  refine FibAPI.lift hf φ ?_
  rintro ⟨y,x⟩ _ ⟨v,rfl⟩
  obtain ⟨s,hs⟩ := h y v
  have e := congrArg (ev x) hs
  rw [ev_spec,ev_Γ,fib_pull_apply,vert_apply] at e
  exact ⟨_,e⟩

theorem OK.kernel (h : OK W) (hes : VB.SES f g)
    (hu : Uniform U) (hY : Kernels Y)
    (d : ℤ) (hd : ∀ y, (Module.finrank k (Vertical V y) : ℤ) = d) :
    OK V := by
  obtain ⟨E,φ,hφ⟩ := h
  obtain ⟨B,i,hi,h⟩ := hφ.sub hes hu hY d hd
  obtain ⟨ψ,hψ⟩ := lift_eval (φ := φ.comp (i.pull Map.fst.hom)) hes.inj (fun y b => by
    rw [spec_pre]
    exact (h _ _).mp ⟨b,rfl⟩)
  refine ⟨B,ψ,fun y => ?_⟩
  have he (b) : (f.pull (vert y).hom).Γ (spec ψ y b) = spec φ y (fib i y b) := by
    rw [← spec_post,hψ,spec_pre]
  constructor
  · intro b b' hb
    have hi' : Injective (fib i y) := hi (Y.point y)
    apply hi'
    apply (hφ y).1
    rw [← he,← he,hb]
  · intro s
    obtain ⟨v,hv⟩ := (hφ y).2 ((f.pull (vert y).hom).Γ s)
    obtain ⟨b,rfl⟩ := (h _ _).mpr ⟨s,hv.symm⟩
    exact ⟨b,(hes.inj.pull _).Γ ((he b).trans hv)⟩

end Direct
end OAI.NumberTheory.BSD.C11.AuxGeom
