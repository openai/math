module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Fiber

/-!
# Specialization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.Fabric

variable {A M V W : Type} [CommRing A] [AddCommGroup M] [Module A M]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {w : A →+* ℂ}

structure Special (t : M →ₛₗ[w] V) : Prop where
  span (G : Submodule ℂ V) : (∀ m, t m ∈ G) → G = ⊤
  lift {W : Type} [AddCommGroup W] [Module ℂ W] (p : M →ₛₗ[w] W) :
    ∃ g : V →ₗ[ℂ] W, ∀ m, g (t m) = p m

theorem Special.ext {t : M →ₛₗ[w] V} (k : Special t)
    {f g : V →ₗ[ℂ] W} (h : ∀ m, f (t m) = g (t m)) : f = g :=
  have a := k.span (LinearMap.eqLocus f g) h
  LinearMap.ext fun x => show x ∈ LinearMap.eqLocus f g by rw [a]; trivial

variable {X : QP ℚ} {F : Fabric X} {c : X.space.AffChart} {x : X.space.All}

theorem Ribbon.special (h : F.Ribbon) (hx : x ∈ c.region) :
    Special (Sect.eval (F := F) hx) :=
  ⟨h.sect_span hx,h.lift hx⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric
