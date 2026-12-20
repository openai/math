module
public import OAI.NumberTheory.BSD.AG.Rel.Forms
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.AuxGeom

open AG
open scoped AuxFast
local notation "k" => Kalg
local notation "𝕜" => LR.of k

variable {X Y : Shape}

namespace Map

/-- The cut map for a primitive direction through t. -/
@[implicit_reducible] def cut (t : surf.K) (p : Fin 2 → ℤ) : Map surf M :=
  (row ![-p 1, p 0]).comp (Map.id - .const t)

end Map

class SurfaceRR : Prop where
  /-- Division by a primitive-direction divisor. -/
  divide' {L : Line surf.sp} {p : Fin 2 → ℤ} (hp : IsCoprime (p 0) (p 1))
    (t : surf.K) {f} (hf : f ∈ Γ' L) (hz : ∀ x, f (Map.col t p x) = 0) :
    ∃ g ∈ Γ' (L - θ (Map.cut t p)), f = (fun y => zeta (Map.cut t p y)) * g
  /-- Restriction surjectivity. -/
  extend' {L : Line surf.sp} {p : Fin 2 → ℤ} (hp : IsCoprime (p 0) (p 1))
    {t : surf.K} {A} (h : Form' (L - θ (Map.cut t p)) A) (hA : A.PosDef)
    {f} (hf : f ∈ Γ' (L.pull (Map.col t p).hom)) :
    ∃ g ∈ Γ' L, ∀ x, g (Map.col t p x) = f x
  /-- Dimension formula. -/
  finrank' {L : Line surf.sp} {A} (h : Form' L A) (hA : A.PosDef) :
    (Module.finrank k (Γ' L) : ℤ) = A.det

namespace SurfaceRR

variable [SurfaceRR] {L : Line surf.sp} {p : Fin 2 → ℤ}

theorem extend (hp : IsCoprime (p 0) (p 1))
    (t : Fin 2 → Tors) {A} (h : Form' (L - θ (Map.cut (surf.pt t) p)) A) (hA : A.PosDef)
    {f} (hf : f ∈ Γ (L.pull (Map.col (surf.pt t) p).hom)) :
    ∃ g ∈ Γ L, ∀ x : Tors, g (fun i => t i + p i • x) = f x := by
  rw [mem_Γ_iff] at hf; obtain ⟨f,hf,rfl⟩ := hf
  obtain ⟨g,hg,e⟩ := extend' hp h hA hf
  refine ⟨_, Γ.restrict hg, fun x => ?_⟩
  exact (congrArg g (Map.Acts.col t p x).symm).trans (e _)

variable [Basic]

theorem finrank {A} (h : Form' L A) (hA : A.PosDef) :
    (Module.finrank k (Γ L) : ℤ) = A.det := by
  rw [← (restrictΓ L).finrank_eq]
  exact finrank' h hA

theorem divide (hp : IsCoprime (p 0) (p 1))
    (t : Fin 2 → Tors) {f} (hf : f ∈ Γ L) (hz : ∀ x : Tors, f (fun i => t i + p i • x) = 0) :
    ∃ g ∈ Γ (L - θ (Map.cut (surf.pt t) p)),
      f = (fun y => zeta (Map.cut (surf.pt t) p (surf.pt y))) * g := by
  rw [mem_Γ_iff] at hf; obtain ⟨f,hf,rfl⟩ := hf
  have hzero : (fun x => f (Map.col (surf.pt t) p x)) = 0 := by
    refine Γ'_ext (Γ'.pull hf _) (Submodule.zero_mem _) fun x => ?_
    exact (congrArg f (Map.Acts.col t p x)).trans (hz x)
  obtain ⟨g,hg,rfl⟩ := divide' hp (surf.pt t) hf (congrFun hzero)
  exact ⟨_, Γ.restrict hg, rfl⟩

end SurfaceRR
end OAI.NumberTheory.BSD.C11.AuxGeom
