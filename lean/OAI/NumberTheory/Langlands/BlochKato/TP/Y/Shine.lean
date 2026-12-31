module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Nick
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Ghost

/-!
# Film witnessing seam marks
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad Light
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {E : Point}
variable {G : Type} [AddCommGroup G] [Module E.R G]

structure Reflector (x y : ℕ) (p : Film K E G (Cost (Pole K))) : Prop where
  x_eq (a) : p.x a = poi x a
  y_eq (a) : p.y a = poi y a

variable (χ : Rates K)
variable (A : Chart (Pole K)) (w : Widths)
variable (x y : ℕ)
variable (W : Cost (Pole K) → Submodule E.R G)
variable (S : Profile K → Mark (Cost (Pole K)) (Submodule E.R G))
variable (p : Film K E G (Cost (Pole K)))

structure Shine : Prop extends Reflector x y p where
  lit : p.Lit χ
  u (d) : p.u d = A.wide w (.inl x) d
  v (d) : p.v d = A.wide w (.inl y) d
  width : A.width = Pole.width
  plain : p.w = W
  z {F} : Gentle F → ∀ d (t : ℝ≥0), S F d t = p.z (t • F) d
  valid {F} : Gentle F → Mark.Valid W (S F)

namespace Shine

variable {χ A w x y W S p} (h : Shine χ A w x y W S p)

include h

lemma seam {F : Profile K} (g : Gentle F) (d) : S F d 1 = p.z F d := by
  simpa using h.z g d 1

lemma z_anti {F F' : Profile K} (g : Gentle F) (g' : Gentle F') (le : F ≤ F') (d) :
    p.z F' d ≤ p.z F d := by
  obtain ⟨hw, hr⟩ := (h.lit.read g' d _).mp le_rfl
  exact (h.lit.read g d _).mpr ⟨hw, fun a b r => hr a b (r.mono le)⟩

lemma reach {F F' : Profile K} (g : Gentle F) (g' : Gentle F')
    (t : ℝ≥0) (le : F ≤ t • F') (D) :
    (S F').far D t ≤ (S F).far D 1 := by
  apply widen.mono
  intro d
  rw [h.z g', h.seam g]
  exact h.z_anti g (g'.smul t) le d

end Shine

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
