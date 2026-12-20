module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Spec

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace BFlag

variable {X Y : Scheme.{0}} {F : BFlag X} {G : BFlag Y} {u : X ⟶ Y}

/-- Map on thickenings of D for a map respecting flag data. -/
def mapD (h : G.pull u = F) (m : ℕ) : F.D m ⟶ G.D m :=
  u.cutMap (by rw [← h, map_pow]; intro; exact dvd_refl _)

@[reassoc (attr := simp)]
theorem mapD_ι (h : G.pull u = F) (m : ℕ) :
    mapD h m ≫ G.ι m = F.ι m ≫ u :=
  u.cutMap_ι _

end BFlag
end OAI.AlgebraicGeometry.FunctionFieldBSD
