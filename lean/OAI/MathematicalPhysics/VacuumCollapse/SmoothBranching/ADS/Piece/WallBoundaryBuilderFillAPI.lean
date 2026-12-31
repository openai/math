module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBuilderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerPort

/-!
# Filling a piece to a roof
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Piece

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff

/-- Building a roof from an immersed sheet reaching the wall deadline.

Cf. ADl1 and ADl3. The sheet is in a piece spanning the required bottom annulus
and missing the center at its foot. Data germs are known at the foot of
the piece, with the same marking as the shoe. We return also a map of the
entire piece into the roof's ambient solution. -/
class FillAPI : Prop where
  fill {P : Piece} {r : ℕ} {B σ} {f : Shoe} {d : Data} {sec : V 3 → ℝ}
      {δ : sph 2 → ℝ}
      (low : 30 ≤ r)
      (shoe : f.Valid)
      (ok : P.Ok (r + 20 : ℕ))
      (foot : P.Foot (r + 20 : ℕ) B σ)
      (sub : B ⊆ disk)
      (miss : 0 ∉ B)
      (width : ∀ z ∈ Roof.shell sec, B ∈ 𝓝[disk] z)
      (face : ∀ z ∈ B, P.W.Ω (σ z) = 0 ↔ z ∉ interior disk)
      (mark : ∀ θ : sph 2, P.W.mark (σ θ.val) = f.ring θ)
      (data : ∀ z ∈ interior disk, sec z ≤ rad z → P.W.g.data σ =ᶠ[𝓝 z] d)
      (bounds : ∀ x, sec x ∈ Ioo 0 1)
      (homog : ∀ x, sec (dir x) = sec x)
      (land : Ray.Land P.W P.K (r + 20 : ℕ) (σ ∘ Ray.shell) (fun θ => -sec θ.val) id δ)
      (cd : Cd (sph 2) line r δ) :
     ∃ R : Roof, R.Valid r f sec d ∧ R.deadline = δ ∧
       ∃ g, P.W.Copy R.W r P.K g ∧ MapsTo g P.K R.U

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Piece
