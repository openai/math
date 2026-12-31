module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.HarborDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.EscapeDefs
public import OAI.MathematicalPhysics.NewtonianGravity.NCCoord

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two
open Filter NC Triple
open scoped Topology

/-- Limiting binary action at escape speed `w` (assuming negative limiting
binary energy). -/
def binaryAction (s : Split) (m : M) (h w : ℝ) : ℝ :=
  s.k m / √(w ^ 2 - 2 * h)

/-- Reconstruct the limiting speed from binary action. -/
def escapeSpeed (s : Split) (m : M) (h L : ℝ) : ℝ :=
  √((s.k m / L) ^ 2 + 2 * h)

namespace Harbor

variable (H : Harbor)

/-- Terminals, parabolic. -/
structure IsPara : Prop extends H.IsSeam where
  escape : ∀ {d m h j z β}, H.safe d m h (j, z, 0, β) → ∀ dir,
    Escape H.split m h (H.shore d dir m h (j, z, 0, β)) dir 0
      (Geographic.reduced 0 j z)
  uniform : ∀ {d m h j z β}, H.safe d m h (j, z, 0, β) → ∀ dir,
    UniformPara H.split m h
      (map (fun p => H.shore d dir m h (j, p.1, 0, p.2)) (𝓝 (z, β))) dir
  binding : ∀ {d m h u}, H.safe d m h u → u.2.2.1 ≤ 0 → ∀ dir,
    ∃ w r, Escape H.split m h (H.shore d dir m h u) dir w r ∧
      binaryAction H.split m h w = binaryAction H.split m h 0 + u.2.2.1

/-- Arbitrarily late apocenter cuts transverse in the following sense:
at fixed center and binding, varying the phase label varies the outer
radius there with nonzero derivative.

`elapsed` is unsigned. `pt` uses coordinates of the escaping split. -/
structure LateCuts (d : ℕ) (dir : Side) where
  pt : ℕ → Vars (Port d) → Pt d
  elapsed : ℕ → Vars (Port d) → ℝ
  tends : ∀ {m h u}, H.safe d m h u → Tendsto (fun n => elapsed n (m, h, u)) atTop atTop
  apo : ∀ {m h u}, H.safe d m h u → ∀ n, H.split.IsApo m (pt n (m, h, u))
  pass : ∀ {m h u}, H.safe d m h u → ∀ n,
    Pass m h (H.shore d dir m h u) (H.split.ord m (pt n (m, h, u)))
      (dir.time (elapsed n (m, h, u)))
  regular : ∀ {m h u}, H.safe d m h u → ∀ n,
    NCAt (pt n) (m, h, u) ∧ NCAt (elapsed n) (m, h, u) ∧ 0 ≤ elapsed n (m, h, u)
  transverse : ∀ {m h j z L β}, H.safe d m h (j, z, L, β) → ∀ n,
    0 < dir.time (deriv (fun t => ‖(pt n (m, h, j, z, L, t)).1.1‖) β)

/-- Terminals, hyperbolic. Here the last canonical pair consists of
absolute action and its conjugate. -/
structure IsWave : Prop where
  action_pos : ∀ {d m h u}, H.safe d m h u → 0 < u.2.2.1
  speed_pos : ∀ {d m h u}, H.safe d m h u → 0 < escapeSpeed H.split m h u.2.2.1
  escape : ∀ {d m h j z L β}, H.safe d m h (j, z, L, β) → ∀ dir,
    Escape H.split m h (H.shore d dir m h (j, z, L, β)) dir
      (escapeSpeed H.split m h L) (Geographic.reduced 0 j z)
  nc : ∀ {d m h u}, H.safe d m h u → ∀ dir, NCAt (H.entry d dir) (m, h, u)
  family : ∀ {d m h u}, H.safe d m h u → ∀ dir,
    SliceFamilyAt ⊤ (portForm d) (H.entry d dir) (m, h, u)
  late : ∀ d, (d = 2 ∨ d = 3) → ∀ dir, Nonempty (H.LateCuts d dir)

end Harbor

end OAI.MathematicalPhysics.NewtonianGravity.Two
