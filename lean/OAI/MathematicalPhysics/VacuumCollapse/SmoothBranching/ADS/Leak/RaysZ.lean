module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyBase

/-!
# Generators on the marked cones

See ADS, `ysetup`, “Filters adapted to the reflected cone”. The marked events
(including mirror images) are at times in πℤ, positions ±1 on the sphere;
the cone sheets are aligned to the empty ones.

Here we take *global* generators. Three are boosts (mixing the sine time-axis with
space), three are rotations; these are AdS Killing. Include also a dilation times
the wall defining function. All are mirror invariant, tangent to the wall and marked
sheets, and vanish at the marks. The boost symbols already generate the radial ideal
on the characteristic, with independent normals everywhere on the radial set.
Rotations guarantee bracket closure and supply angular regularity even near the wall;
the last field ensures full rank off the cones near the polar axis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Distance to marks up to fixed comparison factors. -/
def width (p : ESU) : ℝ := |Real.sin p.1| + ‖S3.xyz p.2‖

abbrev ZIdx := (Fin 3 ⊕ Fin 3) ⊕ Unit

namespace ZIdx

abbrev boost (i : Fin 3) : ZIdx := .inl (.inl i)
abbrev rot (i : Fin 3) : ZIdx := .inl (.inr i)
abbrev dil : ZIdx := .inr ()

end ZIdx

/-- Cylinder-frame components of the round spherical gradient of coordinate `j`. -/
def zGrad (j : Fin 4) (p : ESU) : V 3 :=
  fun a => S3.basisAt p.2 (Pi.single a 1) j

/-- Generators in the cylinder frame. -/
def Z (l : ZIdx) (p : ESU) : V 4 :=
  let x := S3.xyz p.2
  let z := S3.z p.2
  match l with
  | .inl (.inl i) =>
    vecT (Real.cos p.1 * x i) (Real.sin p.1 • zGrad i.castSucc p)
  | .inl (.inr i) =>
    let j := i + 1; let k := i + 2
    vecT 0 (x j • zGrad k.castSucc p - x k • zGrad j.castSucc p)
  | .inr _ => z • vecT (Real.sin p.1 * z) (-Real.cos p.1 • zGrad 3 p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak
