module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.TubeBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.TubeSpan
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzProject

-- internal

/-!
# Null frame for a ray tube (ERibbon)

Order (u, X₁, X₂, t) in tube coordinates. `frame` uses two sets of
rescaled data: the pullback metric in d and parabolic units (`H`),
and embedding columns normalized transversely (`V`). They stay
bounded even at tiny d in the application. A small quadratic root
computed from H gives an exactly null direction near ∂t; use it in
a frame construction with seeds from V, producing a well-behaved
null frame in ambient coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ScaleGeom

set_option autoImplicit false
public section
noncomputable section

/-- Scale weights for the transverse columns. -/
@[expose] def columnWeight (s : Span) (x : X 4) : X 4 :=
  ixt 1 (fun i => s.d (x 3) ^ s.α i) 1

/-- Ambient metric evaluated at the image point. -/
@[expose] def G (B : Ambient) (emb : X 4 → X 4) (x : X 4) : Mat 4 := B.metric (emb x)

/-- Rescaled embedding columns, organized as columns. -/
@[expose] def V (s : Span) (emb : X 4 → X 4) (x : X 4) : Mat 4 :=
  fun i j => jac emb x i j / columnWeight s x j

/-- Rescaled pulled-back metric: H = q·g·q / d with parabolic weights q. -/
@[expose] def H (s : Span) (B : Ambient) (emb : X 4 → X 4) (x : X 4) : Mat 4 :=
  let q := ixt 1 (s.ti (x 3)) 1
  let g := (G B emb x).pull (jac emb x)
  fun i j => q i * q j / s.d (x 3) * g i j

/-- Small null root for ∂t + h ∂u. We apply with bounded H, H(t,t) small,
H(u,t) nondegenerate. -/
@[expose] def slope (H : Mat 4) : ℝ :=
  -(H 3 3 / H 3 0) / (1 + Real.sqrt (1 - H 3 3 * H 0 0 / H 3 0 ^ 2))

/-- Unadjusted Geo convention (+1 cross); see axFrame. -/
def geoBasis (G : Mat 4) (n u v : X 4) : Mat 4 := /-impl-/
  buildNull (G, n, Mat.tp ![u, v], G.mv n)

/-- Build frame with columns e,A,B,n and cross term −1, adapting
the null frame construction of Geo.Lorentz.Project. There the seeds
are the ray, a transverse block and a last column which we take to be
G.mv n (pairs nontrivially with n by symmetry and AxOK.ray). -/
@[expose] def axFrame (G : Mat 4) (n u v : X 4) : Mat 4 :=
  let F := geoBasis G n u v
  Mat.tp ![-F.tp 3, F.tp 1, F.tp 2, n]

/-- Full null frame recipe at a tube point (under the geometric hypotheses). -/
@[expose] def frame (s : Span) (B : Ambient) (emb : X 4 → X 4) (x : X 4) : Mat 4 :=
  let v := (V s emb x).tp
  axFrame (G B emb x) (v 3 + slope (H s B emb x) • v 0) (v 1) (v 2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ScaleGeom
