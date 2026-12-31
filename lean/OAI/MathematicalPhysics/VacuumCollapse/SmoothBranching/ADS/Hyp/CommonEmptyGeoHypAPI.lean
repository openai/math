module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoAmbient
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Time

/-!
# Geometry of the ambient model

Identities for the empty metric and its immersion in the ambient space
of signature (2,3), including the constant-curvature computation.
See `Ambient` for conventions.

We also record the (2,4) cone model, useful e.g. for divergence equations.
It packages the same geometry, but compact: the formulas are nonsingular
up to and through the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Hyp

set_option autoImplicit false

@[expose] public section
noncomputable section

open Matrix Cal Cal.Circle Collar Ext.EE.Spot

section
variable {F : Type} [Field F]

/-- Compact spatial projector, as covariant tensor. -/
def h (x : V4 F) : M4 F := g x + Matrix.single 0 0 1

/-- Connection matrix in the right frame for compact metric, evaluated
on a vector given in that frame. -/
def gamma (y : V4 F) : M4 F :=
  Collar.block 0 0 0 (-crossMat (tail y))

variable [Algebra ℚ F] [Spots F F]

def christMat (k : V4 F → M4 F) (x : V4 F) (i : Fin 4) : M4 F :=
  Matrix.of fun a j => christ k x a i j

end

local macro "∀ᴄ " F:ident ppSpace bs:bracketedBinder* ", " t:term : term =>
  `(∀ {$F : Type} [Field $F] [LinearOrder $F] [IsStrictOrderedRing $F] [Algebra ℚ $F]
      [Streets $F] [Spots $F $F] [City $F] [Laws $F $F] [Cal.Circle $F] [CircleLaw $F]
      $bs:bracketedBinder*, $t)

/-- Ambient geometry identities over a field with local calculus and
circle functions. -/
class API : Prop where
  -- Stereographic formulas; v = dz
  factor_pos : ∀ᴄ F (x : V3 F), 0 < factor x
  spatial_sq : ∀ᴄ F (x : V4 F), spatial x ⬝ᵥ spatial x + z x ^ 2 = 1
  D_z : ∀ᴄ F (x : V4 F) (i : Fin 4), D i z x = v x i
  v_sharp : ∀ᴄ F (x : V4 F), (g x)⁻¹ *ᵥ v x = vsharp x
  v_sq : ∀ᴄ F (x : V4 F), v x ⬝ᵥ vsharp x = 1 - z x ^ 2
  v_frame : ∀ᴄ F (x : V4 F), v x ᵥ* frame x = put 0 (-spatial x)
  hess_z : ∀ᴄ F (x : V4 F) (i j : Fin 4),
    dv v x i j - ∑ a, christ g x a i j * v x a = -z x * h x i j

  -- Frame
  axes_t_mul : ∀ᴄ F (x : V4 F), (axes x)ᵀ * axes x = 1
  axes_mul_t : ∀ᴄ F (x : V4 F), axes x * (axes x)ᵀ = 1
  axes_det : ∀ᴄ F (x : V4 F), (axes x).det = 1
  co_frame : ∀ᴄ F (x : V4 F), coframe x * frame x = 1
  frame_co : ∀ᴄ F (x : V4 F), frame x * coframe x = 1
  det_coframe : ∀ᴄ F (x : V4 F), (coframe x).det = factor (tail x) ^ 3
  co_metric : ∀ᴄ F (x : V4 F), (coframe x)ᵀ * η4 * coframe x = g x
  frame_metric : ∀ᴄ F (x : V4 F), (frame x)ᵀ * g x * frame x = η4
  frame_conn : ∀ᴄ F (x : V4 F) (i : Fin 4),
    dm frame x i + christMat g x i * frame x =
      frame x * gamma ((coframe x).col i)
  co_conn : ∀ᴄ F (x : V4 F) (i : Fin 4),
    dm coframe x i + gamma ((coframe x).col i) * coframe x =
      coframe x * christMat g x i

  -- Hyperboloid
  jac_n : ∀ᴄ F (x : V4 F), Jac n x = dn x
  n_dot : ∀ᴄ F (x : V4 F), dot (n x) (n x) = -(z x ^ 2)
  n_dn : ∀ᴄ F (x : V4 F), n x ᵥ* eta ᵥ* dn x = (-z x) • v x
  dn_metric : ∀ᴄ F (x : V4 F),
    (dn x)ᵀ * eta * dn x = g x - vecMulVec (v x) (v x)

  jac_X : ∀ᴄ F {x : V4 F}, z x ≠ 0 → Jac X x = ee x
  X_dot : ∀ᴄ F {x : V4 F}, z x ≠ 0 → dot (X x) (X x) = -1
  X_e : ∀ᴄ F {x : V4 F}, z x ≠ 0 → X x ᵥ* eta ᵥ* e x = 0
  e_metric : ∀ᴄ F {x : V4 F}, z x ≠ 0 → (e x)ᵀ * eta * e x = g x
  ee_metric : ∀ᴄ F {x : V4 F}, z x ≠ 0 → (ee x)ᵀ * eta * ee x = G x
  resolve : ∀ᴄ F {x : V4 F}, z x ≠ 0 →
    (eUp x * (e x)ᵀ - vecMulVec (X x) (X x)) * eta = 1

  gauss : ∀ᴄ F {x : V4 F}, z x ≠ 0 → ∀ i,
    dm ee x i - ee x * christMat G x i = vecMulVec (X x) (G x i)

  m_eq : ∀ᴄ F {x : V4 F}, z x ≠ 0 → X x + e x *ᵥ vsharp x = m x

  gauss_compact : ∀ᴄ F {x : V4 F}, z x ≠ 0 → ∀ i,
    z x • (dm e x i - e x * christMat g x i) =
      vecMulVec (m x) (g x i) - vecMulVec ((e x).col i) (v x)

  -- Cone compact model for tractor computations
  jac_n6 : ∀ᴄ F (x : V4 F), Jac n6 x = e6 x
  n6_null : ∀ᴄ F (x : V4 F), dot6 (n6 x) (n6 x) = 0
  n6_m6 : ∀ᴄ F (x : V4 F), dot6 (n6 x) (m6 x) = 1
  m6_dot : ∀ᴄ F (x : V4 F), dot6 (m6 x) (m6 x) = -1
  n6_e : ∀ᴄ F (x : V4 F), n6 x ᵥ* η6 ᵥ* e6 x = 0
  m6_e : ∀ᴄ F (x : V4 F), m6 x ᵥ* η6 ᵥ* e6 x = 0
  e6_metric : ∀ᴄ F (x : V4 F), (e6 x)ᵀ * η6 * e6 x = g x
  resolve6 : ∀ᴄ F (x : V4 F),
    (e6 x * (g x)⁻¹ * (e6 x)ᵀ + vecMulVec (n6 x) (n6 x) +
      vecMulVec (n6 x) (m6 x) + vecMulVec (m6 x) (n6 x)) * η6 = 1
  gauss6 : ∀ᴄ F (x : V4 F) (i : Fin 4),
    dm e6 x i - e6 x * christMat g x i =
      -vecMulVec (n6 x) (h x i) - vecMulVec (m6 x) (g x i)
  dm6 : ∀ᴄ F (x : V4 F) (i : Fin 4),
    dv m6 x i = if i = 0 then -(e6 x).col i else 0

  -- Radial. vsharp = −position in the spatial disk.
  dn_radial : ∀ᴄ F (x : V4 F), dn x *ᵥ vsharp x = m x - z x • n x
  christ_G_radial : ∀ᴄ F {x : V4 F}, z x ≠ 0 →
    ∃ a : F, (∑ i, vsharp x i • christMat G x i) *ᵥ vsharp x = a • vsharp x
  n_pt : ∀ᴄ F {y : F} (_hy : |y| < 2) {w : V3 F} (_hw : w ⬝ᵥ w = 1) (t : F),
    n (pt y t w) = pair (cos t) (sin t) (((1-y^2/4) / co y) • w)
  dn_pt : ∀ᴄ F {y : F} (_hy : |y| < 2) {w : V3 F} (_hw : w ⬝ᵥ w = 1) (t : F),
    dn (pt y t w) *ᵥ (Collar.frame y w).col 0 =
      (-y / co y ^ 2) • pair 0 0 w

  -- Curvature: dyad order as in EE
  isMetric_g : ∀ᴄ F (x : V4 F), IsMetricAt g x
  isMetric_G : ∀ᴄ F {x : V4 F}, z x ≠ 0 → IsMetricAt G x
  christ_G : ∀ᴄ F {x : V4 F}, z x ≠ 0 → ∀ i,
    christMat G x i = christMat g x i - (z x)⁻¹ •
      (v x i • (1 : M4 F) + vecMulVec (Pi.single i 1) (v x) -
        vecMulVec (vsharp x) (g x i))
  christ_g_time : ∀ᴄ F (x : V4 F) (i j : Fin 4), christ g x 0 i j = 0

  riemann_g : ∀ᴄ F (x : V4 F) (i j k l : Fin 4),
    riemann g x i j k l = h x i k * h x j l - h x i l * h x j k
  ricci_g : ∀ᴄ F (x : V4 F), ricci g x = (2:F) • h x
  riemann_G : ∀ᴄ F {x : V4 F}, z x ≠ 0 → ∀ i j k l,
    riemann G x i j k l = G x i l * G x j k - G x i k * G x j l
  ricci_G : ∀ᴄ F {x : V4 F}, z x ≠ 0 → ricci G x = (-3:F) • G x

  -- Cylinder symmetries
  jac_transform : ∀ᴄ F (τ : F) (R : M3 F) (x : V4 F),
    Jac (transform τ R) x = border R
  rot_orth : ∀ᴄ F {R : M3 F}, Rᵀ * R = 1 → ∀ τ, (rot τ R)ᵀ * eta * rot τ R = eta
  rot6_orth : ∀ᴄ F {R : M3 F}, Rᵀ * R = 1 → ∀ τ, (rot6 τ R)ᵀ * η6 * rot6 τ R = η6
  z_transform : ∀ᴄ F {R : M3 F}, Rᵀ * R = 1 → ∀ τ x,
    z (transform τ R x) = z x
  v_transform : ∀ᴄ F {R : M3 F}, Rᵀ * R = 1 → ∀ τ x,
    v (transform τ R x) = border R *ᵥ v x
  g_transform : ∀ᴄ F {R : M3 F}, Rᵀ * R = 1 → ∀ τ x,
    (border R)ᵀ * g (transform τ R x) * border R = g x
  n_transform : ∀ᴄ F {R : M3 F}, Rᵀ * R = 1 → ∀ τ x,
    n (transform τ R x) = rot τ R *ᵥ n x
  m_transform : ∀ᴄ F {R : M3 F}, Rᵀ * R = 1 → ∀ τ x,
    m (transform τ R x) = rot τ R *ᵥ m x
  X_transform : ∀ᴄ F {R : M3 F}, Rᵀ * R = 1 → ∀ τ x,
    X (transform τ R x) = rot τ R *ᵥ X x
  n6_transform : ∀ᴄ F {R : M3 F}, Rᵀ * R = 1 → ∀ τ x,
    n6 (transform τ R x) = rot6 τ R *ᵥ n6 x
  m6_transform : ∀ᴄ F {R : M3 F}, Rᵀ * R = 1 → ∀ τ x,
    m6 (transform τ R x) = rot6 τ R *ᵥ m6 x
  dn_transform : ∀ᴄ F {R : M3 F}, Rᵀ * R = 1 → ∀ τ x,
    dn (transform τ R x) * border R = rot τ R * dn x
  e_transform : ∀ᴄ F {R : M3 F}, Rᵀ * R = 1 → ∀ τ x,
    e (transform τ R x) * border R = rot τ R * e x
  e6_transform : ∀ᴄ F {R : M3 F}, Rᵀ * R = 1 → ∀ τ x,
    e6 (transform τ R x) * border R = rot6 τ R * e6 x

  frame_transform : ∀ᴄ F (R : M3 F) (τ : F) (x : V4 F),
    frame (transform τ R x) * frameRot R x = border R * frame x
  co_transform : ∀ᴄ F (R : M3 F) (τ : F) (x : V4 F),
    coframe (transform τ R x) * border R = frameRot R x * coframe x

  frameRot_eq : ∀ᴄ F {R : M3 F}, Rᵀ * R = 1 → ∀ τ x,
    frameRot R x = border (axes (transform τ R x) * R * (axes x)ᵀ)
  frameRot_orth : ∀ᴄ F {R : M3 F}, Rᵀ * R = 1 → ∀ x,
    (frameRot R x)ᵀ * frameRot R x = 1
  det_frameRot : ∀ᴄ F {R : M3 F}, Rᵀ * R = 1 → ∀ x, (frameRot R x).det = R.det
  frameRot_rot : ∀ᴄ F {R : M3 F}, Rᵀ * R = 1 → R.det = 1 → ∀ x, frameRot R x = border R
  dm_frameRot : ∀ᴄ F {R : M3 F}, Rᵀ * R = 1 → ∀ x i,
    dm (frameRot R) x i =
      (1 - R.det) • (frameRot R x * gamma ((coframe x).col i))

  -- Smoothness
  nice_transform : ∀ᴄ F (τ : F) (R : M3 F) (x : V4 F), niceV (transform τ R) x
  nice_frameRot : ∀ᴄ F (R : M3 F) (x : V4 F), niceM (frameRot R) x
  nice_axes : ∀ᴄ F (x : V4 F), niceM axes x
  nice_frame : ∀ᴄ F (x : V4 F), niceM frame x
  nice_coframe : ∀ᴄ F (x : V4 F), niceM coframe x
  nice_dn : ∀ᴄ F (x : V4 F), niceM dn x
  nice_e6 : ∀ᴄ F (x : V4 F), niceM e6 x
  nice_v : ∀ᴄ F (x : V4 F), niceV v x
  nice_vsharp : ∀ᴄ F (x : V4 F), niceV vsharp x
  nice_n : ∀ᴄ F (x : V4 F), niceV n x
  nice_m : ∀ᴄ F (x : V4 F), niceV m x
  nice_n6 : ∀ᴄ F (x : V4 F), niceV n6 x
  nice_m6 : ∀ᴄ F (x : V4 F), niceV m6 x
  nice_e : ∀ᴄ F {x : V4 F}, z x ≠ 0 → niceM e x
  nice_eUp : ∀ᴄ F {x : V4 F}, z x ≠ 0 → niceM eUp x
  nice_ee : ∀ᴄ F {x : V4 F}, z x ≠ 0 → niceM ee x
  nice_X : ∀ᴄ F {x : V4 F}, z x ≠ 0 → niceV X x

export API
  (factor_pos spatial_sq D_z v_sharp v_sq v_frame hess_z axes_t_mul axes_mul_t axes_det
   co_frame frame_co det_coframe co_metric frame_metric frame_conn co_conn jac_n n_dot n_dn
   dn_metric jac_X X_dot X_e e_metric ee_metric resolve gauss m_eq gauss_compact jac_n6
   n6_null n6_m6 m6_dot n6_e m6_e e6_metric resolve6 gauss6 dm6 dn_radial christ_G_radial
   n_pt dn_pt isMetric_g isMetric_G christ_G christ_g_time riemann_g ricci_g riemann_G ricci_G
   jac_transform rot_orth rot6_orth z_transform v_transform g_transform n_transform m_transform
   X_transform n6_transform m6_transform dn_transform e_transform e6_transform frame_transform
   co_transform frameRot_eq frameRot_orth det_frameRot frameRot_rot dm_frameRot nice_transform
   nice_frameRot nice_axes nice_frame nice_coframe nice_dn nice_e6 nice_v nice_vsharp nice_n
   nice_m nice_n6 nice_m6 nice_e nice_eUp nice_ee nice_X)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Hyp
