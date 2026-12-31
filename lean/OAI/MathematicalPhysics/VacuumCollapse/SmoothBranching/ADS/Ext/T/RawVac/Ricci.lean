module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Core
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Duo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# A Ricci calculus for the resonant torus problem

Companion to ADS, “From transverse states to a vacuum metric.”

* An expansion through second order convenient for a fast carrier on
  a slow background.
* A plane-wave calculation giving the leading stress.
* A special formula for variations about a (modified) pp-wave background,
  in the boosted frame. This helps detect a subtle splitting
  beyond principal order.

All done in differential algebra, with the waveform ring to be
substituted later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Ricci

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped TensorRing.Gen

open EE

local notation "ι" => Fin 4

local notation "M" => Matrix ι ι

abbrev Conn (R : Type) := ι → ι → ι → R

variable {R : Type} [CommRing R] [Algebra ℚ R]

section

variable (D : CoordD ι R)
variable (u g h k : M R) (G H : Conn R)

/-- Christoffels Γ. `u` will be inverse to `g`. -/
def gamma : Conn R :=
  christ u (D.dm g)

/-- First derivative part of twice-Ricci. -/
def drift : M R := Matrix.of fun i j => 2 *
  ∑ a, (D a (G a j i) - D j (G a a i))

/-- ΓΓ part of twice-Ricci (nonsymmetric convention). -/
def double : M R := Matrix.of fun i j => 2 *
  ∑ a, ∑ b, (G a a b * H b j i - G a j b * H b a i)

/-- Twice-Ricci. -/
def ric : M R :=
  drift D (gamma D u g) + double (gamma D u g) (gamma D u g)

/-- Variation of twice-Ricci in terms of variation H of Christoffels. -/
def twist : M R :=
  drift D H + double G H + double H G

/-- Influence of variation of the inverse metric: −uhΓ. -/
def tilt : Conn R := fun i j k => -(∑ a, ∑ b, u i a * h a b * G b j k)

/-- First variation of Γ. -/
def lip : Conn R :=
  gamma D u h + tilt u h G

/-- Linearization of twice-Ricci. -/
def key : M R :=
  let γ := gamma D u g
  twist D γ (lip D u h γ)

/-- Second-order coefficient in twice-Ricci. -/
def nix : M R :=
  let γ := gamma D u g
  twist D γ (tilt u h (lip D u k γ)) +
    double (lip D u h γ) (lip D u k γ)

lemma ric_eq (m : IsMetric g) :
    ric D g⁻¹ g = (2 : R) • D.ricci g := by
  ext i j
  change (_ + _ : R) = 2 * ricci _ _ _ _ _
  change drift D (D.christ g) i j + double (D.christ g) (D.christ g) i j = _
  simp only [drift, double, Matrix.of_apply, ricci, contract, riemannUp, curl, wedge,
    Pi.add_apply, D.deriv_christ m.isUnit_det]
  simp only [CoordD.christ, CoordD.dChrist]
  tensor_ring over ℚ

end

section Taylor

variable (D : CoordD ι R) (g h : M R)

omit [Algebra ℚ R] in
lemma tilt_sub (u h : M R) (G H : Conn R) :
    tilt u h (G - H) = tilt u h G - tilt u h H := by
  ext; simp only [tilt, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

lemma twist_sub (G H K : Conn R) :
    twist D G (H - K) = twist D G H - twist D G K := by
  ext
  simp only [twist, double, drift, Matrix.of_apply, Pi.sub_apply, map_sub,
    Matrix.add_apply, Matrix.sub_apply]
  tensor_ring over ℚ

private lemma lip_eq (u v : M R)
    (vu : v = u - u * h * v) :
    gamma D v (g + h) - gamma D u g = lip D u h (gamma D v (g + h)) := by
  nth_rw 1 [vu]
  ext
  simp only [lip, tilt, gamma, christ, CoordD.dm_apply, Matrix.add_apply,
    map_add, Matrix.sub_apply, Matrix.mul_apply, Pi.sub_apply, Pi.add_apply]
  tensor_ring over ℚ

lemma gamma_change (m : IsMetric g) (m' : IsMetric (g+h)) :
    gamma D (g+h)⁻¹ (g+h) - gamma D g⁻¹ g =
      lip D g⁻¹ h (gamma D (g+h)⁻¹ (g+h)) := by
  apply lip_eq
  calc
    _ = (g⁻¹ * g) * (g+h)⁻¹ := by rw [Matrix.nonsing_inv_mul _ m.isUnit_det, Matrix.one_mul]
    _ = (g⁻¹ * ((g+h) - h)) * (g+h)⁻¹ := by rw [add_sub_cancel_right]
    _ = _ := by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ m'.isUnit_det, Matrix.mul_one]

private lemma twist_taylor (G H P Q : Conn R) :
    drift D H + double H H - (drift D G + double G G)
      - twist D G P - (twist D G Q + double P P) =
    twist D G (H - G - P - Q) +
      double (H - G - P) (H - G) + double P (H - G - P) := by
  simp only [twist_sub]
  ext
  simp only [twist, double, Matrix.of_apply, Pi.sub_apply, Matrix.add_apply, Matrix.sub_apply]
  tensor_ring over ℚ

/-- Expansion with explicit cubic remainder. The connection difference `δ` is
itself controlled by `gamma_change`. -/
lemma expansion (m : IsMetric g) (m' : IsMetric (g+h)) :
    let u := g⁻¹
    let γ := gamma D u g
    let δ := gamma D (g+h)⁻¹ (g+h) - γ
    let κ := tilt u h δ
    ric D (g+h)⁻¹ (g+h) - ric D u g - key D u g h - nix D u g h h =
      twist D γ (tilt u h κ) + double κ δ + double (lip D u h γ) κ := by
  intro u γ δ κ
  have s : δ - lip D u h γ = κ := by
    unfold κ δ γ u
    nth_rw 1 [gamma_change D g h m m']
    rw [tilt_sub, lip, lip, add_sub_add_left_eq_sub]
  unfold ric key nix
  rw [twist_taylor, s, show κ - _ = tilt u h κ by
    nth_rw 2 [← s]; rw [tilt_sub]]

end Taylor

section Plane

variable (u : M R) (p : ι → R) (h k : M R)

/-- Plane-wave Christoffel coefficient. -/
def plane : Conn R :=
  christ u (fun a => p a • h)

/-- Null phase and transverse-traceless amplitude. -/
structure TT : Prop where
  bg : u.IsSymm
  symm : h.IsSymm
  null : ∑ a, ∑ b, u a b * p a * p b = 0
  transverse (i : ι) : ∑ a, ∑ b, u a b * p a * h b i = 0
  tr : ∑ a, ∑ b, u a b * h a b = 0

variable {u p h k}

lemma TT.transport (s : TT u p h) (i j : ι) :
    2 * ∑ a, (p a * plane u p h a j i - p j * plane u p h a a i) = 0 := by
  simp only [plane, christ, half, Matrix.smul_apply]
  tensor_ring over ℚ [s.symm.apply, s.bg.apply, s.null, s.transverse, s.tr]

lemma TT.stress (s : TT u p h) (t : TT u p k) (i j : ι) :
    double (plane u p h) (plane u p k) i j =
      -half * p i * p j * pair (raise u h) k := by
  simp only [double, plane, christ, half, Matrix.of_apply, Matrix.smul_apply, pair,
    raise, Matrix.mul_apply]
  tensor_ring over ℚ [s.symm.apply, t.symm.apply, s.bg.apply, s.null,
    s.transverse, s.tr, t.transverse, t.tr]

end Plane

section Boost

/-- Diagonal change. -/
def boost (b : ι → R) (g : M R) : M R :=
  Matrix.of fun i j => b i * b j * g i j

/-- Connection scaling, with an extra derivative scaling r. -/
def liftConn (b c : ι → R) (r : R) (G : Conn R) : Conn R :=
  fun i j k => r * c i * b j * b k * G i j k

variable (D D' : CoordD ι R) (b c : ι → R) (r : R)

/-- Coordinate change by constants at the derivation level. -/
structure Diag : Prop where
  bc (i : ι) : b i * c i = 1
  db (i j : ι) : D i (b j) = 0
  dc (i j : ι) : D i (c j) = 0
  dr (i : ι) : D i r = 0
  deriv (i : ι) (f : R) : D' i f = r * b i * D i f

variable {D D' b c r} (s : Diag D D' b c r) (u g h k : M R) (G H : Conn R)
include s

lemma boost_mul (e : g * u = 1) : boost b g * boost c u = 1 := by
  ext i j
  calc
    _ = b i * c j * (g * u) i j := by
      simp only [boost, Matrix.of_apply, Matrix.mul_apply]
      tensor_ring over ℚ [s.bc]
    _ = _ := by rw [e, Matrix.one_apply]; split <;> simp_all only [s.bc, mul_one, mul_zero]

lemma gamma_boost :
    gamma D' (boost c u) (boost b g) = liftConn b c r (gamma D u g) := by
  ext
  simp only [gamma, boost, liftConn, christ, CoordD.dm_apply, Matrix.of_apply, s.deriv,
    Derivation.leibniz, s.db, smul_zero, add_zero]
  tensor_ring over ℚ [s.bc]

lemma tilt_boost :
    tilt (boost c u) (boost b h) (liftConn b c r G) =
      liftConn b c r (tilt u h G) := by
  ext
  simp only [tilt, boost, liftConn, Matrix.of_apply]
  tensor_ring over ℚ [s.bc]

lemma lip_boost :
    lip D' (boost c u) (boost b h) (liftConn b c r G) =
      liftConn b c r (lip D u h G) := by
  simp only [lip, tilt_boost s, gamma_boost s]
  ext
  simp only [liftConn, Pi.add_apply, mul_add]

lemma double_boost :
    double (liftConn b c r G) (liftConn b c r H) =
      r ^ 2 • boost b (double G H) := by
  ext
  simp only [double, boost, liftConn, Matrix.of_apply, Matrix.smul_apply]
  tensor_ring over ℚ [s.bc]

lemma drift_boost :
    drift D' (liftConn b c r G) =
      r ^ 2 • boost b (drift D G) := by
  ext
  simp only [drift, boost, liftConn, Matrix.of_apply, Matrix.smul_apply, s.deriv,
    Derivation.leibniz, s.db, s.dc, s.dr, smul_zero, add_zero]
  tensor_ring over ℚ [s.bc]

lemma twist_boost :
    twist D' (liftConn b c r G) (liftConn b c r H) =
      r ^ 2 • boost b (twist D G H) := by
  simp only [twist, double_boost s, drift_boost s]
  ext
  simp only [boost, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, smul_add, mul_add]

lemma key_boost :
    key D' (boost c u) (boost b g) (boost b h) =
      r ^ 2 • boost b (key D u g h) := by
  simp only [key, gamma_boost s, lip_boost s, twist_boost s]

lemma nix_boost :
    nix D' (boost c u) (boost b g) (boost b h) (boost b k) =
      r ^ 2 • boost b (nix D u g h k) := by
  simp only [nix, gamma_boost s, lip_boost s, tilt_boost s, twist_boost s, double_boost s]
  ext
  simp only [boost, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, smul_add, mul_add]

end Boost

section PP

variable (D : CoordD ι R)
variable (u g h : M R) (q l ξ : ι → R) (L : M R)

/-- We specialize to a family of modified pp waves. In (u,v,mer) order
the prefactor p on the uv and transverse blocks is affine (q = d log p).
`l` is du; ξ its metric dual. The perturbation h is in lightcone gauge. -/
structure PP : Prop where
  symm : g.IsSymm
  inv : u * g = 1
  hs : h.IsSymm
  dg (a i j : ι) : D a (g i j) = q a * g i j + l i * L a j + l j * L a i
  dq (a i : ι) : D a (q i) = -(q a * q i)
  dual (i : ι) : ∑ j, u i j * l j = ξ i
  xq : ∑ i, ξ i * q i = 0
  xl : ∑ i, ξ i * l i = 0
  xh (j : ι) : ∑ i, ξ i * h i j = 0
  xdh (a j : ι) : ∑ i, ξ i * D a (h i j) = 0
  xL (j : ι) : ∑ i, ξ i * L i j = 0
  xR (j : ι) : ∑ i, ξ i * L j i = 0

/-- Selection constraint on an ordered pair. We want both orders;
in applications this will mean: neither index u, or one index v. -/
structure Select (i j : ι) : Prop where
  lq : l i * q j = 0
  ll : l i * l j = 0
  lh (a : ι) : l i * h j a = 0
  ldh (a b : ι) : l i * D a (h j b) = 0
  lL (a : ι) : l i * L j a = 0
  lR (a : ι) : l i * L a j = 0

/-- Half trace. -/
def tau : R := half * pair u h

def C (i : ι) : R :=
  (∑ a, ∑ b, u a b * D a (h i b)) - D i (tau u h)

/-- Spin coupling. -/
def spin (i j : ι) : R :=
  ∑ a, ∑ b, ∑ c, (L i a - L a i) * u a b * ξ c * D c (h j b)

def box (f : R) : R :=
  ∑ a, ∑ b, D a (u a b * D b f)

/-- h contracted with q raised. -/
def H (i : ι) : R := ∑ a, ∑ b, u a b * q a * h i b

def pairVec (u : M R) (p q : ι → R) : R :=
  ∑ a, ∑ b, u a b * p a * q b

/-- The part of δΓ entering the ordered error term below (before
symmetrizing). -/
def U (a i j : ι) : R :=
  ∑ b, u a b * (D i (h j b) - q i * h j b + half * g i j * H u h q b)

/-- Ordered debris after extracting sym-grad and scalar wave. -/
def E (i j : ι) : R :=
  let G := gamma D u g
  let P := lip D u h G
  (∑ a, D a (U D u g h q a i j)) - D i (∑ a, ∑ b, u a b * D a (h j b)) +
  ∑ a, (D a (tau u h) * G a i j + 2 * q a * P a i j -
    2 * ∑ b, G a i b * P b j a)

/-- Used to discard antisymmetric terms. -/
def askew (i j : ι) : R :=
  (∑ a, ∑ b, q a * u a b * D j (h i b)) +
    half * q j * (D i (tau u h) - H u h q i)

namespace PP

variable {D u g h q l ξ L} (s : PP D u g h q l ξ L)

include s

local notation "Γ" => gamma D u g
local notation "δΓ" => lip D u h (gamma D u g)

lemma us : u.IsSymm :=
  Matrix.inv_eq_left_inv s.inv ▸ s.symm.inv

lemma ug (i j : ι) : ∑ a, u i a * g a j = if i = j then 1 else 0 := by
  rw [← Matrix.mul_apply, s.inv, Matrix.one_apply]

lemma xg (i : ι) : ∑ a, ξ a * g a i = l i := by
  simp_rw [← s.dual]
  tensor_ring over ℚ [s.us.apply, s.ug]

lemma dh (a i j : ι) : D a (h i j) = D a (h j i) := by rw [s.hs.apply]

lemma du (a i j : ι) :
    D a (u i j) = -q a * u i j -
      ∑ b, (ξ i * u j b + ξ j * u i b) * L a b := by
  have d := D.dm_inv (Matrix.isUnit_det_of_left_inverse s.inv) a
  rw [Matrix.inv_eq_left_inv s.inv] at d
  rw [← CoordD.dm_apply, d]
  simp only [linInv, raise, Matrix.neg_apply, Matrix.mul_apply, CoordD.dm_apply, s.dg]
  tensor_ring over ℚ [s.us.apply, s.symm.apply, s.dual, s.ug]

lemma dt (a : ι) :
    D a (tau u h) = half * ∑ i, ∑ j, u i j * (D a (h i j) - q a * h i j) := by
  simp only [tau, pair, half, map_sum, Derivation.leibniz, Derivation.map_algebraMap, s.du]
  tensor_ring over ℚ [s.hs.apply, s.xh]

lemma gam (a i j : ι) :
    Γ a i j = half * (
      q i * (if a = j then 1 else 0) + q j * (if a = i then 1 else 0) -
      g i j * (∑ b, u a b * q b) + (L i j + L j i) * ξ a +
      ∑ b, u a b * (l i * (L j b - L b j) + l j * (L i b - L b i))) := by
  simp only [gamma, christ, CoordD.dm_apply, s.dg]
  tensor_ring over ℚ [s.dual, s.symm.apply, s.ug]

lemma lp (a i j : ι) :
    δΓ a i j = half * (
      U D u g h q a i j + U D u g h q a j i -
      (∑ b, u a b * D b (h i j)) -
      ∑ b, ∑ c, ∑ d, u a b * h b c * u c d *
        (l i * (L j d - L d j) + l j * (L i d - L d i))) := by
  simp only [lip, tilt, Pi.add_apply, s.gam]
  simp only [gamma, christ, CoordD.dm_apply, U, H, half]
  tensor_ring over ℚ [s.hs.apply, s.dh, s.us.apply, s.symm.apply, s.xh]

lemma tr (i : ι) : ∑ a, Γ a a i = 2 * q i := by
  simp only [s.gam, half, ↓reduceIte]
  tensor_ring over ℚ [s.us.apply, s.symm.apply, s.dual, s.ug, s.xL, s.xR]

lemma tr_lp (i : ι) : ∑ a, δΓ a a i = D i (tau u h) := by
  simp only [s.lp, U, H, s.dt, half]
  tensor_ring over ℚ [s.us.apply, s.hs.apply, s.symm.apply, s.dh, s.ug,
    s.dual, s.xh, s.xL, s.xR]

lemma sym_gam (a i j : ι) : Γ a i j = Γ a j i := by
  simp only [s.gam]
  tensor_ring over ℚ [s.symm.apply]

lemma sym_lp (a i j : ι) : δΓ a i j = δΓ a j i := by
  simp only [s.lp]
  tensor_ring over ℚ [s.dh]

variable {i j : ι} (ij : Select D h q l L i j) (ji : Select D h q l L j i)

include ij ji

lemma lp_select (a : ι) :
    δΓ a j i = half * (U D u g h q a i j + U D u g h q a j i -
      ∑ b, u a b * D b (h i j)) := by
  rw [s.sym_lp, s.lp]
  tensor_ring over ℚ [ij.lL, ij.lR, ji.lL, ji.lR]

lemma key_split :
    key D u g h i j = D i (C D u h j) + D j (C D u h i) - box D u (h i j) +
      E D u g h q i j + E D u g h q j i := by
  have dr : drift D δΓ i j =
      (∑ a, D a (U D u g h q a i j)) + (∑ a, D a (U D u g h q a j i)) -
      box D u (h i j) - D i (D j (tau u h)) - D j (D i (tau u h)) := by
    simp only [drift, Matrix.of_apply, Finset.sum_sub_distrib, ← map_sum, s.tr_lp,
      s.lp_select ij ji, box, half]
    simp only [Derivation.leibniz, Derivation.map_algebraMap, map_sub, map_add]
    rw [D.commute i j]
    tensor_ring over ℚ
  simp only [key, twist, Matrix.add_apply, dr, double, Matrix.of_apply, E, C, map_sub]
  tensor_ring over ℚ [s.tr, s.tr_lp, s.sym_lp, s.sym_gam]

lemma ee :
    E D u g h q i j = spin D u h ξ L i j +
      q i * H u h q j + half * (
        (L i j + L j i) * (∑ a, ξ a * D a (tau u h)) -
        pairVec u q q * h i j +
        g i j * (pairVec u q (C D u h) - pairVec u q (H u h q))) +
      askew D u h q i j - askew D u h q j i := by
  simp only [E, s.lp, askew]
  simp only [s.gam, spin, pairVec, C, U, H, map_sum, map_add, map_sub,
    Derivation.leibniz, s.dt, s.du, s.dg, s.dq,
    half, Derivation.map_algebraMap]
  tensor_ring over ℚ [s.us.apply, s.symm.apply, s.hs.apply, s.dh, D.commute,
    s.dual, s.xg, s.ug, s.xq, s.xl, s.xh, s.xdh, s.xL, s.xR,
    ij.lq, ij.ll, ij.lh, ij.ldh, ij.lL, ij.lR,
    ji.lq, ji.lh, ji.ldh, ji.lL, ji.lR]

/-- Polarization calculation on the pp wave. In addition to a sym-grad
and a scalar wave operator on components, a genuine rotation ("spin")
coupling appears. The remaining corrections, also displayed, are
quadratic in q or carry traces. -/
theorem key_pp :
    key D u g h i j = D i (C D u h j) + D j (C D u h i) - box D u (h i j) +
      spin D u h ξ L i j + spin D u h ξ L j i +
      q i * H u h q j + q j * H u h q i - pairVec u q q * h i j +
      (L i j + L j i) * (∑ a, ξ a * D a (tau u h)) +
      g i j * (pairVec u q (C D u h) - pairVec u q (H u h q)) := by
  rw [s.key_split ij ji, s.ee ij ji, s.ee ji ij]
  unfold half
  tensor_ring over ℚ [s.symm.apply, s.hs.apply]

end PP

end PP

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Ricci
