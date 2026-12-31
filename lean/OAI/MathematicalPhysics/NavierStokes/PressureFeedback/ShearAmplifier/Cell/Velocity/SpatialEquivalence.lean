module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.GramTriple.TriGram
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Film
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Cell.Velocity

open Analysis.AsymptoticField SeedResponse Set
open scoped Matrix Matrix.Norms.Elementwise FastCol

variable [Scale]

/-!
## Instantaneous elliptic algebra, after orthogonalizing the two-leg Gram form.

Proves the reconstruction identity for the mixed variables;
also their readings of the velocity rows and momentum equations.
-/

namespace Leg

def G (s : Leg) := s.Fᵀ * s.F

/-- The parameters agree with the Gram matrix. -/
structure Valid (s : Leg) : Prop where
  tri : s.R.Valid
  det : s.F.det = 1
  shape : (s.R.push s.F).shape = ((s.Q, s.l), s.D)

abbrev T (s : Leg) := s.R.push s.F

-- The three readings in the inversion will be first momentum, transverse velocity,
-- axial momentum. Start with the formulas for the readings.
variable {s : Leg}

private lemma coeff (z : 𝓒) (x : 𝓡) : z * x = x • z := by rw [Algebra.smul_def, mul_comm]

private lemma read_p (u r v b) : SeedResponse.dot u (act s.G (s.velocity r v b)) =
    ((s.F *ᵥ u) ⬝ᵥ (s.F *ᵥ s.A)) • s.Q • (r + SeedResponse.dot s.A b) +
      ((s.F *ᵥ u) ⬝ᵥ (s.F *ᵥ s.B)) • s.D • v +
      ((s.F *ᵥ u) ⬝ᵥ (s.F *ᵥ s.R.d)) • (s.D⁻¹ ^ 2) • SeedResponse.dot s.R.d b := by
  have e (w) : SeedResponse.dot u (act s.G (cVec w)) = ((s.F *ᵥ u) ⬝ᵥ (s.F *ᵥ w) : 𝓡) := by
    rw [act_cVec, dot_cVec, G, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  simp only [velocity, act_add, act_mul, dot_add, dot_mul, e, coeff]

private lemma transverse {u} (hu : u ⬝ᵥ s.R.d = 0) (r v b) :
    SeedResponse.dot u (s.velocity r v b) =
      (u ⬝ᵥ s.R.x) • s.Q • (r + SeedResponse.dot s.A b) +
      (u ⬝ᵥ s.R.y - s.l • (u ⬝ᵥ s.R.x)) • s.D • v := by
  have horiz (x) : u ⬝ᵥ s.out x = u ⬝ᵥ x := by
    rw [out, dotProduct_sub, dotProduct_smul, hu, smul_zero, sub_zero]
  simp only [velocity, dot_add, dot_mul, dot_cVec, coeff, hu, zero_smul, add_zero]
  rw [B, dotProduct_sub, dotProduct_smul, A, horiz, horiz]

namespace Valid
variable (h : s.Valid)
include h

lemma t : s.T.Valid := h.tri.push h.det

lemma q_eq : s.T.shape.Q = s.Q := congrArg PlaneKinematics.Shape.Q h.shape

lemma l_eq : s.T.shape.η = s.l := congrArg PlaneKinematics.Shape.η h.shape

lemma d_eq : s.T.D = s.D := congrArg PlaneKinematics.Shape.D h.shape

lemma qn : s.Q ≠ 0 := h.q_eq ▸ h.t.shape_pos.1.ne'

lemma dn : s.D ≠ 0 := h.d_eq ▸ h.t.D_pos.ne'

lemma cdn : (s.D : 𝓒) ≠ 0 := by simpa using h.dn

lemma dd : (s.F *ᵥ s.R.d) ⬝ᵥ (s.F *ᵥ s.R.d) = s.D ^ 2 :=
  h.d_eq ▸ s.T.D_sq.symm

lemma out_F (u) : s.F *ᵥ s.out u = s.T.proj (s.F *ᵥ u) := by
  rw [out, Matrix.mulVec_sub, Matrix.mulVec_smul,
    GramTriple.proj, GramTriple.axial, GramTriple.push_d,
    h.dd, div_eq_mul_inv, inv_pow]

lemma FA : s.F *ᵥ s.A = s.T.X := h.out_F _

lemma FB : s.F *ᵥ s.B = s.T.Y - s.l • s.T.X := by
  rw [B, Matrix.mulVec_sub, Matrix.mulVec_smul, h.FA, h.out_F]; rfl

lemma Ad : (s.F *ᵥ s.A) ⬝ᵥ (s.F *ᵥ s.R.d) = 0 := h.FA ▸ h.t.X_d

lemma Bd : (s.F *ᵥ s.B) ⬝ᵥ (s.F *ᵥ s.R.d) = 0 := by
  rw [h.FB, ← GramTriple.push_d, sub_dotProduct, h.t.Y_d,
    smul_dotProduct, h.t.X_d, smul_zero, sub_zero]

lemma AA : (s.F *ᵥ s.A) ⬝ᵥ (s.F *ᵥ s.A) = s.Q⁻¹ := by
  rw [h.FA, ← GramTriple.xx, ← GramTriple.Valid.gram11, h.shape]
  rfl

lemma AB : (s.F *ᵥ s.A) ⬝ᵥ (s.F *ᵥ s.B) = 0 := by
  rw [h.FA, h.FB, dotProduct_sub, dotProduct_smul, ← GramTriple.xy, ← GramTriple.xx, ← h.t.gram12,
    ← GramTriple.Valid.gram11, PlaneKinematics.Shape.gram12,
      h.l_eq, smul_eq_mul, mul_comm _ s.l, sub_self]

lemma BB : (s.F *ᵥ s.B) ⬝ᵥ (s.F *ᵥ s.B) = s.Q * s.D⁻¹ ^ 2 := by
  nth_rw 1 [h.FB]
  rw [sub_dotProduct, smul_dotProduct, ← h.FA, h.AB, smul_zero, sub_zero, h.FB,
    dotProduct_sub, dotProduct_smul, dotProduct_comm _ s.T.X,
    ← GramTriple.xy, ← GramTriple.yy, ← h.t.gram22, ← h.t.gram12,
      PlaneKinematics.Shape.gram22, smul_eq_mul,
    h.l_eq, mul_comm _ s.l, add_sub_cancel_left, h.shape]
  rfl

lemma axial (r v b) : SeedResponse.dot s.R.d (act s.G (s.velocity r v b) - b) = 0 := by
  rw [dot_sub, read_p, dotProduct_comm _ (s.F *ᵥ s.A), h.Ad,
    dotProduct_comm _ (s.F *ᵥ s.B), h.Bd, h.dd]
  simp [inv_pow, h.dn]

private lemma out_same (u r v b) :
    SeedResponse.dot u (act s.G (s.velocity r v b) - b) =
      SeedResponse.dot (s.out u) (act s.G (s.velocity r v b) - b) := by
  rw [out, sub_dot, smul_dot, h.axial, mul_zero, sub_zero]

lemma px (r v b) : SeedResponse.dot s.R.x (act s.G (s.velocity r v b) - b) = r := by
  rw [h.out_same, ← A, dot_sub, read_p, h.AA, h.AB, h.Ad]
  simp [h.qn]

lemma py (r v b) : SeedResponse.dot s.R.y (act s.G (s.velocity r v b) - b) =
    s.l • r + (s.Q / s.D) • v - SeedResponse.dot s.B b := by
  have e : SeedResponse.dot s.B (act s.G (s.velocity r v b) - b) =
      (s.Q / s.D) • v - SeedResponse.dot s.B b := by
    rw [dot_sub, read_p, h.Bd, h.BB, dotProduct_comm, h.AB]
    simp [mul_smul, sq, h.dn, div_eq_mul_inv]
  nth_rw 1 [B] at e
  rw [sub_dot, smul_dot, A, ← h.out_same, ← h.out_same, h.px] at e
  rw [Algebra.smul_def]
  linear_combination e

lemma vx (r v b) : SeedResponse.dot s.R.kx (s.velocity r v b) =
    s.Q • (r + SeedResponse.dot s.A b) - s.l • (s.D • v) := by
  rw [transverse s.R.kx_d, h.tri.kx_x, s.R.kx_y]
  simp [sub_eq_add_neg]

lemma vy (r v b) : SeedResponse.dot s.R.ky (s.velocity r v b) = s.D • v := by
  rw [transverse s.R.ky_d, s.R.ky_x, h.tri.ky_y]
  simp

-- These three readings determine velocity: surjectivity implies injectivity.
private def rows (s : Leg) : VecC →ₗ[𝓒] VecC where
  toFun a := ![SeedResponse.dot s.R.x (act s.G a),
    SeedResponse.dot s.R.ky a, SeedResponse.dot s.R.d (act s.G a)]
  map_add' a b := by ext i; fin_cases i <;> simp [act_add, dot_add]
  map_smul' c a := by ext i; fin_cases i <;> simp [act_mul, dot_mul]

private lemma rows_inj : Function.Injective (rows s) := by
  apply LinearMap.injective_iff_surjective.mpr
  intro c
  let b := c 2 • cVec s.R.kd
  let r := c 0 - SeedResponse.dot s.R.x b
  let v := s.D⁻¹ • c 1
  refine ⟨s.velocity r v b, ?_⟩
  change ![_, _, _] = c
  ext i; fin_cases i
  · have hx := h.px r v b
    rw [dot_sub, show r = c 0 - _ by rfl, sub_left_inj] at hx
    exact hx
  · exact (h.vy ..).trans (smul_inv_smul₀ h.dn _)
  · have hd := h.axial r v b
    rw [dot_sub, sub_eq_zero] at hd
    refine hd.trans ?_
    rw [show b = _ from rfl, dot_mul, dot_cVec, dotProduct_comm, h.tri.kd_d, map_one, mul_one]
    rfl

lemma recover {a b r v}
    (hd : SeedResponse.dot s.R.d (act s.G a - b) = 0)
    (hx : SeedResponse.dot s.R.x (act s.G a - b) = r)
    (hy : SeedResponse.dot s.R.ky a = s.D • v) :
    s.velocity r v b = a := by
  apply h.rows_inj
  have h₁ := (h.axial r v b).trans hd.symm
  have h₂ := (h.px r v b).trans hx.symm
  rw [dot_sub, dot_sub, sub_left_inj] at h₁ h₂
  change ![_, _, _] = ![_, _, _]
  rw [h₁, h₂, hy, h.vy]

end Valid
end Leg

/-!
## Equivalence in space, with Floquet twist and divergence memory

Fix time. Take through the snapshot velocities `a`, residuals `r`,
normalized components `v`, forcing pair `b` (momentum and divergence)
and memories of velocity and divergence (`q, h`). They depend only
on the angle. Their role is recorded by the identities below; only
the memory *divergence* relation is needed.

This step eliminates pressure by taking the curl of a mixed system.
Either direction transfers precisely the required derivative
regularity. For instance, constructing velocities from residuals
and components we get divergence, then can calculate the memory
divergence; only then do we need to go from curl to pressure.
-/

/-- Floquet derivative, with shift `ζ`. -/
def Dz (ζ : 𝓒) (f : 𝓡 → 𝓒) (y : 𝓡) (w : 𝓒) := HasDerivAt f (w - ζ * f y) y

namespace Dz
variable {ζ : 𝓒} {f g : 𝓡 → 𝓒} {y : 𝓡} {v w : 𝓒}

lemma add (h : Dz ζ f y v) (k : Dz ζ g y w) :
    Dz ζ (fun y => f y + g y) y (v + w) := by
  unfold Dz at *
  convert! h.add k using 1; ring

lemma sub (h : Dz ζ f y v) (k : Dz ζ g y w) :
    Dz ζ (fun y => f y - g y) y (v - w) := by
  unfold Dz at *
  convert! h.sub k using 1; ring

lemma left (h : Dz ζ f y v) (c : 𝓒) :
    Dz ζ (fun y => c * f y) y (c * v) := by
  unfold Dz at *
  convert! h.const_mul c using 1; ring

lemma left_iff {c : 𝓒} (hc : c ≠ 0) :
    Dz ζ (fun y => c * f y) y (c * v) ↔ Dz ζ f y v :=
  ⟨fun h => by simpa [hc] using h.left c⁻¹, fun h => h.left c⟩

lemma sub_iff (k : Dz ζ g y w) :
    Dz ζ (fun y => f y - g y) y (v - w) ↔ Dz ζ f y v :=
  ⟨fun h => by simpa using h.add k, fun h => h.sub k⟩

lemma prod {Ω : 𝓡 → 𝓡} {e} (h : Dz ζ f y v) (k : HasDerivAt Ω e y) :
    Dz ζ (fun y => Ω y * f y) y (e * f y + Ω y * v) := by
  unfold Dz at *
  simp only [← Algebra.smul_def]
  convert! k.smul h using 1
  simp only [Algebra.smul_def]; ring

end Dz

/-- Interpretation of the skew matrix in label coordinates. -/
structure Skew (R : GramTriple) (B : AsymptoticMatrix3) (Ω : 𝓡) : Prop where
  x (a) : SeedResponse.dot R.x (act B a) = Ω * SeedResponse.dot R.ky a
  y (a) : SeedResponse.dot R.y (act B a) = -(Ω * SeedResponse.dot R.kx a)
  d (a) : SeedResponse.dot R.d (act B a) = 0

abbrev Coast := 𝓡 → VecC

namespace Desk
variable (d : Desk)

def ζ : 𝓒 := cI * d.p.ρ

-- `Y`, `X` read off coordinates of vectors; `seatX`, `seatY` read coordinates of covectors.
def Y (a : Coast) (y) := SeedResponse.dot d.tri.ky (a y)
def X (a : Coast) (y) := SeedResponse.dot d.tri.kx (a y)

def seatX (m : Coast) (y) := SeedResponse.dot d.tri.x (m y)
def seatY (m : Coast) (y) := SeedResponse.dot d.tri.y (m y)

/-- Conditions for inverting the instantaneous pivot. -/
structure Valid : Prop where
  ok : d.bed.OK
  pos : d.s.1.Pos
  pitch : 0 < d.p.ν
  leg (y) : (d.leg y).Valid
  loopF : Loop d.F
  spin : Loop d.Ω
  edge (y) : HasDerivAt d.Ω (d.bed.edge y) y

def Compatible (B : 𝓡 → AsymptoticMatrix3) := ∀ y, Skew d.tri (B y) (d.Ω y)

def Flat (m : Coast) := ∀ y, SeedResponse.dot d.tri.d (m y) = 0

/-- The curl of momentum seed `m` encodes launch displacement `f - Y q`.
Here `f` is current displacement and `q` velocity memory. -/
structure Launch (q m : Coast) (f : Row) : Prop where
  flat : d.Flat m
  curl (y) : Dz d.ζ (d.seatX m) y
    (d.p.j * d.seatY m y - d.bed.edge y * (f y - d.Y q y))

def Div (a : Coast) (g : Row) :=
  ∀ y, Dz d.ζ (d.Y a) y (g y - d.p.j * d.X a y)

def Build (b : Ink) (a : Coast) (r v : Row) :=
  ∀ y, (d.leg y).velocity (r y) (v y) (b y).1 = a y

def resid (b : Ink) (a : Coast) (y) := act (d.leg y).G (a y) - (b y).1

/-- Pressure recovery equation; horizontal momentum row, with `r` the corresponding residual. -/
def Pressure (q m : Coast) (φ r : Row) := ∀ y, d.p.j * φ y =
  r y - (d.seatX m y - d.Ω y * d.Y q y)

/-- Velocity-form momentum equation at one instant, as in Velocity reduction in Cell. -/
def Momentum (B : 𝓡 → AsymptoticMatrix3) (b : Ink) (a q m : Coast) (φ : Row) :=
  ∀ y, ∃ z, Dz d.ζ φ y z ∧
    act (d.leg y).G (a y) + act (B y) (q y) =
      (b y).1 + m y + ((d.p.j * φ y) • cVec d.tri.kx + z • cVec d.tri.ky)

-- The mixed pair equations (respectively encoding `Div` and `Momentum`).
def DV (b : Ink) (r v : Row) := ∀ y, Dz d.ζ v y
  (d.p.j * (d.bed.slope d.s y) * v y - d.ik * r y + d.N b y)

def DR (b : Ink) (h f r v : Row) := ∀ y, Dz d.ζ r y
  (d.p.j * (d.bed.slope d.s y) * r y + d.ik * v y + d.M b h y - d.bed.edge y * f y)

lemma ik_eq : d.ik = d.p.j * (d.s.Q / d.s.D : 𝓡) := by
  simp only [ik, Pitch.k, Pitch.j, map_mul, ← mul_assoc]
  rfl

lemma Valid.j {d : Desk} (h : d.Valid) : d.p.j ≠ 0 := by
  simp [Pitch.j, h.pitch.ne']
  exact norm_pos_iff.mp (norm_cI.symm ▸ zero_lt_one)

private lemma test_rows {R : GramTriple} (h : R.Valid) (a b) :
    a = b ↔ SeedResponse.dot R.d a = SeedResponse.dot R.d b ∧
      SeedResponse.dot R.x a = SeedResponse.dot R.x b ∧
        SeedResponse.dot R.y a = SeedResponse.dot R.y b := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  rintro ⟨d, x, y⟩
  funext i
  have read : SeedResponse.dot (asymptoticUnitVec i) a =
    SeedResponse.dot (asymptoticUnitVec i) b := by
    rw [← h.expansion (asymptoticUnitVec i)]
    simp only [add_dot, smul_dot, d, x, y]
  simpa [SeedResponse.dot, dotProduct, asymptoticUnitVec, cVec_apply, Pi.single_apply] using read

/-- Predicted normal derivative of pressure (with Floquet shift). -/
def normal (b : Ink) (a q m : Coast) (y) :=
  SeedResponse.dot d.tri.y (d.resid b a y) - d.Ω y * d.X q y - d.seatY m y

namespace Valid
variable {d} (hd : d.Valid)
variable {B : 𝓡 → AsymptoticMatrix3} {b : Ink} {a q m : Coast} {h f r v φ : Row}
include hd

private lemma rows (c : d.Compatible B) (i : d.Flat m) :
    d.Momentum B b a q m φ ↔ ∀ y, SeedResponse.dot d.tri.d (d.resid b a y) = 0 ∧
      d.p.j * φ y = SeedResponse.dot d.tri.x (d.resid b a y) - (d.seatX m y - d.Ω y * d.Y q y) ∧
      Dz d.ζ φ y (d.normal b a q m y) := by
  unfold Momentum
  refine forall_congr' fun y => ?_

  have r : d.tri.Valid := (hd.leg y).tri
  simp only [test_rows r, dot_add, dot_mul, dot_cVec, dotProduct_comm _ d.tri.kx,
    dotProduct_comm _ d.tri.ky, GramTriple.kx_d, GramTriple.ky_d,
      GramTriple.ky_x, GramTriple.kx_y, r.kx_x, r.ky_y,
    map_one, map_zero, (c y).x, (c y).y, (c y).d, i y, mul_zero, mul_one,
    zero_add, add_zero, normal, resid, dot_sub, X, Y, seatX, seatY]
  constructor
  · rintro ⟨z, dφ, hd, hx, hy⟩
    refine ⟨sub_eq_zero.mpr hd, by linear_combination -hx, ?_⟩
    convert dφ using 1
    linear_combination hy
  · rintro ⟨hd, hx, dφ⟩
    refine ⟨_, dφ, sub_eq_zero.mp hd, by linear_combination -hx, ?_⟩
    ring

lemma recover (c : d.Compatible B) (i : d.Flat m)
    (mom : d.Momentum B b a q m φ)
    (rx : ∀ y, SeedResponse.dot d.tri.x (d.resid b a y) = r y)
    (vy : ∀ y, d.Y a y = d.s.D • v y) :
    d.Build b a r v ∧ d.Pressure q m φ r :=
  ⟨fun y => (hd.leg y).recover ((rows hd c i).mp mom y).1 (rx y) (vy y), fun y => by
    rw [← rx]; exact ((rows hd c i).mp mom y).2.1⟩

variable (build : d.Build b a r v)
include build

lemma rx (y) : SeedResponse.dot d.tri.x (d.resid b a y) = r y := by
  rw [resid, ← build]
  exact (hd.leg y).px ..

lemma vy (y) : d.Y a y = d.s.D • v y := by
  rw [Y, ← build]
  exact (hd.leg y).vy ..

lemma div_iff : d.Div a (fun y => (b y).2) ↔ d.DV b r v := by
  unfold Div DV
  rw [funext (hd.vy build)]
  simp only [Algebra.smul_def]
  refine forall_congr' fun y => ?_
  have dn : (d.s.D : 𝓒) ≠ 0 := (hd.leg y).cdn
  rw [← Dz.left_iff dn (f := v)]
  apply iff_of_eq; congr 1
  have x : d.X a y =
      d.s.Q • (r y + SeedResponse.dot (d.leg y).A (b y).1) - d.bed.slope d.s y • (d.s.D • v y) := by
    rw [X, ← build]
    exact (hd.leg y).vx ..
  simp only [x, N, d.ik_eq, map_div₀, Algebra.smul_def]
  field_simp
  ring

lemma curl_iff :
    d.DR b h f r v ↔ ∀ y, Dz d.ζ r y
      (d.p.j * SeedResponse.dot d.tri.y (d.resid b a y) - d.Ω y * h y - d.bed.edge y * f y) := by
  unfold DR
  refine forall_congr' fun y => ?_
  apply iff_of_eq; congr 1
  have e : SeedResponse.dot d.tri.y (d.resid b a y) =
      d.bed.slope d.s y • r y + (d.s.Q / d.s.D) • v y - SeedResponse.dot (d.leg y).B (b y).1 := by
    rw [resid, ← build]; exact (hd.leg y).py ..
  simp only [e, d.ik_eq, M, Algebra.smul_def]
  ring

/-- Given seed curl, velocity and pressure recovery relations, and memory divergence,
the full momentum equation is equivalent to the first-order curl equation. -/
lemma mom_iff (c : d.Compatible B)
    (dq : d.Div q h) (l : d.Launch q m f) (p : d.Pressure q m φ r) :
    d.Momentum B b a q m φ ↔ d.DR b h f r v := by
  rw [rows hd c l.flat, hd.curl_iff build]
  refine forall_congr' fun y => ?_
  have ax : SeedResponse.dot d.tri.d (d.resid b a y) = 0 := by
    rw [resid, ← build]
    exact (hd.leg y).axial ..
  have dc := (l.curl y).sub ((dq y).prod (hd.edge y))
  rw [hd.rx build, and_iff_right ax, and_iff_right (p y), ← Dz.left_iff hd.j,
    funext p, ← dc.sub_iff (f := r)]
  apply iff_of_eq; congr 1
  rw [normal]
  ring

end Valid
end Desk

end PressureFeedback.ShearAmplifier.Cell.Velocity

end

end OAI.MathematicalPhysics.NavierStokes
