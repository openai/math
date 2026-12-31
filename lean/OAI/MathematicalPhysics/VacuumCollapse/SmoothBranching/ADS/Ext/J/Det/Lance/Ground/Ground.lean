module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Lance.Levels

/-!
# Ground packet down to zero charge

The tensor ground wave, at charge r², transverse frequency rB,
with normalization that both respects dilation and extends to r=0.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Lance.Ground

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Mode Mode.Ladder
open scoped Matrix ComplexConjugate

variable [Zoom] (p : Plane) (σ r B : K)

def index (σ r B : K) : Reed := ((r * B, r ^ 2), σ, 0)

def invWidth (s : K) : K := (p.ρ s)⁻¹

def slope (s : K) : K := difZ p.ρ s 1 * invWidth p s

def skin (s : K) : K := (K.sqrt (p.A s * p.ρ s))⁻¹

def t (X : K4) := r * X 2 - B * p.ξ (X 3)

def arg (X : K4) : K :=
  let s := X 3
  r ^ 2 * X 1 + r * B * (X 0 + difZ p.ξ s 1 * X 2) -
    (1 / 2) * B ^ 2 * (difZ p.ξ s 1 * p.ξ s + p.W s)+
    (1 / 2) * slope p s * t p r B X ^ 2 + σ * p.S s - (1 / 2) * p.ψ s

def decay (X : K4) : K := - ((1 / 2) * (invWidth p (X 3) * t p r B X) ^ 2)

def envelope (X : K4) : KC :=
  ((skin p (X 3) * K.exp (decay p r B X) : K) : KC) * KC.phase (arg p σ r B X)

def α (s : K) : KC :=
  -(((invWidth p s) ^ 2 : K) : KC) + slope p s * KC.I

def tilt (X : K4) : K := σ * (B - r * p.B (X 3) * X 2) * (p.A (X 3))⁻¹

def m (X : K4) : KC :=
  α p (X 3) * t p r B X+ B * difZ p.ξ (X 3) 1 * KC.I - tilt p σ r B X

def d (s : K) : KC :=
  α p s+ σ * p.B s * (p.A s)⁻¹

def accel (X : K4) : KC :=
  -(m p σ r B X) ^ 2 - d p σ (X 3) + difZ p.A (X 3) 1 * (p.A (X 3))⁻¹ * KC.I

def e : Fin 4 → KC := ![0, 0, 0, 1]

def kernel (X : K4) (i j : Fin 4) : KC :=
  let P := Plane.pol σ (p.A (X 3))
  (r : KC) ^ 2 * P i * P j + KC.I * r * m p σ r B X * (P i * e j + e i * P j) +
    accel p σ r B X * e i * e j

def G : MF := fun X => Matrix.of fun i j => envelope p σ r B X * kernel p σ r B X i j

theorem decay_nonpos (X : K4) : decay p r B X ≤ 0 := by
  apply neg_nonpos.mpr
  positivity

/-! ## Dilation -/

theorem envelope_dil (a : K) (X : K4) :
    envelope p σ r B (dil a X) = envelope p σ (a * r) B X := by
  simp only [envelope, arg, decay, t, dil, dilWeight, Plane.getFour, one_mul]
  ring_nf

theorem m_dil (a : K) (X : K4) :
    m p σ r B (dil a X) = m p σ (a * r) B X := by
  simp only [m, tilt, t, dil, dilWeight, Plane.getFour, one_mul]
  ring_nf

theorem kernel_dil (a : K) (X : K4) (i j : Fin 4) :
    dilWeight a i * (dilWeight a j : KC) * kernel p σ r B (dil a X) i j =
      kernel p σ (a * r) B X i j := by
  simp only [kernel, accel, m_dil, show dil a X 3 = X 3 from one_mul _, KC.ofK_mul]
  let P := Plane.pol σ (p.A (X 3))
  have pa (i : Fin 4) : (dilWeight a i : KC)* P i = a * P i := by
    fin_cases i <;> simp [dilWeight, P, Plane.pol]
  have pb (i : Fin 4) : (dilWeight a i : KC) * e i = e i := by
    fin_cases i <;> simp [dilWeight, e]
  change _ * (_ * P i * P j + _ * (P i * e j + e i * P j) + _) = _
  calc
    _ = (r : KC) ^ 2* ((dilWeight a i : KC) * P i) * (dilWeight a j * P j)
        + KC.I * r * m p σ (a * r) B X * ((dilWeight a i * P i) * (dilWeight a j * e j)
          +(dilWeight a i * e i) * (dilWeight a j * P j)) +
        accel p σ (a * r) B X * (dilWeight a i * e i) * (dilWeight a j * e j) := by unfold accel; ring
    _ = _ := by rw [pa, pa, pb, pb]; unfold P accel; ring

theorem dilate {a : K} (ha : a ≠ 0) :
    G p σ (a * r) B = (a : KC) ^ 2 • penF a (G p σ r B) := by
  ext X i j : 2
  simp [penF, G, KC.smul_def, envelope_dil, ← kernel_dil]
  have n : (a : KC) ≠ 0 := by simpa
  field_simp

/-! ## The limit -/

theorem limit_scalar (sq : B ^ 2 = p.κ / (-p.c)) (X : K4) :
    envelope p (-1) 0 B X * accel p (-1) 0 B X = p.ground (X 3) := by
  simp only [Plane.ground, ← sq, envelope]
  have dec : decay p 0 B X = -(B ^ 2 * p.d (X 3) ^ 2 / 2) := by
    unfold decay t invWidth Plane.d
    ring
  rw [dec]
  congr 1
  · congr 1
    · unfold skin; ring_nf
    · unfold arg slope t invWidth; ring_nf
  · let s := X 3
    let L := p.ξ s / p.ρ s ^ 2 + 1 / p.A s
    let N := difZ p.ξ s 1 - p.ξ s * (difZ p.ρ s 1 / p.ρ s)
    have e : m p (-1) 0 B X = B * (L + N * KC.I) := by
      unfold m tilt t α slope invWidth L N s
      push_cast
      ring
    rw [accel, e, mul_pow]
    generalize (L : KC) + N * KC.I = u
    unfold d α slope invWidth
    push_cast
    ring

def hum : MF := fun X => Matrix.of fun i j => p.ground (X 3)* e i * e j

theorem limit (sq : B ^ 2 = p.κ / (-p.c)) :
    G p (-1) 0 B = hum p := by
  ext X i j : 2
  simp [G, hum, kernel, ← limit_scalar p B sq]
  ring

/-! ## Identification -/

variable {p} {r}

theorem tune {w} [PlaneTheory] (hp : p.Valid w) (hr : 0 < r) (x : K) :
    p.tune (ℒ p (index σ r B)) σ * p.θ x = -(1 / 2 * p.ψ x) := by
  have := (PlaneTheory.bounds hp).Φ.ne
  change (-(p.c * (r * B) ^ 2 / r ^ 2 + σ * p.Ω + |r ^ 2| / r ^ 2 * p.Φ * (0 + 1 / 2)) +
    p.c * (r * B) ^ 2 / r ^ 2 + σ * p.Ω) * (p.ψ x / p.Φ) = _
  rw [abs_of_nonneg (sq_nonneg _)]
  field_simp; ring

theorem phase {w} [PlaneTheory] (hp : p.Valid w) (hr : 0 < r) (X : K4) :
    p.phase (ℒ p (index σ r B)) σ X = arg p σ r B X := by
  simp only [Plane.phase, tune σ B hp hr,
    show (ℒ p (index σ r B)).pitch = r * B / r ^ 2 from rfl,
    show (ℒ p (index σ r B)).q = r ^ 2 from rfl,
    Plane.site, Plane.getFour, arg, slope, invWidth, t]
  have := (hp.ρ_pos (X 3))
  field_simp
  ring

def scale (r : K) := K.sqrt r * Hermite.H 0 0

def scalar (p : Plane) (σ r B : K) := p.basis (p.baseNote (index σ r B))

theorem basis [PlaneTheory] [LightTheory] {w} (hp : p.Valid w) (hr : 0 < r) :
    scalar p σ r B = fun X => scale r * envelope p σ r B X := by
  funext X
  change (Hermite.scaled (r ^ 2) 0 ((X 2 - r * B / r ^ 2 * p.ξ (X 3)) / p.ρ (X 3)) / K.sqrt _) •
    KC.phase (p.phase (ℒ p (index σ r B)) σ X) = _
  have := hp.ρ_pos (X 3)
  have e : -((r * ((X 2 - r * B / r ^ 2 * p.ξ (X 3)) / p.ρ (X 3))) ^ 2 / 2) = decay p r B X := by
    unfold decay t invWidth
    field_simp
  rw [phase σ B hp hr, Hermite.scaled, abs_of_nonneg (sq_nonneg _), K.sqrt_sq hr.le,
    LightTheory.hermite.ground, e, KC.smul_def]
  unfold scale envelope skin
  push_cast
  ring

section

variable (p) (r) (X : K4)

local notation "Diff" f : arg v : arg => HasDifZ f X (Pi.single 2 1) v

private theorem ang (u : K → K) : Diff (fun X => u (X 3)) 0 := by
  exact (HasDifZ.const (x := X) (v := Pi.single 2 1) (u (X 3))).congr_line (.of_forall fun t => by simp)

private theorem dt : Diff (t p r B) r := by
  convert! ((HasDifZ.const r).mul ((HasDifZ.id (x := X) (v := Pi.single 2 1)).apply 2)).sub
    (ang X (fun s => B * p.ξ s)) using 1
  simp

private theorem darg : Diff (arg p σ r B)
    (r * (B * difZ p.ξ (X 3) 1 + slope p (X 3) * t p r B X)) := by
  have h := HasDifZ.id (x := X) (v := Pi.single 2 1)
  convert! ((((((HasDifZ.const (r ^ 2)).mul (h.apply 1)).add
    ((HasDifZ.const (r * B)).mul ((h.apply 0).add ((ang X (fun s => difZ p.ξ s 1)).mul (h.apply 2))))).sub
    (ang X fun s => 1 / 2 * B ^ 2 * (difZ p.ξ s 1 * p.ξ s + p.W s))).add
    ((ang X (fun s => 1 / 2 * slope p s)).mul ((dt p r B X).pow 2))).add
    (ang X (fun s => σ * p.S s))).sub (ang X fun s => 1 / 2 * p.ψ s) using 1
  simp
  ring

private theorem ddecay :
    Diff (decay p r B) (-r * invWidth p (X 3) ^ 2 * t p r B X) := by
  convert! ((HasDifZ.const (1 / 2 : K)).mul (((ang X (invWidth p)).mul (dt p r B X)).pow 2)).neg using 1
  ring

private theorem denvelope [ElemTheory] :
    Diff (envelope p σ r B)
      (r * (m p σ r B X + tilt p σ r B X) * envelope p σ r B X) := by
  convert! (ofK_dv ((ang X (skin p)).mul ((ddecay p r B X).exp
    (.of_nonpos (decay_nonpos ..))))).mul (darg p σ r B X).phase using 1
  unfold envelope m α
  push_cast
  ring

private theorem dtilt :
    Diff (tilt p σ r B) (-r * σ * p.B (X 3) * (p.A (X 3))⁻¹) := by
  convert! ((HasDifZ.const σ).mul ((HasDifZ.const B).sub
    ((ang X (fun s => r * p.B s)).mul ((HasDifZ.id (x := X) (v := Pi.single 2 1)).apply 2)))).mul
    (ang X fun s => (p.A s)⁻¹) using 1
  rw [Pi.single_eq_same]
  ring

private theorem angC (u : K → KC) : Diff (fun X => u (X 3)) 0 :=
  (HasDifZ.const (x := X) (v := Pi.single 2 1) (u (X 3))).congr_line (.of_forall fun t => by simp)

private theorem dm :
    Diff (m p σ r B) (r * d p σ (X 3)) := by
  convert! (((angC X (α p)).mul (ofK_dv (dt p r B X))).add
    (angC X fun s => B * difZ p.ξ s 1 * KC.I)).sub (ofK_dv (dtilt p σ r B X)) using 1
  unfold d
  push_cast
  ring

end

def v (p : Plane) (σ r B : K) (X : K4) : KC :=
  KC.I * p.circD (ℒ p (index σ r B)) σ (scalar p σ r B) X / ((r ^ 2 : K) : KC)

theorem circ (p : Plane) (σ r B : K) {f : K4 → KC} {X : K4} {d : KC}
    (h : HasDifZ f X (Pi.single 2 1) d) :
    p.circD (ℒ p (index σ r B)) σ f X = d - r * tilt p σ r B X * f X := by
  change difZ f X _ - (σ * (r * B- p.B (X 3) * X 2 * r ^ 2) / p.A (X 3)) • _ = _
  rw [h.difZ, KC.smul_def, tilt]
  push_cast
  ring

variable [PlaneTheory] [LightTheory] [ElemTheory] {w} (hp : p.Valid w) (hr : 0 < r)
include hp hr

private theorem dscalar (X : K4) :
    HasDifZ (scalar p σ r B) X (Pi.single 2 1)
      (r * (m p σ r B X + tilt p σ r B X) * scalar p σ r B X) := by
  rw [basis σ B hp hr]
  convert! (HasDifZ.const (scale r : KC)).mul (denvelope p σ r B X) using 1
  ring

theorem v_eq : v p σ r B = fun X => KC.I / r * m p σ r B X * scalar p σ r B X := by
  funext X
  rw [v, circ _ _ _ _ (dscalar σ B hp hr X), KC.ofK_pow]
  have n : (r : KC) ≠ 0 := by simpa using hr.ne'
  field_simp
  ring

def cap (p : Plane) (σ r B : K) (X : K4) :=
  KC.I * (p.circD (ℒ p (index σ r B)) σ (v p σ r B) X
    +(difZ p.A (X 3) 1 / p.A (X 3)) • scalar p σ r B X) / ((r ^ 2 : K) : KC)

theorem circ_v (X : K4) :
    p.circD (ℒ p (index σ r B)) σ (v p σ r B) X =
    KC.I * ((m p σ r B X) ^ 2 + d p σ (X 3)) * scalar p σ r B X := by
  rw [v_eq σ B hp hr,
    circ _ _ _ _ (((HasDifZ.const (KC.I / r)).mul (dm p σ r B X)).mul (dscalar σ B hp hr X))]
  have n : (r : KC) ≠ 0 := by simpa using hr.ne'
  field_simp
  ring

theorem cap_eq (X : K4) :
    cap p σ r B X = accel p σ r B X * scalar p σ r B X / (r : KC) ^ 2 := by
  rw [cap, circ_v σ B hp hr, KC.ofK_pow, KC.smul_def, KC.ofK_div]
  unfold accel
  push_cast
  ring_nf
  rw [KC.I_sq]
  ring

def k (r : K) := 2 * r ^ 2 / scale r

omit hp [PlaneTheory] [ElemTheory] in
theorem scale_pos : 0 < scale r :=
  mul_pos (K.sqrt_pos.mpr hr) LightTheory.hermite.zero_pos

theorem wave :
    G p σ r B = (k r : KC) • W p (index σ r B) := by
  ext X i j : 2
  let P := Plane.pol σ (p.A (X 3))
  change envelope p σ r B X * kernel p σ r B X i j =
    (k r : KC) * (scalar p σ r B X * (P i * P j / 2) +
      v p σ r B X / 2 * EE.sym P e i j + cap p σ r B X / 4 * EE.sym e e i j)
  rw [cap_eq σ B hp hr, v_eq σ B hp hr, basis σ B hp hr]
  simp only [EE.sym, Matrix.of_apply, kernel, k, P]
  push_cast
  have n : (r : KC) ≠ 0 := by simpa using hr.ne'
  have b : (scale r : KC) ≠ 0 := by simpa using (scale_pos hr).ne'
  field_simp; ring

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Lance.Ground
