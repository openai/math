module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums.Loom
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear

/-!
# Metric and empty-frame calculations for Drums

On a `Site` as in `Loom`:

* We give notation and basic laws for metric connections.
* Given regularity of the radial functions (a geodesic-chart calculation,
  kept separate), we set up the empty space frame and calculate its covariant
  derivatives.
* We set up a subalgebra of static expressions, containing all these
  fields and stable under derivative.

This is for both `FrameTheory` and the Yang–Mills reduction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums

set_option autoImplicit false

set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped TensorLinear

open ZoomCalc AxK Cal Site
open scoped Matrix Accounting

namespace Site

scoped notation "i4" => Fin 4
scoped notation "i3" => Fin 3
scoped notation "i5" => Fin 5
scoped notation "∂[" a "]" => Site.diff a
scoped notation "δ[" i "," j "]" => if i = j then 1 else 0
scoped notation "½" => algebraMap ℚ _ 2⁻¹

end Site

variable [Zoom] {S : Site}

/-! ## Metric -/

structure Fabric (S : Site) where
  g : i4 → i4 → S.R
  u : i4 → i4 → S.R
  g_sym (i j) : g i j = g j i
  gu (i j) : ∑ k, g i k * u j k = δ[i,j]

namespace Fabric

variable (m : Fabric S)

theorem u_sym (i j) : m.u i j = m.u j i := by
  calc
    _ = ∑ k, ∑ l, m.u i k * m.g k l * m.u j l := by tensor_linear over ℚ [m.gu]
    _ = _ := by tensor_linear over ℚ [m.g_sym, m.gu]

section
variable [ArcTheory]

def Γ (k i j) :=
  ½ * ∑ l, m.u k l * (∂[i] (m.g j l) + ∂[j] (m.g i l) - ∂[l] (m.g i j))

theorem Γ_sym (k i j) : m.Γ k i j = m.Γ k j i := by
  tensor_linear over ℚ unfolding [Γ] [dd% m.g_sym]

theorem Γ_low (i j k) :
    ∑ l, m.Γ l i j * m.g k l = ½ * (∂[i] (m.g j k) + ∂[j] (m.g i k) - ∂[k] (m.g i j)) := by
  tensor_linear over ℚ unfolding [Γ] [m.u_sym, m.gu]

theorem dg (i j k) :
    ∂[i] (m.g j k) = ∑ l, (m.Γ l i j * m.g k l + m.Γ l i k * m.g j l) := by
  tensor_linear over ℚ [m.Γ_low, dd% m.g_sym]

theorem Γ_unique (C : i4 → i4 → i4 → S.R)
    (sym : ∀ k i j, C k i j = C k j i)
    (compat : ∀ i j k, ∂[i] (m.g j k) = ∑ l, (C l i j * m.g k l + C l i k * m.g j l))
    (k i j) : m.Γ k i j = C k i j := by
  tensor_linear over ℚ unfolding [Γ] [compat, sym, m.g_sym, m.gu]

theorem du_raw (i j k) :
    ∂[i] (m.u j k) = -∑ l, ∑ p, m.u k l * ∂[i] (m.g l p) * m.u j p := by
  tensor_linear over ℚ [dd% m.gu => [0], m.g_sym, m.gu]

theorem du (i j k) :
    ∂[i] (m.u j k) = -∑ l, (m.Γ j i l * m.u k l + m.Γ k i l * m.u j l) := by
  tensor_linear over ℚ [m.du_raw, m.dg, m.g_sym, m.gu]

/-- Curvature: component p of R(i,j)k -/
def Rm (i j k p) :=
  ∂[i] (m.Γ p j k) - ∂[j] (m.Γ p i k) +
    ∑ l, (m.Γ p i l * m.Γ l j k - m.Γ p j l * m.Γ l i k)

/-- Derivative of log density -/
def tr (i) := ∑ k, m.Γ k i k

theorem tr_eq (i) :
    m.tr i = ½ * ∑ j, ∑ k, m.u j k * ∂[i] (m.g j k) := by
  tensor_linear over ℚ unfolding [tr, Γ] [m.u_sym]

theorem dtr [ZoomTheory] (i j) :
    ∂[i] (m.tr j) = ∂[j] (m.tr i) := by
  have e (a b c d) := diff_comm a (m.g c d) b
  tensor_linear over ℚ [dd% m.tr_eq, m.du_raw, m.u_sym, dd% m.g_sym, e]

end

end Fabric

namespace Site

/-! ## Reading tensor equations -/

namespace Point

-- Specialized versions to lighten simplification.

variable (p : S.Point) (u v : S.R)
theorem neg : p.ev (-u) = -p.ev u := map_neg ..
theorem zero : p.ev 0 = 0 := map_zero ..
theorem one : p.ev 1 = 1 := map_one ..
theorem numeral (n : ℕ) [n.AtLeastTwo] : p.ev ofNat(n) = ofNat(n) := map_ofNat ..
theorem add : p.ev (u+v) = p.ev u + p.ev v := map_add ..
theorem sub : p.ev (u-v) = p.ev u - p.ev v := map_sub ..
theorem mul : p.ev (u*v) = p.ev u * p.ev v := map_mul ..
theorem pow (n : ℕ) : p.ev (u^n) = (p.ev u)^n := map_pow ..
theorem sum {ι : Type} (s : Finset ι) (w : ι → S.R) :
    p.ev (∑ i ∈ s, w i) = ∑ i ∈ s, p.ev (w i) := map_sum ..
theorem coeff (q : ℚ) : p.ev (algebraMap ℚ _ q) = algebraMap ℚ _ q := p.ev.commutes ..

end Point

theorem Point.ev_ite (p : S.Point) (c : Prop) [Decidable c] (u v : S.R) :
    p.ev (if c then u else v) = if c then p.ev u else p.ev v := by split <;> rfl

open Lean.Parser.Tactic in
/-- Normalize evaluated tensor expressions; optionally from an
equation in the disc ring by applying the point evaluation to it. -/
scoped syntax &"reading" (" [" simpLemma,* "]")? (&" via " term:max term)? : tactic

open Lean.Parser.Tactic in
macro_rules
  | `(tactic| reading $[[$hs,*]]? $[via $p $h]?) => do
    let hs := hs.map (·.getElems) |>.getD #[]
    let via := p.isSome
    let loc? ← if via then some <$> `(location| at eq ⊢) else pure none
    let simpTac ← `(tactic| simp (config := { failIfUnchanged := false }) only
      [Point.neg, Point.zero, Point.one, Point.numeral, Point.add, Point.sub, Point.mul,
       Point.sum, Point.pow, Point.ev_ite, Point.coeff, Matrix.zero_apply, Matrix.one_apply,
       Matrix.of_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply,
       Matrix.smul_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Pi.zero_apply,
       Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
       smul_eq_mul, $hs,*] $[$loc?:location]?)
    match p,h with
    | some p, some h => `(tactic| (have eq := congrArg (Point.ev $p) $h; $simpTac; exact eq))
    | _, _ => `(tactic| $simpTac <;> try rfl)

variable {ι κ ν : Type}

theorem hol0 (f : S.Obj → KV 4 → K) {u : S.R}
    (e : ∀ (p : S.Point), p.ev u = f p.obj p.x) (o) :
    Hol (f o) (S.discAt o) := by
  intro v hv d
  exact (show Rep o u (fun x => f o x) from fun _ hx => e ⟨_,_,hx⟩).hol hv d

theorem hol1 (f : S.Obj → KV 4 → ι → K) {u : ι → S.R}
    (e : ∀ (p : S.Point) i, p.ev (u i) = f p.obj p.x i) (o) :
    Hol (f o) (S.discAt o) := by
  intro v hv d i
  exact (show Rep o (u i) (fun x => f o x i) from fun _ hx => e ⟨_,_,hx⟩ i).hol hv d

theorem hol2 (f : S.Obj → KV 4 → ι → κ → K) {u : ι → κ → S.R}
    (e : ∀ (p : S.Point) i j, p.ev (u i j) = f p.obj p.x i j) (o) :
    Hol (f o) (S.discAt o) := by
  intro v hv d i j
  exact (show Rep o (u i j) (fun x => f o x i j) from fun _ hx => e ⟨_,_,hx⟩ i j).hol hv d

theorem hol3 (f : S.Obj → KV 4 → ι → κ → ν → K) {u : ι → κ → ν → S.R}
    (e : ∀ (p : S.Point) i j k, p.ev (u i j k) = f p.obj p.x i j k) (o) :
    Hol (f o) (S.discAt o) := by
  intro v hv d i j k
  exact (show Rep o (u i j k) (fun x => f o x i j k) from fun _ hx => e ⟨_,_,hx⟩ i j k).hol hv d

variable [Finite ι] [Finite κ] [Finite ν]

theorem ev_diff0 [ArcTheory] (f : S.Obj → KV 4 → K) {u : S.R}
    (e : ∀ (p : S.Point), p.ev u = f p.obj p.x) (p : S.Point) (a) :
    p.ev (∂[a] u) = D a (f p.obj) p.x :=
  (show Rep p.obj u (f p.obj) from fun _ hx => e ⟨_,_,hx⟩).diff a p.mem

theorem ev_diff1 [ArcTheory] (f : S.Obj → KV 4 → ι → K) {u : ι → S.R}
    (e : ∀ (p : S.Point) i, p.ev (u i) = f p.obj p.x i) (p : S.Point) (a i) :
    p.ev (∂[a] (u i)) = D a (f p.obj) p.x i :=
  rep_diff1 (f p.obj) (u := u) (fun i _ hx => e ⟨_,_,hx⟩ i) a i p.mem

theorem ev_diff2 [ArcTheory] (f : S.Obj → KV 4 → ι → κ → K) {u : ι → κ → S.R}
    (e : ∀ (p : S.Point) i j, p.ev (u i j) = f p.obj p.x i j) (p : S.Point) (a i j) :
    p.ev (∂[a] (u i j)) = D a (f p.obj) p.x i j :=
  rep_diff2 (f p.obj) (u := u) (fun i j _ hx => e ⟨_,_,hx⟩ i j) a i j p.mem

theorem ev_diff3 [ArcTheory] (f : S.Obj → KV 4 → ι → κ → ν → K) {u : ι → κ → ν → S.R}
    (e : ∀ (p : S.Point) i j k, p.ev (u i j k) = f p.obj p.x i j k) (p : S.Point) (a i j k) :
    p.ev (∂[a] (u i j k)) = D a (f p.obj) p.x i j k :=
  rep_diff3 (f p.obj) (u := u) (fun i j k _ hx => e ⟨_,_,hx⟩ i j k) a i j k p.mem

end Site

namespace Fabric

def Shows (m : Fabric S) (g : S.Obj → KV 4 → Sq 4 K) : Prop :=
  ∀ (p : S.Point) i j, p.ev (m.g i j) = g p.obj p.x i j

namespace Shows

variable {m : Fabric S} {g : S.Obj → KV 4 → Sq 4 K} (h : m.Shows g)

include h

theorem ev (p : S.Point) (i j) : p.ev (m.g i j) = g p.obj p.x i j := h p i j

theorem hol (o) : Hol (g o) (S.discAt o) := hol2 g h o

theorem sym (p : S.Point) : (g p.obj p.x).IsSymm :=
  Matrix.IsSymm.ext fun i j => by reading [h.ev] via p m.g_sym j i

theorem mul (p : S.Point) :
    g p.obj p.x * Matrix.of (fun i j => p.ev (m.u j i)) = 1 := by
  ext i j
  reading [h.ev] via p m.gu i j

theorem det (p : S.Point) : (g p.obj p.x).det ≠ 0 := by
  intro e
  have hh := congrArg Matrix.det (h.mul p)
  rw [Matrix.det_mul, e, zero_mul, Matrix.det_one] at hh
  exact zero_ne_one hh

theorem inv (p : S.Point) (i j) : p.ev (m.u i j) = (g p.obj p.x)⁻¹ i j := by
  rw [Matrix.inv_eq_right_inv (h.mul p), m.u_sym]
  rfl

theorem ev_dg [ArcTheory] (p : S.Point) (i j k) :
    p.ev (∂[i] (m.g j k)) = D i (g p.obj) p.x j k :=
  ev_diff2 g h _ _ _ _

theorem gamma [ArcTheory] (p : S.Point) (k i j) :
    p.ev (m.Γ k i j) = Drum.gamma (g p.obj) p.x k i j := by
  reading [Γ, h.ev_dg, h.inv]

end Shows
end Fabric

/-! ## Ground for the empty metric

The primary scalars on each disc are the marker rate and spin,
the coordinate radius r, spherical direction N, conformal factor Ω,
sine sn, and some inverses. All belong to our ring of fields.
`ev_*` lemmas give the corresponding expressions at individual
points, so that we can read field equations as numerical equations
with the tactic `reading`.
-/

/-- Radial regularity and derivative laws on a region -/
structure Round (d : Drum K) (s : Set (KV 4)) : Prop where
  loc {x} : x ∈ s → d.RegularAt x
  radius : Hol srad s
  radiusInv : Hol (fun x => (srad x)⁻¹) s
  sin : Hol (fun x => K.sin (srad x)) s
  cos : Hol omega s
  sinInv : Hol (fun x => (K.sin (srad x))⁻¹) s
  unit {x} : x ∈ s → sdir x ⬝ᵥ sdir x = 1
  d_radius {x} : x ∈ s → ∀ i, D i srad x = dr x i
  d_sin {x} : x ∈ s → ∀ i, D i (fun y => K.sin (srad y)) x = omega x * dr x i
  d_cos {x} : x ∈ s → ∀ i, D i omega x = -K.sin (srad x) * dr x i

theorem Round.mono {d s t} (h : Round d s) (k : t ⊆ s) : Round d t :=
  ⟨fun hx => h.loc (k hx), h.radius.mono k, h.radiusInv.mono k, h.sin.mono k, h.cos.mono k,
    h.sinInv.mono k, fun hx => h.unit (k hx), fun hx => h.d_radius (k hx),
    fun hx => h.d_sin (k hx), fun hx => h.d_cos (k hx)⟩

structure Ground (S : Site) where
  d : S.Obj → Drum K
  round (o) : Round (d o) (S.discAt o)

namespace Ground
open Wall

variable (b : Ground S)

theorem loc (p : S.Point) : (b.d p.obj).RegularAt p.x := (b.round _).loc p.mem

def empty (o : S.Obj) : Kit := ⟨b.d o, 0, 0⟩

theorem hol_coord (s) (l : i3) : Hol (fun x : KV 4 => x l.succ) s :=
  fun _ h _ => h l.succ

theorem base_hol {v} (h : Basic v) (o) : Hol (v (b.empty o)) (S.discAt o) := by
  let r := b.round o
  cases h with
  | rate | rate_inv | spin => exact .const _
  | sdir l => exact r.radiusInv.mul (hol_coord _ l)
  | srad => exact r.radius
  | srad_inv => exact r.radiusInv
  | omega => exact r.cos
  | sin => exact r.sin
  | sin_inv => exact r.sinInv

def base {v} (h : Basic v) : S.R := S.lift _ (b.base_hol h)

theorem ev_base {v} (h : Basic v) (p : S.Point) :
    p.ev (b.base h) = v (b.empty p.obj) p.x := by rw [base, ev_lift]

theorem codes_base (k : S.Obj → Kit) (e : ∀ o, (k o).d = b.d o)
    {v} (h : Basic v) : Codes k (b.base h) v := by
  intro o x hx
  rw [base, ev_lift]
  change v (b.empty o) x = v (k o) x
  cases h <;> simp [empty, e]

def rate := b.base .rate
def irate := b.base .rate_inv
def spin := b.base .spin
def N (l : i3) := b.base (.sdir l)
def r := b.base .srad
def ir := b.base .srad_inv
def Ω := b.base .omega
def sn := b.base .sin
def isn := b.base .sin_inv

section
variable (p : S.Point)
theorem ev_rate : p.ev b.rate = (b.d p.obj).rate := b.ev_base .rate p
theorem ev_irate : p.ev b.irate = (b.d p.obj).rate⁻¹ := b.ev_base .rate_inv p
theorem ev_spin : p.ev b.spin = (b.d p.obj).spin := b.ev_base .spin p
theorem ev_N (l) : p.ev (b.N l) = sdir p.x l := b.ev_base (.sdir l) p
theorem ev_r : p.ev b.r = srad p.x := b.ev_base .srad p
theorem ev_ir : p.ev b.ir = (srad p.x)⁻¹ := b.ev_base .srad_inv p
theorem ev_Ω : p.ev b.Ω = omega p.x := b.ev_base .omega p
theorem ev_sn : p.ev b.sn = K.sin (srad p.x) := b.ev_base .sin p
theorem ev_isn : p.ev b.isn = (K.sin (srad p.x))⁻¹ := b.ev_base .sin_inv p
end

/-! ## Frame components

In this calculation we use
* coframe: time (display dt); radial (dr); angle (display angular differential,
  in turning axes);
* dual frame: tick (display time vector); radial; tang (unit-sphere tangent frame).

So the blank metric is radial² − time² + sn² angle². Its inverse
and connection follow from the duality relations. For the connection,
we derive the covariant derivatives of the coframe by checking a
candidate Christoffel formula (compatibility with the metric). Then
`lc_time` says the covariant derivative of time is zero;
`lc_radial` gives the covariant derivative of radial as sn Ω angle²;
`lc_angle` gives the one for angle.
-/

-- Constant coordinate selectors. We include the ground in their
-- signatures to keep tensor notation uniform.

def clock (_ : Ground S) (i : i4) : S.R := δ[i,0]
def sp (_ : Ground S) (l : i3) (i : i4) : S.R := δ[i,l.succ]

def turn (l m : i3) :=
  b.spin * (δ[l,1] * δ[m,0] - δ[l,0] * δ[m,1])

def vel (l) := ∑ m, b.turn l m * b.N m

def time (i) := b.rate * b.clock i

def radial (i) := ∑ l, b.N l * b.sp l i

def n (i) := -b.radial i

def Q (l m) := δ[l,m] - b.N l * b.N m

def angle (l i) :=
  b.ir * (b.sp l i - b.N l * b.radial i) + b.vel l * b.clock i

def tick (i) := b.irate * (b.clock i - b.r * ∑ l, b.vel l * b.sp l i)

def tang (l i) := b.r * (b.sp l i - b.N l * b.radial i)

def angular (i j) := ∑ l, b.angle l i * b.angle l j

def blank (i j) :=
  b.radial i * b.radial j - b.time i * b.time j + b.sn * b.sn * b.angular i j

def inv (i j) :=
  b.radial i * b.radial j - b.tick i * b.tick j +
    b.isn * b.isn * ∑ l, b.tang l i * b.tang l j

section
variable (p : S.Point)

theorem ev_clock (i) : p.ev (b.clock i) = dt i := by
  fin_cases i <;> simp [clock, dt]

theorem ev_sp (l i) : p.ev (b.sp l i) = δ[i,l.succ] := by
  reading [sp]

theorem ev_time (i) : p.ev (b.time i) = (b.d p.obj).dtime i := by
  fin_cases i <;> simp [time, b.ev_clock, b.ev_rate, dt, Drum.dtime]

theorem ev_radial (i) : p.ev (b.radial i) = dr p.x i := by
  cases i using Fin.cases <;>
    simp [radial, b.ev_sp, b.ev_N, dr, Ne.symm (Fin.succ_ne_zero _)]
  rfl

theorem ev_turn (l m) : p.ev (b.turn l m) = (b.d p.obj).turn l m := by
  reading [turn, b.ev_spin, Drum.turn]
  congr 1
  fin_cases l <;> fin_cases m <;> simp [rotGen]

theorem ev_vel (l) :
    p.ev (b.vel l) = ((b.d p.obj).turn *ᵥ sdir p.x) l := by
  reading [vel, b.ev_turn, b.ev_N]

theorem ev_angle (l i) :
    p.ev (b.angle l i) = (b.d p.obj).dangle p.x l i := by
  cases i using Fin.cases <;>
    simp [angle, b.ev_sp, b.ev_N, b.ev_vel, clock, b.ev_radial, b.ev_ir, dr,
      Drum.dangle, Drum.dangleAlg, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero _)]
  simp only [eq_comm (a := l), div_eq_inv_mul]
  rfl

theorem ev_Q (l m) : p.ev (b.Q l m) = roundQ p.x l m := by
  reading [Q, roundQ, b.ev_N]

theorem ev_tang (l i) : p.ev (b.tang l i) = tangent p.x l i := by
  cases i using Fin.cases <;>
    simp [tang, b.ev_sp, b.ev_N, b.ev_radial, b.ev_r, dr, tangent, roundQ, Matrix.one_apply,
      Ne.symm (Fin.succ_ne_zero _)]
  left
  simp only [eq_comm (a := l)]
  rfl

theorem ev_angular (i j) :
    p.ev (b.angular i j) = ((b.d p.obj).dangle p.x)ᵀ i ⬝ᵥ ((b.d p.obj).dangle p.x)ᵀ j := by
  reading [angular, b.ev_angle]

theorem ev_blank (i j) : p.ev (b.blank i j) = (b.d p.obj).blank p.x i j := by
  reading [blank, Drum.blank, Drum.reference, b.ev_time, b.ev_radial, b.ev_angular, b.ev_sn,
    pow_two]

theorem r_vel (l) :
    srad p.x * p.ev (b.vel l) = (b.d p.obj).spin * axis p.x l.succ := by
  have hx : srad p.x • sdir p.x = ksp p.x :=
    smul_inv_smul₀ (b.loc p).radius.ne' _
  rw [b.ev_vel, ← smul_eq_mul, ← Pi.smul_apply, ← Matrix.mulVec_smul, hx,
    Drum.turn, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  congr 1
  fin_cases l <;> simp [Matrix.mulVec, dotProduct, rotGen, Fin.sum_univ_three, axis] <;> rfl

theorem ev_tick (i) : p.ev (b.tick i) = Wall.tick (b.d p.obj) p.x i := by
  reading [tick, Wall.tick, b.ev_sp, b.ev_clock, b.ev_r, b.ev_irate]
  cases i using Fin.cases <;>
    simp [Ne.symm (Fin.succ_ne_zero _), b.r_vel]
  simp [axis]

end

/-! ## Empty frame metric -/

theorem rate_irate : b.rate * b.irate = 1 := by
  apply Site.ext
  intro p
  reading [b.ev_rate, b.ev_irate]
  exact mul_inv_cancel₀ (b.loc p).rate

theorem r_ir : b.r * b.ir = 1 := by
  apply Site.ext
  intro p
  reading [b.ev_r, b.ev_ir]
  exact mul_inv_cancel₀ (b.loc p).radius.ne'

theorem sn_isn : b.sn * b.isn = 1 := by
  apply Site.ext
  intro p
  reading [b.ev_sn, b.ev_isn]
  exact mul_inv_cancel₀ (b.loc p).sin

theorem sn_sq : b.sn * b.sn + b.Ω * b.Ω = 1 := by
  apply Site.ext
  intro p
  reading [b.ev_sn, b.ev_Ω]
  simpa only [sq, omega] using K.sin_sq_add_cos_sq (srad p.x)

theorem N_N : ∑ l, b.N l * b.N l = 1 := by
  apply Site.ext
  intro p
  reading [b.ev_N]
  exact (b.round _).unit p.mem

theorem sp_sp (l m) : ∑ i, b.sp l i * b.sp m i = δ[l,m] := by
  simp [sp]
  simp only [eq_comm]

theorem sp_clock (l) : ∑ i, b.sp l i * b.clock i = 0 := by
  simp [sp, clock, Ne.symm (Fin.succ_ne_zero _)]

theorem clock_clock : ∑ i, b.clock i * b.clock i = 1 := by
  simp [clock]

theorem sp_sp' (i j) : ∑ l, b.sp l i * b.sp l j = δ[i,j] - b.clock i * b.clock j := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [sp, clock, Ne.symm (Fin.succ_ne_zero _)]

theorem turn_skew (l m) : b.turn l m = -b.turn m l := by
  tensor_linear over ℚ unfolding [turn]

theorem vel_N : ∑ l, b.vel l * b.N l = 0 := by
  tensor_linear over ℚ unfolding [vel] [b.turn_skew]

theorem sp_radial (l) : ∑ i, b.sp l i * b.radial i = b.N l := by
  tensor_linear over ℚ unfolding [radial] [b.sp_sp]

theorem clock_radial : ∑ i, b.clock i * b.radial i = 0 := by
  tensor_linear over ℚ unfolding [radial] [b.sp_clock]

theorem radial_radial : ∑ i, b.radial i * b.radial i = 1 := by
  tensor_linear over ℚ unfolding [radial] [b.sp_sp, b.N_N]

theorem time_tick : ∑ i, b.time i * b.tick i = 1 := by
  tensor_linear over ℚ unfolding [time, tick] [b.sp_clock, b.clock_clock, b.rate_irate]

theorem time_radial : ∑ i, b.time i * b.radial i = 0 := by
  tensor_linear over ℚ unfolding [time] [b.clock_radial]

theorem time_tang (l) : ∑ i, b.time i * b.tang l i = 0 := by
  tensor_linear over ℚ unfolding [time, tang] [b.sp_clock, b.clock_radial]

theorem radial_tick : ∑ i, b.radial i * b.tick i = 0 := by
  tensor_linear over ℚ unfolding [tick] [b.clock_radial, b.sp_radial, b.vel_N]

theorem radial_tang (l) : ∑ i, b.radial i * b.tang l i = 0 := by
  tensor_linear over ℚ unfolding [tang] [b.sp_radial, b.radial_radial]

theorem angle_radial (l) : ∑ i, b.angle l i * b.radial i = 0 := by
  tensor_linear over ℚ unfolding [angle] [b.sp_radial, b.radial_radial, b.clock_radial]

theorem angle_sp (l m) : ∑ i, b.angle l i * b.sp m i = b.ir * b.Q l m := by
  tensor_linear over ℚ unfolding [angle, Q] [b.sp_sp, b.sp_radial, b.sp_clock]

theorem angle_clock (l) : ∑ i, b.angle l i * b.clock i = b.vel l := by
  tensor_linear over ℚ unfolding [angle] [b.sp_clock, b.clock_radial, b.clock_clock]

theorem angle_tick (l) : ∑ i, b.angle l i * b.tick i = 0 := by
  tensor_linear over ℚ unfolding [tick] [b.angle_clock, b.angle_sp, formula% b.Q, b.vel_N, b.r_ir]

theorem Q_sym (l m) : b.Q l m = b.Q m l := by
  tensor_linear over ℚ unfolding [Q]

theorem angle_tang (l m) : ∑ i, b.angle l i * b.tang m i = b.Q m l := by
  tensor_linear over ℚ unfolding [tang] [b.angle_sp, b.angle_radial, b.r_ir, b.Q_sym]

theorem angle_N (i) : ∑ l, b.angle l i * b.N l = 0 := by
  tensor_linear over ℚ unfolding [angle] [b.N_N, b.vel_N, formula% b.radial => [1]]

theorem tang_N (i) : ∑ l, b.tang l i * b.N l = 0 := by
  tensor_linear over ℚ unfolding [tang] [b.N_N, formula% b.radial => [1]]

theorem split (i j) :
    b.tick i * b.time j + b.radial i * b.radial j +
      (∑ l, b.tang l i * b.angle l j) = δ[i,j] := by
  tensor_linear over ℚ unfolding [tick, time, tang, angle]
    [b.N_N, formula% b.radial => [1], b.r_ir, b.vel_N, b.rate_irate, b.sp_sp']

theorem blank_tick (i) : ∑ j, b.blank i j * b.tick j = -b.time i := by
  tensor_linear over ℚ unfolding [blank, angular] [b.time_tick, b.radial_tick, b.angle_tick]

theorem blank_radial (i) : ∑ j, b.blank i j * b.radial j = b.radial i := by
  tensor_linear over ℚ unfolding [blank, angular] [b.time_radial, b.radial_radial, b.angle_radial]

theorem blank_tang (i l) : ∑ j, b.blank i j * b.tang l j = b.sn ^ 2 * b.angle l i := by
  tensor_linear over ℚ unfolding [blank, angular]
    [b.time_tang, b.radial_tang, b.angle_tang, formula% b.Q, b.angle_N]

theorem blank_sym (i j) : b.blank i j = b.blank j i := by
  tensor_linear over ℚ unfolding [blank, angular]

theorem blank_inv (i j) : ∑ k, b.blank i k * b.inv j k = δ[i,j] := by
  tensor_linear over ℚ unfolding [inv]
    [b.blank_tick, b.blank_radial, b.blank_tang, b.sn_isn, b.split]

def fabric : Fabric S :=
  ⟨b.blank, b.inv, b.blank_sym, b.blank_inv⟩

theorem shows : b.fabric.Shows (fun o => (b.d o).blank) := b.ev_blank

theorem ev_inv (p : S.Point) (i j) :
    p.ev (b.inv i j) = ((b.d p.obj).blank p.x)⁻¹ i j :=
  b.shows.inv ..

section

/-! ### Differentiating the frame -/

variable [ArcTheory]

theorem d_clock (i j) : ∂[i] (b.clock j) = 0 := diff_delta ..
theorem d_sp (i l j) : ∂[i] (b.sp l j) = 0 := diff_delta ..

theorem d_rate (i) : ∂[i] b.rate = 0 :=
  Site.ext fun p => (ev_diff0 (fun o _ => (b.d o).rate) b.ev_rate p i).trans <|
    (difZ_const ..).trans p.zero.symm

theorem d_irate (i) : ∂[i] b.irate = 0 :=
  Site.ext fun p => (ev_diff0 (fun o _ => (b.d o).rate⁻¹) b.ev_irate p i).trans <|
    (difZ_const ..).trans p.zero.symm

theorem d_spin (i) : ∂[i] b.spin = 0 :=
  Site.ext fun p => (ev_diff0 (fun o _ => (b.d o).spin) b.ev_spin p i).trans <|
    (difZ_const ..).trans p.zero.symm

theorem d_r (i) : ∂[i] b.r = b.radial i := by
  apply Site.ext
  intro p
  rw [b.ev_radial, ev_diff0 (fun _ => srad) b.ev_r]
  exact (b.round _).d_radius p.mem i

theorem d_sn (i) : ∂[i] b.sn = b.Ω * b.radial i := by
  apply Site.ext
  intro p
  rw [map_mul, b.ev_radial, b.ev_Ω, ev_diff0 (fun _ x => K.sin (srad x)) b.ev_sn]
  exact (b.round _).d_sin p.mem i

theorem d_Ω (i) : ∂[i] b.Ω = -b.sn * b.radial i := by
  apply Site.ext
  intro p
  rw [map_mul, map_neg, b.ev_radial, b.ev_sn, ev_diff0 (fun _ => omega) b.ev_Ω]
  exact (b.round _).d_cos p.mem i

theorem d_N_mul (i l) :
    b.r * ∂[i] (b.N l) = b.sp l i - b.N l * b.radial i := by
  have ev (p : S.Point) : p.ev (b.r * b.N l) = p.x l.succ := by
    rw [map_mul, b.ev_r, b.ev_N, sdir, Pi.smul_apply, smul_eq_mul,
      mul_inv_cancel_left₀ (b.loc p).radius.ne']
    rfl
  have der : ∂[i] (b.r * b.N l) = b.sp l i := by
    apply Site.ext
    intro p
    rw [b.ev_sp, ev_diff0 (fun _ x => x l.succ) ev]
    let v : KV 4 := Pi.single i 1
    have h : HasDifZ (fun x => x) p.x v v := .id
    have hh : HasDifZ (fun x : KV 4 => x l.succ) p.x v (v l.succ) :=
      h.apply l.succ
    refine hh.difZ.trans ?_
    simp [v, Pi.single_apply, eq_comm]
  rw [diff_mul, b.d_r, mul_comm (b.radial i)] at der
  exact eq_sub_of_add_eq' der

theorem d_N_raw (i l) :
    ∂[i] (b.N l) = b.ir * (b.sp l i - b.N l * b.radial i) := by
  rw [← b.d_N_mul, ← mul_assoc, mul_comm b.ir, b.r_ir, one_mul]

theorem d_N (i l) :
    ∂[i] (b.N l) = b.angle l i - b.clock i * ∑ m, b.turn l m * b.N m := by
  rw [b.d_N_raw, angle, vel, mul_comm _ (b.clock i), add_sub_cancel_right]

private theorem diff_inv {u v : S.R} (h : u * v = 1) (i : i4) :
    ∂[i] v = -v * (∂[i] u * v) := by
  rw [← neg_eq_of_add_eq_zero_left ((dd% h) i), neg_mul_neg, ← mul_assoc, mul_comm v, h, one_mul]

theorem d_ir (i) : ∂[i] b.ir = -b.ir * (b.radial i * b.ir) := by rw [diff_inv b.r_ir, b.d_r]

theorem d_isn (i) : ∂[i] b.isn = -b.isn * (b.Ω * b.radial i * b.isn) := by
  rw [diff_inv b.sn_isn, b.d_sn]

theorem d_turn (i l m) : ∂[i] (b.turn l m) = 0 := by
  simp only [turn, diff_mul, diff_sub, diff_delta, b.d_spin, mul_zero, zero_mul, add_zero, sub_self]

theorem d_time (i j) : ∂[i] (b.time j) = 0 := by
  simp only [time, diff_mul, b.d_rate, b.d_clock, zero_mul, mul_zero, add_zero]

/-- Rotating derivative of d(angle). -/
def da (i l j) :=
  ∂[i] (b.angle l j) + b.clock i * ∑ m, b.turn l m * b.angle m j

theorem da_N (i j) : ∑ l, b.da i l j * b.N l = -b.angular i j := by
  tensor_linear over ℚ unfolding [da, angular] [dd% b.angle_N, b.d_N, b.turn_skew]

theorem da_sym [ZoomTheory] (i l j) :
    b.da i l j = b.da j l i := by
  have h (k m a) := diff_comm k (b.N m) a
  tensor_linear over ℚ unfolding [da]
    [dd% b.d_N => [1], h, b.d_clock, b.d_turn, b.d_N]

theorem radial_sym [ZoomTheory] (i j) :
    ∂[i] (b.radial j) = ∂[j] (b.radial i) := by
  rw [← b.d_r, ← b.d_r, diff_comm]

def radialCoeff (i j) :=
  ∂[i] (b.radial j) - b.sn * b.Ω * b.angular i j

def angleCoeff (i j l) :=
  b.da i l j + b.N l * b.angular i j +
    b.Ω * b.isn * (b.radial i * b.angle l j + b.radial j * b.angle l i)

theorem angleCoeff_N (i j) : ∑ l, b.angleCoeff i j l * b.N l = 0 := by
  tensor_linear over ℚ unfolding [angleCoeff] [b.da_N, b.N_N, b.angle_N]

def gammaCandidate (k i j) :=
  b.radial k * b.radialCoeff i j + ∑ l, b.tang l k * b.angleCoeff i j l

omit [ArcTheory] in
theorem angular_sym (i j) : b.angular i j = b.angular j i := by
  tensor_linear over ℚ unfolding [angular]

theorem gammaCandidate_sym [ZoomTheory] (k i j) :
    b.gammaCandidate k i j = b.gammaCandidate k j i := by
  tensor_linear over ℚ unfolding [gammaCandidate, radialCoeff, angleCoeff]
    [b.angular_sym, b.radial_sym, b.da_sym]

theorem d_angular (i j k) :
    ∂[i] (b.angular j k) = ∑ l, (b.da i l j * b.angle l k + b.da i l k * b.angle l j) := by
  tensor_linear over ℚ unfolding [da] [dd% formula% b.angular, b.turn_skew]

theorem gammaCandidate_low (i j k) :
    ∑ p, b.gammaCandidate p i j * b.blank k p =
      b.radial k * b.radialCoeff i j + b.sn ^ 2 * ∑ l, b.angle l k * b.angleCoeff i j l := by
  tensor_linear over ℚ unfolding [gammaCandidate] [b.blank_radial, b.blank_tang]

theorem compat (i j k) :
    ∂[i] (b.blank j k) =
      ∑ p, (b.gammaCandidate p i j * b.blank k p + b.gammaCandidate p i k * b.blank j p) := by
  tensor_linear over ℚ unfolding [radialCoeff, angleCoeff]
    [dd% formula% b.blank, b.d_time, b.d_sn, b.d_angular,
      b.gammaCandidate_low, b.angle_N, b.sn_isn, formula% b.angular]

/-- Empty Christoffels. -/
def lc := b.fabric.Γ

theorem ev_lc (p : S.Point) (k i j) :
    p.ev (b.lc k i j) = Drum.gamma (b.d p.obj).blank p.x k i j :=
  b.shows.gamma ..

theorem lc_sym (k i j) : b.lc k i j = b.lc k j i := b.fabric.Γ_sym ..

theorem d_blank (i j k) :
    ∂[i] (b.blank j k) = ∑ l, (b.lc l i j * b.blank k l + b.lc l i k * b.blank j l) :=
  b.fabric.dg ..

theorem d_inv (i j k) :
    ∂[i] (b.inv j k) = -∑ l, (b.lc j i l * b.inv k l + b.lc k i l * b.inv j l) :=
  b.fabric.du ..

variable [ZoomTheory]

theorem lc_eq (k i j) : b.lc k i j = b.gammaCandidate k i j :=
  b.fabric.Γ_unique _ b.gammaCandidate_sym b.compat ..

theorem lc_time (i j) : ∑ k, b.lc k i j * b.time k = 0 := by
  tensor_linear over ℚ unfolding [gammaCandidate] [b.lc_eq, b.time_radial, b.time_tang]

theorem lc_radial (i j) : ∑ k, b.lc k i j * b.radial k = b.radialCoeff i j := by
  tensor_linear over ℚ unfolding [gammaCandidate] [b.lc_eq, b.radial_radial, b.radial_tang]

theorem lc_angle (i j l) : ∑ k, b.lc k i j * b.angle l k = b.angleCoeff i j l := by
  tensor_linear over ℚ unfolding [gammaCandidate, Q]
    [b.lc_eq, b.angle_radial, b.angle_tang, b.angleCoeff_N]

end

theorem inv_sym (i j) : b.inv i j = b.inv j i := b.fabric.u_sym ..

end Ground

theorem difZ_eq [ArcTheory]
    {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : KV 4 → A} {x} (h : HolAt f x) (v : KV 4) :
    difZ f x v = ∑ i, v i • D i f x := by
  have he : (∑ i, v i • Pi.single i 1 : KV 4) = v := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv => lhs; rw [← he]
  rw [h.difZ_dir_sum]
  simp_rw [h.difZ_dir_smul]
  rfl

namespace Ground

/-! ## Reading off the empty frame equations -/

open Wall
variable (b : Ground S)

theorem difZ_sdir [ArcTheory] (p : S.Point) (v) :
    difZ sdir p.x v = (b.d p.obj).dangle p.x *ᵥ v - (v 0) • ((b.d p.obj).turn *ᵥ sdir p.x) := by
  have h := holAt_of_hol (hol1 (fun _ => sdir) b.ev_N _) p.mem
  have e (i : i4) (l : i3) : D i sdir p.x l =
      (b.d p.obj).dangle p.x l i - δ[i,0] * ((b.d p.obj).turn *ᵥ sdir p.x) l := by
    reading [ev_diff1 (fun _ => sdir) b.ev_N, b.ev_angle, clock, b.ev_turn, b.ev_N] via p b.d_N i l
  rw [difZ_eq h]
  funext l
  simp [Finset.sum_apply, e, mul_sub, Finset.sum_sub_distrib, Matrix.mulVec, dotProduct, mul_comm]

theorem emptyFrame [ArcTheory] [ZoomTheory] (p : S.Point) :
    (b.d p.obj).EmptyFrame p.x where
  near := mem_nhdsZ.mp (Filter.mem_of_superset (mem_nhds p.mem) (fun _ hx => (b.round _).loc hx))
  blankHol := holAt_of_hol (b.shows.hol _) p.mem
  dangleHol := holAt_of_hol (hol2 (fun o => (b.d o).dangle) b.ev_angle _) p.mem
  difZ_sdir := b.difZ_sdir p
  time_tick := by reading [b.ev_time, b.ev_tick] via p b.time_tick
  time_dr := by reading [b.ev_time, b.ev_radial] via p b.time_radial
  time_tangent i := by reading [b.ev_time, b.ev_tang] via p b.time_tang i
  dr_tick := by reading [b.ev_radial, b.ev_tick] via p b.radial_tick
  dr_dr := by reading [b.ev_radial] via p b.radial_radial
  dr_tangent i := by reading [b.ev_radial, b.ev_tang] via p b.radial_tang i
  angle_tick := funext fun l => by reading [b.ev_angle, b.ev_tick] via p b.angle_tick l
  angle_dr := funext fun l => by reading [b.ev_angle, b.ev_radial] via p b.angle_radial l
  angle_tangent i := funext fun l => by reading [b.ev_angle, b.ev_tang, b.ev_Q] via p b.angle_tang l i
  angle_sdir := funext fun i => by reading [b.ev_angle, b.ev_N] via p b.angle_N i
  tangent_sdir := funext fun i => by reading [b.ev_tang, b.ev_N] via p b.tang_N i
  split := by
    ext i j
    reading [b.ev_tick, b.ev_time, b.ev_radial, b.ev_tang, b.ev_angle] via p b.split i j
  det := b.shows.det p
  symm := b.shows.sym p
  blank_tick := funext fun i => by reading [b.ev_blank, b.ev_tick, b.ev_time] via p b.blank_tick i
  blank_dr := funext fun i => by reading [b.ev_blank, b.ev_radial] via p b.blank_radial i
  blank_tangent l := funext fun i => by
    reading [b.ev_blank, b.ev_tang, b.ev_angle, b.ev_sn] via p b.blank_tang i l
  blank_inv := by
    ext i j
    rw [← b.ev_inv]
    reading [inv, b.ev_radial, b.ev_tick, b.ev_isn, b.ev_tang, sq]
  gamma_time i j := by reading [b.ev_lc, b.ev_time] via p b.lc_time i j
  gamma_dr i j := by
    apply sub_eq_iff_eq_add'.mpr
    apply Eq.symm
    apply eq_sub_iff_add_eq.mp
    reading [b.ev_lc, b.ev_radial, radialCoeff, ev_diff1 (fun _ => dr) b.ev_radial,
      b.ev_sn, b.ev_Ω, b.ev_angular] via p b.lc_radial i j
  gamma_angle i j l := by
    rw [neg_mul, div_eq_mul_inv]
    have key {u v w t : K} (h : v = u + w + t) : u - v = -w - t := by rw [h]; abel
    apply key
    reading [b.ev_lc, b.ev_angle, b.ev_radial, angleCoeff, da, b.ev_clock, b.ev_turn, b.ev_N,
      ev_diff2 (fun o => (b.d o).dangle) b.ev_angle, b.ev_Ω, b.ev_isn, b.ev_angular]
      via p b.lc_angle i j l

/-! ## Static expressions -/

/-- Subalgebra generated by the static scalars (`Basic` in the reduction contract). -/
inductive Static : S.R → Prop
  | base {v} (h : Basic v) : Static (b.base h)
  | rat (q : ℚ) : Static (algebraMap ℚ _ q)
  | add {u v} : Static u → Static v → Static (u+v)
  | mul {u v} : Static u → Static v → Static (u*v)
  | neg {u} : Static u → Static (-u)

def fixed : Scale ℕ S.R where
  cost _ := b.Static
  zero := by simpa only [map_zero] using Static.rat (b := b) 0
  rat := Static.rat
  add := Static.add
  neg := Static.neg
  mul := Static.mul
  mono h _ := h

theorem fixed_rate : b.fixed.cost 0 b.rate := Static.base _
theorem fixed_irate : b.fixed.cost 0 b.irate := Static.base _
theorem fixed_spin : b.fixed.cost 0 b.spin := Static.base _
theorem fixed_N (l) : b.fixed.cost 0 (b.N l) := Static.base _
theorem fixed_r : b.fixed.cost 0 b.r := Static.base _
theorem fixed_ir : b.fixed.cost 0 b.ir := Static.base _
theorem fixed_Ω : b.fixed.cost 0 b.Ω := Static.base _
theorem fixed_sn : b.fixed.cost 0 b.sn := Static.base _
theorem fixed_isn : b.fixed.cost 0 b.isn := Static.base _

theorem fixed_clock (i) : b.fixed.cost 0 (b.clock i) := by
  unfold clock
  billing

theorem fixed_sp (l i) : b.fixed.cost 0 (b.sp l i) := by
  unfold sp
  billing

theorem fixed_turn (l m) : b.fixed.cost 0 (b.turn l m) := by
  unfold turn
  billing [b.fixed_spin]

theorem fixed_vel (l) : b.fixed.cost 0 (b.vel l) := by
  unfold vel
  billing [b.fixed_turn, b.fixed_N]

theorem fixed_time (i) : b.fixed.cost 0 (b.time i) := by
  unfold time
  billing [b.fixed_rate, b.fixed_clock]

theorem fixed_radial (i) : b.fixed.cost 0 (b.radial i) := by
  unfold radial
  billing [b.fixed_N, b.fixed_sp]

theorem fixed_n (i) : b.fixed.cost 0 (b.n i) := by
  unfold n
  billing [b.fixed_radial]

theorem fixed_Q (l m) : b.fixed.cost 0 (b.Q l m) := by
  unfold Q
  billing [b.fixed_N]

theorem fixed_angle (l i) : b.fixed.cost 0 (b.angle l i) := by
  unfold angle
  billing [b.fixed_ir, b.fixed_sp, b.fixed_N, b.fixed_radial, b.fixed_vel, b.fixed_clock]

theorem fixed_tick (i) : b.fixed.cost 0 (b.tick i) := by
  unfold tick
  billing [b.fixed_irate, b.fixed_clock, b.fixed_r, b.fixed_vel, b.fixed_sp]

theorem fixed_tang (l i) : b.fixed.cost 0 (b.tang l i) := by
  unfold tang
  billing [b.fixed_r, b.fixed_sp, b.fixed_N, b.fixed_radial]

theorem fixed_angular (i j) : b.fixed.cost 0 (b.angular i j) := by
  unfold angular
  billing [b.fixed_angle]

theorem fixed_blank (i j) : b.fixed.cost 0 (b.blank i j) := by
  unfold blank
  billing [b.fixed_radial, b.fixed_time, b.fixed_sn, b.fixed_angular]

theorem fixed_inv (i j) : b.fixed.cost 0 (b.inv i j) := by
  unfold inv
  billing [b.fixed_radial, b.fixed_tick, b.fixed_isn, b.fixed_tang]

section
variable [ArcTheory]

theorem fixed_diff_base {v} (h : Basic v) (i) :
    b.fixed.cost 0 (∂[i] (b.base h)) := by
  cases h with
  | rate => rw [← rate, b.d_rate]; exact b.fixed.zero
  | rate_inv => rw [← irate, b.d_irate]; exact b.fixed.zero
  | spin => rw [← spin, b.d_spin]; exact b.fixed.zero
  | sdir l =>
    rw [← N, b.d_N_raw]
    billing [b.fixed_ir, b.fixed_sp, b.fixed_N, b.fixed_radial]
  | srad => rw [← r, b.d_r]; exact b.fixed_radial i
  | srad_inv =>
    rw [← ir, b.d_ir]
    billing [b.fixed_ir, b.fixed_radial]
  | omega =>
    rw [← Ω, b.d_Ω]
    billing [b.fixed_sn, b.fixed_radial]
  | sin =>
    rw [← sn, b.d_sn]
    billing [b.fixed_Ω, b.fixed_radial]
  | sin_inv =>
    rw [← isn, b.d_isn]
    billing [b.fixed_isn, b.fixed_Ω, b.fixed_radial]

theorem fixed_diff (i m u) (h : b.fixed.cost m u) :
    b.fixed.cost 0 (∂[i] u) := by
  induction h with
  | base h => exact b.fixed_diff_base h i
  | rat => rw [diff_coeff]; exact b.fixed.zero
  | add _ _ d e => rw [diff_add]; exact b.fixed.add d e
  | neg _ d => rw [diff_neg]; exact b.fixed.neg d
  | mul h k d e =>
    rw [diff_mul]
    exact Static.add (Static.mul d k) (Static.mul h e)

theorem fixed_lc (k i j) : b.fixed.cost 0 (b.lc k i j) := by
  simp only [lc, Fabric.Γ, fabric]
  billing [b.fixed_diff, b.fixed_blank, b.fixed_inv]

end

theorem of_fixed {G : Type} [AddCommMonoid G] [LinearOrder G] (t : Scale G S.R)
    (g : ∀ {v} (h : Basic v), t.cost 0 (b.base h))
    (m u) (h : b.fixed.cost m u) : t.cost 0 u := by
  induction h with
  | base h => exact g h
  | rat q => exact t.rat q
  | add _ _ d e => exact t.add d e
  | neg _ d => exact t.neg d
  | mul _ _ d e => exact t.mono (t.mul d e) (by rw [add_zero])

end Ground

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums
