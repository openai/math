module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Dyn.Kinetics
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.DeckChart
import OAI.Analysis.AsymptoticField.ConormalBounds.Extras
import OAI.Analysis.AsymptoticField.PlanarIsometry.Symmetry
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.ConormalBounds
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.FoldingLayer.Dyn.Current
open Analysis.AsymptoticField Set Filter
open scoped FastCol Matrix

@[expose] public section

variable [Scale]

def circle (θ : 𝓡) : AsymptoticVector3 := ![ccos (2 * cpi * θ), csin (2 * cpi * θ), 0]

/-- Factor for material tangent per radian. -/
def radian : 𝓡 := (2 * cpi)⁻¹

variable [Params] [Setup]

abbrev Sheet (Y : Type) := Scene → Lab → Y

section
variable (s : Scene)

def q := route.q s.i
def vol := route.volume s.i
def level := route.level s.i
def slope := tube.b s.i
def T := leaf (slope s)

end

/-! ## Derivatives in labels -/

section

/-- Horizontal velocity with components $a,b$. -/
def span (a b : Sheet 𝓡) (s : Scene) (x : Lab) : Lab :=
  a s x • T s x + b s x • asymptoticUnitVec 1

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

def front (f : Sheet Y) (s : Scene) : Lab → Y :=
  cv (T s) (f s)

def around (f : Sheet Y) (s : Scene) : Lab → Y :=
  cv (fun _ => asymptoticUnitVec 1) (f s)

def vert (f : Sheet Y) (s : Scene) : Lab → Y :=
  vv (f s)

/-- Derivative by the horizontal velocity. -/
def along (a b : Sheet 𝓡) (f : Sheet Y) (s : Scene) (x : Lab) : Y :=
  a s x • front f s x + b s x • around f s x

end

/-! ## Registered chart -/

def readVar (k : Var) (s : Scene) := s.u.get k

def pigment (p : Passive) := readVar (.ink p)
def eta := readVar .eta
def mer := readVar .mer
def ang := readVar .ang
def tilt := readVar .tilt
def offset := readVar .offset

def slideAt (s : Scene) := slide (eta s)
def pose (s : Scene) : DeckChart := ⟨level s, s.place⟩
def Z (s : Scene) := s.place ∘ slideAt s
def chart (s : Scene) : DeckChart := ⟨level s, Z s⟩
def cut (k : 𝓡) (s : Scene) := (chart s).mask k

def stretch (s : Scene) (x : Lab) := 1 + vert eta s x

/-- Jacobian for Z (formula valid on clear region). -/
def jac (s : Scene) (x : Lab) := vol s * stretch s x

/- Columns in space and their duals. We replace $∂_v Z$ by
its rescaling `up` (the vertical derivative in posed labels, before
registration) so that all columns here have bounded vertical derivative.
This matters even if such a derivative were multiplied by something
tiny: it must not cost the frequency of the layer. -/
def forward := front Z
def side := around Z
def up (s : Scene) (x : Lab) := (stretch s x)⁻¹ • vert Z s x

def frontDual (s : Scene) (x : Lab) := (vol s)⁻¹ • (side s x ⨯₃ up s x)
def sideDual (s : Scene) (x : Lab) := (vol s)⁻¹ • (up s x ⨯₃ forward s x)
def normal (s : Scene) (x : Lab) := (vol s)⁻¹ • (forward s x ⨯₃ side s x)

/-! ## Induced velocity -/

def shear (s : Scene) (x : Lab) := front ang s x - around mer s x

/-- Scaled physical vorticity pulled to labels. This formula pushes forward
the label curl of the state covector as a two-form. -/
def omega (s : Scene) (x : Lab) : AsymptoticVector3 :=
  (jac s x)⁻¹ •
    (vert mer s x • side s x - vert ang s x • forward s x +
      shear s x • vert Z s x)

/-- Corresponding scaled velocity field. -/
def wind (s : Scene) :=
  NearlyInternal.cBs ((chart s).push (omega s))

/-- Local wind. -/
def localWind (s : Scene) (x : Lab) :=
  cut 6 s x • wind s (Z s x)

/- Horizontal velocity components and vertical displacement velocity. -/

def speedX (s : Scene) (x : Lab) :=
  cut 10 s x * (frontDual s x ⬝ᵥ localWind s x)
def speedY (s : Scene) (x : Lab) :=
  cut 10 s x * (sideDual s x ⬝ᵥ localWind s x)
def rise (s : Scene) (x : Lab) :=
  cut 10 s x * (normal s x ⬝ᵥ localWind s x)

def drift := span speedX speedY

/-! ## Stress -/

/-- Square norm, regularized outside. -/
def normSq (f : Sheet AsymptoticVector3) (s : Scene) (x : Lab) :=
  f s x ⬝ᵥ f s x + (1 - cut 6 s x) ^ 2

def geoAngle (s : Scene) (x : Lab) := x 1 + offset s x

/-- Angular component of tangent on labels. -/
def azimuth (s : Scene) (x : Lab) :=
  (1 - tilt s x * front offset s x) / (1 + around offset s x)

/-- Tangent on labels; derivative of `geoAngle` along this is one. -/
def tangent := span tilt azimuth

/-- Physical tangent on the forcing set. Ultimately masked by g. -/
def strand (s : Scene) (x : Lab) :=
  radian • along tilt azimuth Z s x

def strandDir (s : Scene) (x : Lab) :=
  (csqrt (normSq strand s x))⁻¹ • strand s x

/-- Scaled stress covector at sites; physical coordinates. -/
def stress (s : Scene) (x : Lab) :=
  (q s ^ 2 * s.τ * pigment .a s x ^ 2 * radian) •
    along tilt azimuth strandDir s x

/-! ## Gauge correction -/

/-- State covector in space. -/
def potential (s : Scene) (x : Lab) :=
  mer s x • frontDual s x + ang s x • sideDual s x

def coefficient (s : Scene) (x : Lab) :=
  (normal s x ⬝ᵥ potential s x) / normSq normal s x

/-- Tangential projection (in layer). -/
def plane (s : Scene) (x : Lab) :=
  potential s x - coefficient s x • normal s x

def energy (s : Scene) (x : Lab) :=
  cut 10 s x * ((plane s x ⬝ᵥ plane s x) / 2)

/-- Cancellation: this is tamer than the two terms separately. -/
def residual (s : Scene) (x : Lab) :=
  (mer s x * vert speedX s x + ang s x * vert speedY s x)
    - vert energy s x

/-- Gauge for the state covector rate: adding this differential
to (negative vorticity contraction plus force) gives zero last component. -/
def gauge (s : Scene) (x : Lab) :=
  energy s x - (mer s x * speedX s x + ang s x * speedY s x) +
    prim (fun y => residual s y - vert Z s y ⬝ᵥ stress s y) x

/-! ## Evolution -/

/-- State rate, before multiplying by $μ/q$. -/
def rhs (s : Scene) : State := fun x => fun
  | .eta => rise s x
  | .mer => speedY s x * shear s x + front gauge s x +
      forward s x ⬝ᵥ stress s x
  | .ang => -speedX s x * shear s x + around gauge s x +
      side s x ⬝ᵥ stress s x
  | .ink p => -along speedX speedY (pigment p) s x
  | .offset => -along speedX speedY offset s x - speedY s x
  | .tilt => -along speedX speedY tilt s x +
      along tilt azimuth speedX s x

/-! ## Physical fields -/

/-- Label expression for the position portion of the tag. -/
def tagged (s : Scene) (x : Lab) :=
  pigment .radius s x • circle (geoAngle s x) +
    pigment .height s x • asymptoticUnitVec 2

def masked (s : Scene) (x : Lab) := pigment .g s x • strand s x

def raw (s : Scene) : Raw := fun y =>
  ((q s)⁻¹ • (chart s).push (omega s) y,
    (chart s).push (masked s) y, (chart s).push (pigment .a s) y)

def tag (s : Scene) (y : AsymptoticVector3) :=
  ((chart s).push (pigment .flag s) y, (chart s).push (tagged s) y)

end

/-!
## Symbol class for the folding equations

Package the conormal, analytic and symmetry conditions common to most
of the elementary fields. Use `Parity` as a bigrading throughout; thus,
for instance, a vector product shifts the second parity. The first
parity (meridional flip) is essential for the covering argument for
pushing fields; the second (reflections in space) for symmetrization.
-/

@[expose] public section

/-- Two parity bits, meridional and angular respectively. -/
@[ext] structure Parity where
  r : Bool
  s : Bool

instance : Add Parity := ⟨fun p q => ⟨xor p.r q.r, xor p.s q.s⟩⟩
instance : Zero Parity := ⟨⟨false, false⟩⟩

def mFlip : Parity := ⟨true, false⟩
def aFlip : Parity := ⟨false, true⟩

namespace Parity
@[simp] lemma plus_self (p : Parity) : p + p = 0 := by
  rcases p with ⟨_ | _, _ | _⟩ <;> rfl
@[simp] lemma plus_zero (p : Parity) : p + 0 = p := by
  rcases p with ⟨_ | _, _ | _⟩ <;> rfl
@[simp] lemma zero_plus (p : Parity) : 0 + p = p := by
  rcases p with ⟨_ | _, _ | _⟩ <;> rfl
end Parity

variable [Scale]

def Parity.m (p : Parity) : 𝓡 := if p.r then -1 else 1
def Parity.a (p : Parity) (g : O2) : 𝓡 := if p.s then g.sign else 1

namespace Parity
variable (p q : Parity) (g : O2)
@[simp] lemma m_zero : (0 : Parity).m = 1 := rfl
@[simp] lemma a_zero : (0 : Parity).a g = 1 := rfl
@[simp] lemma m_mer : mFlip.m = -1 := rfl
@[simp] lemma a_mer : mFlip.a g = 1 := rfl
@[simp] lemma m_ang : aFlip.m = 1 := rfl
@[simp] lemma a_ang : aFlip.a g = g.sign := rfl
@[simp] lemma m_add : (p + q).m = p.m * q.m := by
  unfold m; rw [show (p + q).r = xor p.r q.r from rfl]
  cases p.r <;> cases q.r <;> simp
@[simp] lemma a_add : (p + q).a g = p.a g * q.a g := by
  unfold a; rw [show (p + q).s = xor p.s q.s from rfl]
  cases p.s <;> cases q.s <;> simp
end Parity

/-- For the two target spaces we use. -/
class Fabric (Y : Type) [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] where
  rotate (g : O2) : Y →L[𝓡] Y

instance : Fabric 𝓡 := ⟨fun _ => ContinuousLinearMap.id ..⟩
instance : Fabric AsymptoticVector3 := ⟨O2.act⟩

@[simp] lemma rotate_scalar (g : O2) (a : 𝓡) : Fabric.rotate g a = a := rfl
@[simp] lemma rotate_vector (g : O2) (x : AsymptoticVector3) : Fabric.rotate g x = g.act x := rfl

variable [Params] [Setup]

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
  [NormedSpace 𝓡 Y] [Fabric Y]

/-- A controlled field with specified parity. Along with the conormal bound
we keep the family properties and transformation laws that we'll need in `Works`. -/
structure Silk (f : Sheet Y) (p : Parity) (A : ℝ := 1) : Prop where
  layer {s} (hs : Scene.Ready s) : Con (tube.b s.i) (speed s.i) (f s) A
  ni {P : Type} {P₀ : ℕ → Type} [Model P P₀] {D : Set P} {s}
      (hs : Scene.Family s D) :
    NearlyInternalOn (fun w => f (s w.1) w.2) (D ×ˢ univ)
  disc {s} (hs : Scene.Plot s) (x) : Disc fun z => f (s z) x
  flip {s} (hs : Scene.Ready s) (x) : f s (blink x) = p.m • f s x
  rotates {s t} (hs : Scene.Ready s) (ht : Scene.Ready t) {g}
      (h : s.Rotates t g) (x) :
    f t (turn g x) = p.a g • Fabric.rotate g (f s x)

namespace Silk

variable {f g : Sheet Y} {p k : Parity} {A B : ℝ}

section
variable (hf : Silk f p A) {s} (hs : Scene.Ready s)
include hf hs

lemma reg : Regular (f s) := (hf.layer hs).reg
lemma per : Per (f s) := (hf.layer hs).per
lemma germ (x) : RegularAt (f s) x := (hf.reg hs).regAt univ_mem
lemma le (x) : ‖f s x‖ ≤ A := (hf.layer hs).le x

lemma ink (hp : p.r = false)
    (hsupp : ∀ x, level s x < 2 → f s x = 0) :
    (chart s).Ink (f s) :=
  ⟨hf.reg hs, hf.per hs, fun x => by rw [hf.flip hs]; simp [Parity.m, hp], fun {_} => hsupp _⟩

lemma jet [ModelVectorSpace Y Y₀] [FarApart] (x) :
    JetBound {d | ‖d‖ ≤ rough⁻¹} (f s) x A :=
  ((hf.layer hs).cjet hs.frame x).mono_set fun _ hd =>
    le_trans hd (inv_anti₀ (norm_speed_pos hs.node) (norm_speed_le hs.node))

end

lemma mono (hf : Silk f p A) (hle : A ≤ B) : Silk f p B :=
  { hf with layer := fun hs => (hf.layer hs).mono hle }

lemma refine_bound [ModelVectorSpace Y Y₀] (hf : Silk f p A)
    (h : ∀ s, Scene.Ready s → ∀ x, ‖f s x‖ ≤ B) : Silk f p B :=
  { hf with layer := fun hs => (hf.layer hs).interp hs.frame (h _ hs) }

lemma const {y : Y} (h : ‖y‖ ≤ A) (he : ∀ g, Fabric.rotate g y = y) :
    Silk (fun _ _ => y) 0 A where
  layer _ := .const h
  ni _ := .const _
  disc _ _ := .const _
  flip := by simp
  rotates := by simp [he]

lemma scalar {c : 𝓡} (hc : ‖c‖ ≤ A) : Silk (fun _ _ => c) 0 A :=
  .const hc (fun _ => rfl)

lemma one : Silk (fun _ _ => (1 : 𝓡)) 0 := .scalar norm_one.le

variable [ModelVectorSpace Y Y₀]

lemma add (hf : Silk f p A) (hg : Silk g p A) :
    Silk (fun s x => f s x + g s x) p A where
  layer hs := (hf.layer hs).add_same (hg.layer hs)
  ni hs := (hf.ni hs).add (hg.ni hs)
  disc hs x := (hf.disc hs x).add (hg.disc hs x)
  flip hs x := by rw [hf.flip hs, hg.flip hs, smul_add]
  rotates hs ht _ h x := by rw [hf.rotates hs ht h, hg.rotates hs ht h, map_add, smul_add]

lemma neg (hf : Silk f p A) : Silk (fun s x => -f s x) p A where
  layer hs := (hf.layer hs).neg
  ni hs := (hf.ni hs).neg
  disc hs x := (hf.disc hs x).neg
  flip hs x := by rw [hf.flip hs, smul_neg]
  rotates hs ht _ h x := by rw [hf.rotates hs ht h, map_neg, smul_neg]

lemma sub (hf : Silk f p A) (hg : Silk g p A) :
    Silk (fun s x => f s x - g s x) p A := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

variable {u v : Sheet 𝓡}

lemma smul_all (hu : Silk u k B) (hf : Silk f p A) :
    Silk (fun s x => u s x • f s x) (k + p) (B * A) where
  layer hs := (hu.layer hs).smul (hf.layer hs)
  ni hs := (hu.ni hs).smul (hf.ni hs)
  disc hs x := (hu.disc hs x).smul (hf.disc hs x)
  flip hs x := by
    rw [hu.flip hs, hf.flip hs, Parity.m_add, smul_eq_mul, smul_smul, smul_smul, mul_right_comm]
  rotates hs ht _ h x := by
    rw [hu.rotates hs ht h, hf.rotates hs ht h, Parity.a_add, rotate_scalar, map_smul, smul_eq_mul,
      smul_smul, smul_smul, mul_right_comm]

lemma smul (hu : Silk u k) (hf : Silk f p A) :
    Silk (fun s x => u s x • f s x) (k + p) A :=
  (hu.smul_all hf).mono (one_mul _).le

lemma smul_left (hu : Silk u k B) (hf : Silk f p) :
    Silk (fun s x => u s x • f s x) (k + p) B :=
  (hu.smul_all hf).mono (mul_one _).le

lemma mul (hu : Silk u k) (hv : Silk v p A) :
    Silk (fun s x => u s x * v s x) (k + p) A :=
  hu.smul hv

lemma mul_left (hu : Silk u k B) (hv : Silk v p) :
    Silk (fun s x => u s x * v s x) (k + p) B :=
  hu.smul_left hv

lemma square (hu : Silk u k) : Silk (fun s x => u s x ^ 2) 0 := by
  simpa only [Parity.plus_self, sq] using hu.mul hu

lemma inv (hu : Silk u 0) (hb : ∀ s, Scene.Ready s → ∀ x, 1 ≤ ‖u s x‖) :
    Silk (fun s x => (u s x)⁻¹) 0 where
  layer hs := ((hu.layer hs).inv zero_lt_one (hb _ hs)).mono inv_one.le
  ni hs := (hu.ni hs).inv (fun _ hx => norm_pos_iff.mp
    (zero_lt_one.trans_le (hb _ (hs.ready hx.1) _)))
  disc hs x := (hu.disc hs x).inv_of_norm_le (fun _ hz =>
    (hu.le (hs.ready hz) x).trans (hb _ (hs.ready (by simp)) x))
  flip hs x := by simp [hu.flip hs]
  rotates hs ht _ h x := by simp [hu.rotates hs ht h]

lemma div (hv : Silk v k A) (hu : Silk u 0)
    (hb : ∀ s, Scene.Ready s → ∀ x, 1 ≤ ‖u s x‖) :
    Silk (fun s x => v s x / u s x) k A := by
  simpa only [Parity.plus_zero, div_eq_mul_inv] using hv.mul_left (hu.inv hb)

lemma sqrt (hu : Silk u 0) (hp : ∀ s, Scene.Ready s → ∀ x, 0 < u s x)
    (hb : ∀ s, Scene.Ready s → ∀ x, 1 ≤ ‖u s x‖) :
    Silk (fun s x => csqrt (u s x)) 0 where
  layer {s} hs := by
    refine ⟨(hu.reg hs).csqrt (fun x _ => hp s hs x), (hu.per hs).map _, fun x => ?_⟩
    have e : ‖u s x‖ = 1 := le_antisymm (hu.le hs x) (hb s hs x)
    exact (((hu.layer hs).co x).csqrt (hp s hs x) e.ge).mono (by
      rw [norm_csqrt (hp s hs x).le, e, Real.sqrt_one])
  ni hs := (hu.ni hs).csqrt
  disc hs x := Disc.csqrt (hu.disc hs x) (hp _ (hs.ready (by simp)) x) (fun _ hz =>
    (hu.le (hs.ready hz) x).trans (hb _ (hs.ready (by simp)) x))
  flip hs x := by simp [hu.flip hs]
  rotates hs ht _ h x := by simp [hu.rotates hs ht h]

end Silk

omit [Params] [Setup] in
lemma norm_radian : ‖radian‖ = 1 := by
  rw [radian, norm_inv, norm_mul, norm_ofNat_col, norm_cpi, mul_one, inv_one]

lemma silk_radian : Silk (fun _ _ => radian) 0 :=
  .scalar norm_radian.le

/-! ## The state as input -/

def parity (k : Var) : Parity := ⟨k.merOdd, k.angOdd⟩

lemma silk_readVar (k) : Silk (readVar k) (parity k) where
  layer hs := (hs.box.con k).mono (cost_le hs.node k)
  ni hs := hs.state.apply k
  disc hs x := (hs.state x).apply k
  flip hs x := hs.box.blink x k
  rotates {s t} _ _ g h x := by
    unfold readVar State.get
    rw [h.state, State.poseBy, inv_turn]
    rfl

lemma silk_eta : Silk eta mFlip := silk_readVar _
lemma silk_mer : Silk mer mFlip := silk_readVar _
lemma silk_ang : Silk ang aFlip := silk_readVar _
lemma silk_offset : Silk offset aFlip := silk_readVar _
lemma silk_tilt : Silk tilt (mFlip + aFlip) := silk_readVar _
lemma silk_pigment (p) : Silk (pigment p) 0 := silk_readVar _

end

section
/-!
## Leafwise derivatives on folding fields

Including parity and analytic families. The estimates are anisotropic:
vertical derivatives may cost the frequency, but the two tangential
derivatives cost nothing.
-/

lemma derivative_equiv {K X Y : Type} [NontriviallyNormedField K]
    [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
    {f g : X → Y} {φ : X → X} {x}
    (hf : DifferentiableAt K f x) (hg : DifferentiableAt K g (φ x))
    (hd : DifferentiableAt K φ x) (L : Y →L[K] Y) {a b : K}
    (h : ∀ y, g (φ y) = b • L (f y))
    {w v} (he : w = a • fderiv K φ x v) :
    fderiv K g (φ x) w = (a * b) • L (fderiv K f x v) := by
  have e : g ∘ φ = (b • L) ∘ f := funext h
  rw [he, map_smul, ← ContinuousLinearMap.comp_apply, ← fderiv_comp _ hg hd, e,
    fderiv_comp _ (b • L).differentiableAt hf, (b • L).fderiv, mul_smul]
  rfl

variable [Scale] [Params] [Setup]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
  [NormedSpace 𝓡 Y] [Fabric Y]
variable {f : Sheet Y} {p : Parity} {A : ℝ}

namespace Silk

section
variable (hf : Silk f p A)
include hf

/- The two covariance laws for a derivative, with the parity updated
according to the differentiating direction. -/

lemma flip_deriv {s} (hs : Scene.Ready s) (x)
    (k : Parity) (v w) (he : w = k.m • blink v) :
    fderiv 𝓡 (f s) (blink x) w = (k + p).m • fderiv 𝓡 (f s) x v := by
  rw [Parity.m_add]
  exact derivative_equiv (hf.germ hs _).diff (hf.germ hs _).diff
    (regular_blink.regAt univ_mem).diff (.id ..) (hf.flip hs)
    (by rw [fderiv_blink, blinkL_apply]; exact he)

lemma rotates_deriv {s t} (hs : Scene.Ready s) (ht : Scene.Ready t)
    {g} (h : s.Rotates t g) (x)
    (k : Parity) (v w) (he : w = k.a g • turnL g v) :
    fderiv 𝓡 (f t) (turn g x) w = (k + p).a g • Fabric.rotate g (fderiv 𝓡 (f s) x v) := by
  rw [Parity.a_add]
  exact derivative_equiv (hf.germ hs _).diff (hf.germ ht _).diff
    ((regular_turn g).regAt univ_mem).diff (Fabric.rotate g) (hf.rotates hs ht h)
    (by rw [fderiv_turn]; exact he)

variable [ModelVectorSpace Y Y₀]

lemma disc_deriv {s} (hs : Scene.Plot s) (x v) :
    Disc (fun z => fderiv 𝓡 (f (s z)) x v) := by
  simpa only [dirDerivWithin_univ] using Disc.cd (x := x) (Eventually.of_forall (hf.disc hs))
    (fun _ hz => hf.germ (hs.ready hz) x) v

lemma ni_deriv [FarApart] {P : Type} {P₀ : ℕ → Type} [Model P P₀]
    {s} {D : Set P} (hs : Scene.Family s D) (v) :
    NearlyInternalOn (fun w => fderiv 𝓡 (f (s w.1)) w.2 v) (D ×ˢ univ) := by
  simpa only [dirDerivWithin_univ] using NearlyInternalOn.dirDerivWithin_of_map_ball
    (F := fun i => f (s i)) (hf.ni hs)
    (fun _ hz => hf.reg (hs.ready hz)) (fun _ hz x => (hf.jet (hs.ready hz) x).map)
    (inv_pos.mpr rough_pos) v

end

variable [ModelVectorSpace Y Y₀] [FarApart]

public lemma vert (hf : Silk f p) :
    Silk (Current.vert f) (mFlip + p) rough where
  layer hs := ((hf.layer hs).vv hs.frame).mono (by rw [mul_one]; exact norm_speed_le hs.node)
  disc hs x := hf.disc_deriv hs x _
  ni hs := hf.ni_deriv hs _
  flip hs x := hf.flip_deriv hs x mFlip (asymptoticUnitVec 2) (asymptoticUnitVec 2) (by simp)
  rotates hs ht _ h x := hf.rotates_deriv hs ht h x mFlip
    (asymptoticUnitVec 2) (asymptoticUnitVec 2) (by simp)

public lemma around (hf : Silk f p A) :
    Silk (Current.around f) (aFlip + p) A where
  layer hs := (hf.layer hs).angle
  disc hs x := hf.disc_deriv hs x _
  ni hs := hf.ni_deriv hs _
  flip hs x := hf.flip_deriv hs x aFlip (asymptoticUnitVec 1) (asymptoticUnitVec 1) (by simp)
  rotates hs ht g h x := hf.rotates_deriv hs ht h x aFlip (asymptoticUnitVec 1)
    (asymptoticUnitVec 1) (by simp [smul_smul])

public lemma front (hf : Silk f p A) :
    Silk (Current.front f) (mFlip + p) A where
  layer hs := (hf.layer hs).cv hs.frame leaf_mem
  disc {s} hs x := (hf.disc_deriv hs x (T (s 0) x)).congr fun z hz => by
    unfold Current.front cv T slope
    rw [hs.step hz]
  ni {P P₀ _ D s} hs := by
    have h : NearlyInternalOn (fun w => tube.b (s w.1).i w.2) (D ×ˢ univ) :=
      Setup.good.b_ni.comp
        ((hs.step.comp NearlyInternalOn.id.fst fun _ hw => hw.1).prod NearlyInternalOn.id.snd)
        (fun _ hw => ⟨(hs.ready hw.1).node, hw.2⟩)
    simp only [Current.front, T, slope, cv_leaf]
    exact (hf.ni_deriv hs _).add (h.smul (hf.ni_deriv hs _))
  flip {s} hs x := hf.flip_deriv hs x mFlip (T s x) (T s (blink x)) (by
    simp [T, slope, leaf_eq, hs.frame.even])
  rotates {s t} hs ht g h x :=
    hf.rotates_deriv hs ht h x mFlip (T s x) (T t (turn g x)) (by
      unfold T slope
      rw [h.index, turnL_leaf hs.frame.axis, Parity.a_mer, one_smul])

omit [Scale] [Params] [Setup] [FarApart] in
private lemma cancel (k p q : Parity) : (k + q) + (q + p) = k + p := by
  have cancel_bit (a b c : Bool) : xor (xor a b) (xor b c) = xor a c := by
    cases a <;> cases b <;> cases c <;> rfl
  exact Parity.ext (cancel_bit k.r q.r p.r) (cancel_bit k.s q.s p.s)

public lemma along (k : Parity) (hf : Silk f p A) {a b}
    (ha : Silk a (k + mFlip)) (hb : Silk b (k + aFlip)) :
    Silk (Current.along a b f) (k + p) A := by
  have h₁ := ha.smul hf.front
  have h₂ := hb.smul hf.around
  rw [cancel] at h₁ h₂
  exact h₁.add h₂

end Silk
end

section
/-!
## Products of physical vectors in the fold

In addition to the Euclidean scalar product we need the axial product,
where we twist parity by the reflection character.
-/

variable [Scale]

public lemma cross_smul_left (c : 𝓡) (x y : AsymptoticVector3) :
    (c • x) ⨯₃ y = c • (x ⨯₃ y) := by
  rw [map_smul]; rfl

lemma cross_act (g : O2) (x y : AsymptoticVector3) :
    g.act x ⨯₃ g.act y = g.sign • g.act (x ⨯₃ y) := by
  rw [← g.cross_cov, map_smul, smul_smul]
  simp

namespace Silk

variable [Params] [Setup] {f l : Sheet AsymptoticVector3} {p k : Parity}
  (hf : Silk f p) (hl : Silk l k)
include hf hl

public lemma dot : Silk (fun s x => f s x ⬝ᵥ l s x) (p + k) where
  layer hs := by
    unfold dotProduct
    exact Con.sum zero_le_one fun i _ =>
      (((hf.layer hs).apply i).mul ((hl.layer hs).apply i)).mono (mul_one _).le
  ni hs := (hf.ni hs).dot (hl.ni hs)
  disc hs x := (hf.disc hs x).dot (hl.disc hs x)
  flip hs x := by
    rw [hf.flip hs, hl.flip hs, smul_dotProduct, dotProduct_smul, smul_smul, Parity.m_add]
  rotates hs ht g h x := by
    rw [hf.rotates hs ht h, hl.rotates hs ht h, smul_dotProduct, dotProduct_smul, smul_smul,
      rotate_vector, rotate_vector, O2.dotProduct_act, rotate_scalar, Parity.a_add]

public lemma cross : Silk (fun s x => f s x ⨯₃ l s x) (p + k + aFlip) where
  layer hs := by
    refine Con.pi zero_le_one fun i => ?_
    simp only [cross_product_apply]
    have h a b := (((hf.layer hs).apply a).mul ((hl.layer hs).apply b)).mono (mul_one _).le
    exact (h _ _).sub_same (h _ _)
  ni hs := (hf.ni hs).cross (hl.ni hs)
  disc hs x := (hf.disc hs x).cross (hl.disc hs x)
  flip hs x := by
    rw [hf.flip hs, hl.flip hs, cross_smul_left, map_smul, smul_smul]
    simp
  rotates hs ht g h x := by
    rw [hf.rotates hs ht h, hl.rotates hs ht h, cross_smul_left, map_smul, smul_smul]
    simp only [rotate_vector, cross_act, smul_smul, Parity.a_add, Parity.a_ang]

end Silk
end
end HarmonicTransfer.FoldingLayer.Dyn.Current

end

end OAI.MathematicalPhysics.NavierStokes
