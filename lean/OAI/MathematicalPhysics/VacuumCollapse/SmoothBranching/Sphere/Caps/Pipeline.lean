module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps.Caps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps.Problem

/-!
# Construction of the effective caps

The steps and interfaces. We also assemble the cap contract (from three
subcontracts).

* Cut a Cauchy bottom through the adiabatic strips, including through the
  stage (late-time exact portion of strips) and into the early vacuum end.
  At the outer end choose the radius parameter to equal isotropic radius.
* Build double-null potentials on the two whole caps. The additive gauge in
  each Schwarzschild time is chosen so that the cut endpoint is at Killing
  time zero; one can transition from here to the horizontal and then bend
  to Scri. The two bottom germs for the radial null labels extend in the
  static region; we use one label of each cap for its own retarded time and
  the other cap's label (plus bending) for advanced time. This specifies the
  Scri problem (interior portion of cap); we join by vacuum uniqueness.
* Lift these potentials to regular Cartesian caps and match them on the
  seam and to the cylinder.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter DeckStat Bichar
open scoped Matrix Topology ContDiff Matrix.Norms.Elementwise FastInstances
  FastInstances.Elementwise

sb_fix_matrix

/-! ## The inner cut -/

def other : Side → Side
  | .past => .future
  | .future => .past

@[simp] lemma other_other (i : Side) : other (other i) = i := by cases i <;> rfl

namespace Cut

variable (J : Cut) (p : Pulse) -- physical

/-- `∂v log h` on the cut. -/
def gain (t : ℝ) :=
  deriv (deriv J.s) t / deriv J.s t - p.k (J.coords t) * deriv J.s t

/-- Matching of two cuts with opposite orientations. We ask both ways
(e.g. so both expansions match). -/
structure Match (K : Cut) (q : Pulse) (t : ℝ) : Prop where
  d_eq : J.d p t = K.d q t
  area : p.R (J.coords t) = q.R (K.coords t)
  gain : J.gain p t + K.gain q t = deriv (J.d p) t / J.d p t
  expansion : deriv J.s t * deriv K.s t * p.P (J.coords t) = J.d p t * q.l (K.coords t)
  gas : ∀ z, 0 < z →
    p.f (J.coords t) z = q.f (K.coords t) (2 * J.d p t / (deriv J.s t * deriv K.s t * z))

end Cut

/-- We use a future cap truncated at a positive radius `a` on the
bottom (for cloaking), and also allow the future cap to be whole:
`a = 0` (for independent coordinates). -/
structure Pair where
  B : ℝ
  a : ℝ
  L : ℝ
  m : ℝ
  W : Side → Strip
  cut : Side → Cut

namespace Pair

variable (p : Pair)

def left : Side → ℝ
  | .past => 0
  | .future => p.a

def D := 3 * p.B

def pat : Attach.Door.Pattern := ⟨p.B, 0, 1⟩

def field (i : Side) := (p.W i).p.physical

def tip (i : Side) := (p.cut i).coords p.L

structure Inner (n : ℕ) : Prop where
  large : 2 < p.B
  radius : p.a ∈ Ico 0 p.B
  mass : 0 < p.m
  wide : 5 * p.D < p.L
  outer : 20000 * p.m < p.L
  strip (i) : (p.W i).Good n (p.left i) ((p.cut i).s p.L)
  good (i) : (p.cut i).Good (p.W i) n (p.left i) p.L
  isotropic (i) : (p.field i).R (p.tip i) = (Static.Raw.areal p.m p.L)⁻¹
  mass_eq (i) : schwarzMass (p.field i) (p.tip i) = p.m
  seam (i) {t} : t ∈ Icc p.D p.L → ∀ᶠ u in 𝓝 t,
    (p.cut i).Match (p.field i) (p.cut (other i)) (p.field (other i)) u

/-- Cylinder as seen through an adiabatic chart at a radial point. -/
structure Shows (n : ℕ) (zone : Set (V 4)) (g : Met) (b : Glow)
    (i : Side) (P : Panel) (t : ℝ × ℝ) : Prop where
  regular (u : SO) : P.RegularAt n t u
  mem (u : SO) : P.atFrame t u ∈ interior zone
  view (u : SO) : View (g (P.atFrame t u)) (P.frame t u)
    ((p.field i).q t) ((p.field i).R t ^ 2)⁻¹ (-i.sign)
  arc (u : SO) : ∃ f, b (P.atFrame t u) = f ^ 2 ∧ f 0 = 0 ∧
    ArcRoot (P.frame t u) ((p.field i).q t) (-i.sign) f ((p.field i).f t)

/-- Identification with the cylinder cut. At a cap center the
identification is simply affine in Cartesian coordinates; we give
the associated statement in a full neighborhood. -/
structure Display (n : ℕ) (zone : Set (V 4)) (g : Met) (b : Glow)
    (P : Side → Panel) (c : Side → ℝ) : Prop where
  slice (i) {r} : r ∈ Icc (p.left i) (5 * p.D) → 0 < r →
    ∀ᶠ t in 𝓝 r, ∀ θ, rad θ = 1 →
      (P i).point ((p.cut i).coords t) θ = i.chart p.pat (tx 0 (t • θ))
  shows (i) {r} : r ∈ Icc (p.left i) (5 * p.D) → 0 < r →
    ∀ᶠ t in 𝓝 ((p.cut i).coords r), p.Shows n zone g b i (P i) t
  pos (i) : 0 < c i
  axis (i) : p.left i = 0 → ∀ᶠ s in 𝓝 i.sign, tx s 0 ∈ interior zone ∧
    ContinuousAt g (tx s 0) ∧ Sliced (g (tx s 0)) ∧ b (tx s 0) = 0
  center (i) : p.left i = 0 → ∀ᶠ z in 𝓝 (0, 0), z.1 < z.2 →
    let t := ((p.cut i).s z.2, (p.cut i).coreY z.1 z.2)
    p.Shows n zone g b i (P i) t ∧
      ∀ θ, rad θ = 1 → (P i).point t θ =
        tx (i.sign * (1 + c i * ((z.1 + z.2) / 2))) (((z.2 - z.1)/2) • θ)

structure Starts (n : ℕ) (zone : Set (V 4)) (g : Met) (b : Glow) : Prop extends p.Inner n where
  upright : p.pat.Upright g
  display : ∃ P c, p.Display n zone g b P c
  bright : ∃ t z, t ∈ Ioo (3 * p.D) (3.5 * p.D) ∧ 0 < z ∧
    (p.field .past).f ((p.cut .past).coords t) z ≠ 0

end Pair

/-! ## Completed scalar solutions -/

def uv (x : V 4) := (x 0 - rad (sp x), x 0 + rad (sp x))

def angle (x : V 4) := dir (sp x)

def uCov (x : V 4) := tx 1 (- angle x)

def vCov (x : V 4) := tx 1 (angle x)

/-- Product metric with lapse h. -/
def block (x : V 4) (h : ℝ) : Mat 4 4 :=
  (-h) • (Matrix.vecMulVec (uCov x) (vCov x) + Matrix.vecMulVec (vCov x) (uCov x)) +
    (jacmat angle x)ᵀ * jacmat angle x

namespace DN

/-- Physical metric in cap coordinates off-axis, away from Scri. -/
def metric (F : DN) : Met := fun x =>
  ((F.ρ (uv x)) ^ 2)⁻¹ • block x (F.h (uv x))

/-- Matching jets and gas (opposite cap times). We ask both ways. -/
structure Match (F G : DN) (z : ℝ × ℝ) : Prop where
  lapse : F.h z = G.h z
  area : F.ρ z = G.ρ z
  dv_h : dv F.h z = - du G.h z
  dv_ρ : dv F.ρ z = - du G.ρ z
  gas : ∀ w, 0 < w → F.φ z w = G.φ z (F.h z / (2 * w))

end DN

structure Pair.Complete (p : Pair) (n : ℕ) (R : ℝ) (F : Side → DN) : Prop where
  room : 20 * p.D + 20000 * p.m + 100 < R
  room_L : 4 * p.L < R
  good (i) {z} : Triangle (p.left i) (10 * R) z → (F i).Good n (10 * R) z
  axis (i) : p.left i = 0 → ∀ v ∈ Icc 0 (10 * R), (F i).Axis n (10 * R) v
  bottom (i) : (p.cut i).Bottom (p.W i).p n (p.left i) p.L (F i)
  seam (i) {t} : t ∈ Icc p.D R → ∀ᶠ u in 𝓝 t, (F i).Match (F (other i)) (-u,u)
  dark (i) {t} : t ∈ Icc (R/4) (10 * R) → ∀ᶠ u in 𝓝 t, (F i).φ (-u,u) = 0
  edge (i) {x} : rad x ∈ Icc (R/3) (10 * R) → ∀ᶠ y in 𝓝 x,
    (Quiet.edge p.m R).Ω (tx 0 y) ≠ 0 →
    Coord.sliceData (F i).metric 0 y = Coord.sliceData (Quiet.edge p.m R).physical 0 y

/-! ## Assembly -/

class StartAPI : Prop where
  start {k n : ℕ} {S : Stage} {R : Rechart} {r : ℝ} {b : Glow} {zone : Set (V 4)} :
    10 ≤ k → k + 50 ≤ n → Input n S R r b zone →
      ∀ᶠ B in atTop, ∃ p : Pair, p.Starts k zone (Cyl.met (R.fabric S.g)) b ∧ p.B = B ∧
        0 < p.a ∧ ∀ θ, rad θ = 1 → r = rad (Cyl.ofDisk (p.a • θ))

class CompletionAPI : Prop where
  finish {k : ℕ} {p : Pair} :
    10 ≤ k → p.Inner (k+40) → ∃ R F, p.Complete k R F

class LiftAPI : Prop where
  lift {k n N : ℕ} {p : Pair} {R : ℝ} {F : Side → DN} {zone : Set (V 4)} {g : Met} {b : Glow} :
    2*k + 100 ≤ n → n ≤ N → p.Starts N zone g b → p.Complete n R F → 0 < p.a →
      ∃ P : Plan, P.Ready k zone g b ∧ P.B = p.B ∧ P.a = p.a

theorem makeAPI [StartAPI] [CompletionAPI] [LiftAPI] : API where
  anchor {k _ _ _ _ _ _} hn h := by
    filter_upwards [StartAPI.start (k := 2*k+100+40) (by omega) (by omega) h] with B hB
    obtain ⟨p, hp, hB, pos, ha⟩ := hB
    obtain ⟨R, F, hc⟩ := CompletionAPI.finish (by omega) hp.toInner
    obtain ⟨P, hP, hB', ha'⟩ := LiftAPI.lift le_rfl (by omega) hp hc pos
    exact ⟨P, hP, hB'.trans hB, by simpa only [ha']⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.Caps.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps
