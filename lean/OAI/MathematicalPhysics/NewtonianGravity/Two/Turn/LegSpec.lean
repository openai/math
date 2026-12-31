module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.ArmCutSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.HarborDefs
public import OAI.MathematicalPhysics.NewtonianGravity.TripleDefs

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Turn.Space

open Triple Euler Geographic Filter ContinuousLinearMap
open scoped Real Topology ContDiff

/-! ## Coordinate operations -/

/-- Change of label basis, (X, Y) to split A. -/
@[no_expose] def push (m : Wedge) : Q 3 →L[ℝ] Q 3 :=
  let c := Real.cos (m.theta .B)
  let s := Real.sin (m.theta .B)
  let F := fst ℝ (V 3) (V 3)
  let G := snd ℝ (V 3) (V 3)
  (c • F - s • G).prod (s • F + c • G)

/-- Adjoint change of basis. -/
@[no_expose] def pull (m : Wedge) : Q 3 →L[ℝ] Q 3 :=
  let c := Real.cos (m.theta .B)
  let s := Real.sin (m.theta .B)
  let F := fst ℝ (V 3) (V 3)
  let G := snd ℝ (V 3) (V 3)
  (c • F + s • G).prod (c • G - s • F)

lemma push_apply (m : Wedge) (v : Q 3) :
    push m v =
    (Real.cos (m.theta .B) • v.1 - Real.sin (m.theta .B) • v.2,
     Real.sin (m.theta .B) • v.1 + Real.cos (m.theta .B) • v.2) := by
  exact Eq.refl _

lemma pull_apply (m : Wedge) (v : Q 3) :
    pull m v =
    (Real.cos (m.theta .B) • v.1 + Real.sin (m.theta .B) • v.2,
     Real.cos (m.theta .B) • v.2 - Real.sin (m.theta .B) • v.1) := by
  exact Eq.refl _

/-- Project each pair of a port. Vector in geographic coordinates. -/
private def project (f : Pair →L[ℝ] ℝ) : Port 3 →L[ℝ] V 3 :=
  LinearMap.toContinuousLinearMap
  { toFun z := !₂[f z.2, f z.1.1, f z.1.2]
    map_add' := by
      intro x y
      ext i
      fin_cases i
      · exact f.map_add x.2 y.2
      · exact f.map_add x.1.1 y.1.1
      · exact f.map_add x.1.2 y.1.2
    map_smul' := by
      intro c x
      ext i
      fin_cases i
      · exact f.map_smul c x.2
      · exact f.map_smul c x.1.1
      · exact f.map_smul c x.1.2 }

/-- Normal position in cut units. -/
@[no_expose] def w : Port 3 →L[ℝ] V 3 := project (fst ..)

/-- Normal velocity in cut units. -/
@[no_expose] def p : Port 3 →L[ℝ] V 3 := project (snd ..)

@[simp] lemma w_zero (z) : w z 0 = z.2.1 := by exact Eq.refl _
@[simp] lemma w_one (z) : w z 1 = z.1.1.1 := by exact Eq.refl _
@[simp] lemma w_two (z) : w z 2 = z.1.2.1 := by exact Eq.refl _
@[simp] lemma p_zero (z) : p z 0 = z.2.2 := by exact Eq.refl _
@[simp] lemma p_one (z) : p z 1 = z.1.1.2 := by exact Eq.refl _
@[simp] lemma p_two (z) : p z 2 = z.1.2.2 := by exact Eq.refl _

/-! ## The cuts -/

/-- Body angular momentum in cut units. -/
def bodyJ (ρ : ℝ) (z : FullPort) : Biv 3 :=
  ρ⁻¹ • attBodyJ z.1 (ρ * Center.area 3 z.2.1)

/-- Transverse velocity of Euler mode resolved in body axes and cut units. -/
def tang (ρ : ℝ) (z : FullPort) : V 3 :=
  spin (bodyJ ρ z - wedge (w z.2) (p z.2)) (axis 3 0)

variable (m : Wedge)

/-- Configuration in body axes and cut units. -/
def shape (z : FullPort) : Q 3 := push m (axis 3 0, w z.2)

/-- Square of radial speed in cut units. -/
def rad (ρ h : ℝ) (z : FullPort) : ℝ :=
  2 * (Split.A.U m (shape m z) + h * ρ ^ 2) - ‖p z.2‖ ^ 2 - ‖tang ρ z‖ ^ 2

/-- Velocity of Euler mode in body axes and cut units. -/
def vel (s : Side) (ρ h : ℝ) (z : FullPort) : V 3 :=
  s.time √(rad m ρ h z) • axis 3 0 + tang ρ z

/-- Valid cut domain. -/
structure On (ρ h : ℝ) (z : FullPort) : Prop where
  pos : 0 < ρ
  latitude : |z.1.2.1| < π / 2
  dom : shape m z ∈ Split.A.domQ m
  rad_pos : 0 < rad m ρ h z

/-- Jacobi point in body axes. -/
def body (s : Side) (ρ h : ℝ) (z : FullPort) : Pt 3 :=
  (ρ ^ 2 • shape m z,
   ρ⁻¹ • push m (vel m s ρ h z, p z.2))

/-- Full cut. -/
def cut (s : Side) (ρ h : ℝ) (z : FullPort) : Pt 3 :=
  mapPt (attFrame z.1) (body m s ρ h z)

/-- Cut in regularized space. -/
def slice (s : Side) (ρ h : ℝ) (z : FullPort) : RPt 3 :=
  (sys m 3).ofOrd (cut m s ρ h z)

/-- Reduced cut. -/
def red (s : Side) (ρ h : ℝ) : ℝ × Port 3 → RPt 3 :=
  slice m s ρ h ∘ FullPort.red ρ

/-! ## Cut interface -/

structure Good : Prop where
  pos : m.Pos

  /- Label algebra. -/
  push_pull (v) : push m (pull m v) = v
  pull_push (v) : pull m (push m v) = v
  map_push (f) (v) : mapQ f (push m v) = push m (mapQ f v)
  map_pull (f) (v) : mapQ f (pull m v) = pull m (mapQ f v)
  pairing_push (v z) : pairing 3 v (push m z) = pairing 3 (pull m v) z
  push_plane (i) (v) : push m (mapQ i (cartQ v)) = mapQ i (m.frame.push v)
  pull_plane (i) (v) : pull m (mapQ i v) = mapQ i (cartQ (m.frame.pull v))

  /- Valid analytic cuts. -/
  open_on : IsOpen {x : ℝ × ℝ × FullPort | On m x.1 x.2.1 x.2.2}
  analytic_cut (s) {ρ h z} : On m ρ h z →
    AnalyticAt ℝ (fun x : ℝ × ℝ × FullPort => cut m s x.1 x.2.1 x.2.2) (ρ, h, z)
  analytic_slice (s) {ρ h z} : On m ρ h z →
    AnalyticAt ℝ (fun x : ℝ × ℝ × FullPort => slice m s x.1 x.2.1 x.2.2) (ρ, h, z)
  cartan (s) {ρ h z} : On m ρ h z →
    CartanAt ω m h ρ (slice m s ρ h) z
  cut_dom (s) {ρ h z} : On m ρ h z → cut m s ρ h z ∈ Split.A.dom m
  ordinary (s) {ρ h z} : On m ρ h z → (slice m s ρ h z).Ordinary
  read (s) {ρ h z} : On m ρ h z →
    (slice m s ρ h z).read none = cut m s ρ h z

  /- Normal-mode projection. -/
  pos_f (s ρ h z) :
    (pull m (cut m s ρ h z).1).2 = ρ ^ 2 • attFrame z.1 (w z.2)
  vel_f (s ρ h z) :
    (pull m (cut m s ρ h z).2).2 = ρ⁻¹ • attFrame z.1 (p z.2)
  pos_df (s) {ρ h z} : On m ρ h z → z.2 = 0 → ∀ v,
    (pull m (fderiv ℝ (fun x => cut m s ρ x.1 x.2) (h, z) v).1).2 =
      ρ ^ 2 • attFrame z.1 (w v.2.2)
  vel_df (s) {ρ h z} : On m ρ h z → z.2 = 0 → ∀ v,
    (pull m (fderiv ℝ (fun x => cut m s ρ x.1 x.2) (h, z) v).2).2 =
      ρ⁻¹ • attFrame z.1 (p v.2.2)

  /- Changing yaw. -/
  on_yaw (θ) {ρ h z} : On m ρ h z → On m ρ h (FullPort.yaw θ z)
  cut_yaw (s θ ρ h z) :
    cut m s ρ h (FullPort.yaw θ z) = mapPt (azimuth 3 θ) (cut m s ρ h z)
  slice_yaw (s θ) {ρ h z} : On m ρ h z →
    slice m s ρ h (FullPort.yaw θ z) = mapR (azimuth 3 θ) (slice m s ρ h z)

  /- Compatibility. -/
  on_plane (ρ h j z) : On m ρ h (FullPort.plane (j, z)) ↔ m.frame.On ρ h j z
  cut_plane (s ρ h j z) :
    cut m s ρ h (FullPort.plane (j, z)) = mapPt planeIncl (m.frame.cut s ρ h j z)
  slice_plane (s) {ρ h j z} : m.frame.On ρ h j z →
    slice m s ρ h (FullPort.plane (j, z)) = mapR planeIncl (m.frame.slice s ρ h (j, z))
  twin (s) {ρ h z} : m.frame.On ρ h 0 (0, z) →
    TwinAt m h ρ (m.frame.slice s ρ h) (red m s ρ h) z

  /- Newtonian scaling: to energy h and spin σ * j. -/
  on_scale {σ ρ h j z} : 0 < σ →
    On m ρ (h * σ ^ 2) (FullPort.red ρ (j, z)) →
    On m (σ * ρ) h (FullPort.red (σ * ρ) (σ * j, z))
  red_scale (s) {σ ρ h j z} : 0 < σ →
    On m ρ (h * σ ^ 2) (FullPort.red ρ (j, z)) →
    red m s (σ * ρ) h (σ * j, z) = (dilation σ).rpt m (red m s ρ (h * σ ^ 2) (j, z))

variable {m}

lemma Good.eventually_on (g : Good m) {ρ h z} (hz : On m ρ h z) :
    ∀ᶠ x : ℝ × ℝ × FullPort in 𝓝 (ρ, h, z), On m x.1 x.2.1 x.2.2 :=
  g.open_on.mem_nhds hz

def Spec : Prop := ∀ {m : Wedge}, m.Pos → Good m

end OAI.MathematicalPhysics.NewtonianGravity.Two.Turn.Space

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Turn
open Triple Euler Filter
open scoped Topology

/-! ## Transition interface -/

/-- Full transition map with duration. -/
structure Leg where
  out : ℝ → FullPort → FullPort
  time : ℝ → FullPort → ℝ

namespace Leg

variable (L : Leg) (m : Wedge) (s : Side) (ρ : ℝ) (s' : Side) (ρ' : ℝ)

/-- Fee from the duration and output longitude, scaling to units k. -/
def fee (k h : ℝ) (z : FullPort) : Pair :=
  (k ^ 3 * L.time h z, (L.out h z).1.1.1)

structure At (h : ℝ) (z : FullPort) : Prop where
  analytic : AnalyticAt ℝ (fun p : ℝ × FullPort => L.out p.1 p.2) (h, z)
  analytic_time : AnalyticAt ℝ (fun p : ℝ × FullPort => L.time p.1 p.2) (h, z)
  source : Space.On m ρ h z
  target : Space.On m ρ' h (L.out h z)
  pass : Pass m h (Space.slice m s ρ h z) (Space.slice m s' ρ' h (L.out h z)) (L.time h z)
  hop {k H j w} :
    0 < k → h = H * k ^ 2 →
    FullPort.RedOK ρ (j, w) → z = FullPort.red ρ (j, w) →
      Hop m H (Space.red m s (k * ρ) H (k * j, w))
        (Space.red m s' (k * ρ') H (k * j, (L.out h z).2))
        (L.fee k h z)

/-- Linearized output port for an input with no attitude variation. -/
def portD (h : ℝ) (z : FullPort) (v : Port 3) : Port 3 :=
  (fderiv ℝ (L.out h) z (0, v)).2

/-- Behavior needed at a collinear orbit. -/
structure AxialAt (h : ℝ) (z : FullPort) : Prop where
  dlat (t : ℝ) (v : Port 3) :
    (fderiv ℝ (L.out h) z ((0, (t, 0)), v)).2 = L.portD h z v
  equiv (v : Port 3) :
    L.portD h z (Port.equator 3 v) = Port.equator 3 (L.portD h z v)

/-- Planar data fit the spatial transition. -/
structure Planar (h j : ℝ) (w w' : W) (δ : Pair) : Prop where
  out_plane :
    L.out h (FullPort.plane (j, w)) =
      FullPort.yaw δ.2 (FullPort.plane (j, w'))
  time_plane :
    L.time h (FullPort.plane (j, w)) = δ.1

/-- Good around homographic data. -/
structure Around (h j : ℝ) (δ : Pair) : Prop where
  eventually_at :
    ∀ᶠ p in 𝓝 (h, FullPort.plane (j, 0)), L.At m s ρ s' ρ' p.1 p.2
  planar : L.Planar h j 0 0 δ
  nearby :
    ∀ᶠ p : ℝ × ℝ × W × W × Pair in 𝓝 (h, j, 0, 0, δ),
      Hop m p.1 (m.frame.slice s ρ p.1 (p.2.1, p.2.2.1))
        (m.frame.slice s' ρ' p.1 (p.2.1, p.2.2.2.1)) p.2.2.2.2 →
      L.Planar p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  axial : j = 0 → δ.2 = 0 →
    ∀ᶠ p in 𝓝 (h, (0 : Pair)), L.AxialAt p.1 (0, 0, p.2)

/-- Transition interface. -/
def Spec : Prop :=
  ∀ {m : Wedge} {s ρ s' ρ' h j δ},
    m.Pos → m.frame.On ρ h j 0 → m.frame.On ρ' h j 0 →
    Hop m h (m.frame.slice s ρ h (j, 0)) (m.frame.slice s' ρ' h (j, 0)) δ →
      ∃ L : Leg, L.Around m s ρ s' ρ' h j δ

end Leg
end OAI.MathematicalPhysics.NewtonianGravity.Two.Turn
