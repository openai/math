module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Optic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pilot.Worthy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Palette

/-!
# Access conditions for the screen solver

ADS qscreen. Here are two kinds of inputs for the operators in
`Screen.Portal`, and corresponding conditions on families:

* `OpenDoor` is sufficient for `regular`. `BaseDoor` is a special
  case adapted to the scales of the small-body problem.
* `Enabled` is sufficient for `grow`. This requires a check of
  center holonomy against a vertical axis. With controls it also
  requires admissible marks. Their transversality condition
  `Marks.Fit` is tested on the **regular** forecast.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open ZoomCalc Wave Wave.Lab Echo

variable [Request] [Design] [Block] [Loom]

structure OpenDoor (k v : ℝ) (P : Plan) (σ : Speed) (p : WallTen) : Prop where
  valid : P.Valid k
  cold : P.heat = none
  enough : tidyReq k ≤ v
  speed : Price v σ
  face : P.Face k p
  signal : SignalW p
  cost (θ x) : Price v (p θ x)

structure BaseDoor (k : ℝ) (P : Plan) (σ : Speed) (p : WallTen) : Prop where
  valid : P.Valid k
  cold : P.heat = none
  ceiling : k ≤ (s 488 : ℝ)
  speed : Price (lumen - PredMeter) σ
  face : P.Face k p
  signal : SignalW p
  cost (θ x) : Price (lumen / 2 - PredMeter) (p θ x)

/-- Cross-product vector of the central connection nearly vertical
and with vertical component not too small on the response scale. -/
structure Axled (k : ℝ) (A : KV 3) : Prop where
  axial_ne : A 2 ≠ 0
  axial_inv : Price (-lumen - PredMeter * k) (A 2)⁻¹
  first : Price 20 (A 0 / A 2)
  second : Price 20 (A 1 / A 2)
  scale : ExactPrice (lumen - (Bb + Jj)) (A 2)

/-- Width of a test signal, accommodating both the palette and
the clock calibration. -/
structure Marks.Sync (M : Marks) (P : Plan) (χ : Signal) : Prop where
  lifts : Lifts χ
  periodic (t n : K) : IntK n → χ (t + K.pi * n) = χ t
  wide (t) : Hol χ {y | High P.p ((y - t) / P.s.L t) ∨ High (-1) ((y - t) / M.radius)}

/-- Accuracy and transversality at the forecast scale.
Actual calibration will use the readings of the body itself,
but we will have the accuracy to infer transversality for them
from this condition. -/
structure Marks.Fit (M : Marks) (P : Plan) (g : LabTen) : Prop where
  inv_ne : M.inv.det ≠ 0
  inv_cost : Price (-PredMeter) M.inv
  time_pos : 0 < M.radius
  ang_pos : 0 < M.ang
  time_cost : Price (-PredMeter) M.radius⁻¹
  ang_cost : Price (-PredMeter) M.ang⁻¹
  time_small : Price 5 M.radius
  ang_small : Price 5 M.ang
  ticks_sync (i) : M.Sync P (M.ticks i)
  ticks_cost (i t) : Price (-PredMeter) (M.ticks i t)
  pred_zero : Price 1 (M.pred g 0)
  pred_jac (x v) : Price 0 x → Price 0 v → Price 1 (difZ (M.pred g) x v - v)

structure Enabled [Tidy] (q : Pilot) (k : ℝ) (P : Plan) (σ : Speed) (p : WallTen)
    (M : Option Marks) (χ : Signal) : Prop extends BaseDoor k P σ p where
  worthy : q.Worthy
  axled : Axled k (centerConn (regular P.s σ p))
  absent : M = none → χ = 0
  present : ∀ μ, M = some μ →
    μ.Fit P (regular P.s σ p) ∧ μ.Sync P χ ∧ (∀ t, Price PierceCost (χ t))

variable {X R : Type} [Reps X R]

structure UseOpen (F : Family X) (v : ℝ) (σ : X → Speed) (p : X → WallTen) : Prop where
  valid : F.Valid
  cold : ∀ x ∈ F.dom, (F.plan x).heat = none
  enough : tidyReq F.k ≤ v
  speed : F.Item v σ
  face : F.Face v p
  signal : ∀ x ∈ F.dom, SignalW (p x)

structure UseTone (F : Family X) (χ : X → Signal) : Prop where
  lifts : LiftsOn (Function.uncurry χ) (F.dom ×ˢ Set.univ)
  arc {x f} : F.paths x f → ∀ t, Arc (fun z => χ (x z) t)

/-- For families with marks, we use paths without retiming. -/
structure UseGrow [Tidy] (q : Pilot) (F : Family X) (σ : X → Speed) (p : X → WallTen)
    (M : Option Marks) (χ : X → Signal) : Prop where
  valid : F.Valid
  enabled : ∀ x ∈ F.dom, Enabled q F.k (F.plan x) (σ x) (p x) M (χ x)
  speed : F.Item (lumen - PredMeter) σ
  face : F.Face (lumen / 2 - PredMeter) p
  rest {x f} : M ≠ none → F.paths x f → f = fun _ => id
  tone : UseTone F χ

theorem UseOpen.eval {F : Family X} {v : ℝ} {σ : X → Speed} {p : X → WallTen}
    (h : UseOpen F v σ p) (x) (hx : x ∈ F.dom) :
    OpenDoor F.k v (F.plan x) (σ x) (p x) :=
  ⟨h.valid.plan x hx, h.cold x hx, h.enough, h.speed.price x hx, h.face.face x hx,
    h.signal x hx, h.face.price x hx⟩

variable {k v : ℝ} {P : Plan} {σ : Speed} {p : WallTen} {q : Pilot} {M : Option Marks}
variable {χ : Signal}

theorem OpenDoor.single (h : OpenDoor k v P σ p) :
    UseOpen (Family.singleton P k) v (fun _ => σ) (fun _ => p) :=
  ⟨Family.valid_singleton.mpr h.valid, fun _ _ => h.cold, h.enough,
    Family.item_singleton.mpr h.speed, Family.face_singleton.mpr ⟨h.face, h.cost⟩, fun _ _ => h.signal⟩

theorem Enabled.unmarked [Tidy] (h : Enabled q k P σ p M χ) :
    Enabled q k P σ p none 0 :=
  ⟨h.toBaseDoor, h.worthy, h.axled, fun _ => rfl, fun _ e => nomatch e⟩

theorem UseTone.single (h : Lifts χ) :
    UseTone (Family.singleton P k) (fun _ => χ) :=
  ⟨h.comp LiftsOn.id.snd (fun _ _ => Set.mem_univ _), fun h => h.elim⟩

theorem Enabled.lifts [Tidy] (h : Enabled q k P σ p M χ) : Lifts χ := by
  cases M with
  | none =>
    rw [h.absent rfl]
    exact LiftsOn.const 0
  | some μ =>
    exact (h.present μ rfl).2.1.lifts

theorem Enabled.single [Tidy] (h : Enabled q k P σ p M χ) :
    UseGrow q (Family.singleton P k) (fun _ => σ) (fun _ => p) M (fun _ => χ) :=
  ⟨Family.valid_singleton.mpr h.valid, fun _ _ => h, Family.item_singleton.mpr h.speed,
    Family.face_singleton.mpr ⟨h.face, h.cost⟩, fun _ h => h.elim, UseTone.single h.lifts⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
