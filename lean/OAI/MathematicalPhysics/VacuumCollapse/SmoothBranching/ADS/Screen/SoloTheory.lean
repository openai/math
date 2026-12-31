module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Picture
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.PortalTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kiosk.CollarKiosk

/-!
# Screen solver with anchors

ADS qscreen, qpre. This interface accompanies `PortalTheory`.
We expose

* the state, its picture estimates and its boundary conditions;
* solves near an existing solution ("reruns"), with changed wall momentum
  and controls at refined width, keeping the axes fixed;
* the linear solver with bulk forcing ("servo"), used in particular
  to finish solving for the high-band parametrix.

In `SoloTheory` the fields stored in `Portal` are related to the
state. The metric is that of the state, the reading is that
determined by the observation station.

Reruns allow us to vary through solutions with a thinner palette.
For these, we need slightly less family regularity than for the
primary solver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ext Wave Wave.Lab Echo

variable [Request] [Design] [Block] [Loom]

class Solo where
  reader : Pilot → Kiosk.Reader
  lead (q : Pilot) (s : Strip) (σ : Speed) (p : WallTen) : Baton
  solo (q : Pilot) (s : Strip) (σ : Speed) (p : WallTen) (M : Option Marks) (χ : Signal) : Act
  rerun (q : Pilot) (s : Strip) (σ : Speed) (p : WallTen) (M : Option Marks) (χ : Signal)
    (z : Strip) (δp : WallTen) (δχ : Signal) : Act

export Solo (lead solo rerun)

def panel [Solo] (q : Pilot) (M : Option Marks) : Kiosk.Panel :=
  ⟨q, Solo.reader q, M⟩

/-- Size and shape requirement on changes for reruns. -/
structure Change (k v : ℝ) (P Z : Plan) (M : Option Marks) (δp : WallTen) (δχ : Signal) : Prop where
  size : (s 819 : ℝ) ≤ v
  valid : Z.Valid k
  cold : Z.heat = none
  refines : Z.Refines P
  signal : Z.Signal k v δp
  absent : M = none → δχ = 0
  present : ∀ μ, M = some μ → μ.Sync Z δχ ∧ (∀ t, Price v (δχ t))

structure Act.SoundArc (a : K → Act) : Prop where
  arc (θ x) : x ∈ shell gate 1 → Arc (fun z => (a z).sound.1 θ x)
  knob (T n) : Arc (fun z => Knob.point n ((a z).sound.2 T))

structure Act.Orb (a b : Act) (σ τ : Speed) (r : Phase → Phase → Prop) : Prop where
  agree : AgreeT r a.sound.1 b.sound.1 (shell gate 1)
  drive : AgreeW r (Lab.drive σ a.sound.1) (Lab.drive τ b.sound.1)
  knob : a.sound.2 = b.sound.2

/-- State property of the primary solve. -/
structure Soloed [Tidy] [Solo] [Kiosk.Feedback]
    (q : Pilot) (k : ℝ) (P : Plan) (σ : Speed) (p : WallTen)
    (M : Option Marks) (χ : Signal) : Prop where
  cast : Cast q k P (regular P.s σ p) (lead q P.s σ p) (solo q P.s σ p M χ)
  quiet : Kiosk.Quiet (panel q M) σ (lead q P.s σ p).Q (solo q P.s σ p M χ).sound χ
  det (θ x) : x ∈ shell gate 1 → ExactPrice 0 ((solo q P.s σ p M χ).sound.1 θ x).det
  inv : (spanRange q k P (lead q P.s σ p).Q).Full 13 0
    (fun θ x => ((solo q P.s σ p M χ).sound.1 θ x)⁻¹)
  vol : (spanRange q k P (lead q P.s σ p).Q).Full 13 0
    (fun θ => EE.Spot.vol ((solo q P.s σ p M χ).sound.1 θ))
  off : χ = 0 → solo q P.s σ p M χ = solo q P.s σ p none 0
  close :
    let R := spanRange q k P (lead q P.s σ p).Q
    let h := (solo q P.s σ p M χ).sound - (solo q P.s σ p none 0).sound
    R.Full 13 (100 * life) h.1 ∧ R.Knows (100 * life) h.2

/-- State property after a change. -/
structure Reran [Solo] [Kiosk.Feedback]
    (q : Pilot) (k v : ℝ) (Z : Plan) (σ : Speed) (p : WallTen) (M : Option Marks)
    (χ : Signal) (Q : KMat 3 3) (a a' : Act) : Prop where
  quiet : Kiosk.Quiet (panel q M) σ Q a'.sound χ
  det (θ x) : x ∈ shell gate 1 → ExactPrice 0 (a'.sound.1 θ x).det
  mom : Lab.mom σ a'.sound.1 = p
  radialCollar (θ x) (hx : x ∈ shell gate 1) (hc : Z.s.Collar x) : FG.Radial (a'.sound.1 θ) x
  drive : Z.Signal k 0 (Lab.drive σ a'.sound.1)
  full : (spanRange q k Z Q).Full 14 (v - s 818) (a'.sound.1 - a.sound.1)
  knows : (spanRange q k Z Q).Knows (v - s 818) (a'.sound.2 - a.sound.2)

/-- Linear solve with interior and boundary loads. -/
structure Servo [Solo] [Kiosk.Feedback]
    (q : Pilot) (M : Option Marks) (R : Range) (v : ℝ)
    (σ : Speed) (χ : Signal) (b f h : Kin.Burden) : Prop where
  tangent : Kiosk.Tangent (panel q M) σ R.Q b h
  mom : dmom σ b.1 h.1 = 0
  load : Kin.SameB ftn (Kiosk.dLoad (panel q M) σ R.Q b χ h) f
  full : R.Full 15 v h.1
  knows : R.Knows v h.2
  radialCollar (θ x) (hx : x ∈ shell gate 1) (hc : R.P.s.Collar x) : FG.RadialVar (h.1 θ) x
  face : R.P.Face R.k (Lab.dDrive σ h.1)

section
variable {X R : Type} [Reps X R]

/-- Use a whole family of changes; here at a fixed refined plan, on families
  with no retiming along paths. -/
structure UseChange (F : Family X) (v : ℝ) (Z : Plan) (M : Option Marks)
    (δp : X → WallTen) (δχ : X → Signal) : Prop where
  change : ∀ x ∈ F.dom, Change F.k v (F.plan x) Z M (δp x) (δχ x)
  rest {x f} : F.paths x f → f = fun _ => id
  tone : UseTone F δχ
  face : ({ F with plan := fun _ => Z } : Family X).Face v δp

structure Tracks (q : Pilot) (F : Family X) (Q : X → KMat 3 3) (a : X → Act) : Prop where
  axes : F.Item 0 Q
  arc {x} : F.paths x (fun _ => id) →
    (∀ z ∈ delta, High q.width (Q (x z) - Q (x 0))) → Act.SoundArc (fun z => a (x z))

end

variable [Tidy] [Portal] [Solo] [Kiosk.Feedback]

class SoloTheory : Prop where
  grow_eq (q s σ p M χ) : grow q s σ p M χ = (solo q s σ p M χ).sound.1

  reading_eq (q s σ p μ χ) : reading q s σ p μ χ =
    Kiosk.record (panel q (some μ)) (Kiosk.here (lead q s σ p).Q (solo q s σ p (some μ) χ).sound)

  soloed {q k P σ p M χ} :
    Enabled q k P σ p M χ → Soloed q k P σ p M χ

  tracks {X R : Type} [Reps X R] {q} {F : Family X} {σ p M χ} :
    UseGrow q F σ p M χ →
      Tracks q F (fun x => (lead q (F.strip x) (σ x) (p x)).Q)
        (fun x => solo q (F.strip x) (σ x) (p x) M (χ x))

  axes_thin {q k P σ p₁ p₂ M χ} :
    Enabled q k P σ p₁ M χ → Enabled q k P σ p₂ M χ →
    (∀ θ x, Price (life / 2) (p₁ θ x - p₂ θ x)) →
      High q.width ((lead q P.s σ p₁).Q - (lead q P.s σ p₂).Q)

  orb {q k P₁ P₂ σ₁ σ₂ p₁ p₂ M χ r} :
    Enabled q k P₁ σ₁ p₁ M χ → Enabled q k P₂ σ₂ p₂ M χ →
    P₁.s = P₂.s → Lab.Relation σ₁ σ₂ r → AgreeW r p₁ p₂ →
      (lead q P₁.s σ₁ p₁).Q = (lead q P₂.s σ₂ p₂).Q ∧
      Act.Orb (solo q P₁.s σ₁ p₁ M χ) (solo q P₂.s σ₂ p₂ M χ) σ₁ σ₂ r

  reran {q k P σ p M χ v Z δp δχ} :
    Enabled q k P σ p M χ → Change k v P Z M δp δχ →
      Reran q k v Z σ (p + δp) M (χ + δχ) (lead q P.s σ p).Q
        (solo q P.s σ p M χ) (rerun q P.s σ p M χ Z.s δp δχ)

  rerun_zero (q s σ p M χ z) : rerun q s σ p M χ z 0 0 = solo q s σ p M χ

  tracks_rerun {X R : Type} [Reps X R] {q} {F : Family X} {σ p M χ v Z δp δχ} :
    UseGrow q F σ p M χ → UseChange F v Z M δp δχ →
      let a := fun x => rerun q (F.strip x) (σ x) (p x) M (χ x) Z.s (δp x) (δχ x)
      Tracks q F (fun x => (lead q (F.strip x) (σ x) (p x)).Q) a ∧
      ({ F with plan := fun _ => Z } : Family X).Face 0
        (fun x => Lab.drive (σ x) (a x).sound.1)

  orb_rerun {q k P₁ P₂ σ₁ σ₂ p₁ p₂ M χ v Z₁ Z₂ δp₁ δp₂ δχ r} :
    Enabled q k P₁ σ₁ p₁ M χ → Enabled q k P₂ σ₂ p₂ M χ →
    Change k v P₁ Z₁ M δp₁ δχ → Change k v P₂ Z₂ M δp₂ δχ →
    P₁.s = P₂.s → Z₁.s = Z₂.s → Lab.Relation σ₁ σ₂ r → AgreeW r p₁ p₂ →
    AgreeW r δp₁ δp₂ →
      Act.Orb (rerun q P₁.s σ₁ p₁ M χ Z₁.s δp₁ δχ)
        (rerun q P₂.s σ₂ p₂ M χ Z₂.s δp₂ δχ) σ₁ σ₂ r

  servo {q k P σ p M χ Z T j v} {f : Kin.Burden} :
    Enabled q k P σ p M χ → Z.Refines P → 13 ≤ j → j < 15 →
    let b := (solo q P.s σ p M χ).sound
    let R := { spanRange q k Z (lead q P.s σ p).Q with T := T }
    R.Valid j → Kin.NeatB ftn f → Kin.Aligned σ.ν ftn R.Q b.1 b.2 f →
    R.Full j v f.1 → R.Knows v f.2 →
      ∃ h, Servo q M R (v - 10 * life) σ χ b f h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
