module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTorusCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.BoxPatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysPalette
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Localization along a radial front

Reflecting proof, ADS qecho (radial assertion), qpre (high-frequency
data and transition). We restrict to the primary mark centered at zero.

`Color` imposes the tangential wavefront rule through middle boxes of a
radial leg. This is augmented by charge neutrality, angular bandwidth
and flexible radial regularity at endpoints. `Column` is the interval
version not asking for radial regularity. `Mid` asks for localization
only away from endpoints. `Cool` is used all the way through the center
and wall with through regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Channel

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Echo

open Echo.Rays (Dir Vec)

variable [Request] [Design] [Block] [Loom]

/-- The unperturbed leg. -/
def axis (σ : Dir) (x : K) (n : KS2) : KESU :=
  (σ.val * x, KS3.polar x n)

/-- Center region, in radial coordinates. -/
def Center (P : Plan) (x : K) : Prop := High 0 (x / P.s.L 0)

/-- Wall region. -/
def Edge (P : Plan) (x : K) : Prop := Price P.p ((K.pi / 2 - x) / P.s.L 0)

def middle (P : Plan) : Set K :=
  {x ∈ Set.Icc 0 (K.pi / 2) | ¬ Center P x ∧ ¬ Edge P x}

/-- Signed radial step in a tangent patch: the opposite null coordinate
changes by one box. -/
def stride (P : Plan) (σ : Dir) (x : K) : K :=
  σ.val / 2 * Box.spanAt P.s.L P.p (2 * σ.val * x)

/-- Radial and angular coordinates in the tangent patch, allowing
redundancy in the angular coordinates. -/
def tangent (P : Plan) (σ : Dir) (x : K) (n : KS2) (u : Box.Patch) : K × KS2 :=
  (x + stride P σ x * u.1, Box.moveN n.1 (mon P.p • u.2))

/-- Restrict frequencies from a polar box to the tangent patch. -/
def arrows (p : ℝ) (σ : Dir) (v : Rays.View) : Box.Patch :=
  mon p • (-v.2.1 (-σ), v.2.2)

/-- Allowed tangent frequencies through a middle point, up to uncertainty. -/
def Tangential (P : Plan) (σ : Dir) (x : K) (n : KS2) (l : Phase) (η : Box.Patch) : Prop :=
  ∃ v, Rays.Allow P (axis σ x n) l v ∧ Price 0 (η - arrows P.p σ v)

/-- Tangential wavefront rule in middle patches. -/
def AxisWF (P : Plan) (σ : Dir) (l : Phase) (g : K → KS2 → KC) : Prop :=
  ∀ x ∈ middle P, ∀ n η,
    Box.WF (fun u => Function.uncurry g (tangent P σ x n u)) η → Tangential P σ x n l η

/-- Domain and optional radial radius at endpoints. Radius zero for no
radial regularity assumption. -/
structure Reach where
  dom : Set K
  rad : K → K

def bare (P : Plan) : Reach := ⟨middle P, 0⟩

def segment (a b : K) : Reach := ⟨Set.Icc a b, 0⟩

open Classical in
/-- Full interval through a halo of width exponent `r`. -/
def halo (P : Plan) (r : ℝ) : Reach where
  dom := kThick r (Set.Icc 0 (K.pi / 2))
  rad x := mon r + if Center P x then mon P.p * |x| else |K.pi / 2 - x|

/-- Plans in the radial localization lemmas. -/
structure Good (P : Plan) : Prop where
  valid : ∃ k, P.Valid k
  present : P.g.u 0 ≠ 0
  center : P.g.q 0 = 0

/-- Conditions for the algebra of localized fields. -/
structure Ready (P : Plan) (R : Reach) : Prop extends Good P where
  sub : middle P ⊆ R.dom
  ends : ∀ x ∈ R.dom, x ∉ middle P → Center P x ∨ Edge P x
  stay : ∀ x ∈ R.dom, x ∉ middle P → ∀ t ∈ delta, x + R.rad x * t ∈ R.dom \ middle P

/-- Width condition yielding automatic regularity. -/
structure Broad (P : Plan) (R : Reach) (r : ℝ) : Prop extends Ready P R where
  width : ∃ k, P.Valid k ∧ 2 * k ≤ r
  radius : ∀ x ∈ R.dom, x ∉ middle P → R.rad x ≠ 0 ∧ Price (-r) (R.rad x)⁻¹

/-- Fields in stamp coordinates: initial phase, radius, direction. -/
protected abbrev Field (A : Type) := Phase → K → KS2 → A

/-- Uncurried domain. -/
def belt (s : Set K) : Set (Phase × K × KS2) := {z | z.2.1 ∈ s}

def Field.flat {A : Type} (f : Channel.Field A) (z : Phase × K × KS2) : A :=
  f z.1 z.2.1 z.2.2

/-- Localization conditions for a scalar field. -/
structure Tint (P : Plan) (σ : Dir) (R : Reach) (f : Channel.Field K) : Prop where
  lifts : LiftsOn f.flat (belt R.dom)
  per (x) (hx : x ∈ R.dom) (n) : Phase.Per (fun θ => f θ x n)
  order (x) (hx : x ∈ R.dom) (n) : Phase.Order 2 (fun θ => f θ x n)
  neutral (x) (hx : x ∈ R.dom) (hm : x ∉ middle P) (θ θ' n) : f θ x n = f θ' x n
  angle (x) (hx : x ∈ R.dom) (hm : x ∉ middle P) (θ n) : Hol (f θ x) (kBall P.p n)
  radial (x) (hx : x ∈ R.dom) (hm : x ∉ middle P) (θ n) :
    Arc (fun t => f θ (x + R.rad x * t) n)
  wf (l : Phase) (hl : l.Label) :
    AxisWF P σ l (fun x n => Phase.coeff (fun θ => (f θ x n : KC)) l)

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Localization conditions componentwise. -/
def Color (P : Plan) (σ : Dir) (R : Reach) (f : Channel.Field A) : Prop :=
  ∀ i, Tint P σ R (fun θ x n => Cart.coord (f θ x n) i)

/-- Localization at middle patches only. -/
abbrev Mid (P : Plan) (σ : Dir) (f : Channel.Field A) :=
  Color P σ (bare P) f

/-- Localization along a segment. -/
abbrev Column (P : Plan) (σ : Dir) (a b : K) (f : Channel.Field A) :=
  Color P σ (segment a b) f

/-- Localization through center and wall. -/
abbrev Cool (P : Plan) (σ : Dir) (r : ℝ) (f : Channel.Field A) :=
  Color P σ (halo P r) f

variable {P : Plan} {R : Reach} {σ : Dir} {f : Channel.Field A}

theorem Color.tint {g : Channel.Field K} (h : Color P σ R g) : Tint P σ R g := h ()

theorem Tint.color {g : Channel.Field K} (h : Tint P σ R g) : Color P σ R g :=
  fun _ => h

namespace Color

theorem coord (h : Color P σ R f) (i) :
    Color P σ R (fun θ x n => Cart.coord (f θ x n) i) :=
  (h i).color

theorem of_coord (h : ∀ i, Color P σ R (fun θ x n => Cart.coord (f θ x n) i)) :
    Color P σ R f :=
  fun i => (h i).tint

theorem per (h : Color P σ R f) (x) (hx : x ∈ R.dom) (n) :
    Phase.Per (fun θ => f θ x n) :=
  fun θ k hk => Cart.coord.injective (funext fun i => (h i).per _ hx n θ k hk)

theorem order (h : Color P σ R f) (x) (hx : x ∈ R.dom) (n) :
    Phase.Order 2 (fun θ => f θ x n) := by
  have : Phase.Order 2 (fun θ => Cart.coord (f θ x n)) :=
    Phase.order_pi.mpr fun i => (h i).order _ hx n
  simpa only [LinearEquiv.symm_apply_apply] using this.map Cart.coord.symm

theorem neutral (h : Color P σ R f) (x) (hx : x ∈ R.dom) (hm : x ∉ middle P) (θ θ' n) :
    f θ x n = f θ' x n :=
  Cart.coord.injective (funext fun i => (h i).neutral _ hx hm θ θ' n)

theorem angle (h : Color P σ R f) (x) (hx : x ∈ R.dom) (hm : x ∉ middle P) (θ n) :
    Hol (f θ x) (kBall P.p n) :=
  fun _ ha hd => Cart.arc_iff.mpr fun i => (h i).angle _ hx hm θ n ha hd

theorem radial (h : Color P σ R f) (x) (hx : x ∈ R.dom) (hm : x ∉ middle P) (θ n) :
    Arc (fun t => f θ (x + R.rad x * t) n) :=
  Cart.arc_iff.mpr fun i => (h i).radial _ hx hm θ n

section
variable {S : Type} [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem lifts (h : Color P σ R f) : LiftsOn f.flat (belt R.dom) :=
  LiftsOn.coord_iff.mpr fun i => (h i).lifts

/-- Extend localization from the middle region by neutral fields. -/
theorem of_mid
    (h : Mid P σ f) (lift : LiftsOn f.flat (belt R.dom))
    (neutral : ∀ x ∈ R.dom, x ∉ middle P → ∀ θ θ' n, f θ x n = f θ' x n)
    (angle : ∀ x ∈ R.dom, x ∉ middle P → ∀ θ n, Hol (f θ x) (kBall P.p n))
    (radial : ∀ x ∈ R.dom, x ∉ middle P → ∀ θ n, Arc (fun t => f θ (x + R.rad x * t) n)) :
    Color P σ R f := fun i =>
  { lifts := lift.coord.apply i
    per x hx n := by
      by_cases hm : x ∈ middle P
      · exact (h i).per _ hm n
      · exact fun θ _ _ => congrArg (fun a => Cart.coord a i) (neutral _ hx hm _ θ n)
    order x hx n := by
      by_cases hm : x ∈ middle P
      · exact (h i).order _ hm n
      · have eq : (fun θ => Cart.coord (f θ x n) i) = (fun _ => Cart.coord (f 0 x n) i) :=
          funext fun θ => congrArg (fun a => Cart.coord a i) (neutral _ hx hm θ _ n)
        rw [eq]
        exact .const _ _
    neutral x hx hm θ θ' n := congrArg (fun a => Cart.coord a i) (neutral _ hx hm θ θ' n)
    angle x hx hm θ n _ ha hd := Cart.arc_iff.mp (angle _ hx hm θ n ha hd) i
    radial x hx hm θ n := Cart.arc_iff.mp (radial _ hx hm θ n) i
    wf := (h i).wf }

end

theorem mid (h : Color P σ R f) (hr : Ready P R) : Mid P σ f := fun i =>
  { lifts := (h i).lifts.mono (fun _ hx => hr.sub hx)
    per := fun x hx => (h i).per x (hr.sub hx)
    order := fun x hx => (h i).order x (hr.sub hx)
    neutral := fun _ hx hm => False.elim (hm hx)
    angle := fun _ hx hm => False.elim (hm hx)
    radial := fun _ hx hm => False.elim (hm hx)
    wf := (h i).wf }

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem pair (hf : Color P σ R f) {g : Channel.Field B} (hg : Color P σ R g) :
    Color P σ R (fun θ x n => (f θ x n, g θ x n)) :=
  fun
  | .inl i => hf i
  | .inr i => hg i

theorem fst {g : Channel.Field (A × B)} (h : Color P σ R g) :
    Color P σ R (fun θ x n => (g θ x n).1) := fun i => h (.inl i)

theorem snd {g : Channel.Field (A × B)} (h : Color P σ R g) :
    Color P σ R (fun θ x n => (g θ x n).2) := fun i => h (.inr i)

variable {ι κ : Type} [Finite ι] [Finite κ]
variable {C : ι → Type} [∀ i, AddCommGroup (C i)] [∀ i, Module K (C i)]
variable [∀ i, Prices (C i)] [∀ i, Arcs (C i)] [∀ i, Cart (C i)]

theorem pi {g : Channel.Field (∀ i, C i)} (h : ∀ i, Color P σ R (fun θ x n => g θ x n i)) :
    Color P σ R g := fun i => h i.fst i.snd

theorem apply {g : Channel.Field (∀ i, C i)} (h : Color P σ R g) (i) :
    Color P σ R (fun θ x n => g θ x n i) := fun j => h ⟨i,j⟩

theorem matrix {g : Channel.Field (Matrix ι κ A)}
    (h : ∀ i j, Color P σ R (fun θ x n => g θ x n i j)) :
    Color P σ R g := fun i => h i.1 i.2.1 i.2.2

theorem entry {g : Channel.Field (Matrix ι κ A)} (h : Color P σ R g) (i j) :
    Color P σ R (fun θ x n => g θ x n i j) := fun k => h ⟨i,j,k⟩

end Color

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Channel
