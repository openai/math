module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.ClearedAndSmoothPressureDayData
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.SpatialAndObservationOperators
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.MixedJetsWithExtraDerivative


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

/-!
## Sources and action domains
-/

section

/-- Compactly supported in the workspace. -/
def Tucked (Ω : Set AsymptoticVector3) {E : Type} [Zero E] (f : AsymptoticVector3 → E) : Prop :=
  ∃ K, KSet K ∧ K ⊆ Ω ∧ Inside Ω K f

variable {P E : Type} {P₀ E₀ : ℕ → Type}

/-- Compactly supported on every slice with a uniform compact. -/
def Packed [Zero E] (U : Set P) (Ω : Set AsymptoticVector3) (f : P × AsymptoticVector3 → E) : Prop :=
  ∃ K, KSet K ∧ K ⊆ Ω ∧ ∀ t ∈ U, Inside Ω K (fun x => f (t, x))

abbrev Board.Packed [Zero E] (b : Board) : FieldOn E → Prop :=
  PressureLaw.Packed b.U b.Ω

variable [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Regular source with compact support. -/
structure Source (Ω : Set AsymptoticVector3) (f : AsymptoticVector3 → E) : Prop where
  reg : RegularOn f Ω
  tucked : Tucked Ω f

variable [Model P P₀] [NormedAddCommGroup P] [NormedSpace 𝓡 P]

/-- Parameterized regular source. -/
structure Payload (U : Set P) (Ω : Set AsymptoticVector3) (f : P × AsymptoticVector3 → E) : Prop where
  reg : RegularOn f (U ×ˢ Ω)
  packed : Packed U Ω f

abbrev Board.Payload (b : Board) : FieldOn E → Prop :=
  PressureLaw.Payload b.U b.Ω

end

namespace Shot

/-- Physical-space velocity emitted by this momentum. -/
def output (s : Shot) (Ω : Set AsymptoticVector3)
    (m : AsymptoticVector3 → AsymptoticVector3) : AsymptoticVector3 → AsymptoticVector3 :=
  NearlyInternal.cLeray (s.push Ω m)

/-- Static test of momentum, measurable from its exterior velocity. -/
def Reports (s : Shot) (Ω : Set AsymptoticVector3)
    (probe : AsymptoticVector3 → AsymptoticVector3) : Prop :=
  ∀ u v, Source Ω u → Source Ω v →
    EqOn (s.output Ω u) (s.output Ω v) (s.Y '' Ω)ᶜ →
      spaceIntegral (Ω.indicator fun x => probe x ⬝ᵥ u x) =
        spaceIntegral (Ω.indicator fun x => probe x ⬝ᵥ v x)

end Shot

section Act

variable {P E F G : Type} {P₀ F₀ G₀ : ℕ → Type}
  [Model P P₀] [NormedAddCommGroup P] [NormedSpace 𝓡 P]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
  [Model G G₀] [NormedAddCommGroup G] [NormedSpace 𝓡 G]

/-- A linear domain of fields. -/
structure LinearDomain (D : (P → E) → Prop) : Prop where
  zero : D 0
  add : ∀ {f g}, D f → D g → D (f + g)
  smul : ∀ {f}, D f → ∀ c : 𝓡, D (c • f)

/-- Regular linear operation on fields. Congruence here requires no
domain conditions (all our operators respect equality on workspace). -/
structure Act (U : Set P) (D : (P → E) → Prop) (T : (P → E) → P → F) : Prop where
  domain : LinearDomain D
  reg : ∀ {f}, D f → RegularOn (T f) U
  congr : ∀ {f g}, EqOn f g U → EqOn (T f) (T g) U
  linear : ∀ {f g}, D f → D g → ∀ c d : 𝓡,
    EqOn (T (c • f + d • g)) (c • T f + d • T g) U

namespace Act

variable {U : Set P} {D : (P → E) → Prop} {T : (P → E) → P → F}
variable (h : Act U D T) {f g k : P → E}
include h

theorem zero : EqOn (T 0) 0 U := by
  simpa using h.linear h.domain.zero h.domain.zero 0 0

theorem add (hf : D f) (hg : D g) : EqOn (T (f + g)) (T f + T g) U := by
  simpa using h.linear hf hg 1 1

theorem sub (hf : D f) (hg : D g) : EqOn (T (f - g)) (T f - T g) U := by
  simpa [sub_eq_add_neg] using h.linear hf hg 1 (-1)

theorem smul (hf : D f) (c : 𝓡) : EqOn (T (c • f)) (c • T f) U := by
  simpa using h.linear hf hf c 0

theorem combo (hf : D f) (hg : D g) {c d : 𝓡} (e : EqOn k (c • f + d • g) U) :
    EqOn (T k) (c • T f + d • T g) U :=
  (h.congr e).trans (h.linear hf hg c d)

theorem difference [ModelVectorSpace F F₀] {T' : (P → E) → P → F} (h' : Act U D T') :
    Act U D (fun f x => T f x - T' f x) where
  domain := h.domain
  reg v := (h.reg v).sub (h'.reg v)
  congr e _ hx := congrArg₂ (· - ·) (h.congr e hx) (h'.congr e hx)
  linear v w c d _ hx := by
    simp only [h.linear v w c d hx, h'.linear v w c d hx,
      Pi.add_apply, Pi.smul_apply, smul_sub, add_sub_add_comm]

theorem sum {ι : Type*} [Fintype ι] {u : ι → P → E} (hu : ∀ i, D (u i)) :
    EqOn (T (∑ i, u i)) (∑ i, T (u i)) U :=
  (Finset.sum_hom_rel (r := fun f g => D f ∧ EqOn (T f) g U) ⟨h.domain.zero, h.zero⟩
    fun i _ _ p => ⟨h.domain.add (hu i) p.1, (h.add (hu i) p.1).trans
      (fun _ hx => congrArg (_ + ·) (p.2 hx))⟩).2

end Act

theorem Act.comp {U : Set P} {D : (P → E) → Prop} {T : (P → E) → P → F}
    {D' : (P → F) → Prop} {S : (P → F) → P → G}
    (hs : Act U D' S) (ht : Act U D T) (r : ∀ {f}, D f → D' (T f)) : Act U D (S ∘ T) :=
  ⟨ht.domain, fun h => hs.reg (r h), fun e => hs.congr (ht.congr e),
    fun h g c d => hs.combo (r h) (r g) (ht.linear h g c d)⟩

end Act

/-!
## Projection and transfer
-/

/-- Newton gradient read in label space. -/
def Shot.newt (s : Shot) (Ω : Set AsymptoticVector3) (j : Fin 3)
    (f : AsymptoticVector3 → 𝓡) (x : AsymptoticVector3) : 𝓡 :=
  NearlyInternal.cPDNewton j (s.push Ω f) (s.Y x)

section
variable {P : Type} {P₀ : ℕ → Type} [Model P P₀]
    [NormedAddCommGroup P] [NormedSpace 𝓡 P]

/-- Parameterized shots. -/
structure Scene (U : Set P) (Ω : Set AsymptoticVector3) (s : P → Shot) : Prop where
  op : OpenRep U
  openΩ : OpenRep Ω
  shot_ok : ∀ t ∈ U, (s t).OK Ω
  regY : RegularOn (fun z => (s z.1).Y z.2) (U ×ˢ Ω)
  regL : RegularOn (fun z => (s z.1 z.2).L) (U ×ˢ Ω)

/-- Estimate on uniform-in-space directions, full slices. -/
abbrev sceneBox (U : Set P) (Ω : Set AsymptoticVector3) (test : Set P)
    (thin : P → Set (P × AsymptoticVector3)) (thick : Set (P × AsymptoticVector3))
      (k : ℕ) : Box (P × AsymptoticVector3) :=
  ⟨U ×ˢ Ω, Prod.fst ⁻¹' test, fun p => thin p.1, thick, k⟩

end

/-- Act on each slice separately. -/
abbrev onShots {P E : Type} (s : P → Shot)
    (T : Shot → (AsymptoticVector3 → E) → AsymptoticVector3 → E)
      (m : P × AsymptoticVector3 → E) (z : P × AsymptoticVector3) : E :=
  T (s z.1) (fun x => m (z.1, x)) z.2

namespace Kernel

/-- Static projection / transfer. -/
structure Frozen (s : Shot) (Ω : Set AsymptoticVector3)
    (T : (AsymptoticVector3 → AsymptoticVector3) → AsymptoticVector3 → AsymptoticVector3) :
    Prop extends Act Ω (Source Ω) T where
  adjoint : ∀ {f g}, Source Ω f → Source Ω g →
    s.vol Ω (fun x => T f x ⬝ᵥ g x) = s.vol Ω (fun x => f x ⬝ᵥ T g x)
  tab : ∀ {f a thin thick k}, Steady Ω (thin ∪ thick) s.Y →
    Tucked Ω f →
    Tab (Box.all Ω thin thick k) f a →
    Tab (Box.all Ω thin thick k) (T f) a

/-- Spacetime projection / transfer. -/
structure Moving (g : Vie) (b : Board) (T : FieldOn AsymptoticVector3 → FieldOn AsymptoticVector3) :
    Prop extends Act b.dom b.Payload T where
  tab : ∀ {m a test time thin thick k},
    Movement b.Ω test (shifts (thin ∪ thick) time) g.Y →
    b.Packed m →
    Tab ((Drum.temp test time thin thick k).box b) m a →
    Tab ((Drum.temp test time thin thick k).box b) (T m) a

/-- Parameter version. -/
structure Joint {P : Type} {P₀ : ℕ → Type} [Model P P₀]
    [NormedAddCommGroup P] [NormedSpace 𝓡 P]
    (U : Set P) (Ω : Set AsymptoticVector3) (s : P → Shot)
    (T : (P × AsymptoticVector3 → AsymptoticVector3) → P × AsymptoticVector3 → AsymptoticVector3)
    : Prop extends Act (U ×ˢ Ω) (Payload U Ω) T where
  tab : ∀ {m a test thin thick k},
    Movement Ω test (fun t => thin t ∪ thick) (fun z => (s z.1).Y z.2) →
    Packed U Ω m →
    Tab (sceneBox U Ω test thin thick k) m a →
    Tab (sceneBox U Ω test thin thick k) (T m) a

/-- Smoothing by one power of physical length. -/
structure OfOrderOne {P : Type} {P₀ : ℕ → Type} [Model P P₀]
    [NormedAddCommGroup P] [NormedSpace 𝓡 P]
    (U : Set P) (Ω : Set AsymptoticVector3) (s : P → Shot)
    (T : (P × AsymptoticVector3 → 𝓡) → P × AsymptoticVector3 → 𝓡)
    : Prop extends Act (U ×ˢ Ω) (Payload U Ω) T where
  tab : ∀ {m a test thin thick k},
    Movement Ω test (fun t => thin t ∪ thick) (fun z => (s z.1).Y z.2) →
    Packed U Ω m →
    Tab (sceneBox U Ω test thin thick k) m a →
    ∀ {R : ℝ}, 0 ≤ R →
      (∀ t ∈ test ∩ U, ∀ x ∈ Ω, ∀ y ∈ Ω, ‖(s t).Y x - (s t).Y y‖ ≤ R) →
      Tab (sceneBox U Ω test thin thick k) (T m) (R * a)

end Kernel

open Kernel

/-- Kernel calculus: Leray and transition are order zero; Newton gradient
gains a power of length. -/
class Projection : Prop where
  leray_shot [Scale] {s : Shot} {Ω} (h : s.OK Ω) (ho : OpenRep Ω) :
    Frozen s Ω (s.leray Ω)
  leray_vie [Scale] {g : Vie} {b : Board} (h : g.OK b) (hb : b.OK) :
    Moving g b (g.leray b.Ω)
  leray_scene [Scale] {P : Type} {P₀ : ℕ → Type} [Model P P₀]
      [NormedAddCommGroup P] [NormedSpace 𝓡 P] [ModelVectorSpace P P₀] [FiniteDimensional 𝓡 P]
      {U : Set P} {Ω s} (h : Scene U Ω s) :
    Joint U Ω s (onShots s (fun r => r.leray Ω))
  tr_shot [Scale] {s : Shot} {Ω} (h : s.OK Ω) (ho : OpenRep Ω) :
    Frozen s Ω (s.tr Ω)
  tr_vie [Scale] {g : Vie} {b : Board} (h : g.OK b) (hb : b.OK) :
    Moving g b (g.tr b.Ω)
  tr_scene [Scale] {P : Type} {P₀ : ℕ → Type} [Model P P₀]
      [NormedAddCommGroup P] [NormedSpace 𝓡 P] [ModelVectorSpace P P₀] [FiniteDimensional 𝓡 P]
      {U : Set P} {Ω s} (h : Scene U Ω s) :
    Joint U Ω s (onShots s (fun r => r.tr Ω))
  newt_scene [Scale] {P : Type} {P₀ : ℕ → Type} [Model P P₀]
      [NormedAddCommGroup P] [NormedSpace 𝓡 P] [ModelVectorSpace P P₀] [FiniteDimensional 𝓡 P]
      {U : Set P} {Ω s} (h : Scene U Ω s) (j) :
    Kernel.OfOrderOne U Ω s (onShots s (fun r => r.newt Ω j))

namespace Shot.OK
export Projection (leray_shot tr_shot)
end Shot.OK

namespace Vie.OK
export Projection (leray_vie tr_vie)
end Vie.OK

namespace Scene
export Projection (leray_scene tr_scene newt_scene)
end Scene

/-!
## Gate estimates
-/

variable [p : Params]

/-- Vertical step at the bandwidth scale. -/
def riseDir : AsymptoticVector3 := cpowN (-(p.B 800 * 0.997)) • asymptoticUnitVec 2

namespace Kernel

/-- Small gain factor, after comparison and killing costs. -/
abbrev gain : ℝ := Real.exp (p.B 800 * (-0.000000001))

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Horizontal transmission at arbitrary compatible plain levels. -/
def Level (Ω : Set AsymptoticVector3) (lo hi : ℕ)
    (T : (AsymptoticVector3 → E) → AsymptoticVector3 → E) (price : ℝ) : Prop :=
  ∀ {f b}, Tab ((plain lo).spatial Ω) f b →
    Tab ((plain hi).spatial Ω) (T f) (price * b)

/-- Smoothing and transfer. Domain D is True for gates and Tucked for tr. -/
structure Pair (Ω : Set AsymptoticVector3) (lo hi : ℕ) (D : (AsymptoticVector3 → E) → Prop)
    (S T : (AsymptoticVector3 → E) → AsymptoticVector3 → E) : Prop where
  slow : ∀ {f b}, D f → Tab ((body lo).spatial Ω) f b →
    PlusTab ((body hi).spatial Ω) univ riseDir (S f) (cost 674.1 * b)
  kill : ∀ {f b}, D f → PlusTab ((body lo).spatial Ω) univ riseDir f b →
    ∀ {m}, Wisp Ω m (fine * bandwidth⁻¹) →
    Tab ((body hi).spatial Ω) (S (m • f)) (gain * b)
  compare : ∀ {f b}, D f → Tab ((body lo).spatial Ω) f b →
    Tab ((body hi).spatial Ω) (T f - S f) (gain * b)

/-- A gate at a decision, in a given view. -/
abbrev gateAt (v : Venue) (w : View) (t : 𝓡) (src dst : Station)
    (c d : AsymptoticVector3 → Duo) (n : AsymptoticVector3) (j : ℕ) :=
  (w.g.shot t).gate v.b.Ω (w.dir src) (w.dir dst) c d n j

/-- Compatible level pair for an edge of order j. -/
def Step (lo hi j : ℕ) : Prop :=
  j ≤ 4 ∧ 2 ≤ lo ∧ lo ≤ 6 ∧ hi + 2 ≤ lo + j

/-- A gate coefficient at the design rate. -/
structure Coef (v : Venue) (c : AsymptoticVector3 → Duo) : Prop where
  inside : Inside v.b.Ω v.Q c
  tab : Tab (Box.jet v.b.Ω (ball (cost 674))) c (cost 674)

/-- Horizontal gate estimates at a time, charging both coefficient costs. -/
def Fitted (v : Venue) (w : View) (t : 𝓡) : Prop :=
  ∀ (src dst : Station) {c d}, Coef v c → Coef v d → ∀ {n}, ‖n‖ ≤ 1 →
    ∀ {lo hi j}, Step lo hi j →
    Level v.b.Ω lo hi (gateAt v w t src dst c d n j) (cost 674.1)

/-- Smoothing and transfer estimates between geometries, on body levels. -/
structure Across (v : Venue) (g : Vie) (w : View) (t : 𝓡) : Prop where
  tr : ∀ k, 1 ≤ k → Pair v.b.Ω k k (Tucked v.b.Ω)
    ((g.shot t).tr v.b.Ω) ((w.g.shot t).tr v.b.Ω)
  gate : ∀ (src dst : Station) {c d}, Coef v c → Coef v d → ∀ {n}, ‖n‖ ≤ 1 →
    ∀ {lo hi j}, Step lo hi j →
    Pair v.b.Ω lo hi (fun _ => True)
      (gateAt v (smoothView g) t src dst c d n j)
      (gateAt v w t src dst c d n j)

/-! ### RF recovery on active bands -/

abbrev band (Ω : Set AsymptoticVector3) : Box AsymptoticVector3 := Box.jet Ω thin

/-- Horizontal thin steps, also vertical data on the active set. -/
def roots (Ω A : Set AsymptoticVector3) : Box AsymptoticVector3 := { band Ω with
  thin := fun x => {d | d ∈ thin ∨ x ∈ A ∧ d ∈ ball (cost 802.1)} }

/-- Horizontal geometry with vertical data in A. -/
structure Lush (s : Shot) (Ω A : Set AsymptoticVector3) : Prop where
  ok : s.OK Ω
  op : OpenRep Ω
  steady : Steady Ω thin s.Y
  Y : Tab (roots Ω A) s.Y (cost 802.1)
  L : Tab (roots Ω A) (fun x => (s x).L) (cost 802.1)
  density : Tab (roots Ω A) s.density (cost 802.1)
  reciprocal : Tab (roots Ω A) (s.density)⁻¹ (cost 802.1)

/-- Recovery and killing on active bands. -/
structure Fruit (s : Shot) (Ω A : Set AsymptoticVector3) : Prop where
  recover : ∀ {f b}, Tucked Ω f → Tab (band Ω) f b →
    PlusTab (band Ω) A (asymptoticUnitVec 2) (s.tr Ω f) (cost 802.2 * b)
  kill : IsClosed A →
    ∀ {f b}, Tucked Ω f → Inside Ω A f → PlusTab (band Ω) A (asymptoticUnitVec 2) f b →
    ∀ {m r}, Wisp Ω m r →
    Tab (band Ω) (s.tr Ω (m • f)) (cost 802.2 * b * r)

end Kernel

/-- Gate estimates for the smooth and cleared geometries, and for
vertical recovery. -/
class GateTheory : Prop where
  fitted {v : Venue} {g : Vie} (h : Day v g) {t} (ht : t ∈ wide) :
    Fitted v (smoothView g) t
  across {v : Venue} {g : Vie} {c : Cut} (h : Matchup v g c) {t} (ht : t ∈ wide) :
    Across v g c.v t
  fruit {s : Shot} {Ω A} (h : Lush s Ω A) : Fruit s Ω A

namespace Day
export GateTheory (fitted)
end Day
namespace Matchup
export GateTheory (across)
end Matchup
namespace Kernel.Lush
export GateTheory (fruit)
end Kernel.Lush

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
