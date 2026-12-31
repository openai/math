module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Answer
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Routes

/-!
# Bridge between probe selection and beat analysis

To play probes we choose four strings: eikonal phases whose differentials
form a basis, and that we can pluck pairwise as probes (first string and
any one other). The listening argument of Beat.Listening ([V] J3–J4)
uses this and some global hypotheses (`StageOK`) to force linearity
in the null covector, `Dark.Aff`, even for singular distributions.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open Filter Topology Weak
open ER Set
open Source (Config)
open Veil (Pt)

namespace Dark

variable (u : Dark)

/-- Linear also allowing distributional coefficients. -/
structure Tuned (z : Z) (v : 𝒲 VecF) : Prop where
  valid : WAt v z.1
  eqn : WEq u.y (qX u.g v) z

def Aff (z : Z) : Prop := ∃ v, Tuned u z v

def scaleError (v : 𝒲 VecF) : 𝒲 ScalF :=
  fun x =>
    let e := tensor (u.w - JPhys logScale u.g v) x
    (∑ i, ∑ j, (u.G x).inv i j * e i j) / 4

/-- The residual metric variation is conformal, with factor having parallel gradient. -/
structure Parallel (x : Pt) (v : 𝒲 VecF) : Prop where
  valid : WAt (JPhys logScale u.g v) x
  field : WAt (u.scaleError v) x
  eqn : WEq u.w (fun x' => JPhys logScale u.g v x' + u.scaleError v x' • u.g x') x
  parallel : WEq (hess (tensor (physical logScale u.g)) (u.scaleError v)) 0 x

end Dark

def backRay (φ : ScalF) (x : Pt) : Z :=
  (x, -X.tail (grad4 φ x))

/-- An eikonal with phase increasing toward the future. We use this at
nonzero direction (`backRay` records the opposite future covector). -/
def Eik (G : Pt → Mat 4) (φ : ScalF) (x : Pt) : Prop :=
  ∀ᶠ x' in 𝓝 x,
    CAt ⊤ φ x' ∧ grad4 φ x' = -(backRay φ x').q G

section
variable {c : Config} (s : Station c) (R : ℝ) (m : Mode)

/-- Global inputs of ray geometry. -/
structure StageOK (u : Dark) : Prop where
  good : s.Good
  lobby : s.Lobby R
  metric : u.g = s.orbit.pull
  rich : Rich s R m u
  valid (z : Z) : Band s R m z → u.Valid z
  zero (z : Z) : Band s R m z → 0 < hgap s z.1 → WEq u.y 0 z
  past : m = .forward → ∀ z, Band s R m z →
    Cyl.PastRank s.G s.H z.time (s.euler z.time z.phase)
  nonconj (z w : Z) : Band s R m z → Band s R m w →
    z.Joins s.glass s.clear w → z.time ≠ w.time →
    Cyl.SkyRank (fun p => (Ray.flow s.glass 0 z.time w.time (z.phase.1, p)).1) z.2
  eik (r : Trip) : r.Valid s R m → ∀ φ, r.Matched s φ →
    ∀ i, ∀ t ∈ uIcc r.time r.T,
      let p := r.probe s i t
      Eik s.glass (φ i) p.1 ∧ backRay (φ i) p.1 = p

def pickPair (Φ : Fin 4 → ScalF) (j : Fin 3) : Bool → ScalF
  | false => Φ 0
  | true => Φ j.succ

/-- Fixed phases for four probes. Together with an arc through z
and nearby, each pair forms the input for listening to beats. -/
structure Strings (z : Z) (Φ : Fin 4 → ScalF) : Prop where
  band : Band s R m z
  independent : Mat.det (fun i => grad4 (Φ i) z.1) ≠ 0
  eik (i : Fin 4) : Eik s.glass (Φ i) z.1
  rays (i : Fin 4) : Band s R m (backRay (Φ i) z.1)
  oblique (i : Fin 4) : (s.glass z.1).inv.bil (grad4 (Φ i) z.1) (z.q s.glass) ≠ 0
  pluck :
    ∀ᶠ w : Z in 𝓝 z, hgap s w.1 ≤ 0 → ∀ j : Fin 3, ∃ r : Trip,
      r.Valid s R m ∧ r.z = w ∧
      (∀ i, r.k s i = grad4 (pickPair Φ j i) w.1) ∧
      (∀ φ, r.Matched s φ → ∀ i, pickPair Φ j i =ᶠ[𝓝 w.1] φ i)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
