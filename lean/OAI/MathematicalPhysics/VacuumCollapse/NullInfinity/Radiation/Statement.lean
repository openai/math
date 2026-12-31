module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchModelAF
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.MainNewsUnique
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.NewsPowerAPI

/-!
# II.C, statement vocabulary

Universality; recovery near a reference.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-!
## Universal retarded solutions

The inherited `News.Retarded`, `News.Universal` and
`News.Universal.equiv` specify the solution class (including completion
through the vertex), universality, and uniqueness up to marked isometry. `g.Retarded`
(i.e. `Lor.Retarded`) includes universality.
-/

/-- A thin Cauchy development in a news collar. -/
structure ThinCap (X : News.Collar) (f : News) (B : Set (V 4)) (σ : V 3 → V 4) :
    Prop where
  sub : B ⊆ X.body
  germ : ∀ z ∈ NP.scri, ∀ᶠ w in 𝓝 z, w ∈ X.body → w ∈ B
  dev : X.lor.Dev B σ
  complete : X.lor.PastComplete B
  retarded {N : Mfd 4} {g : Lor N} {M : Set N} {τ : V 3 → N} :
    g.MG M τ → g.data τ = X.lor.data σ → g.Retarded M f
  cauchy {N : Mfd 4} {g : Lor N} {M : Set N} {e : V 4 → N} :
    News.Retarded g M X e f → g.Cauchy M (e '' range σ)

class UniversalAPI : Prop where
  thin {X : News.Collar} {f : News} (h : X.Valid f)
    {D : Set (V 4)} (ho : IsOpen D) (hd : NP.scri ⊆ D) :
    ∃ B σ, ThinCap X f B σ ∧ B ⊆ D
  /-- The existence of a retarded solution (even just of a valid collar)
  implies the existence of a universal one, which can also be taken MG. -/
  exists_universal {X : News.Collar} {f : News} (h : X.Valid f) :
    ∃ (N : Mfd 4) (g : Lor N) (σ : V 3 → N),
      g.MG Set.univ σ ∧ g.Retarded Set.univ f
  /-- Past completeness from the retarded condition, even for solutions
  outside the open-set part of Theorem C. -/
  complete {N : Mfd 4} {g : Lor N} {M : Set N} {X : News.Collar}
    {e : V 4 → N} {f : News} (h : News.Retarded g M X e f) :
    g.PastComplete M

/-!
## Recovery near a reference

Paper II, principal theorem C. Existence part (given a reference
with marked incoming news `f`): `RecoversNear`. Here we specify
the conclusions in terms of just the reference data, mass and news,
leaving the specification of the leg hypothesis for later.
We give the result for *any* choice of round marking with shear
normalized to vanish in the past. Thus the leg can e.g. come
with a marking by the rest angles; and the news ball and the
recovered marked spacetimes use the chosen frame.
-/

open SmoothBranching.News

/-- Incoming news of a conformal geometry (in coordinates).
`z` runs through that face, `w` changes to round conformal scale, `v`
is the normalized transverse null normal, `σ` is half the shear.
Time on the round cylinder is **minus** advanced Bondi time.
See the definitions in `Launch.News`. -/
def Carries (g : V 4 → Mat 4 4) (Ω : V 4 → ℝ) (S : Set (V 4))
    (f : News) : Prop :=
  Smooth f ∧ ∃ z w v σ,
    (∀ p ∈ NP.cyl, ContDiffAt ℝ ∞ z p) ∧
    BijOn z NP.cyl S ∧
    Round g Ω z w v ∧ Shear g z w v σ ∧ Primitive σ f

/-- Angular model at every order, with positive mass parameter. -/
def PositiveModel (d : Data) : Prop :=
  ∃ m > 0, ∃ B, Plane.TT ∞ B ∧ ∀ j, Plane.Tail d j m B

/-- A spacetime for `f`, both universal for the marked incoming radiation
problem and maximal for the Cauchy problem with data `d`. The early exact
flatness (for pulses) is included in `Lor.Retarded`. -/
def Solves (f : News) (d : Data) : Prop :=
  (∀ j, Wide j d) ∧ PositiveModel d ∧
  ∃ (M : Mfd 4) (g : Lor M) (σ : V 3 → M),
    g.Retarded univ f ∧
    g.PastComplete univ ∧
    g.MG univ σ ∧ g.data σ = d

/-- Many pulses, continuously in Schwartz topology, in one fixed band,
with identical memory and energy per direction. The pulses also recover
the reference ADM four-momentum and leading asymptotics. -/
structure Family (s : Set News) (u : Set Data) (m : ℝ)
    (F : Power.HilbertCube → News) : Prop where
  mem : ∀ t, F t ∈ s
  support : ∃ R, ∀ t p, R ≤ |p 0| → F t p = 0
  continuous : ∀ t k w ε, 0 < ε → ∀ᶠ t' in 𝓝 t, Control k w (F t' - F t) ε
  injective : Function.Injective F
  memory : ∀ t t', ∀ n ∈ sky, News.memory (F t) n = News.memory (F t') n
  jump : ∀ t σ, Angular σ → Primitive σ (F t) → ∀ n ∈ sky,
    ∀ᶠ r in atBot, (2 : ℝ) • σ (tx r n) = News.memory (F t) n
  power : ∀ t t', ∀ p ∈ NP.cyl, Power.power (F t) p = Power.power (F t') p
  energy : ∀ t t', ∀ n ∈ sky, News.energy (F t) n = News.energy (F t') n
  recovers : ∀ t, ∃ d ∈ u, Solves (F t) d ∧ d.Fine m ∧ d.HasADM (tx m 0)

/-- Existence part of Theorem C. -/
structure RecoversNear (d : Data) (m : ℝ) (f : News) : Prop where
  reference : (∀ j, Wide j d) ∧ d.HasADM (tx m 0)
  decay : ∀ k, ∃ c, Control k 4 f c
  near (j : ℕ) (u : Set Data) (hu : WideOpen j u) (hd : d ∈ u) :
    ∃ k ε, 0 < ε ∧
      ∀ δ ∈ Ioc 0 ε,
        let s := controlBall k f δ
        s.Nonempty ∧ OpenAtOrder k s ∧ PulseDense s ∧
        (∀ N ∈ s, ∃ e ∈ u, Solves N e) ∧
        ∃ F, Family s u m F

end
end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation
