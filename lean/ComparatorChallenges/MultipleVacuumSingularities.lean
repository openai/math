module

public import Mathlib

/-!
# Multiple causally unrelated vacuum singularities
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology

-- Match the instance choices of the geometric definitions. The cache resets below
-- keep generated proof names local to their original group of definitions.
attribute [-instance] LocallyConvexSpace.toPolynormableSpace CompleteLattice.toCompletePartialOrder

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

section

/-! ## Coordinates -/

abbrev X (d : ℕ) := Fin d → ℝ

variable {d : ℕ}

def X.cons (t : ℝ) (x : X d) : X (d + 1) :=
  Fin.cons t x

end

section

attribute [-instance] InnerProductSpace.toNormedSpace

/-! ## Tensors and the vacuum constraints -/

abbrev Mat (d : ℕ) (e : ℕ := d) := Fin d → X e

variable {d e f : ℕ}

namespace Mat

def toMatrix (A : Mat d e) : Matrix (Fin d) (Fin e) ℝ := Matrix.of A

def mm (A : Mat d e) (B : Mat e f) : Mat d f :=
  fun i j => ∑ k, A i k * B k j

def mv (A : Mat d e) (x : X e) : X d := fun i => ∑ j, A i j * x j

def tp (A : Mat d e) : Mat e d := fun i j => A j i

def det (A : Mat d) : ℝ := A.toMatrix.det

def inv (A : Mat d) : Mat d := fun i j => A.toMatrix⁻¹ i j

def bil (A : Mat d e) (x : X d) (y : X e) : ℝ :=
  ∑ i, ∑ j, A i j * x i * y j

def pull (g : Mat d) (A : Mat d e) : Mat e :=
  A.tp.mm (g.mm A)

def Symm (g : Mat d) : Prop := ∀ i j, g i j = g j i

structure IsMetric (g : Mat d) : Prop where
  symm : g.Symm
  det : g.det ≠ 0

structure PosDef (g : Mat d) : Prop where
  symm : g.Symm
  pos : ∀ v ≠ 0, 0 < g.bil v v

def trace (g h : Mat d) : ℝ := ∑ i, ∑ j, g.inv i j * h i j

def pair (g h k : Mat d) : ℝ :=
  ∑ i, ∑ j, ∑ a, ∑ b, g.inv i a * g.inv j b * h i j * k a b

end Mat

end

section

attribute [-instance] InnerProductSpace.toNormedSpace

/-! ## Coordinate derivatives -/

class Axes (E : Type) (ι : outParam Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  vec : ι → E
  coord : ι → E →L[ℝ] ℝ
  ext {x y : E} : (∀ i, coord i x = coord i y) → x = y
  self (i) : coord i (vec i) = 1
  ne {i j} : i ≠ j → coord i (vec j) = 0

variable {E F ι κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (E) in
def axis [Axes E ι] : ι → E := Axes.vec

instance [Fintype ι] [DecidableEq ι] : Axes (ι → ℝ) ι where
  vec i := Pi.single i 1
  coord := ContinuousLinearMap.proj
  ext h := funext h
  self i := Pi.single_eq_same i _
  ne h := Pi.single_eq_of_ne h _

def pd [Axes E ι] (i : ι) (f : E → F) (x : E) : F :=
  fderiv ℝ f x (axis E i)

abbrev CAt (k : ℕ∞) (f : E → F) (x : E) : Prop := ContDiffAt ℝ k f x

def COn (k : ℕ∞) (f : E → F) (s : Set E) : Prop := ∀ x ∈ s, CAt k f x

end

section

attribute [-instance] InnerProductSpace.toNormedSpace

section topology

variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]

def RelOpen (s t : Set P) : Prop :=
  t ⊆ s ∧ ∀ x ∈ t, t ∈ 𝓝[s] x

structure HomeoOn (s : Set P) (t : Set Q) (f : P → Q) (g : Q → P) : Prop where
  maps : MapsTo f s t
  inv_maps : MapsTo g t s
  left : LeftInvOn g f s
  right : LeftInvOn f g t
  cont : ContinuousOn f s
  inv_cont : ContinuousOn g t

def Thick (s : Set P) : Prop := s ⊆ closure (interior s)

end topology

variable {d e : ℕ} {P Q E F : Type}
  [TopologicalSpace P] [TopologicalSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def CNearAt (k : ℕ∞) (f : E → F) (s : Set E) (x : E) : Prop :=
  ∃ g : E → F, g =ᶠ[𝓝[s] x] f ∧ ∀ᶠ y in 𝓝[s] x, CAt k g y

def CNear (k : ℕ∞) (f : E → F) (s : Set E) : Prop :=
  ∀ x ∈ s, CNearAt k f s x

def eDeriv (s : Set E) (f : E → F) (x : E) : E →L[ℝ] F :=
  fderiv ℝ (Classical.epsilon fun g : E → F =>
    g =ᶠ[𝓝[s] x] f ∧ CAt 1 g x) x

def eJac (s : Set (X d)) (f : X d → X e) (x : X d) : Mat e d :=
  fun i j => eDeriv s f x (axis (X d) j) i

/-! ## Manifolds and regularity -/

structure Chart (d : ℕ) (P : Type) where
  dom : Set P
  box : Set (X d)
  coord : P → X d
  pt : X d → P
  jac : P → Mat d

namespace Chart

structure Valid (c : Chart d P) (s : Set P) : Prop
    extends HomeoOn c.dom c.box c.coord c.pt where
  isOpen : RelOpen s c.dom
  thick : Thick c.box
  det : ∀ p ∈ c.dom, (c.jac p).det ≠ 0

def Compat (c b : Chart d P) (k : ℕ∞) : Prop :=
  ∀ p ∈ c.dom, p ∈ b.dom →
    CNearAt (max 1 k) (b.coord ∘ c.pt) c.box (c.coord p) ∧
    eJac c.box (b.coord ∘ c.pt) (c.coord p) = (b.jac p).mm (c.jac p).inv

def sub (c : Chart d P) (s : Set P) : Chart d P :=
  { c with dom := c.dom ∩ s, box := c.box ∩ c.pt ⁻¹' s }

def metric (c : Chart d P) (g : P → Mat d) (x : X d) : Mat d :=
  (g (c.pt x)).pull (c.jac (c.pt x)).inv

def cov (c : Chart d P) (u : P → X d) (x : X d) : X d :=
  (c.jac (c.pt x)).inv.tp.mv (u (c.pt x))

end Chart

structure Atlas (d : ℕ) where
  Pt : Type
  [topo : TopologicalSpace Pt]
  [t2 : T2Space Pt]
  pts : Set Pt
  charts : Set (Chart d Pt)

attribute [instance] Atlas.topo Atlas.t2

instance : CoeSort (Atlas d) Type where coe := Atlas.Pt

namespace Atlas

variable (M : Atlas d) (N : Atlas e)

structure Good (k : ℕ∞) : Prop where
  cover : ∀ p ∈ M.pts, ∃ c ∈ M.charts, p ∈ c.dom
  valid : ∀ ⦃c⦄, c ∈ M.charts → c.Valid M.pts
  compat : ∀ ⦃c⦄, c ∈ M.charts → ∀ ⦃b⦄, b ∈ M.charts → c.Compat b k

def chart (p : M) : Chart d M :=
  letI : Nonempty (Chart d M) :=
    ⟨⟨∅, ∅, 0, fun _ => p, 0⟩⟩
  Classical.epsilon fun c => c ∈ M.charts ∧ p ∈ c.dom

structure IsChart (k : ℕ∞) (c : Chart d M) : Prop
    extends c.Valid M.pts where
  from_compat : ∀ ⦃b⦄, b ∈ M.charts → b.Compat c k
  to_compat : ∀ ⦃b⦄, b ∈ M.charts → c.Compat b k

def Open : Prop := ∀ c ∈ M.charts, IsOpen c.box

abbrev sub (s : Set M) : Atlas d :=
  { M with pts := M.pts ∩ s, charts := (fun c => c.sub s) '' M.charts }

def FuncAt (k : ℕ∞) (f : M → E) (p : M) : Prop :=
  ∀ ⦃c⦄, c ∈ M.charts → p ∈ c.dom →
    CNearAt k (f ∘ c.pt) c.box (c.coord p)

def deriv (f : M → E) (p : M) (v : X d) : E :=
  let c := M.chart p
  eDeriv c.box (f ∘ c.pt) (c.coord p) ((c.jac p).mv v)

def grad (f : M → ℝ) (p : M) : X d :=
  fun i => M.deriv f p (axis (X d) i)

structure TangentAt (x : ℝ → M) (v : X d) (I : Set ℝ) (t : ℝ) : Prop where
  mem : ∀ᶠ u in 𝓝[I] t, x u ∈ M.pts
  cont : ContinuousWithinAt x I t
  deriv : ∀ ⦃c⦄, c ∈ M.charts → x t ∈ c.dom →
    HasDerivWithinAt (c.coord ∘ x) ((c.jac (x t)).mv v) I t

def Tangent (x : ℝ → M) (v : ℝ → X d) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, M.TangentAt x (v t) I t

structure Map (k : ℕ∞) (f : M → N) : Prop where
  maps : MapsTo f M.pts N.pts
  cont : ContinuousOn f M.pts
  reg : ∀ ⦃c⦄, c ∈ M.charts → ∀ p ∈ c.dom, ∀ ⦃b⦄, b ∈ N.charts → f p ∈ b.dom →
    CNearAt k (b.coord ∘ f ∘ c.pt) c.box (c.coord p)

def diff (f : M → N) (p : M) : Mat e d :=
  let c := M.chart p
  let b := N.chart (f p)
  ((b.jac (f p)).inv.mm
    (eJac c.box (b.coord ∘ f ∘ c.pt) (c.coord p))).mm (c.jac p)

structure Embedding (k : ℕ∞) (f : M → N) : Prop extends M.Map N k f where
  inj : InjOn f M.pts
  tendsto_inv : ∀ (p : M), p ∈ M.pts → ∀ l : Filter M, M.pts ∈ l →
    Tendsto f l (𝓝 (f p)) → l ≤ 𝓝 p
  immersion : ∀ p ∈ M.pts, Function.Injective (M.diff N f p).mv

def Metric (k : ℕ∞) (g : M → Mat d) : Prop :=
  ∀ c ∈ M.charts, CNear k (c.metric g) c.box

def pull (f : M → N) (g : N → Mat e) (p : M) : Mat d :=
  (g (f p)).pull (M.diff N f p)

end Atlas

structure Chart.RepMetric (c : Chart d P) (k : ℕ∞) (g : P → Mat d)
    (G : X d → Mat d) : Prop where
  eq : EqOn G (c.metric g) c.box
  reg : COn k G c.box
  metric : ∀ x ∈ c.box, ∀ᶠ y in 𝓝 x, (G y).IsMetric

end

namespace Atlas

variable {d : ℕ}

structure Closed (M : Atlas d) : Prop where
  good : M.Good ⊤
  isOpen : M.Open
  pts : M.pts = Set.univ
  compact : IsCompact M.pts

structure ClosedConn (M : Atlas d) : Prop extends M.Closed where
  connected : IsConnected M.pts
  secondCountable : SecondCountableTopology M
  full : ∀ c : Chart d M, M.IsChart ⊤ c → IsOpen c.box → c ∈ M.charts

end Atlas

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

attribute [-instance] InnerProductSpace.toNormedSpace

abbrev Arr3 (d : ℕ) := Fin d → Mat d

abbrev Arr4 (d : ℕ) := Fin d → Arr3 d

variable {d e : ℕ}

def christ (g : X d → Mat d) (x : X d) : Arr3 d :=
  fun k i j => ∑ l, (g x).inv k l *
    (pd i g x j l + pd j g x i l - pd l g x i j) / 2

def curvature (Γ : X d → Arr3 d) (x : X d) : Arr4 d :=
  fun a b i j =>
    pd i Γ x a j b - pd j Γ x a i b +
      ∑ c, (Γ x a i c * Γ x c j b - Γ x a j c * Γ x c i b)

def riem (g : X d → Mat d) (x : X d) : Arr4 d :=
  fun a b i j => ∑ c, g x a c * curvature (christ g) x c b i j

def ric (g : X d → Mat d) (x : X d) : Mat d :=
  fun i j => ∑ k, curvature (christ g) x k i k j

def scal (g : X d → Mat d) (x : X d) : ℝ :=
  (g x).trace (ric g x)

def Mat.pair4 (g : Mat d) (R S : Arr4 d) : ℝ :=
  ∑ a, ∑ b, ∑ i, ∑ j, g.inv a i * g.inv b j * g.pair (R a b) (S i j)

def nabla2 (g T : X d → Mat d) (x : X d) : Arr3 d :=
  fun i j k => pd i T x j k -
    ∑ a, (christ g x a i j * T x a k + christ g x a i k * T x j a)

def div2 (g T : X d → Mat d) (x : X d) : X d :=
  fun k => ∑ i, ∑ j, (g x).inv i j * nabla2 g T x i j k

def second (F : X d → X e) (g : X e → Mat e) (x : X d) (n : X e) : Mat d :=
  fun i j => -(g (F x)).bil n
    (fun a => pd i (pd j F) x a + (christ g (F x) a).bil (pd i F x) (pd j F x))

def hamilton (h k : X d → Mat d) (x : X d) : ℝ :=
  scal h x + ((h x).trace (k x)) ^ 2 - (h x).pair (k x) (k x)

def momentum (h k : X d → Mat d) (x : X d) : X d :=
  div2 h (fun y => k y - ((h y).trace (k y)) • h y) x

def ConstraintsAt (Λ : ℝ) (h k : X d → Mat d) (x : X d) : Prop :=
  hamilton h k x = 2 * Λ ∧ momentum h k x = 0

abbrev CData (P : Type) := (P → Mat 3) × (P → Mat 3)

end

section

variable {d n : ℕ}

structure IsLorentz (g : Mat d) : Prop where
  symm : g.Symm
  exists_pos : ∃ u, g.bil u u < 0 ∧ ∀ v ≠ 0, g.bil u v = 0 → 0 < g.bil v v

structure Oriented (g : Mat d) (τ : X d) : Prop where
  lorentz : IsLorentz g
  neg : g.inv.bil τ τ < 0

def Future (g : Mat d) (τ v : X d) : Prop :=
  g.bil v v ≤ 0 ∧ 0 ≤ τ ⬝ᵥ v

def Timelike (g : Mat d) (τ v : X d) : Prop :=
  g.bil v v < 0 ∧ 0 < τ ⬝ᵥ v

def Lightlike (g : Mat d) (τ v : X d) : Prop :=
  g.bil v v = 0 ∧ 0 < τ ⬝ᵥ v

-- Lean reuses the index proof from the time covector in the Minkowski metric.
abbrev dtCov : X (n+1) := Pi.single 0 1

def mink (n : ℕ) : Mat (n+1) := fun i j =>
  if i = j then (if i = 0 then -1 else 1) else 0

end

section

variable {d e : ℕ}

def Arr4.eval (R : Arr4 d) (u v w z : X d) : ℝ :=
  ∑ i, ∑ j, u i * v j * (R i j).bil w z

def Mat.col (A : Mat d e) (j : Fin e) : X d := fun i => A i j

def Arr4.pull (R : Arr4 d) (A : Mat d e) : Arr4 e :=
  fun i j k l => R.eval (A.col i) (A.col j) (A.col k) (A.col l)

end

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

attribute [-instance] InnerProductSpace.toNormedSpace

/-! ## Time-oriented spacetimes and the vacuum equation -/

structure ST extends Atlas 4 where
  g : Pt → Mat 4
  τ : Pt → X 4

instance : CoeSort ST Type where coe S := S.Pt

namespace ST

variable (S T : ST)

abbrev sub (s : Set S) : ST :=
  ⟨S.toAtlas.sub s, S.g, S.τ⟩

abbrev rev : ST := ⟨S.toAtlas, S.g, -S.τ⟩

abbrev Future (p : S) : X 4 → Prop := StableAttractors.Future (S.g p) (S.τ p)

abbrev Timelike (p : S) : X 4 → Prop := StableAttractors.Timelike (S.g p) (S.τ p)

abbrev Lightlike (p : S) : X 4 → Prop := StableAttractors.Lightlike (S.g p) (S.τ p)

structure Regular (k : ℕ∞) : Prop where
  good : S.Good (k + 1)
  oriented : ∀ p ∈ S.pts, Oriented (S.g p) (S.τ p)
  metric : S.Metric k S.g
  orient : ∀ c ∈ S.charts, ∀ x ∈ c.box, ∃ v : X 4,
    ∀ᶠ y in 𝓝[c.box] x, StableAttractors.Timelike (c.metric S.g y) (c.cov S.τ y) v

def PreservesMetric (f : S → T) : Prop := EqOn (S.pull T.toAtlas f T.g) S.g S.pts

def PreservesFuture (f : S → T) : Prop :=
  ∀ p ∈ S.pts, ∀ v, S.Future p v → T.Future (f p) ((S.diff T.toAtlas f p).mv v)

structure IsoEmb (f : S → T) : Prop where
  emb : S.Embedding T.toAtlas 2 f
  metric : S.PreservesMetric T f
  future : S.PreservesFuture T f

end ST

variable {d e : ℕ} {P E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Chart.repMetric (c : Chart d P) (k : ℕ∞) (g : P → Mat d) : X d → Mat d :=
  Classical.epsilon (c.RepMetric k g)

def localExt (k : ℕ∞) (f : X d → E) (s : Set (X d)) (x : X d) : X d → E :=
  Classical.epsilon fun g => g =ᶠ[𝓝[s] x] f ∧ CAt k g x

namespace Atlas

variable (M : Atlas d) (N : Atlas e)

def riemann (g : M → Mat d) (p : M) : Arr4 d :=
  let c := M.chart p
  (riem (c.repMetric 2 g) (c.coord p)).pull (c.jac p)

def ricci (g : M → Mat d) (p : M) : Mat d :=
  let c := M.chart p
  (ric (c.repMetric 2 g) (c.coord p)).pull (c.jac p)

def second (g : N → Mat e) (f : M → N) (p : M) (n : X e) : Mat d :=
  let c := M.chart p
  let b := N.chart (f p)
  let x := c.coord p
  let F := localExt 2 (b.coord ∘ f ∘ c.pt) c.box x
  (StableAttractors.second F (b.repMetric 1 g) x ((b.jac (f p)).mv n)).pull (c.jac p)

end Atlas

namespace ST

variable (S : ST)

def riem (p : S) : Arr4 4 := S.riemann S.g p

def ric (p : S) : Mat 4 := S.ricci S.g p

def kretsch (p : S) : ℝ := (S.g p).pair4 (S.riem p) (S.riem p)

def Vacuum (Λ : ℝ) : Prop :=
  ∀ p ∈ S.pts, S.ric p = Λ • S.g p

def Spacelike (M : Atlas d) (f : M → S) : Prop :=
  ∀ p ∈ M.pts, (M.pull S.toAtlas f S.g p).PosDef

variable (M : Atlas 3)

def IsNormal (f : M → S) (p : M) (v : X 4) : Prop :=
  S.Future (f p) v ∧ (S.g (f p)).bil v v = -1 ∧
    ∀ w, (S.g (f p)).bil v ((M.diff S.toAtlas f p).mv w) = 0

def normal (f : M → S) (p : M) : X 4 :=
  Classical.epsilon (S.IsNormal M f p)

def induced (f : M → S) : CData M :=
  (M.pull S.toAtlas f S.g, fun p => M.second S.toAtlas S.g f p (S.normal M f p))

end ST

end

namespace X

variable {d e : ℕ}

def append (x : X d) (y : X e) : X (d+e) :=
  Fin.append x y

def fst (x : X (d+e)) : X d :=
  fun i => x (Fin.castAdd e i)

def snd (x : X (d+e)) : X e :=
  fun j => x (Fin.natAdd d j)

end X

section

attribute [-instance] InnerProductSpace.toNormedSpace

variable {d e : ℕ} {P Q : Type}

structure Proto (d : ℕ) (P : Type) where
  pts : Set P
  charts : Set (Chart d P)

namespace Proto

variable (B : Proto d P)

def refChart (p : P) : Chart d P :=
  letI : Nonempty (Chart d P) := ⟨⟨∅, ∅, 0, fun _ => p, 0⟩⟩
  Classical.epsilon fun c => c ∈ B.charts ∧ p ∈ c.dom

def framed (c : Chart d P) : Chart d P :=
  { c with
    jac := fun p =>
      let b := B.refChart p
      eJac b.box (c.coord ∘ b.pt) (b.coord p) }

@[instance_reducible] def finalTopology : TopologicalSpace P :=
  ⨆ c : B.charts, TopologicalSpace.coinduced
    (fun x : c.1.box => c.1.pt x) inferInstance

-- Use the Hausdorff instance induced by the metric, as in GeoAtlasConstruct.
attribute [local instance high] TopologicalSpace.t2Space_of_metrizableSpace in
open Classical in
def protectedTopology : {t : TopologicalSpace P // @T2Space P t} :=
  if h : @T2Space P B.finalTopology then
    ⟨_, h⟩
  else
    letI : TopologicalSpace P := ⊥
    haveI : DiscreteTopology P := ⟨rfl⟩
    ⟨_, inferInstance⟩

def atlas : Atlas d where
  Pt := P
  topo := B.protectedTopology.1
  t2 := B.protectedTopology.2
  pts := B.pts
  charts := B.framed '' B.charts

end Proto

namespace Atlas

variable (M : Atlas d) (N : Atlas e)

structure TanPt where
  base : M
  vec : X d

def tanRaw (c : Chart d M) : Chart (d+d) M.TanPt where
  dom := {z | z.base ∈ c.dom}
  box := {z | X.fst z ∈ c.box}
  coord z := X.append (c.coord z.base) ((c.jac z.base).mv z.vec)
  pt z := let p := c.pt (X.fst z); ⟨p, (c.jac p).inv.mv (X.snd z)⟩
  jac := 0

def tanProto : Proto (d+d) M.TanPt where
  pts := {z | z.base ∈ M.pts}
  charts := M.tanRaw '' M.charts

def tanChart (c : Chart d M) : Chart (d+d) M.TanPt :=
  M.tanProto.framed (M.tanRaw c)

instance : TopologicalSpace M.TanPt := M.tanProto.atlas.topo
instance : T2Space M.TanPt := M.tanProto.atlas.t2

abbrev tan : Atlas (d+d) where
  Pt := M.TanPt
  pts := {z | z.base ∈ M.pts}
  charts := M.tanChart '' M.charts

end Atlas

end

section

attribute [-instance] InnerProductSpace.toNormedSpace

variable {d : ℕ} (G : X d → Mat d)

def conn (x v : X d) : Mat d :=
  fun i j => ∑ a, christ G x i a j * v a

namespace Coord

def CovAt (x v : X d) (J : ℝ → X d) (w : X d) (I : Set ℝ) (t : ℝ) : Prop :=
  HasDerivWithinAt J (w - (conn G x v).mv (J t)) I t

end Coord

end

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

namespace ST

variable (S : ST)

def CovAt (x : ℝ → S) (v : X 4) (J : ℝ → X 4) (w : X 4) (I : Set ℝ) (t : ℝ) : Prop :=
  ∀ ⦃c⦄, c ∈ S.charts → x t ∈ c.dom →
    Coord.CovAt (c.repMetric 1 S.g) (c.coord (x t)) ((c.jac (x t)).mv v)
      (fun s => (c.jac (x s)).mv (J s)) ((c.jac (x t)).mv w) I t

def Parallel (x : ℝ → S) (v J : ℝ → X 4) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, S.CovAt x (v t) J 0 I t

structure Geodesic (x : ℝ → S) (v : ℝ → X 4) (I : Set ℝ) : Prop where
  tangent : S.Tangent x v I
  parallel : S.Parallel x v v I

def curvOp (p : S) (u v : X 4) : Mat 4 :=
  (S.g p).inv.mm (fun i j => (S.riem p i j).bil u v)

structure Jacobi (x : ℝ → S) (v J K : ℝ → X 4) (I : Set ℝ) : Prop where
  first : ∀ t ∈ I, S.CovAt x (v t) J (K t) I t
  second : ∀ t ∈ I, S.CovAt x (v t) K ((S.curvOp (x t) (v t) (J t)).mv (v t)) I t

def times (p : S) (v : X 4) : Set ℝ :=
  {t | ∃ x w, S.Geodesic x w (uIcc 0 t) ∧ x 0 = p ∧ w 0 = v}

def shoot (p : S) (v : X 4) (t : ℝ) : S :=
  letI : Nonempty S := ⟨p⟩
  Classical.epsilon fun q =>
    ∃ x w, S.Geodesic x w (uIcc 0 t) ∧ x 0 = p ∧ w 0 = v ∧ x t = q

def shootVel (p : S) (v : X 4) (t : ℝ) : X 4 :=
  Classical.epsilon fun u =>
    ∃ x w, S.Geodesic x w (uIcc 0 t) ∧ x 0 = p ∧ w 0 = v ∧ w t = u

def transport (p : S) (v : X 4) (t : ℝ) : Mat 4 :=
  Classical.epsilon fun A =>
    ∀ u, ∃ J, S.Parallel (S.shoot p v) (S.shootVel p v) J (uIcc 0 t) ∧
      J 0 = u ∧ J t = A.mv u

end ST

section

/-! ## Singular geodesics and the curvature profile -/

structure Emitter (S : ST) where
  x : ℝ → S
  v : ℝ → X 4
  life : ℝ
  τ : ℝ → ℝ

namespace Emitter

variable {S : ST} (e : Emitter S)

def interval : Set ℝ := Ico 0 e.life

def initial : S.tan := ⟨e.x 0, e.v 0⟩

def Crushed (n : ℕ) : Prop :=
  ∀ a ∈ e.interval, ∀ J K : Fin n → ℝ → X 4,
    (∀ i, S.Jacobi e.x e.v (J i) (K i) (Ioo a e.life)) →
    (∀ i, ∀ s ∈ Ioo a e.life, (S.g (e.x s)).bil (J i s) (e.v s) = 0) →
    Tendsto (fun s => Mat.det fun i j => (S.g (e.x s)).bil (J i s) (J j s))
      (𝓝[<] e.life) (𝓝 0)

end Emitter

structure Emitters (S : ST) where
  ray : Emitter S
  arc : ℝ → Emitter S

namespace Emitters

variable {S : ST} (es : Emitters S)

def members : Set (Emitter S) := insert es.ray (es.arc '' Icc 0 1)

def initial : ℝ → S.tan := fun s => (es.arc s).initial

def Event (p : S) (τ : ℝ) : Prop :=
  ∃ e ∈ es.members, ∃ s ∈ e.interval, e.x s = p ∧ e.τ s = τ

end Emitters

structure Record where
  ν : ℝ
  F : ℝ → ℝ

namespace Record

variable (R : Record)

structure Good : Prop where
  exponent : 2 < R.ν
  periodic : ∃ T > 0, Function.Periodic R.F T
  smooth : ContDiff ℝ 1 R.F
  positive : ∃ t, 0 < R.F t
  negative : ∃ t, R.F t < 0

def Fits {S : ST} (es : Emitters S) : Prop :=
  ∀ e ∈ es.members, ∃ A > 0, ∃ B : ℝ, ∃ ε > (0 : ℝ), ∃ C : ℝ, ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
    |ρ ^ R.ν * S.kretsch (e.x (e.life - ρ)) - A * R.F (Real.log ρ + B)| ≤ C * ρ ^ ε

end Record

end

section

/-! ## Sobolev norms -/

open Filter MeasureTheory Set
open scoped ContDiff Topology
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev volIn (s : Set (X d)) : Measure (X d) :=
  volume.restrict (interior s)

structure IsWpd (s : Set (X d)) (i : Fin d) (f g : X d → E) : Prop where
  lp : MemLp g 2 (volIn s)
  ibp (φ : X d → ℝ) : ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ interior s →
    (∫ x, φ x • g x) = - ∫ x, pd i φ x • f x

open Classical in
def wpd (s : Set (X d)) (i : Fin d) (f : X d → E) : X d → E :=
  if IsWpd s i f (pd i f) then pd i f else epsilon (IsWpd s i f)

def wpds (s : Set (X d)) (w : List (Fin d)) (f : X d → E) : X d → E :=
  w.foldr (wpd s) f

structure MemH (n : ℕ) (f : X d → E) (s : Set (X d)) : Prop where
  lp : MemLp f 2 (volIn s)
  deriv (w : List (Fin d)) : w.length < n → ∀ i,
    IsWpd s i (wpds s w f) (wpds s (i :: w) f)

def hWords (d : ℕ) : ℕ → Finset (List (Fin d))
  | 0 => {[]}
  | n+1 => insert [] (Finset.univ.biUnion fun i => (hWords d n).image (List.cons i))

def hNorm (n : ℕ) (f : X d → E) (s : Set (X d)) : ℝ :=
  Real.sqrt (∑ w ∈ hWords d n, lpNorm (wpds s w f) 2 (volIn s) ^ 2)

structure HOn (n : ℕ) (f : X d → E) (s : Set (X d)) : Prop where
  mem : MemH n f s
  continuousOn : ContinuousOn f s

def HAt (n : ℕ) (f : X d → E) (x : X d) : Prop :=
  ∃ t ∈ 𝓝 x, HOn n f t

end

section

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def HLAt (J : ℕ∞) (f : X d → E) (x : X d) : Prop :=
  match J with
  | (j : ℕ) => HAt j f x
  | ⊤ => ∀ᶠ y in 𝓝 x, CAt ⊤ f y

variable {j : ℕ} {f : X d → E} {x : X d}

end

namespace CData

structure Valid (M : Atlas 3) (Λ : ℝ) (J : ℕ∞) (d : CData M) : Prop where
  pos : ∀ p ∈ M.pts, (d.1 p).PosDef
  symm : ∀ p ∈ M.pts, (d.2 p).Symm
  hreg : ∀ e ∈ M.charts, ∀ x ∈ e.box, HLAt J (e.metric d.1) x
  kreg : ∀ e ∈ M.charts, ∀ x ∈ e.box, HLAt (J - 1) (e.metric d.2) x
  constraints : ∀ e ∈ M.charts, ∀ x ∈ e.box, ConstraintsAt Λ (e.metric d.1) (e.metric d.2) x

def chartNorm {P : Type} (e : Chart 3 P) (J : ℕ) (s : Set (X 3)) (d : CData P) : ℝ :=
  hNorm J (e.metric d.1) s + hNorm (J - 1) (e.metric d.2) s

structure Test (M : Atlas 3) where
  chart : Chart 3 M
  mem : chart ∈ M.charts
  set : Set (X 3)
  compact : IsCompact set
  sub : set ⊆ chart.box

def Close (M : Atlas 3) (J : ℕ) (ts : Finset (Test M)) (ε : ℝ) (d d' : CData M) : Prop :=
  ∀ t ∈ ts, chartNorm t.chart J t.set (d' - d) < ε

structure Basin (M : Atlas 3) (Λ : ℝ) (J : ℕ) (U : Set (CData M)) : Prop where
  nonempty : U.Nonempty
  valid : ∀ d ∈ U, Valid M Λ J d
  isOpen : ∀ d ∈ U, ∃ ts, ∃ ε > 0, ∀ d', Valid M Λ J d' → Close M J ts ε d d' → d' ∈ U
  dense : ∀ d ∈ U, ∀ ts, ∀ ε > 0, ∃ d' ∈ U, Valid M Λ ⊤ d' ∧ Close M J ts ε d d'

end CData

section

/-! ## Cauchy developments -/

structure Dev (M : Atlas 3) extends ST where
  mark : M → Pt

instance {M : Atlas 3} : CoeSort (Dev M) Type where coe D := D.Pt

namespace Dev

variable {M : Atlas 3}

def base (D : Dev M) : Set D := D.mark '' M.pts

structure Realizes (D : Dev M) (d : CData M) : Prop where
  emb : M.Embedding D.toAtlas 40 D.mark
  space : D.Spacelike M D.mark
  h : EqOn (D.induced M D.mark).1 d.1 M.pts
  k : EqOn (D.induced M D.mark).2 d.2 M.pts

structure Arrow (D E : Dev M) (f : D → E) : Prop extends D.IsoEmb E.toST f where
  marks : EqOn (f ∘ D.mark) E.mark M.pts

end Dev

end

section

attribute [-instance] InnerProductSpace.toNormedSpace

namespace ST

variable (S : ST)

structure TempoAt (f : S → ℝ) (p : S) : Prop where
  reg : S.FuncAt 1 f p
  pos : ∀ v, S.Future p v → v ≠ 0 → 0 < S.deriv f p v

structure Causal (x : ℝ → S) (I : Set ℝ) : Prop where
  maps : MapsTo x I S.pts
  cont : ContinuousOn x I
  test : ∀ t ∈ I, ∀ f, S.TempoAt f (x t) →
    ∃ u ∈ 𝓝[I] t, MonotoneOn (f ∘ x) u

structure Arc (x : ℝ → S) (v : ℝ → X 4) (I : Set ℝ) : Prop where
  tangent : S.Tangent x v I
  cont : ∀ c ∈ S.charts,
    ContinuousOn (fun t => (c.jac (x t)).mv (v t)) (I ∩ x ⁻¹' c.dom)
  time : ∀ t ∈ I, S.Timelike (x t) (v t)

def LeIn (D : Set S) (p q : S) : Prop :=
  ∃ x, S.Causal x (Icc 0 1) ∧ MapsTo x (Icc 0 1) D ∧ x 0 = p ∧ x 1 = q

def ArcIn (D : Set S) (p q : S) : Prop :=
  ∃ x v, S.Arc x v (Icc 0 1) ∧ MapsTo x (Icc 0 1) D ∧ x 0 = p ∧ x 1 = q

def LtIn (D : Set S) : S → S → Prop :=
  Relation.TransGen (S.ArcIn D)

abbrev Le := S.LeIn S.pts

abbrev Lt := S.LtIn S.pts

def Chron (s : Set S) : Set S := {q | ∃ p ∈ s, S.Lt p q}

def Strong : Prop :=
  ∀ p ∈ S.pts, ∀ u ∈ 𝓝[S.pts] p, ∃ v ∈ 𝓝[S.pts] p,
    ∀ ⦃a b c⦄, a ∈ v → c ∈ v → S.Le a b → S.Le b c → b ∈ u

def Ends (x : ℝ → S) (l : Filter ℝ) : Prop :=
  ∃ p ∈ S.pts, Tendsto x l (𝓝 p)

def Acausal (s : Set S) : Prop :=
  ∀ ⦃p q r⦄, p ∈ s → r ∈ s → S.Le p q → S.Le q r → p = q

structure Cauchy (s : Set S) : Prop where
  sub : s ⊆ S.pts
  acausal : S.Acausal s
  hit : ∀ x, S.Causal x univ → ¬ S.Ends x atBot → ¬ S.Ends x atTop → ∃ t, x t ∈ s

def DomPlus (s : Set S) : Set S :=
  {p ∈ S.pts | ∀ x, S.Causal x (Iic 0) → x 0 = p →
    ¬ S.Ends x atBot → ∃ t ≤ 0, x t ∈ s}

def HorizonPlus (s : Set S) : Set S :=
  (S.pts ∩ closure (S.DomPlus s)) \ S.rev.Chron (S.DomPlus s)

end ST

end

namespace ST

structure LevelChart (S : ST) (J : ℕ∞) (c : Chart 4 S) : Prop where
  chart : S.toAtlas.IsChart 41 c
  open_box : IsOpen c.box
  reg : ∀ x ∈ c.box, HLAt J (c.metric S.g) x

def LevelAt (S : ST) (J : ℕ∞) (p : S) : Prop :=
  ∃ c, S.LevelChart J c ∧ p ∈ c.dom

structure Level (S : ST) (J : ℕ∞) : Prop where
  cover : ∀ p ∈ S.pts, S.LevelAt J p
  transition : ∀ ⦃c b : Chart 4 S⦄, S.LevelChart J c → S.LevelChart J b →
    ∀ p ∈ c.dom, p ∈ b.dom →
      HLAt (J+1) (b.coord ∘ c.pt) (c.coord p)

end ST

section

namespace Dev

variable {M : Atlas 3}

structure Develops (D : Dev M) (Λ : ℝ) (d : CData M) : Prop extends D.Realizes d where
  reg : D.Regular 40
  open_manifold : D.Open
  sc : SecondCountableTopology D.pts
  vac : D.Vacuum Λ
  cauchy : D.Cauchy D.base

structure MG (D : Dev M) (Λ : ℝ) (d : CData M) : Prop extends D.Develops Λ d where
  universal : ∀ E : Dev M, E.Develops Λ d → ∃ f, E.Arrow D f

structure AtLevel (D : Dev M) (J : ℕ∞) : Prop extends D.Level J where
  adapted : ∀ c ∈ M.charts, ∀ p ∈ c.dom, ∃ b : Chart 4 D,
    D.LevelChart J b ∧ D.mark p ∈ b.dom ∧
    b.coord ∘ D.mark =ᶠ[𝓝[M.pts] p] X.cons 0 ∘ c.coord

end Dev

end

section

variable {d n : ℕ}

def OrthoFrame (g F : Mat (n+1)) : Prop := g.pull F = mink n

end

section

open Set MeasureTheory

def ST.launch (S : ST) (base : Set S) : Set S.TanPt :=
  {p | p.base ∈ S.pts ∧ p.base ∈ base ∧ S.Timelike p.base p.vec ∧
    (S.g p.base).bil p.vec p.vec = -1}

end

structure ST.Receives (S : ST) (region : Set S) (ev : S → ℝ → Prop) (u : S.TanPt) : Prop where
  stays : MapsTo (S.shoot u.base u.vec) (S.times u.base u.vec ∩ Ici 0) region
  signal : ∃ L, ∀ p τ, L ≤ τ → ev p τ →
    ∃ t ∈ S.times u.base u.vec, 0 < t ∧
      ∃ x v, S.Geodesic x v (Icc 0 1) ∧
        (∀ s ∈ Icc 0 1, S.Lightlike (x s) (v s) ∧ x s ∈ region) ∧
        x 0 = p ∧ x 1 = S.shoot u.base u.vec t

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

namespace ST

variable (S : ST)

def Halt (u : S.TanPt) (b : ℝ) : Prop :=
  0 < b ∧ Ico 0 b ⊆ S.times u.base u.vec ∧ b ∉ S.times u.base u.vec

def tide (p : S) (F : Mat 4) (t : ℝ) : Mat 4 :=
  let v := F.col 0
  let A := (S.transport p v t).mm F
  fun i j => ((S.riem (S.shoot p v t)).pull A) 0 i 0 j

end ST

/-! ## Vacuum continuations and tidal measurements -/

structure Continuation (S : ST) where
  T : ST
  incl : S → T

namespace Continuation

variable {S : ST} (e : Continuation S)

def old : Set e.T := e.incl '' S.pts

def horizon (base : Set S) : Set e.T :=
  e.T.HorizonPlus (e.incl '' base)

structure Good (base : Set S) (Λ : ℝ) (J : ℕ) : Prop where
  regular : e.T.Regular 40
  open_manifold : e.T.Open
  sc : SecondCountableTopology e.T.pts
  connected : IsConnected e.T.pts
  level : e.T.Level J
  strong : e.T.Strong
  vac : e.T.Vacuum Λ
  iso : S.IsoEmb e.T e.incl
  open_image : RelOpen e.T.pts e.old
  future : ∃ p ∈ e.old, ∃ q ∈ e.T.pts \ e.old, e.T.Lt p q
  acausal : e.T.Acausal (e.incl '' base)
  closed : closure (e.incl '' base) ∩ e.T.pts ⊆ e.incl '' base
  horizon_eq : e.horizon base = (e.T.pts ∩ closure e.old) \ e.old
  null : ∀ p ∈ e.horizon base, ∃ d : e.T → ℝ, ∀ᶠ q in 𝓝[e.T.pts] p,
    e.T.FuncAt 2 d q ∧
    (q ∈ e.old ↔ d q < 0) ∧ (q ∈ e.horizon base ↔ d q = 0) ∧
    (d q = 0 → e.T.Lightlike q (-(e.T.g q).inv.mv (e.T.grad d q)))

def Excludes (base : Set S) (V : ST) : Prop :=
  ∀ p ∈ e.horizon base, ∀ U, RelOpen e.T.pts U → p ∈ U →
    ¬ ∃ f : e.T → V, (e.T.sub U).Map V.toAtlas 2 f ∧ (e.T.sub U).PreservesMetric V f

def initial (u : S.TanPt) : X 4 :=
  (S.diff e.T.toAtlas e.incl u.base).mv u.vec

def pos (u : S.TanPt) : ℝ → e.T :=
  e.T.shoot (e.incl u.base) (e.initial u)

def velocity (u : S.TanPt) : ℝ → X 4 :=
  e.T.shootVel (e.incl u.base) (e.initial u)

def Frame (u : S.TanPt) (b : ℝ) (F : Mat 4) : Prop :=
  OrthoFrame (e.T.g (e.pos u b)) F ∧ F.col 0 = e.velocity u b

structure Crosses (base : Set S) (u : S.TanPt) (b : ℝ) : Prop where
  time : b ∈ e.T.times (e.incl u.base) (e.initial u)
  past : EqOn (e.pos u) (e.incl ∘ S.shoot u.base u.vec) (Ico 0 b)
  crosses : e.pos u b ∈ e.horizon base
  frame : ∃ F, e.Frame u b F

def tick (δ : ℝ) (i : Fin 44) : ℝ := δ * (i.val + 1 : ℝ)

def CanRead (u : S.TanPt) (b δ : ℝ) : Prop :=
  ∀ i, tick δ i ∈ e.T.times (e.pos u b) (e.velocity u b)

def readings (u : S.TanPt) (b δ : ℝ) (F : Mat 4) : Fin 44 → Mat 4 :=
  fun i => e.T.tide (e.pos u b) F (tick δ i)

def axes (u : S.TanPt) (F : Mat 4) : Mat 4 :=
  (S.diff e.T.toAtlas e.incl u.base).mm F

def reading (u : S.TanPt) (F : Mat 4) (t : ℝ) :=
  e.T.tide (e.incl u.base) (e.axes u F) t

end Continuation

section

variable {S : ST} (e : Icc (0 : ℝ) 1 → Continuation S)
  (u : S.TanPt) (b : ℝ)

/-- A single tidal measurement with a common frame transported from launch. -/
def EarlyDistinction : Prop :=
  (∃ F, OrthoFrame (S.g u.base) F ∧ F.col 0 = u.vec) ∧
    ∀ᶠ t in 𝓝[>] b,
      (∀ c, t ∈ (e c).T.times ((e c).incl u.base) ((e c).initial u)) ∧
      ∀ F, OrthoFrame (S.g u.base) F → F.col 0 = u.vec →
        Function.Injective (fun c => (e c).reading u F t)

/-- A sequence of measurements with independent frames chosen at crossing. -/
def SampleDistinction : Prop :=
  ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    (∀ c, (e c).CanRead u b δ) ∧
    (∀ c d, c ≠ d → ∀ F G, (e c).Frame u b F → (e d).Frame u b G →
      (e c).readings u b δ F ≠ (e d).readings u b δ G)

end

end

namespace Results

/-! ## Maximal globally hyperbolic developments -/

structure InMG (J : ℕ) (A : Atlas 3) (Λ : ℝ) (data : CData A) (smooth : Prop)
    (claim : (S : ST) → Set S → Prop) : Prop where
  exists_mg : ∃ D : Dev A, D.MG Λ data
  conclusion : ∀ D : Dev A, D.MG Λ data →
    D.AtLevel J ∧ (smooth → D.AtLevel ⊤) ∧ claim D.toST D.base

end Results

/-! ## The main statement -/

/-- A future geodesic from the initial surface with finite lifetime, unbounded
curvature of both signs and collapse of transverse Jacobi volumes. -/
structure SingularEmitter {S : ST} (base : Set S) (e : Emitter S)
    (massSq : ℝ) : Prop where
  life : 0 < e.life
  start : e.x 0 ∈ base
  geodesic : S.Geodesic e.x e.v e.interval
  future : ∀ s ∈ e.interval, S.Future (e.x s) (e.v s)
  nonzero : ∀ s ∈ e.interval, e.v s ≠ 0
  norm : ∀ s ∈ e.interval, (S.g (e.x s)).bil (e.v s) (e.v s) = -massSq
  mono : StrictMonoOn e.τ e.interval
  late : Tendsto e.τ (𝓝[<] e.life) atTop
  endless : ∀ q ∈ S.pts, ¬Tendsto e.x (𝓝[<] e.life) (𝓝 q)
  high : ∀ C, ∃ᶠ s in 𝓝[<] e.life, C < S.kretsch (e.x s)
  low : ∀ C, ∃ᶠ s in 𝓝[<] e.life, S.kretsch (e.x s) < C
  area : e.Crushed 2
  volume : massSq = 1 → e.Crushed 3

/-- One family of extensions works for every observer in `U`. The two tests
use the same crossing time. One reading suffices with a common launch frame,
and 44 samples suffice even for independent frames at the crossing. -/
def ST.DifferentFutures (S : ST) (base : Set S) (Λ : ℝ) (J : ℕ) (U : Set S.TanPt) : Prop :=
  U ⊆ S.launch base ∧
  ∃ e : Icc (0 : ℝ) 1 → Continuation S,
    (∀ c, (e c).Good base Λ J) ∧
    (∀ c d, c ≠ d → (e c).Excludes base (e d).T) ∧
    ∀ u ∈ U, ∃ b, S.Halt u b ∧ (∀ c, (e c).Crosses base u b) ∧
      EarlyDistinction e u b ∧ SampleDistinction e u b

namespace Results

/-- Each region contains the late events of a null emitter and a family of
timelike emitters whose initial conditions form a continuous injective arc.
Observers in each region receive the late signals, have finite future lifetimes
and distinguish the same continuum of continuations by a single early tidal
reading in a transported launch frame, or by 44 samples in independent frames. -/
def MultipleCollapse {n : ℕ} (J : ℕ) (Λ : ℝ) (profile : Fin n → Record)
    (S : ST) (base : Set S) : Prop :=
  ∃ (region : Fin n → Set S) (es : Fin n → Emitters S) (U : Fin n → Set S.TanPt),
    (∀ i, region i ⊆ S.pts ∧ (region i).Nonempty ∧
      SingularEmitter base (es i).ray 0 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, SingularEmitter base ((es i).arc s) 1) ∧
      ContinuousOn (es i).initial (Icc 0 1) ∧ InjOn (es i).initial (Icc 0 1) ∧
      (profile i).Fits (es i) ∧
      ∃ L, ∀ p τ, L ≤ τ → (es i).Event p τ → p ∈ region i) ∧
    (∀ i j, i ≠ j → ∀ p ∈ region i, ∀ q ∈ region j, ¬ S.Le p q) ∧
    (∀ i, RelOpen (S.launch base) (U i) ∧ (U i).Nonempty ∧
      ∀ u ∈ U i, S.Receives (region i) (es i).Event u ∧
        ∃ t > 0, S.times u.base u.vec ∩ Ici 0 = Ico 0 t) ∧
    S.DifferentFutures base Λ J (⋃ i, U i)

/-- On every closed connected smooth three-manifold, for every cosmological
constant and positive number of regions, there is an open set of vacuum data
with causally unrelated singularities. Each region's curvature exponent can
be selected in an independently specified open subset of a common interval. -/
theorem multipleVacuumSingularities :
    ∀ᶠ J : ℕ in atTop, ∃ x y : ℝ, 2 < x ∧ x < y ∧ y ≤ 2 + 4 / J ∧
      ∀ N : Atlas 3, N.ClosedConn → ∀ (Λ : ℝ) (n : ℕ), 0 < n →
        ∀ O : Fin n → Set ℝ, (∀ i, O i ⊆ Ioo x y ∧ IsOpen (O i) ∧ (O i).Nonempty) →
          ∃ profile : Fin n → Record, (∀ i, (profile i).Good ∧ (profile i).ν ∈ O i) ∧
            ∃ basin, CData.Basin N Λ J basin ∧
              ∀ d ∈ basin, InMG J N Λ d (CData.Valid N Λ ⊤ d) (MultipleCollapse J Λ profile) := by
  sorry

end Results

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
