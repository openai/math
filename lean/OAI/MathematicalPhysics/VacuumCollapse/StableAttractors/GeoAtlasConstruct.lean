module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X.GeoAtlasAppend
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasBasic

/-! Basic manifold constructions. -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology
set_option autoImplicit false

variable {d e : ℕ} {P Q : Type}

def Chart.overlap (c b : Chart d P) : Set (X d) :=
  c.box ∩ c.pt ⁻¹' b.dom

/-- Jacobian for transition c→b. -/
def Chart.transJac (c b : Chart d P) (x : X d) : Mat d :=
  (b.jac (c.pt x)).mm (c.jac (c.pt x)).inv

/-- Restrict chart to smaller box. -/
def Chart.inner (c : Chart d P) (s : Set (X d)) : Chart d P :=
  { c with dom := c.dom ∩ c.coord ⁻¹' s, box := c.box ∩ s }

/-- Reparametrize chart by φ : new→old, ψ : old→new. -/
def Chart.reparam (c : Chart d P) (s : Set (X d)) (φ ψ : X d → X d) : Chart d P where
  box := s
  dom := c.dom ∩ c.coord ⁻¹' (φ '' s)
  pt := c.pt ∘ φ
  coord := ψ ∘ c.coord
  jac p := (eJac s φ (ψ (c.coord p))).inv.mm (c.jac p)

/-- Atlas construction from chart data (ignoring jac fields).
`P` should typically be a fresh type, for topology instance coherence. -/
structure Proto (d : ℕ) (P : Type) where
  pts : Set P
  charts : Set (Chart d P)

namespace Proto

variable (B : Proto d P)

structure ChartOK (c : Chart d P) : Prop where
  sub : c.dom ⊆ B.pts
  maps : MapsTo c.coord c.dom c.box
  inv_maps : MapsTo c.pt c.box c.dom
  left : LeftInvOn c.pt c.coord c.dom
  right : LeftInvOn c.coord c.pt c.box
  thick : Thick c.box

/-- Provide an atlas by checking transitions and compatibility.
Separation condition: the graph of each transition is relatively
closed in the product of the two boxes. -/
structure Valid (k : ℕ∞) : Prop where
  cover : ∀ p ∈ B.pts, ∃ c ∈ B.charts, p ∈ c.dom
  chartOK : ∀ c ∈ B.charts, B.ChartOK c
  isOpen : ∀ c ∈ B.charts, ∀ b ∈ B.charts, RelOpen c.box (c.overlap b)
  smooth : ∀ c ∈ B.charts, ∀ b ∈ B.charts,
    CNear (max 1 k) (b.coord ∘ c.pt) (c.overlap b)
  sep : ∀ c ∈ B.charts, ∀ b ∈ B.charts, ∀ x ∈ c.box, ∀ y ∈ b.box,
    c.pt x ≠ b.pt y → ∃ u ∈ 𝓝[c.box] x, ∃ v ∈ 𝓝[b.box] y, Disjoint (c.pt '' u) (b.pt '' v)

def refChart (p : P) : Chart d P :=
  letI : Nonempty (Chart d P) := ⟨⟨∅, ∅, 0, fun _ => p, 0⟩⟩
  Classical.epsilon fun c => c ∈ B.charts ∧ p ∈ c.dom

/-- Equip chart with Jacobian computed in the (point-dependent) reference chart. -/
def framed (c : Chart d P) : Chart d P :=
  { c with
    jac := fun p =>
      let b := B.refChart p
      eJac b.box (c.coord ∘ b.pt) (b.coord p) }

/-- Final topology of parameterizations. -/
@[instance_reducible] def finalTopology : TopologicalSpace P :=
  ⨆ c : B.charts, TopologicalSpace.coinduced
    (fun x : c.1.box => c.1.pt x) inferInstance

-- Keep `atlas` independent of proof of `Valid`; under `Valid`
-- we get the final topology (see Tangent).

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

def Mat.blockDiag (A : Mat d) (B : Mat e) : Mat (d+e) :=
  Fin.append (fun i => X.append (A i) (0 : X e))
    (fun j => X.append (0 : X d) (B j))

def Chart.prod (c : Chart d P) (b : Chart e Q) : Chart (d+e) (P × Q) where
  dom := c.dom ×ˢ b.dom
  box := {z | X.fst z ∈ c.box ∧ X.snd z ∈ b.box}
  coord p := X.append (c.coord p.1) (b.coord p.2)
  pt z := (c.pt (X.fst z), b.pt (X.snd z))
  jac p := (c.jac p.1).blockDiag (b.jac p.2)

def Chart.real (s : Set ℝ) : Chart 1 ℝ where
  dom := s
  box := {z | z 0 ∈ s}
  coord t _ := t
  pt z := z 0
  jac _ := Mat.one 1

namespace Atlas

/-- Real subset (good if thick). -/
abbrev real (s : Set ℝ) : Atlas 1 where
  Pt := ℝ
  pts := s
  charts := {Chart.real s}

variable (M : Atlas d) (N : Atlas e)

abbrev prod : Atlas (d+e) where
  Pt := M × N
  pts := M.pts ×ˢ N.pts
  charts := image2 Chart.prod M.charts N.charts

/-- Data for the tangent bundle (topology via charts, **not** the product in general!). -/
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

/-- Bundle chart: append vector coordinates in this chart. -/
def tanChart (c : Chart d M) : Chart (d+d) M.TanPt :=
  M.tanProto.framed (M.tanRaw c)

instance : TopologicalSpace M.TanPt := M.tanProto.atlas.topo
instance : T2Space M.TanPt := M.tanProto.atlas.t2

/-- Tangent bundle atlas. -/
abbrev tan : Atlas (d+d) where
  Pt := M.TanPt
  pts := {z | z.base ∈ M.pts}
  charts := M.tanChart '' M.charts

/-- Differential as tangent bundle map. -/
def tanMap (f : M → N) (z : M.TanPt) : N.TanPt :=
  ⟨f z.base, (M.diff N f z.base).mv z.vec⟩

end Atlas

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
