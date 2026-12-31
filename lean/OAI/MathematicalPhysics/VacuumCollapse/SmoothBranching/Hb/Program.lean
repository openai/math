module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.HbDesign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API

/-!
# Mark coordinates and optical program (Hb6, Hc3)

A `Program` is a record of the marks at a parabolic station. Designed to
be invariant (literally the same data) under repetition and changes of
bridge charts. Reading in particular chart conventions will need offsets,
which aren't part of the mathematical record.

Mark protocols use a finite set of knobs, and a finite set of outputs:
the detunings (handled separately) and the rows, see `Row`. Presets are
the knobs *not* varied for rank; adjustments to the other knobs, including
the offsets, are allowed. `Tier` refers to how many orders of marks are
required/read, base (order one) vs top (through order J). See Md1.

As for the circuit, index types are fixed and we use membership in finsets.

All jet coordinates of this protocol are bare mixed derivatives (as in
`Taylor.coeff`).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb

set_option autoImplicit false

noncomputable section

open Filter Set Matrix Code
open scoped Topology

set_option genSizeOf false

inductive Tier
  | base | top
  deriving DecidableEq, Inhabited

def depth (d : Design) : Tier → ℕ
  | .base => 1
  | .top => d.J

abbrev DKey (n : ℕ) := Multiset (Fin n)

deriving instance Inhabited for Circuit

/-- Mark protocol constants. `P` is period and `a` enters the red alignment. -/
@[ext]
structure Job where
  c : Circuit
  d : Design
  tier : Tier
  P : ℝ
  a : ℕ
  /-- Whether to include the E pin in joint tuning and rank tests.
  Does not affect I-chamber mark semantics. -/
  pinned : Bool := true
  deriving Inhabited

def Job.depth (j : Job) := Hb.depth j.d j.tier

/-! ## Output coordinates -/

/-- Output axes:

* bridge exponent,
* stable socket value and phase mismatch jet at links,
* spatial phase jets in gate frames,
* signed residual at writes,
* selected physical metric jet entries in coordinates at logic gates. -/
inductive Row
  | rate (n : Node)
  | root (e : Link)
  | link (e : Link) (m : DKey 3)
  | phase (a : Arm) (m : DKey 3)
  | write (g : Gate) (m : DKey 4)
  | metric (g : Gate) (i j : Fin 4) (m : DKey 4)
  deriving Inhabited, DecidableEq

/-- A triangular ordering for rank tests. -/
def Row.grade (d : Design) : Row → ℕ
  | .rate _ => 0
  | .metric _ _ _ m => m.card
  | .root _ => d.J + 1
  | .link _ m => d.J + 1 + 2*m.card
  | .phase _ m => d.J + 1 + 2*m.card
  | .write _ m => d.J + 1 + 2*m.card

/-! At logic gates we select a coordinate subset degree by degree. It must
separate the kernel of the principal Ricci map on degree-k metric jets,
and be minimal with that property. This includes all gauge directions; the
higher coordinate jets are themselves knobs. -/

abbrev MJET := Fin 4 → Fin 4 → DKey 4 → ℝ

/-- Twice principal Ricci, at η. -/
def symbol (h : MJET) (i j : Fin 4) (m : DKey 4) : ℝ :=
  ∑ k, (eta 4 k k) * (h j k (i ::ₘ k ::ₘ m) + h i k (j ::ₘ k ::ₘ m)
    - h k k (i ::ₘ j ::ₘ m) - h i j (k ::ₘ k ::ₘ m))

structure LinVac (k : ℕ) (h : MJET) : Prop where
  symm : ∀ i j m, m.card = k → h i j m = h j i m
  eqn : ∀ i j m, m.card + 2 = k → symbol h i j m = 0

abbrev MKey := Fin 4 × Fin 4 × DKey 4

def Separates (k : ℕ) (t : Finset MKey) : Prop :=
  (∀ i j m, (i,j,m) ∈ t → m.card = k) ∧
  ∀ h, LinVac k h → (∀ i j m, (i,j,m) ∈ t → h i j m = 0) →
    ∀ i j m, m.card = k → h i j m = 0

def metricRows (k : ℕ) : Finset MKey :=
  Classical.epsilon fun t => Separates k t ∧ ∀ u, Separates k u → t.card ≤ u.card

/-! ## Inputs and program -/

/-- Knobs (including presets `speed`, `special`, `linkTime`). -/
inductive Knob
  | speed (n : Node)
  | special (g : Gate)
  | linkTime (e : Link)
  | offset (n : Node) (s : End)
  | linkPos (e : Link) (i : Fin 3)
  | x (e : Link) (i : Fin 2) (m : DKey 3)
  | gateTime (g : Gate)
  | gatePos (g : Gate) (i : Fin 3)
  | frame (g : Gate) (i j : Fin 4)
  | chart (g : Gate) (i : Fin 4) (m : DKey 4)
  | quotient (g : Gate) (m : DKey 4)
  | initTime
  | init (i : Fin 4) (j : Fin 3)
  deriving Inhabited, DecidableEq

/-- Tilt: extra increment of target link jet (Hc8.2). -/
inductive TiltKey
  | jet (e : Link) (m : DKey 3)
  deriving Inhabited, DecidableEq

/-- Separation test to store no offsets. -/
def Knob.isOffset : Knob → Prop
  | .offset .. => True
  | _ => False

def cordTime (z : Knob → ℝ) : Cord → ℝ
  | .arm a => z (.gateTime a.gate)
  | .link e => z (.linkTime e)

/-- Record:

* raw knob inputs (excluding offsets);
* bridge phases at seam (normalized spatial momentum);
* gate and link rays at the marked events (again normalized);
* red source phase at seam (again normalized).

Only meaningful at active indices; offset knobs here wholly ignored. -/
@[ext]
structure Program where
  knob : Knob → ℝ
  bridge : Node → Bichar.Phase
  ray : Cord → Bichar.Phase
  source : Bichar.Phase
  deriving Inhabited

namespace Program

variable (p : Program)

def gateTime (g : Gate) := p.knob (.gateTime g)
def linkTime (e : Link) := p.knob (.linkTime e)

def time (w : Cord) := cordTime p.knob w

def event (w : Cord) := tx (p.time w) (p.ray w).1

@[simp] theorem time_arm (a : Arm) : p.time (.arm a) = p.gateTime a.gate := rfl
@[simp] theorem time_link (e : Link) : p.time (.link e) = p.linkTime e := rfl

instance : TopologicalSpace Program :=
  .induced (fun p => (p.knob, p.bridge, p.ray, p.source)) inferInstance

end Program

/-! ## Finite active keys -/

def phaseDepth (d : Design) (t : Tier) (a : Arm) : ℕ :=
  if a.gate.kind = .write then 1 else depth d t

/-- Active output coordinates. -/
def Row.active (c : Circuit) (d : Design) (t : Tier) : Row → Prop
  | .rate n => t = .top ∧ n ∈ c.nodes
  | .root e => e ∈ c.links
  | .link e m => e ∈ c.links ∧ m.card ≤ depth d t
  | .phase a m => a ∈ c.arms ∧ m.card ≤ phaseDepth d t a
  | .write g m => t = .top ∧ g ∈ c.writes ∧ 2 ≤ m.card ∧ m.card ≤ d.J
  | .metric g i j m =>
    t = .top ∧ g ∈ c.emitters ∧ 1 ≤ m.card ∧ m.card ≤ d.J ∧
      (i,j,m) ∈ metricRows m.card

def rowBox (c : Circuit) (d : Design) (t : Tier) : Finset Row :=
  c.nodes.image Row.rate ∪ c.links.image Row.root ∪
    (c.links.biUnion fun e =>
      (Taylor.through _ (depth d t)).image (Row.link e)) ∪
    (c.arms.biUnion fun a =>
      (Taylor.through _ (phaseDepth d t a)).image (Row.phase a)) ∪
    (c.writes.biUnion fun g =>
      (Taylor.through _ d.J).image (Row.write g)) ∪
    c.emitters.biUnion fun g => Finset.univ.biUnion fun i => Finset.univ.biUnion fun j =>
      (Taylor.through _ d.J).image (Row.metric g i j)

open Classical in
def rows (c : Circuit) (d : Design) (t : Tier) : Finset Row :=
  (rowBox c d t).filter (Row.active c d t)

theorem mem_rows {c d t r} : r ∈ rows c d t ↔ Row.active c d t r := by
  classical
  rw [rows, Finset.mem_filter, and_iff_right_of_imp]
  cases r <;> simp [Row.active, rowBox] <;> tauto

def Knob.preset (c : Circuit) : Knob → Prop
  | .speed n => n ∈ c.nodes
  | .special g => g ∈ c.emitters
  | .linkTime e => e ∈ c.links
  | _ => False

def presets (c : Circuit) : Finset Knob :=
  c.nodes.image Knob.speed ∪ c.emitters.image Knob.special ∪ c.links.image Knob.linkTime

theorem mem_presets {c k} : k ∈ presets c ↔ Knob.preset c k := by
  cases k <;> simp [Knob.preset, presets]

/-- Always allow the full adjustments through order J even at base tier,
where higher entries are immaterial. Also allow unused columns of frame
parameters at write gates. -/
def Knob.adjustable (c : Circuit) (d : Design) : Knob → Prop
  | .offset n _ => n ∈ c.nodes
  | .linkPos e _ => e ∈ c.links
  | .x e _ m => e ∈ c.links ∧ 1 ≤ m.card ∧ m.card ≤ d.J
  | .gateTime g => g ∈ c.gates
  | .gatePos g _ => g ∈ c.emitters
  | .frame g _ _ => g ∈ c.gates
  | .chart g _ m => g ∈ c.emitters ∧ 2 ≤ m.card ∧ m.card ≤ d.J+1
  | .quotient g m => g ∈ c.writes ∧ m.card ≤ d.J-2
  | .initTime | .init .. => True
  | _ => False

def knobBox (c : Circuit) (d : Design) : Finset Knob :=
  (c.nodes.biUnion fun n => Finset.univ.image (Knob.offset n)) ∪
  (c.links.biUnion fun e => Finset.univ.image (Knob.linkPos e) ∪
    Finset.univ.biUnion fun i => (Taylor.through _ d.J).image (Knob.x e i)) ∪
  (c.gates.biUnion fun g => {Knob.gateTime g} ∪
    Finset.univ.biUnion fun i => Finset.univ.image (Knob.frame g i)) ∪
  (c.emitters.biUnion fun g => Finset.univ.image (Knob.gatePos g) ∪
    Finset.univ.biUnion fun i => (Taylor.through _ (d.J+1)).image (Knob.chart g i)) ∪
  (c.writes.biUnion fun g => (Taylor.through _ (d.J-2)).image (Knob.quotient g)) ∪
  ({Knob.initTime} ∪ Finset.univ.biUnion fun i => Finset.univ.image (Knob.init i))

open Classical in
def knobs (c : Circuit) (d : Design) : Finset Knob :=
  (knobBox c d).filter (Knob.adjustable c d)

theorem mem_knobs {c d k} : k ∈ knobs c d ↔ Knob.adjustable c d k := by
  classical
  rw [knobs, Finset.mem_filter, and_iff_right_of_imp]
  simp only [knobBox, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_univ, true_and, Taylor.mem_through, Finset.mem_singleton, or_assoc]
  intro h
  cases k with
  | speed | special | linkTime => exact False.elim h
  | offset n s => left; exact ⟨n, h, s, rfl⟩
  | linkPos e i => right; left; exact ⟨e, h, .inl ⟨i, rfl⟩⟩
  | x e i m => right; left; exact ⟨e, h.1, .inr ⟨i, m, h.2.2, rfl⟩⟩
  | gateTime g => right; right; left; exact ⟨g, h, .inl rfl⟩
  | frame g i j => right; right; left; exact ⟨g, h, .inr ⟨i, j, rfl⟩⟩
  | gatePos g i => (iterate 3 right); left; exact ⟨g, h, .inl ⟨i, rfl⟩⟩
  | chart g i m => (iterate 3 right); left; exact ⟨g, h.1, .inr ⟨i, m, h.2.2, rfl⟩⟩
  | quotient g m => (iterate 4 right); left; exact ⟨g, h.1, m, h.2, rfl⟩
  | initTime => (iterate 5 right); left; exact rfl
  | init i j => (iterate 6 right); exact ⟨i, j, rfl⟩

theorem presets_disjoint_knobs (c d) : Disjoint (presets c) (knobs c d) := by
  rw [Finset.disjoint_left]
  simp only [mem_presets, mem_knobs]
  intro k h h'
  cases k <;> first | exact h | exact h'

def tilts (c : Circuit) (d : Design) : Finset TiltKey :=
  c.links.biUnion fun e => (Taylor.through _ d.J).image (TiltKey.jet e)

theorem jet_mem_tilts {c d e m} :
    TiltKey.jet e m ∈ tilts c d ↔ e ∈ c.links ∧ m.card ≤ d.J := by simp [tilts]

namespace Job

variable (j : Job)

abbrev rows := Hb.rows j.c j.d j.tier
abbrev presets := Hb.presets j.c
abbrev knobs := Hb.knobs j.c j.d
abbrev tilts := Hb.tilts j.c j.d

def keys := j.presets ∪ j.knobs

theorem mem_keys {k} :
    k ∈ j.keys ↔ k.preset j.c ∨ k.adjustable j.c j.d := by
  simp only [keys, presets, knobs, Finset.mem_union, mem_presets, mem_knobs]

end Job

/-- Force adjusted inputs to agree with program, except on offsets. -/
def Compatible (j : Job) (p : Program) (z : Knob → ℝ) : Prop :=
  ∀ k ∈ j.keys, ¬ k.isOffset → z k = p.knob k

theorem Program.tendsto_iff {ι : Type*} {l : Filter ι} {p : Program} {f : ι → Program} :
    Tendsto f l (𝓝 p) ↔
    (∀ k, Tendsto (fun i => (f i).knob k) l (𝓝 (p.knob k))) ∧
    (∀ n, Tendsto (fun i => (f i).bridge n) l (𝓝 (p.bridge n))) ∧
    (∀ r, Tendsto (fun i => (f i).ray r) l (𝓝 (p.ray r))) ∧
    Tendsto (fun i => (f i).source) l (𝓝 p.source) := by
  have hc : Topology.IsInducing (fun p : Program => (p.knob,p.bridge,p.ray,p.source)) := ⟨rfl⟩
  rw [hc.tendsto_nhds_iff]
  constructor
  · intro h
    exact ⟨tendsto_pi_nhds.mp h.fst_nhds, tendsto_pi_nhds.mp h.snd_nhds.fst_nhds,
      tendsto_pi_nhds.mp h.snd_nhds.snd_nhds.fst_nhds, h.snd_nhds.snd_nhds.snd_nhds⟩
  · rintro ⟨a,b,c,d⟩
    exact (tendsto_pi_nhds.mpr a).prodMk_nhds
      ((tendsto_pi_nhds.mpr b).prodMk_nhds ((tendsto_pi_nhds.mpr c).prodMk_nhds d))

/-- The minimal separating coordinates exist by cardinal minimization. -/
theorem metricRows_spec (k) : Separates k (metricRows k) ∧
    ∀ t, Separates k t → (metricRows k).card ≤ t.card := by
  classical
  let u : Finset MKey := Finset.univ ×ˢ Finset.univ ×ˢ Taylor.layer _ k
  have hu : ∀ i j m, (i,j,m) ∈ u ↔ m.card = k := by simp [u]
  have hok : Separates k u :=
    ⟨fun i j m => (hu i j m).mp,
     fun _ _ h i j m hm => h i j m ((hu i j m).mpr hm)⟩
  have ex : ∃ n : ℕ, ∃ t, Separates k t ∧ t.card = n := ⟨_, u, hok, rfl⟩
  obtain ⟨t, ht, he⟩ := Nat.find_spec ex
  let P := fun t => Separates k t ∧ ∀ s, Separates k s → t.card ≤ s.card
  apply Classical.epsilon_spec (p := P)
  exact ⟨t, ht, fun s hs => he.trans_le (Nat.find_min' ex ⟨s, hs, rfl⟩)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb
