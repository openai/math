module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAG
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Box
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.CellData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base

/-!
# Bridge graph lemmas

* `EndAPI`: working with `EndsAt` and `Peeled`. Compatibility with cell addresses.
* `DAGAPI`: using the graph and marked rays at a fixed system.
* `SeamAPI`: a sampled ray.
* `BlockAPI`: block lemma, for exact rays (Hb5.2). Signs for transitions
  tested on finite segments, allowing either boundary designation.
* `LocalBridge`: local persistence hypothesis.

See also the persistence results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Bichar hiding Phase
open Code Geometry Filter Set Topology

/-! ## Rays with bridge ends -/

/-- Ray, specified at seam 0, with periodic return and unit multiplier. -/
structure ClosedRay (P : ℝ) (g : Met) (b : Bichar.Phase) : Prop
    extends RoundTrip P g b where
  pos : 0 < P
  per : Function.Periodic g (tx P 0)

/-- A pinned cell centered at this specified seam direction. -/
structure Cell.About (c : Cell) (P : ℝ) (g : Met) (b : Bichar.Phase) : Prop
    extends c.Pinned P g where
  center : c.dir 0 = b

def Boxed (c : Circuit) (P : ℝ) (g : Met) (B : Node → Bichar.Phase) : Prop :=
  ∀ x ∈ c.nodes, ∃ C : Cell, C.About P g (B x)

section

lemma AtBridge.roundTrip {P g e b} (h : AtBridge P g e b) : RoundTrip P g e :=
  ⟨h.unit, h.lives, h.fixed⟩

lemma Cell.Pinned.about {c : Cell} {P g} (h : c.Pinned P g) :
    c.About P g (c.dir 0) :=
  ⟨h, rfl⟩

variable {c : Circuit} {P R : ℝ} {g : Met} {h : Sheet} {B : Node → Bichar.Phase}

lemma DAG.pos (d : DAG c P R g h B) : 0 < P := d.setting.periodic.pos

lemma DAG.per (d : DAG c P R g h B) : Function.Periodic g (tx P 0) :=
  fun z => congrFun d.setting.periodic.metric z

lemma DAG.closedRay (d : DAG c P R g h B) {x} (hx : x ∈ c.nodes) :
    ClosedRay P g (B x) :=
  ⟨d.bridge x hx, d.pos, d.per⟩

lemma Adjacent.reaches {x y} (h : Adjacent c x y) : c.Reaches x y := by
  obtain ⟨_,hw,rfl,rfl⟩ := h
  exact (c.reaches_link hw).1

lemma Adjacent.ne {x y} (h : Adjacent c x y) : x ≠ y := by
  obtain ⟨_,hw,rfl,rfl⟩ := h
  exact (c.reaches_link hw).2

end

class EndAPI : Prop where
  /- Basics of a closed ray -/
  complete {P g b} (h : ClosedRay P g b) (t : ℝ) : Lives g 0 b t
  periodic_ray {P g b} (h : ClosedRay P g b) : Function.Periodic (ray g 0 b) P
  periodic_pRay {P g b} (h : ClosedRay P g b) : Function.Periodic (pRay g 0 b) P
  seam {P g b} (h : ClosedRay P g b) (i : ℤ) : pRay g 0 b (i * P) = b
  end_self {P g b} (h : ClosedRay P g b) (s : End) (t : ℝ) :
      EndsAt g s b t (pRay g 0 b t)

  /- Invariances -/
  endsAt_normed {g s b t e} : EndsAt g s b t (normed e) ↔ EndsAt g s b t e
  endsAt_rescale {g s b t e} {r : ℝ} (hr : 0 < r) :
      EndsAt g s b t (rescale r e) ↔ EndsAt g s b t e
  endsAt_pRay {g s b t e u} (h : Lives g t e u) :
      EndsAt g s b u (pRay g t e u) ↔ EndsAt g s b t e
  endsAt_ray {g s b t e u} (h : Lives g t e u) :
      EndsAt g s b u (ray g t e u) ↔ EndsAt g s b t e
  endsAt_echo {P g s b t e} (h : ClosedRay P g b) (i : ℤ) :
      EndsAt g s b (t + i * P) e ↔ EndsAt g s b t e
  peeled_normed {g s b t e} : Peeled g s b t (normed e) ↔ Peeled g s b t e
  peeled_rescale {g s b t e} {r : ℝ} (hr : 0 < r) :
      Peeled g s b t (rescale r e) ↔ Peeled g s b t e
  peeled_pRay {g s b t e u} (h : Lives g t e u) :
      Peeled g s b u (pRay g t e u) ↔ Peeled g s b t e
  peeled_ray {g s b t e u} (h : Lives g t e u) :
      Peeled g s b u (ray g t e u) ↔ Peeled g s b t e
  peeled_echo {P g s b t e} (h : ClosedRay P g b) (i : ℤ) :
      Peeled g s b (t + i * P) e ↔ Peeled g s b t e

  /- Comparisons and testing at seams -/
  unique {P g s b t e b'} (h : EndsAt g s b t e) (h' : EndsAt g s b' t e)
      (hb : ClosedRay P g b) (hb' : ClosedRay P g b') :
      b = b'
  differs {P g s b t e} (h : Peeled g s b t e) (hb : ClosedRay P g b) :
      normed e ≠ pRay g 0 b t
  endsAt_sample {P g s b t e} (h : ClosedRay P g b) (a : ℝ) :
      EndsAt g s b t e ↔
        (∀ᶠ (i : ℤ) in s.towards, Lives g t e (a + i * P)) ∧
        Tendsto (fun i : ℤ => pRay g t e (a + i * P)) s.towards (𝓝 (pRay g 0 b a))
  peeled_sample {P g s b t e} (h : ClosedRay P g b) (a : ℝ) :
      Peeled g s b t e ↔ EndsAt g s b t e ∧
        ¬ Tendsto (fun i : ℤ => (i : ℝ) * dist (pRay g t e (a + i * P)) (pRay g 0 b a))
          s.towards (𝓝 0)

  /- Equivalence with the wing conditions in cell coordinates -/
  closedRay {c P g b} (hc : Cell.About c P g b) : ClosedRay P g b
  toEnds {c P g b s a} (ha : Address.Stays a c P g s) (hc : c.About P g b) :
      EndsAt g s b a.x.1 (a.direction c P g s)
  toPeel {c P g b s a} (ha : Address.Valid a c P g s) (hc : c.About P g b) :
      Peeled g s b a.x.1 (a.direction c P g s)
  peel_iff {c P g b s a} (ha : Address.Stays a c P g s) (hc : c.About P g b) :
      Peeled g s b a.x.1 (a.direction c P g s) ↔ a.Valid c P g s
  late_stays {P g s b t e} (h : EndsAt g s b t e) {c : Cell} (hc : c.About P g b) :
      ∀ᶠ (i : ℤ) in s.towards, let a := c.decode P g s i t e
        a.Stays c P g s ∧ a.direction c P g s = normed e
  late_valid {P g s b t e} (h : Peeled g s b t e) {c : Cell} (hc : c.About P g b) :
      ∀ᶠ (i : ℤ) in s.towards, let a := c.decode P g s i t e
        a.Valid c P g s ∧ a.direction c P g s = normed e
  of_stuck {c P g s b t e i} (hc : Cell.About c P g b)
      (h : ∀ j, End.later s i j →
        Lives g t e (j * P) ∧ c.inside (pRay g t e (j * P))) :
      EndsAt g s b t e ∧
        (Peeled g s b t e ↔ 0 < signed s (c.coords (pRay g t e (i * P))).1.1)
  /-- Through both wings gives the bridge itself. -/
  eq_of_stuck {c P g b t e} (hc : Cell.About c P g b)
      (h : ∀ j : ℤ, Lives g t e (j * P) ∧ c.inside (pRay g t e (j * P))) :
      normed e = pRay g 0 b t

export EndAPI (endsAt_normed endsAt_ray endsAt_pRay endsAt_rescale
  peeled_normed peeled_ray peeled_pRay peeled_rescale)

namespace ClosedRay
export EndAPI (complete periodic_ray periodic_pRay seam end_self
  endsAt_echo peeled_echo endsAt_sample peeled_sample)
end ClosedRay

namespace EndsAt
export EndAPI (unique late_stays)
end EndsAt

namespace Peeled
export EndAPI (differs late_valid)
end Peeled

namespace Address.Stays
export EndAPI (toEnds peel_iff)
end Address.Stays

namespace Address.Valid
export EndAPI (toPeel)
end Address.Valid

namespace Cell.About
export EndAPI (closedRay of_stuck eq_of_stuck)
end Cell.About

section

variable [EndAPI] {P : ℝ} {g : Met} {s : End} {b : Bichar.Phase} {t u : ℝ}
  {e : Bichar.Phase}

lemma EndsAt.normalized (h : EndsAt g s b t e) : EndsAt g s b t (normed e) :=
  endsAt_normed.mpr h

lemma EndsAt.along (h : EndsAt g s b t e) (hu : Lives g t e u) :
    EndsAt g s b u (pRay g t e u) :=
  (endsAt_pRay hu).mpr h

lemma EndsAt.echo (h : EndsAt g s b t e) (hb : ClosedRay P g b) (i : ℤ) :
    EndsAt g s b (t + i * P) e :=
  (hb.endsAt_echo i).mpr h

lemma Peeled.normalized (h : Peeled g s b t e) : Peeled g s b t (normed e) :=
  peeled_normed.mpr h

lemma Peeled.along (h : Peeled g s b t e) (hu : Lives g t e u) :
    Peeled g s b u (pRay g t e u) :=
  (peeled_pRay hu).mpr h

lemma Peeled.echo (h : Peeled g s b t e) (hb : ClosedRay P g b) (i : ℤ) :
    Peeled g s b (t + i * P) e :=
  (hb.peeled_echo i).mpr h

lemma ClosedRay.zero (hb : ClosedRay P g b) : pRay g 0 b 0 = b := by
  simpa only [Int.cast_zero, zero_mul] using hb.seam 0

lemma ClosedRay.endsAt_seam (hb : ClosedRay P g b) :
    EndsAt g s b t e ↔
      (∀ᶠ (i : ℤ) in s.towards, Lives g t e (i * P)) ∧
      Tendsto (fun i : ℤ => pRay g t e (i * P)) s.towards (𝓝 b) := by
  rw [hb.endsAt_sample 0]
  simp only [zero_add, hb.zero]

lemma ClosedRay.peeled_seam (hb : ClosedRay P g b) :
    Peeled g s b t e ↔ EndsAt g s b t e ∧
      ¬ Tendsto (fun i : ℤ => (i : ℝ) * dist (pRay g t e (i * P)) b)
        s.towards (𝓝 0) := by
  rw [hb.peeled_sample 0]
  simp only [zero_add, hb.zero]

lemma EndsAt.seam (h : EndsAt g s b t e) (hb : ClosedRay P g b) :
    Tendsto (fun i : ℤ => pRay g t e (i * P)) s.towards (𝓝 b) :=
  (hb.endsAt_seam.mp h).2

end

/-! ## Geometry at a fixed system -/

namespace Program

/-- From bridge to sheet-crossing along an input ray. For logic,
already at the crossing the position avoids the source. -/
structure InputPath (p : Program) (g : Met) (h : Sheet)
    (src : ℝ → V 3) (R : ℝ) (i : Terminal) : Prop where
  le : p.gateTime i.gate ≤ p.crossTime g h i
  logic : i.gate.Emits → p.gateTime i.gate < p.crossTime g h i
  write : i.gate.kind = .write → p.crossTime g h i = p.gateTime i.gate
  through {t} : t ≤ p.crossTime g h i →
    Through g (shell 0 R) (p.gateTime i.gate) (p.ray (inCord i)) t
  onSheet {t} : p.OnSheet g h (inCord i) t ↔ t = p.crossTime g h i
  gap_before {t} : t < p.crossTime g h i →
    h.gap (tx t (p.along g (inCord i) t).1) < 0
  gap_after {t} : p.followsTo g (inCord i) t → p.crossTime g h i < t →
    0 < h.gap (tx t (p.along g (inCord i) t).1)
  transverse :
    0 < deriv (fun t => h.gap (tx t (p.along g (inCord i) t).1)) (p.crossTime g h i)
  avoids {t} : i.gate.Emits → p.followsTo g (inCord i) t →
    (p.along g (inCord i) t).1 ≠ (h.phase t (src t)).1

lemma InputPath.crossing {p g h src R i} (hi : InputPath p g h src R i) :
    p.OnSheet g h (inCord i) (p.crossTime g h i) :=
  hi.onSheet.mpr rfl

/-- Distinctness properties, including uniqueness even for echo copies. -/
structure CordPath (p : Program) (c : Circuit) (P : ℝ) (g : Met) (h : Sheet)
    (w : Cord) : Prop where
  unit : rad (p.ray w).2 = 1
  self : p.along g w (p.time w) = p.ray w
  lives : p.followsTo g w (p.time w)
  unique {t w'} {n : ℤ} (hw' : w' ∈ c.cords) (ht : p.followsTo g w t)
      (ht' : p.followsTo g w' (t + n * P))
      (he : p.along g w t = p.along g w' (t + n * P)) :
    w = w' ∧ n = 0
  defect {t} : p.followsTo g w t → h.defect t (p.along g w t) ≠ 0
  not_bridge {x t} : x ∈ c.nodes → p.followsTo g w t →
    p.along g w t ≠ pRay g 0 (p.bridge x) t

/-- Trajectory to a bridge. -/
structure SocketPath (p : Program) (g : Met) (h : Sheet) (R : ℝ) (x : Socket) :
    Prop where
  through {t} : signed x.side (p.time x.cord) ≤ signed x.side t →
    Through g (shell 0 R) (p.time x.cord) (p.ray x.cord) t
  gap {t} : signed x.side (p.time x.cord) ≤ signed x.side t →
    h.gap (tx t (p.along g x.cord t).1) ≤ 0
  write_only {t} : signed x.side (p.time x.cord) ≤ signed x.side t →
    h.gap (tx t (p.along g x.cord t).1) = 0 →
    t = p.time x.cord ∧ ∃ i, x = .arm (.into i) ∧ i.gate.kind = .write

end Program

class DAGAPI : Prop where
  /-- Forward ends have their whole ray (both directions) strictly inside the sheet. -/
  within {c P R g h B x t e} (d : DAG c P R g h B)
      (hx : x ∈ c.nodes) (he : EndsAt g .stable (B x) t e) :
      h.gap (tx t e.1) < 0
  whole {c P R g h B x t e} (d : DAG c P R g h B)
      (hx : x ∈ c.nodes) (he : EndsAt g .stable (B x) t e) :
      ∀ u, Through g (shell 0 R) t e u
  not_approaches {c P R g h B x t e} (d : DAG c P R g h B)
      (hx : x ∈ c.nodes) (he : EndsAt g .unstable (B x) t e) :
      ¬ h.Approaches g t e
  not_sheet {c P R g h B x t e s} (d : DAG c P R g h B)
      (hx : x ∈ c.nodes) (he : EndsAt g s (B x) t e) :
      h.defect t (normed e) ≠ 0
  /-- Outgoing sets: end at a bridge, or cross sheet transversally and exit at rim. -/
  escapes {c P R g h B x t e} (d : DAG c P R g h B)
      (hx : x ∈ c.nodes) (he : EndsAt g .unstable (B x) t e) (hr : rad e.1 ≤ R) :
      (∃ y ∈ c.nodes, EndsAt g .stable (B y) t e) ∨
      ∃ T ≥ t, Through g (shell 0 R) t e T ∧ rad (ray g t e T).1 = R ∧
        ∃ u < T, let f := fun v => h.gap (tx v (ray g t e v).1)
          Through g (shell 0 R) t e u ∧ f u = 0 ∧ 0 < deriv f u
  /-- Compatibility with absence-of-exterior-trapping tests for the past. -/
  only_exterior {c P R g h B} (d : DAG c P R g h B) :
      h.Only g (shell 0 R ∩ {z | 0 ≤ -(-1:ℝ) * h.gap z})

  /-- Locality (and radius reduction). -/
  restrict {c P R g h B g' R'} (d : DAG c P R g h B)
      (hr : R' ≤ R) (he : EqOn g' g (shell 0 R'))
      (hs : h.Setting g' P 0 R') (hg : ∃ ξ, h.Gentle g' (-1) ξ) :
      DAG c P R' g' h B
  rep {c P R g h B} (d : DAG c P R g h B) {m : ℕ} (hm : 0 < m) :
      DAG c (m * P) R g h B
  repMarks {c P R g h src sink p} (d : MarkedGeo c P R g h src sink p)
      {m : ℕ} (hm : 0 < m) :
      MarkedGeo c (m * P) R g h src sink p

  /- Working with marked rays -/
  red_all {c P R g h src sink p} (d : MarkedGeo c P R g h src sink p) (t : ℝ) :
      Lives g 0 p.source t ∧ pRay g 0 p.source t = h.phase t (src t)
  cord {c P R g h src sink p w} (d : MarkedGeo c P R g h src sink p) (hw : w ∈ c.cords) :
      p.CordPath c P g h w
  socket {c P R g h src sink p x} (d : MarkedGeo c P R g h src sink p) (hx : x ∈ c.sockets) :
      p.SocketPath g h R x
  behavior {c P R g h src sink p i} (d : MarkedGeo c P R g h src sink p) (hi : i ∈ c.terms) :
      p.InputPath g h src R i

namespace DAG
export DAGAPI (within whole not_approaches not_sheet escapes only_exterior restrict rep)
end DAG

namespace MarkedGeo
export DAGAPI (repMarks red_all cord socket behavior)
end MarkedGeo

/-! ## Chains of seam states -/

def seamSet (R : ℝ) : Set Bichar.Phase :=
  {e | rad e.1 ≤ R ∧ rad e.2 = 1}

/-- A ray sampled at seams indexed by `I`. Use with a periodic metric.
We ask pairwise compatibility, giving easy restriction; when `I` is an interval
this follows from compatibility of consecutive steps. -/
structure SeamChain (P R : ℝ) (g : Met) (I : Set ℤ) (v : ℤ → Bichar.Phase) : Prop where
  state {i} : i ∈ I → v i ∈ seamSet R
  go {i j : ℤ} : i ∈ I → j ∈ I → Through g (shell 0 R) 0 (v i) (((j : ℝ) - i) * P)
  arrive {i j : ℤ} : i ∈ I → j ∈ I → pRay g 0 (v i) (((j : ℝ) - i) * P) = v j

namespace SeamChain

variable {P R : ℝ} {g : Met} {I J : Set ℤ} {v : ℤ → Bichar.Phase} {i : ℤ}

lemma restrict (h : SeamChain P R g I v) (hs : J ⊆ I) :
    SeamChain P R g J v :=
  ⟨fun hi => h.state (hs hi),
   fun hi hj => h.go (hs hi) (hs hj),
   fun hi hj => h.arrive (hs hi) (hs hj)⟩

lemma through (h : SeamChain P R g I v) (hi : i ∈ I) (hj : i+1 ∈ I) :
    Through g (shell 0 R) 0 (v i) P := by
  simpa only [Int.cast_add, Int.cast_one, add_sub_cancel_left, one_mul] using h.go hi hj

lemma step (h : SeamChain P R g I v) (hi : i ∈ I) (hj : i+1 ∈ I) :
    pRay g 0 (v i) P = v (i+1) := by
  simpa only [Int.cast_add, Int.cast_one, add_sub_cancel_left, one_mul] using h.arrive hi hj

lemma reindex (h : SeamChain P R g I v) (k : ℤ) (hs : ∀ i ∈ J, k + i ∈ I) :
    SeamChain P R g J (fun i => v (k + i)) := by
  refine ⟨fun hi => h.state (hs _ hi), ?_, ?_⟩
  · intro i j hi hj
    simpa only [Int.cast_add, add_sub_add_left_eq_sub] using h.go (hs _ hi) (hs _ hj)
  · intro i j hi hj
    simpa only [Int.cast_add, add_sub_add_left_eq_sub] using h.arrive (hs _ hi) (hs _ hj)

end SeamChain

class SeamAPI : Prop where
  isCompact_seamSet (R : ℝ) : IsCompact (seamSet R)
  of_step {P R : ℝ} {g : Met} {I : Set ℤ} {v : ℤ → Bichar.Phase}
      (per : Function.Periodic g (tx P 0)) (setup : Setup g 0 R)
      (hI : I.OrdConnected)
      (state : ∀ i ∈ I, v i ∈ seamSet R)
      (step : ∀ i ∈ I, i+1 ∈ I →
        Through g (shell 0 R) 0 (v i) P ∧ pRay g 0 (v i) P = v (i+1)) :
      SeamChain P R g I v
  of_ray {P R : ℝ} {g : Met} {I : Set ℤ} {t : ℝ} {e : Bichar.Phase}
      (per : Function.Periodic g (tx P 0))
      (through : ∀ i ∈ I, Through g (shell 0 R) t e (i * P)) :
      SeamChain P R g I (fun i => pRay g t e (i * P))
  endsAt_iff {P R g I v b i} (h : SeamChain P R g I v) (hi : i ∈ I)
      {s : End} (hall : I ∈ s.towards) (hb : ClosedRay P g b) :
      EndsAt g s b 0 (v i) ↔ Tendsto v s.towards (𝓝 b)
  peeled_iff {P R g I v b i} (h : SeamChain P R g I v) (hi : i ∈ I)
      {s : End} (hall : I ∈ s.towards) (hb : ClosedRay P g b) :
      Peeled g s b 0 (v i) ↔ Tendsto v s.towards (𝓝 b) ∧
        ¬ Tendsto (fun j : ℤ => (j : ℝ) * dist (v j) b) s.towards (𝓝 0)

export SeamAPI (isCompact_seamSet)

namespace SeamChain
export SeamAPI (of_step of_ray endsAt_iff peeled_iff)
end SeamChain

/-! ## The block lemma -/

/-- Wall coordinate in Hb5.2. -/
def wallCoord (A : ℝ) (u : BP) : ℝ :=
  u.1.1 + A * (‖u.2‖^2 - ‖u.1.2‖^2)

/-- Wall inequality (coefficient on final term taken to be one). -/
def Chart.Wall (c : Chart) (A δ : ℝ) : Prop :=
  ∀ u : BP, ‖u‖ ≤ δ →
    wallCoord A u + c.d - 2 * wallCoord A u ^ 2 + (‖u.1.2‖^2 + ‖u.2‖^2) ≤
      wallCoord A (c.step u)

namespace Cell

/-- Narrow box (use for small positive `r`). Allows any scaling of momentum. -/
structure Box (C : Cell) (r : ℝ) (e : Bichar.Phase) : Prop where
  inside : C.inside e
  a : |(C.coords e).1.1| ≤ r
  p : ‖(C.coords e).1.2‖ ≤ r^2
  q : ‖(C.coords e).2‖ ≤ r^2

structure StrictBox (C : Cell) (r : ℝ) (e : Bichar.Phase) : Prop where
  inside : C.inside e
  a : |(C.coords e).1.1| < r
  p : ‖(C.coords e).1.2‖ < r^2
  q : ‖(C.coords e).2‖ < r^2

lemma StrictBox.box {C r e} (h : StrictBox C r e) : C.Box r e :=
  ⟨h.inside, h.a.le, h.p.le, h.q.le⟩

end Cell

/-- Block at the lifted sheet, on seam states. Strict backward entry
and isolation in future. It may be chosen ambient compact with base
strictly inside the rim; we do not need those additional properties
here. -/
structure RedBlock (c : Circuit) (P R : ℝ) (g : Met) (h : Sheet)
    (B : Node → Bichar.Phase) (Z : Set Bichar.Phase) : Prop where
  closed : IsClosed Z
  surrounds (x) : h.phase 0 x ∈ interior Z
  avoids {x} : x ∈ c.nodes → B x ∉ Z
  entry {e} : e ∈ seamSet R → Through g (shell 0 R) 0 e P →
    pRay g 0 e P ∈ Z → e ∈ interior Z
  isolates {v} : SeamChain P R g (Ici 0) v → (∀ i ≥ 0, v i ∈ Z) → h.defect 0 (v 0) = 0

/-- Behavior of an exact segment from box `x` to box `y` (indices may coincide).
Thus in particular any transition, meaning at least one intermediate
step and no intermediate point in the box interiors, uses an edge `x→y`,
with these signs on longitudinal endpoints. This implication allows
boundary choices; it is useful with compactness on bounded strings. -/
structure SpanLaw (c : Circuit) (C : Node → Cell) (r : ℝ) (x y : Node)
    (i j : ℤ) (v : ℤ → Bichar.Phase) : Prop where
  short : j ≤ i+1 → x = y
  stays : x = y → ∀ k ∈ Ioo i j, (C x).StrictBox r (v k)
  edge : x ≠ y → Adjacent c x y
  only {z k} : z ∈ c.nodes → k ∈ Icc i j → (C z).Box r (v k) → x = z ∨ y = z
  leaves : i+1 < j → ¬ (C x).StrictBox r (v (i+1)) → ((C x).coords (v i)).1.1 < -(r/2)
  enters : i+1 < j → ¬ (C y).StrictBox r (v (j-1)) → r/2 < ((C y).coords (v j)).1.1

def BoxRule (c : Circuit) (P R : ℝ) (g : Met) (C : Node → Cell) (r : ℝ) : Prop :=
  ∀ ⦃x y i j v⦄, x ∈ c.nodes → y ∈ c.nodes → i ≤ j →
    SeamChain P R g (Icc i j) v →
    (C x).Box r (v i) → (C y).Box r (v j) →
    SpanLaw c C r x y i j v

class BlockAPI : Prop where
  /- Basic box geometry -/
  open_strictBox {C P g} (h : Cell.Valid C P g) (r : ℝ) :
      IsOpen {e | C.StrictBox r e}
  center_strictBox {C P g} (h : Cell.Valid C P g) {r : ℝ} (hr : 0 < r) :
      C.StrictBox r (C.dir 0)
  compact_box {C P g} (h : Cell.Valid C P g) {r : ℝ}
      (hr : r < 1) (hr' : r < C.win.r) :
      IsCompact {e | rad e.2 = 1 ∧ C.Box r e}
  box_shrinks {C P g} (h : Cell.Valid C P g)
      {U : Set Bichar.Phase} (hu : U ∈ 𝓝 (C.dir 0)) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ e : Bichar.Phase, rad e.2 = 1 → C.Box r e → e ∈ U

  /-- Wall works locally, also for nearby charts (no root assumption). -/
  wall {w G c} (h : Valid w G c) :
      ∀ᶠ A in (atTop : Filter ℝ),
        (∃ δ > 0, c.Wall A δ) ∧
        ∀ {ι : Type} {l : Filter ι} {d : ι → Chart},
          (∀ᶠ i in l, ∃ F, Valid w F (d i)) →
          TendsCAt 2 l (fun i => (d i).step) c.step 0 →
          ∃ δ > 0, ∀ᶠ i in l, (d i).Wall A δ
  /-- Thus, for fixed wall coefficient, longitudinal signs in `SpanLaw`
  imply wall signs with room. -/
  wall_error (A : ℝ) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ C : Cell, ∀ e, C.Box r e →
        |wallCoord A (C.coords e) - (C.coords e).1.1| ≤ r/6

  /- Dynamics -/
  red_block {c P R g h B} (d : DAG c P R g h B) {U : Set Bichar.Phase}
      (hu : ∀ x, U ∈ 𝓝 (h.phase 0 x)) :
      ∃ Z ⊆ U, RedBlock c P R g h B Z ∧ IsCompact Z ∧ ∀ e ∈ Z, rad e.1 < R
  /-- Bounded time outside the blocks. Apply e.g. to union of red interior
  and strict boxes. -/
  outside {c P R g h B} (d : DAG c P R g h B) {U : Set Bichar.Phase}
      (hu : ∀ x, U ∈ 𝓝 (h.phase 0 x)) (hb : ∀ x ∈ c.nodes, U ∈ 𝓝 (B x)) :
      ∃ N : ℤ, ∀ i j v, SeamChain P R g (Icc i j) v →
        (∀ k ∈ Icc i j, v k ∉ U) → j - i ≤ N
  box_rule {c P R g h B} (d : DAG c P R g h B) {C : Node → Cell}
      (hc : ∀ x ∈ c.nodes, (C x).About P g (B x)) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), BoxRule c P R g C r

export BlockAPI (wall_error)

namespace Cell.Valid
export BlockAPI (open_strictBox center_strictBox compact_box box_shrinks)
end Cell.Valid

namespace Valid
export BlockAPI (wall)
end Valid

namespace DAG
export BlockAPI (red_block outside box_rule)
end DAG

/-! ## A local criterion for persistence (Hb5.3, Nm1)

Here `g'` is a perturbation, with bridge seam marker `b'` converging
to `b`. For a sufficiently small fixed neighborhood of `b` we ask for:

* uniqueness of a full stay;
* convergence of an infinite tail, which must moreover be peeled if
  its start converges to a point with peeled end;
* exclusion of a long stay with endpoint limits peeling on the
  respective inward sides.

Seam indices of all these tests can be normalized by translation.
The criterion allows large focusing derivatives near a hinge.
-/

open Ultra

def End.tail (s : End) (i : ℤ) : Set ℤ := {j | s.later i j}

/-- A stay: seam chain remaining in a fixed ball. -/
structure Confined (P R : ℝ) (g : Met) (b : Bichar.Phase) (δ : ℝ)
    (I : Set ℤ) (v : ℤ → Bichar.Phase) : Prop extends SeamChain P R g I v where
  stays {i} : i ∈ I → dist (v i) b < δ

structure LocalTest (P R : ℝ) (g : Met) (b : Bichar.Phase)
    (g' : Hy Met) (b' : Hy Bichar.Phase) (δ : ℝ) : Prop where
  full {v : Hy (ℤ → Bichar.Phase)} :
    Ev (Confined P R g' b δ univ v) → Ev (∀ i, v i = b')
  half (s : End) {i : Hy ℤ} {v : Hy (ℤ → Bichar.Phase)} :
    Ev (Confined P R g' b δ (s.tail i) v) →
    Ev (EndsAt g' s b' 0 (v i)) ∧
      ∀ e, Near (𝓝 e) (v i) → Peeled g s b 0 e → Ev (Peeled g' s b' 0 (v i))
  opposed {i j : Hy ℤ} {v : Hy (ℤ → Bichar.Phase)} {e f : Bichar.Phase} :
    Near (atTop : Filter ℤ) (j - i) →
    Ev (Confined P R g' b δ (Icc i j) v) →
    Near (𝓝 e) (v i) → Near (𝓝 f) (v j) →
    Peeled g .stable b 0 e → Peeled g .unstable b 0 f → False

def LocalBridge (P R : ℝ) (g : Met) (b : Bichar.Phase)
    (g' : Hy Met) (b' : Hy Bichar.Phase) : Prop :=
  ∃ δ > 0, LocalTest P R g b g' b' δ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb
