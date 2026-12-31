module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Radial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchTarget
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Reference middle, and stages of exterior propagation

Common middle-to-far geometry for flat ends; in particular, the future
construction from the rounded fold. Compare Iq2.1 and Am1; Ge4 and CLK
W1.

Here are:
* `Base.Ok`: reference temporal product geometry from bottom to gate,
  including matching with reference Far coordinates there; apart
  from infinity conditions.
* `Runs` and `LabelsFor`: stages of propagation in a perturbing sequence.
* Assembly contracts for the future propagation:
  `Deck`, `DeckOK` (choice of reference);
  `Mids`, `MidsOK` (evolved metric);
  `Labels`, `LabelsOK` (gate marking, which can also depend on an optical
    construction with this metric);
  `Fars`, `BridgesOK` (metric in far coordinates and its matching).
  Additional contracts for the ends, initial data and Far results come
  separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise

lemma compact_tx {u : Set ℝ} {S : Set (V 3)} (hu : IsCompact u) (hS : IsCompact S) :
    IsCompact {p : V 4 | p 0 ∈ u ∧ sp p ∈ S} := by
  convert (hu.prod hS).image (continuous_fst.tx continuous_snd) using 1
  ext p
  constructor
  · exact fun hp => ⟨(p 0, sp p), hp, tx_sp p⟩
  rintro ⟨⟨t, z⟩, hz, rfl⟩
  simpa using hz

/-! ## Spatial markings -/

/-- Negative log-radius. -/
def L (z : V 3) : ℝ := -Real.log (rad z)

/-- Far-coordinate exterior (spatial coordinates only). -/
def outside (q : ℝ) : Set (V 3) := {ζ | ζ ≠ 0 ∧ L ζ < q}

lemma t_eq_L (p : V 4) : Far.t p = L (sp p) := rfl

lemma L_cd {k : ℕ∞ω} {z : V 3} (hz : z ≠ 0) : ContDiffAt ℝ k L z :=
  ((contDiffAt_rad hz).log (rad_pos_iff.mpr hz).ne').neg

lemma outside_open (q : ℝ) : IsOpen (outside q) :=
  isOpen_iff_mem_nhds.mpr fun _ h => inter_mem (compl_singleton_mem_nhds h.1)
    ((L_cd (k := 0) h.1).continuousAt (gt_mem_nhds h.2))

/-- Nondegenerate coordinate marking of exterior slices. -/
structure Mark (k : ℕ) (f : V 3 → V 3) (s t : Set (V 3)) : Prop where
  bij : BijOn f s t
  cd {z} : z ∈ s → ContDiffAt ℝ k f z
  jac {z} : z ∈ s → (jacmat f z).det ≠ 0

lemma Mark.of_le {k j : ℕ} {f : V 3 → V 3} {s t : Set (V 3)} (h : Mark k f s t)
    (hj : j ≤ k) : Mark j f s t :=
  ⟨h.bij, fun hz => (h.cd hz).of_le (by exact_mod_cast hj), h.jac⟩

/-! ## Metric conditions -/

structure VacAt (k : ℕ) (g : V 4 → Mat 4 4) (p : V 4) : Prop where
  cd : ContDiffAt ℝ k g p
  sliced : Sliced (g p)
  ricci : Coord.ricci g p = 0

/-- Strict lateral exit. -/
def ExitAt (A : V 3 → ℝ) (m : Mat 4 4) (p : V 4) : Prop :=
  ∀ v, (Cone.ofSlice m).causal v → v ≠ 0 → 0 < fderiv ℝ A (sp p) (sp v)

def SpeedAt (M : ℝ) (m : Mat 4 4) (p : V 4) : Prop :=
  ∀ v, (Cone.ofSlice m).causal v → v ≠ 0 → |fderiv ℝ L (sp p) (sp v)| < M * v 0

/-- Germ at the seam, middle to far coordinates. The matched metrics here
are physical. -/
structure BridgeAt (k : ℕ) (b G : ℝ) (Z : V 3 → V 3) (g g' : V 4 → Mat 4 4)
    (F : V 4 → V 4) (z : V 3) : Prop where
  cd : ContDiffAt ℝ k F (tx b z)
  jac : (jacmat F (tx b z)).det ≠ 0
  sign : jacmat F (tx b z) 0 0 < 0
  gate : ∀ᶠ x in 𝓝 z, F (tx b x) = tx G (Z x)
  metric : g =ᶠ[𝓝 (tx b z)] Coord.pullback F g'

/-! ## The reference -/

/-- Middle data of the reference construction. Middle coordinates
`p = (λ,z)`; far coordinates `(Y,ζ)`, see `Far`. -/
structure Base where
  /-- Radially decreasing label. -/
  A : V 3 → ℝ
  lo : ℝ
  /-- Outer strip label at which we still want coverage. -/
  last : ℝ
  /-- Works up to (not necessarily including) this label. -/
  hi : ℝ
  /-- Far Y-coordinate of gate. -/
  G : ℝ
  /-- Spatial transition z to ζ on gate. -/
  Z : V 3 → V 3
  /-- Middle metric. -/
  gm : V 4 → Mat 4 4
  /-- Far conformal metric. -/
  h : V 4 → Mat 4 4

namespace Base
variable (B : Base)

def mid : ℝ := (B.last + B.hi) / 2

def low : ℝ := (B.last + B.mid) / 2

def region (q : ℝ) : Set (V 3) := {z | B.A z < q}

/-- The temporal product of interest. -/
def box (b q : ℝ) : Set (V 4) :=
  {p | p 0 ∈ Icc 0 b ∧ B.A (sp p) < q}

/-- Product with extra collar. -/
def slab (b q ε : ℝ) : Set (V 4) :=
  {p | p 0 ∈ Ioo (-ε) (b + ε) ∧ B.A (sp p) < q}

/-- Geometry of a reference product with bottom at `λ = 0` and gate
at `λ = b`, the latter corresponding to `Y = G`. -/
structure Ok (b : ℝ) (k : ℕ) : Prop where
  time : 0 ≤ b
  pos : 0 < B.G
  lo_le : B.lo ≤ B.last
  gap : B.last < B.hi
  radial : Radial k B.A B.hi
  vac {p} : p ∈ B.box b B.hi → ∀ᶠ x in 𝓝 p, VacAt k B.gm x
  exit {p} : 0 < b → p ∈ B.box b B.hi → B.last ≤ B.A (sp p) → ExitAt B.A (B.gm p) p
  mark : Mark k B.Z (B.region B.hi) (outside B.hi)
  match_side {z} : B.A z < B.hi → B.A z = L (B.Z z) ∨ (B.A z < B.lo ∧ L (B.Z z) < B.lo)
  dn {ζ} : ζ ∈ outside B.hi → ∀ᶠ p in 𝓝 (tx B.G ζ), Far.DN (B.h p) p
  bridge {z} : B.A z < B.hi → ∃ F, BridgeAt k b B.G B.Z B.gm (Far.phys B.h) F z

variable {B} {b : ℝ} {k : ℕ}

lemma region_mono {s t : ℝ} (hst : s ≤ t) : B.region s ⊆ B.region t :=
  fun _ hx => lt_of_lt_of_le hx hst

lemma box_subset {q ε : ℝ} (hε : 0 < ε) : B.box b q ⊆ B.slab b q ε :=
  fun _ hx => ⟨⟨(neg_neg_of_pos hε).trans_le hx.1.1,
    hx.1.2.trans_lt (lt_add_of_pos_right _ hε)⟩, hx.2⟩

namespace Ok
variable (h : B.Ok b k)
include h

lemma last_mid : B.last < B.mid := left_lt_add_div_two.mpr h.gap
lemma mid_hi : B.mid < B.hi := add_div_two_lt_right.mpr h.gap
lemma last_low : B.last < B.low := left_lt_add_div_two.mpr h.last_mid
lemma low_mid : B.low < B.mid := add_div_two_lt_right.mpr h.last_mid

lemma region_open (q : ℝ) : IsOpen (B.region q) := isOpen_lt h.radial.cont continuous_const

lemma slab_open (q ε : ℝ) : IsOpen (B.slab b q ε) :=
  (isOpen_Ioo.preimage (continuous_apply _)).inter ((h.region_open q).preimage continuous_sp)

lemma lt_iff {z : V 3} (hz : B.A z < B.hi) {q : ℝ} (hq : B.lo ≤ q) :
    B.A z < q ↔ L (B.Z z) < q := by
  rcases h.match_side hz with e | e
  · rw [e]
  exact iff_of_true (e.1.trans_le hq) (e.2.trans_le hq)

lemma le_iff {z : V 3} (hz : B.A z < B.hi) {q : ℝ} (hq : B.lo ≤ q) :
    B.A z ≤ q ↔ L (B.Z z) ≤ q := by
  rcases h.match_side hz with e | e
  · rw [e]
  exact iff_of_true (e.1.le.trans hq) (e.2.le.trans hq)

lemma mark_at {q : ℝ} (hq : B.lo ≤ q) (hq' : q ≤ B.hi) :
    Mark k B.Z (B.region q) (outside q) := by
  have s : B.region q ⊆ B.region B.hi := region_mono hq'
  refine ⟨⟨?_, h.mark.bij.injOn.mono s, ?_⟩, fun hz => h.mark.cd (s hz),
    fun hz => h.mark.jac (s hz)⟩
  · intro z hz
    exact ⟨(h.mark.bij.mapsTo (s hz)).1, (h.lt_iff (s hz) hq).mp hz⟩
  intro ζ hz
  have hz' : ζ ∈ outside B.hi := ⟨hz.1, hz.2.trans_le hq'⟩
  obtain ⟨z, hz0, rfl⟩ := h.mark.bij.surjOn hz'
  exact ⟨z, (h.lt_iff hz0 hq).mpr hz.2, rfl⟩

lemma mark_mid : Mark k B.Z (B.region B.mid) (outside B.mid) :=
  h.mark_at (h.lo_le.trans h.last_mid.le) h.mid_hi.le

-- companion compactness lemma to the speed estimate

lemma compact (u v s : ℝ) :
    IsCompact {p : V 4 | p 0 ∈ Icc u v ∧ B.A (sp p) ≤ B.hi ∧ s ≤ L (sp p)} := by
  apply compact_tx (S := {z | B.A z ≤ B.hi ∧ s ≤ L z}) isCompact_Icc
  convert (isCompact_rad_le (n := 3) (Real.exp (-s))).inter_left
    (isClosed_le h.radial.cont (continuous_const (y := B.hi))) using 1
  ext z
  change _ ∧ s ≤ -_ ↔ _ ∧ _
  refine and_congr_right fun hz => ?_
  exact le_neg.trans (Real.log_le_iff_le_exp (rad_pos_iff.mpr (h.radial.ne_zero hz)))

end Ok
end Base

/-! ## Perturbation stages -/

/-- Middle solution with some uniform collar. -/
def Runs (B : Base) (b : ℝ) (k : ℕ) (gm : ℕ → V 4 → Mat 4 4) : Prop :=
  ∃ ε M : ℝ, 0 < ε ∧ 0 < M ∧
    TendsCOn k atTop gm B.gm (B.slab b B.mid ε) ∧
    ∀ᶠ n in atTop, ∀ p ∈ B.slab b B.mid ε,
      VacAt k (gm n) p ∧ SpeedAt M (gm n p) p ∧
      (0 < b → B.last ≤ B.A (sp p) → ExitAt B.A (gm n p) p)

/-- Choice of perturbed markings. They can depend on the solution, in
particular to line up with an optical strip. -/
structure LabelsFor (B : Base) (k : ℕ) (Z : ℕ → V 3 → V 3) : Prop where
  mark : ∀ᶠ n in atTop, Mark k (Z n) (B.region B.mid) (outside B.mid)
  tends : TendsCOn k atTop Z B.Z (B.region B.mid)
  tail : ∃ r : ℝ, ∀ᶠ n in atTop, ∀ z : V 3, r < rad z → Z n z = B.Z z

lemma Base.Ok.fixed {B : Base} {b : ℝ} {k j : ℕ} (h : B.Ok b k) (hj : j ≤ k) :
    LabelsFor B j (fun _ => B.Z) :=
  let m := h.mark_mid.of_le hj
  ⟨.of_forall (fun _ => m), fun _ hz => (m.cd hz).tendsCAt,
    0, .of_forall (fun _ _ _ => rfl)⟩

/-- Bridge between physical metrics along the gate above a specified Far
region, in the perturbed coordinates. -/
def Joins (B : Base) (b : ℝ) (k : ℕ) (q : ℝ) (gm : V 4 → Mat 4 4) (Z : V 3 → V 3)
    (bridge : OpenPartialHomeomorph (V 4) (V 4)) (g' : V 4 → Mat 4 4) : Prop :=
  ∀ z, B.A z < B.mid → L (Z z) < q →
    tx b z ∈ bridge.source ∧ BridgeAt k b B.G Z gm g' bridge z

/-! ## Future construction -/

/-- Fixed reference (independent of launch index). -/
class Deck where
  ref : Base

class DeckOK [Target] [Deck] : Prop where
  geom : Deck.ref.Ok 1 (Target.r + 5000)

/-- Solutions in the middle region; also chooses unit of length `c`
for the far region, to allow varying mass in the strong comparison. -/
class Mids where
  gm : ℕ → V 4 → Mat 4 4
  c : ℕ → ℝ

class MidsOK [Run] [Deck] [Mids] : Prop where
  runs : Runs Deck.ref 1 (Run.r + 4000) Mids.gm
  unit : Tendsto Mids.c atTop (𝓝 1)

class Labels where
  Z : ℕ → V 3 → V 3

class LabelsOK [Run] [Deck] [Labels] : Prop where
  valid : LabelsFor Deck.ref (Run.r + 3000) Labels.Z

/-- Far piece including matching. -/
class Fars where
  bridge : ℕ → OpenPartialHomeomorph (V 4) (V 4)
  h : ℕ → V 4 → Mat 4 4

class BridgesOK [Run] [Deck] [Mids] [Labels] [Fars] : Prop where
  joins : ∀ᶠ n in atTop,
    Joins Deck.ref 1 (Run.r + 1000) Deck.ref.low (Mids.gm n) (Labels.Z n)
      (Fars.bridge n) (Mids.c n ^ 2 • Far.phys (Fars.h n))

/-- In the creased case the markings stay fixed. -/
@[instance_reducible]
def fixedLabels [Deck] : Labels := ⟨fun _ => Deck.ref.Z⟩

open scoped Assembly.Target in
theorem fixedLabelsOK [Run] [Deck] [DeckOK] : @LabelsOK _ _ fixedLabels :=
  letI := fixedLabels
  ⟨DeckOK.geom.fixed (Nat.add_le_add_left (by decide) _)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.C] attribute [instance] SmoothBranching.Middle.fixedLabels SmoothBranching.Middle.fixedLabelsOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle
