module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLoadBark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLoadTrellis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber.RunnerChamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerGalleryKit

/-!
# Loading at a junction: the armor invariant

The station precision-raising solve, and transmission to later
station computations, depend on which profiles can occur when a
new edit is echoed (ADS dann, dstations; cf. jbelt). We run at a
junction **on tape**, i.e., with an invariant strong enough to
correctly describe the modes, widths, support etc., but also closed
under echo, shifts and so on among the operations of a station
computation.

There are two values throughout: "old", before making the junction
edit, and "new". This has the important effect that we can work only
where the *changes* are supported, while handling pure old terms very
simply by inheritance. Width assertions for changes target the
wake part of their support.

* `Rind`: widths **after** a phase, and localization.
* `Plank`: atoms, or scalar assertions at one ink.
* `Armor`: hull up to a given ink budget; intrinsic to fields, in
  particular not tied to any one spectral realization.
* `Fort`: armor for wind data.

As throughout the Price calculations, width "cost" increases
for more rapid variation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc D

variable [Request] [Design] [Forecast] [Zoom]

namespace Params
variable (p : Params)

/-- Maximum budget for an armored operation. -/
abbrev armCap := p.m.v 241.40

/-- Tier. `k`: ink budget. `r`: support sleeve (raw).
`l`: beat cost (absolute). -/
structure Tier (k : ℕ) (r l : ℝ) : Prop where
  count : k ≤ p.armCap
  lower : 0.34 * p.w ≤ r
  upper : r ≤ 0.4 * p.w
  first : p.firstBand ≤ l
  last : l ≤ p.lastBand

/-- Tilt for across-glider variations in wake. -/
abbrev rindTilt := p.fy (1.4 / p.v 240)

/-- Time and sky cost after taking off the carrier. -/
abbrev rindTurn := p.fy (4 * p.b')

end Params

namespace Chamber
variable (c : Chamber) (s : Stage) {b : Book}

/-- Support of changes: halo on the quiet side and a sleeve cost
`r` (raw) on the active side. -/
def forest (r : ℝ) : Set K4 :=
  {X | (∀ ε : ℝ, 0 < ε →
       K.real (-0.3 - ε) * c.dial.Ldiam ≤ c.ann.level X) ∧
       Price (s.fy r) (max 0 (c.ann.level X) / c.ann.a)}

/-- Wake depths; quiet-side extent tied to lip unit. -/
def Wake (x : K) : Prop :=
  (∀ ε : ℝ, 0 < ε → K.real (-0.00095 - ε) * c.dial.a ≤ x) ∧
    Price (s.fy (0.322 * s.w)) x

/-- Stationary-radius coordinate, using final pitch `p`. -/
def wand (p : K) := (c.pJ - p) / s.α

/-- Penrose coordinates, from final chart coordinates. -/
def upChart (q : K4) : K4 := dil s.α⁻¹ (c.fold q)

/-- Which radial costs on final pitch to test. -/
structure Husk (Z : Set K) (p : K) (h : ℝ) : Prop where
  wand : s.Rad Z (c.wand s p) (h - s.peel)
  tilt : Low (h - s.rindTilt) (max (c.ann.x p) c.dial.a)

variable (v : Speed b)

/-- Carrier to strip over the final chart, with sky rotations. -/
def foil (m : Ink b.Wave) (a : Sky) (q : K4) : K :=
  let u := c.upChart s q
  let n := b.charge m.word
  s.scar (s.frame.lab n) (u 0) (u 1) (c.wand s (q 2)) (q 3) +
    n.1 * a 0 + n.2 * a 1 + v.phase s m.word (s.frame.t u + a 0)

/-- Stripped profile. -/
def bast (m : Ink b.Wave) (f : Sky × K4 → KC) (z : Sky × K4) : KC :=
  KC.phase (-c.foil s v m z.1 z.2) * f (z.1, c.ann.chart z.2)

/-- Width condition (on wake); exact localization when nonzero. -/
structure Rind (l : ℝ) (m : Ink b.Wave) (f : Sky × K4 → KC) : Prop where
  active {a q} : c.Wake s (c.ann.x (q 2)) → f (a, c.ann.chart q) ≠ 0 →
    b.Sector s m ∧ s.Energy (s.frame.lab (b.charge m.word)) (c.wand s (q 2))
  beats {q} : c.Wake s (c.ann.x (q 2)) →
    ∃ g, s.Faint l g ∧ ∀ a, c.bast s v m f (a, q) = g (a 0)
  hol (a) {q h} : c.Wake s (c.ann.x (q 2)) → c.Husk s (b.sites s) (q 2) h →
    Hol (c.bast s v m f)
      (disc s.rindTurn a ×ˢ box ![s.rindTurn, s.rindTurn, h, s.bandN] q)

/-- Inherited field, with spectator frozen. -/
def Legacy (k : ℕ) (f : Sky × K4 → KC) : Prop :=
  Hull (fun h : Strip Unit (Fin 3) =>
    ∃ j ≤ k, ∃ g, c.ledger (tick j) g ∧ h = fun _ z => g () (still z.1, z.2)) (fun _ => f)

/-- A single strip of the junction expansion, at a given ink.

False branch is the inherited (pre-edit) value. True branch is
what is being computed. The tests are on the *difference*. -/
structure Plank (k : ℕ) (r l : ℝ) (m : Ink b.Wave) (f : Strip Bool (Fin 3)) : Prop where
  good : Hull.Good f
  count : f ≠ 0 → m.card ≤ k
  base : c.Legacy k (f false)
  blank : m ≠ 0 → f false = 0
  rear (a X) : X ∉ c.forest s r → f true (a, X) = f false (a, X)
  fresh : c.Rind s v l m (f true - f false)

/-- Armor through a budget. -/
def Armor (k : ℕ) (r l : ℝ) (f : Strip Bool (Fin 3)) : Prop :=
  Hull (fun g => ∃ m, c.Plank s v k r l m g) f

/-- Armor on a pure change. -/
def Copper (k : ℕ) (r l : ℝ) (f : Sky × K4 → KC) : Prop :=
  c.Armor s v k r l (fun t => if t then f else 0)

/-- Armor on a (tensorial) change. -/
def Cargo (k : ℕ) (r l : ℝ) (g : MF) : Prop :=
  ∀ i j, c.Copper s v k r l (fun z => (z.1.turn.pull g) z.2 i j)

/-- Armor on a program edit. -/
def Sends (k : ℕ) (r l : ℝ) (f : c.full.Program) : Prop :=
  ∀ i, c.Copper s v k r l (fun z => f i (z.1.turn.pos z.2))

/-- Armor on changes of wind. -/
structure Fort (k : ℕ) (r l : ℝ) (w : Wind c.full) : Prop where
  metric : c.Cargo s v k r l (w.g 0 - c.lead.g 0)
  program : c.Sends s v k r l (w.f 0 - c.lead.f 0)

/-! ## Hard aperture

Hard edits can be commissioned with angular restriction. Their
presence in an overall solve will use just the resulting general armor.
-/

def Tassel (σ₀ σ : K) : Prop :=
  ∃ t, T.Glide.Turn t ∧ Price (s.fy s.w) (σ - σ₀ - t)

/-- The aperture condition needed. -/
def AllowsTassel (σ₀ : K) : Prop :=
  ∀ σ, Tassel s σ₀ σ → c.dial.Ap c.ann 500 (c.ann.a * σ)

/-- Hard ring with angular restriction. -/
def tussock (σ₀ : K) : Set K4 :=
  c.ann.chart '' {q | Price (-s.pitchR) (c.wand s (q 2)) ∧ Tassel s σ₀ (q 3)}

/-- Ticket on a hard edit. -/
def Sash (k : ℕ) (l : ℝ) (σ₀ : K) (f : Sky × K4 → KC) : Prop :=
  Hull
    (fun g : Strip Unit (Fin 3) =>
      (∃ m : Ink b.Wave, m.card ≤ k ∧ (b.charge m.word).2 ≠ 0 ∧ c.Rind s v l m (g ())) ∧
      (∀ a X, g () (a, X) ≠ 0 → X ∈ c.tussock s σ₀)) (fun _ => f)

/-- Its tape: allow everything higher, with no closure issue. -/
def sashTape (k : ℕ) (l : ℝ) (σ₀ : K) : Ledger :=
  fun d f => match d.size with
    | 0 => c.Legacy 0 (f ())
    | 1 => c.Sash s v k l σ₀ (f ())
    | _ => Hull.Good f

/-! ## Basic API -/

variable {c s v} {k k' : ℕ} {r r' l l' : ℝ}

theorem forest_mono (hr : r' ≤ r) : c.forest s r ⊆ c.forest s r' :=
  fun _ h => ⟨h.1, h.2.mono (mul_le_mul_of_nonneg_left hr s.weight_pos.le)⟩

theorem Rind.mono {m : Ink b.Wave} {f} (h : c.Rind s v l m f)
    (hl : l ≤ l') : c.Rind s v l' m f := by
  refine { h with beats := ?_ }
  intro q hq
  obtain ⟨g, hg, e⟩ := h.beats hq
  refine ⟨g, { hg with support := ?_ }, e⟩
  intro ω hω ne
  obtain ⟨u, hu, eq⟩ := hg.support ω hω ne
  exact ⟨u, ⟨hu.1, hu.2.mono (neg_le_neg hl)⟩, eq⟩

theorem Legacy.mono {f} (h : c.Legacy k f) (hk : k ≤ k') : c.Legacy k' f :=
  Hull.mono h fun _ ⟨j,hj,t⟩ => ⟨j,hj.trans hk,t⟩

section
variable {m : Ink b.Wave} {f g : Strip Bool (Fin 3)}

theorem Plank.mono (h : c.Plank s v k r l m f) (hk : k ≤ k') (hr : r' ≤ r) (hl : l ≤ l') :
    c.Plank s v k' r' l' m f :=
  { h with
    count hf := (h.count hf).trans hk
    base := h.base.mono hk
    rear a X e := h.rear a X (fun hX => e (forest_mono hr hX))
    fresh := h.fresh.mono hl }

theorem Plank.armor (h : c.Plank s v k r l m f) : c.Armor s v k r l f :=
  Hull.mem ⟨m, h⟩ h.good

namespace Armor

theorem stable [HullTheory] : Hull.Stable (c.Armor s v k r l) := Hull.stable

theorem mono (h : c.Armor s v k r l f) (hk : k ≤ k') (hr : r' ≤ r) (hl : l ≤ l') :
    c.Armor s v k' r' l' f :=
  Hull.mono h fun _ ⟨m,hm⟩ => ⟨m,hm.mono hk hr hl⟩

theorem zero : c.Armor s v k r l 0 := Hull.zero

theorem add (hf : c.Armor s v k r l f) (hg : c.Armor s v k r l g) :
    c.Armor s v k r l (f + g) :=
  Hull.add hf hg

theorem neg (hf : c.Armor s v k r l f) : c.Armor s v k r l (-f) :=
  Hull.neg hf

theorem sub (hf : c.Armor s v k r l f) (hg : c.Armor s v k r l g) :
    c.Armor s v k r l (f - g) :=
  Hull.sub hf hg

theorem rear [HullTheory] (hf : c.Armor s v k r l f)
    (a : Sky) {X} (hX : X ∉ c.forest s r) :
    f true (a,X) = f false (a,X) :=
  (Hull.elim hf (Hull.stable_eqAt true (a,X) false (a,X))
    (fun _ ⟨_,h⟩ _ => ⟨h.good, h.rear _ _ hX⟩)).2

end Armor
end

theorem Armor.copper [HullTheory] {f} (hf : c.Armor s v k r l f) :
    c.Copper s v k r l (f true - f false) := by
  let T (g : Strip Bool (Fin 3)) : Strip Bool (Fin 3) := g - fun _ => g false
  have n : Hull.IsNormal T :=
    Hull.isNormal_id.sub (Hull.normal_pull (fun _ => false) (fun _ => LiftsOn.id))
  have low (g) : T g false = 0 := sub_self _
  unfold Copper
  rw [show (fun t => if t then f true - f false else 0) = T f from
    funext (Bool.rec (low f).symm rfl)]
  refine Hull.mapElim hf Armor.stable n ?_
  rintro g ⟨m,hm⟩ hg
  apply Plank.armor (m := m)
  refine ⟨n.good hg, fun ne => hm.count (fun e => ne ?_), ?_, fun _ => low g, ?_, ?_⟩
  · rw [e]; exact sub_self (0 : Strip Bool (Fin 3))
  · rw [low]
    exact Hull.zero
  · intro a X hX
    rw [low]
    change g true _ - g false _ = 0
    rw [hm.rear _ _ hX, sub_self]
  · rw [low, sub_zero]
    exact hm.fresh

namespace Copper

variable {f g : Sky × K4 → KC}

theorem mono (h : c.Copper s v k r l f) (hk : k ≤ k') (hr : r' ≤ r) (hl : l ≤ l') :
    c.Copper s v k' r' l' f :=
  Armor.mono h hk hr hl

theorem zero : c.Copper s v k r l 0 := by
  unfold Copper
  simp only [ite_self]
  exact Armor.zero

theorem add (hf : c.Copper s v k r l f) (hg : c.Copper s v k r l g) :
    c.Copper s v k r l (f + g) := by
  unfold Copper at *
  convert hf.add hg using 1
  funext t
  cases t
  · exact (zero_add _).symm
  · rfl

theorem neg (hf : c.Copper s v k r l f) : c.Copper s v k r l (-f) := by
  unfold Copper at *
  convert hf.neg using 1
  funext t
  cases t
  · exact neg_zero.symm
  · rfl

theorem sub (hf : c.Copper s v k r l f) (hg : c.Copper s v k r l g) :
    c.Copper s v k r l (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem rear [HullTheory] (hf : c.Copper s v k r l f)
    (a : Sky) {X : K4} (hX : X ∉ c.forest s r) :
    f (a,X) = 0 :=
  Armor.rear hf a hX

end Copper

section

omit [Request] [Design] [Forecast]
variable (i : Rotate.Iso) (g h : MF)

theorem turn_zero_field : i.pull 0 = 0 := by
  funext X; simp [Rotate.Iso.pull, Rotate.Iso.unmat]

theorem turn_add_field : i.pull (g + h) = i.pull g + i.pull h := by
  funext X; simp [Rotate.Iso.pull, Rotate.Iso.unmat, add_mul, mul_add]

theorem turn_neg_field : i.pull (-g) = -i.pull g := by
  funext X; simp [Rotate.Iso.pull, Rotate.Iso.unmat]

theorem turn_sub_field : i.pull (g - h) = i.pull g - i.pull h := by
  rw [sub_eq_add_neg, turn_add_field, turn_neg_field, ← sub_eq_add_neg]

end

namespace Cargo

variable {f g : MF}

theorem mono (h : c.Cargo s v k r l f) (hk : k ≤ k') (hr : r' ≤ r) (hl : l ≤ l') :
    c.Cargo s v k' r' l' f :=
  fun i j => (h i j).mono hk hr hl

theorem zero : c.Cargo s v k r l 0 := by
  intro i j
  simp only [turn_zero_field]
  exact Copper.zero

theorem add (hf : c.Cargo s v k r l f) (hg : c.Cargo s v k r l g) :
    c.Cargo s v k r l (f + g) := by
  intro i j
  simp only [turn_add_field]
  exact (hf i j).add (hg i j)

theorem neg (hf : c.Cargo s v k r l f) : c.Cargo s v k r l (-f) := by
  intro i j
  simp only [turn_neg_field]
  exact (hf i j).neg

theorem sub (hf : c.Cargo s v k r l f) (hg : c.Cargo s v k r l g) :
    c.Cargo s v k r l (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem rear [HullTheory] (hf : c.Cargo s v k r l f) {X} (hX : X ∉ c.forest s r) :
    f X = 0 := by
  apply Matrix.ext; intro i j
  simpa using (hf i j).rear 0 hX

end Cargo

namespace Sends

variable {f g : c.full.Program}

theorem mono (h : c.Sends s v k r l f) (hk : k ≤ k') (hr : r' ≤ r) (hl : l ≤ l') :
    c.Sends s v k' r' l' f :=
  fun i => (h i).mono hk hr hl

theorem zero : c.Sends s v k r l 0 := fun _ => Copper.zero

theorem add (hf : c.Sends s v k r l f) (hg : c.Sends s v k r l g) :
    c.Sends s v k r l (f + g) := fun i => (hf i).add (hg i)

theorem neg (hf : c.Sends s v k r l f) : c.Sends s v k r l (-f) := fun i => (hf i).neg

theorem sub (hf : c.Sends s v k r l f) (hg : c.Sends s v k r l g) :
    c.Sends s v k r l (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem rear [HullTheory] (hf : c.Sends s v k r l f) (i) {X} (hX : X ∉ c.forest s r) :
    f i X = 0 := by simpa using (hf i).rear 0 hX

end Sends

namespace Fort
variable {w w' : Wind c.full}

theorem mono (h : c.Fort s v k r l w) (hk : k ≤ k') (hr : r' ≤ r) (hl : l ≤ l') :
    c.Fort s v k' r' l' w :=
  ⟨h.metric.mono hk hr hl, h.program.mono hk hr hl⟩

theorem lead : c.Fort s v k r l c.lead where
  metric := by rw [sub_self]; exact .zero
  program := by rw [sub_self]; exact .zero

theorem increment (h : c.Fort s v k r l w)
    (hg : c.Cargo s v k r l (w'.g 0 - w.g 0)) (hf : c.Sends s v k r l (w'.f 0 - w.f 0)) :
    c.Fort s v k r l w' where
  metric := by simpa only [sub_add_sub_cancel] using hg.add h.metric
  program := by simpa only [sub_add_sub_cancel] using hf.add h.program

end Fort

end Chamber

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
