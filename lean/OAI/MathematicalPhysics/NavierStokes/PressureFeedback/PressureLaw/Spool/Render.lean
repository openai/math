module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Coil
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Bobbin
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.FramesAndStationMoments

/-!
# Render with paths

Paper III §§N2–3. Core of the primitive rules in Loom.

We ultimately want to deliver a certain *force* from a spatial
input. We write a corresponding *stress* assembled from very simple
atoms (see Cut). Here we explain how to realize these stress atoms
on paths, through the reduction and spool mechanism.

Key result `Addressed.render`. A stress atom is a shape modulated
by a static scalar derived from the input (of interest: volume,
Newton potential gradient). The available path recipes for the
scalar and its horizontal derivatives suffice:

* outward paths for stress (Lead.print), via a moment identity
  through column-local operations;
* inward paths for thread (Lead.receive, Addressed.thread_piece),
  via the vanishing vertical symbol in Coil.

For the quadrature in Cut we need to work in parallel on internally
indexed families of such atoms; aggregate emissions are then to
realize an aggregate unreduced stress.

In order:

* emission algebra and indexed families
* emitting via paths (one recipe; then outward/inward emission)
* rendering unreduced atoms
* consequences towards primitive rules.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

namespace Spool.Loom
open scoped QuickWeave

variable [Scale] [Params] [Loom]

section

/-!
## Joining emissions additively

Concatenate racks for a fixed leg.
-/

variable {ι κ : Type} [Index ι] [Index κ] {σ : Leg}

private def fork : Node × (ι ⊕ κ) → (Node × ι) ⊕ (Node × κ)
  | (i, .inl j) => .inl (i, j)
  | (i, .inr k) => .inr (i, k)

omit [Loom] in
private theorem changes : Change (fork (ι := ι) (κ := κ)) := by
  have h := Change.id (ι := Node × (ι ⊕ κ))
  convert (select_side.pull h.snd).switch_ite
    ((h.fst.prod ((change_left (Index.decode 0)).comp h.snd)).inl)
    ((h.fst.prod ((change_right (Index.decode 0)).comp h.snd)).inr) using 1
  funext z; rcases z with ⟨_, _ | _⟩ <;> rfl

private theorem stitch {x : Rack ι} {y : Rack κ}
    (hx : x.OK σ.cap σ.guardTime) (hy : y.OK σ.cap σ.guardTime) :
    Rack.OK (fun z => Sum.elim x y (fork z)) σ.cap σ.guardTime where
  size := by
    rw [Index.size_sum]
    exact um_add hx.size hy.size
  tip := Select.pull (d := fun t => (Sum.elim x y t).tip) (.sum_cases hx.tip hy.tip) changes
  path := Strand.pull (w := fun t => (Sum.elim x y t).path)
    (p := fun _ => Scatter.hub) (q := fun t => (Sum.elim x y t).tip)
    (.sum hx.path hy.path) changes
  source := Bill.pull (f := fun t => (Sum.elim x y t).source)
    (.sum_cases hx.source hy.source) changes
  profile := Bill.pull (f := fun t => (Sum.elim x y t).profile)
    (.sum_cases hx.profile hy.profile) changes
  thread := Bill.pull (f := fun t => (Sum.elim x y t).thread)
    (.sum_cases hx.thread hy.thread) changes
  start := by rintro ⟨i, j | k⟩; exact hx.start (i, j); exact hy.start (i, k)
  support := by rintro ⟨i, j | k⟩; exact hx.support (i, j); exact hy.support (i, k)
  belt := by rintro ⟨i, j | k⟩; exact hx.belt (i, j); exact hy.belt (i, k)
  mode := by rintro ⟨i, j | k⟩; exact hx.mode (i, j); exact hy.mode (i, k)
  guard := by rintro ⟨i, j | k⟩; exact hx.guard (i, j); exact hy.guard (i, k)
  clock := by rintro ⟨i, j | k⟩; exact hx.clock (i, j); exact hy.clock (i, k)

/-- Family of operations, to be summed over κ. -/
abbrev Atoms (κ E : Type) := Node → Input → κ → FieldOn E

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]

/-- Internal dependence (at each event), allowing summation. -/
def Varying (σ : Leg) (A : Atoms κ E) : Prop :=
  ∀ i f, σ.Test f → ∀ p ∈ b.dom, Varies fun k => A i f k p

/-- Stress terms from a rack. -/
def stressAtoms (σ : Leg) (x : Rack κ) : Atoms κ AsymptoticMatrix3 :=
  fun i f k p => (x (i, k)).emit i f p.2 • (x (i, k)).command σ.anchor p

/-- Thread terms from a rack. -/
def threadAtoms (x : Rack κ) : Atoms κ Spindle :=
  fun i f k p => (x (i, k)).emit i f p.2 • (x (i, k)).thread p

section
variable [Projection]

theorem stress_varying {x : Rack κ} (h : x.OK σ.cap σ.guardTime) :
    Varying σ (stressAtoms σ x) := by
  intro i f hf p hp
  exact (((h.emitStore (.const hf.reg)).varies hp.2).smul
    ((h.commandStore (anchor_mem σ)).varies hp)).pull ((Change.const i).prod Change.id)

theorem thread_varying {x : Rack κ} (h : x.OK σ.cap σ.guardTime) :
    Varying σ (threadAtoms x) := by
  intro i f hf p hp
  exact (((h.emitStore (.const hf.reg)).varies hp.2).smul
    (h.thread.store.varies hp)).pull ((Change.const i).prod Change.id)

omit [Projection] in
theorem Local.add {J K} (hx : Local σ J) (hy : Local σ K) : Local σ (J + K) where
  bill := (hx.bill.add hy.bill).mono (max_le le_rfl le_rfl)
  support i := (hx.support i).add (hy.support i)
  clock i p hp hn := by
    by_cases e : J i p = 0
    · exact hy.clock i p hp (by simpa [e] using hn)
    exact hx.clock i p hp e
  silent h := by rw [hx.silent h, hy.silent h, add_zero]

theorem Emits.add {W V Z U} (h : Emits σ W Z) (h' : Emits σ V U) : Emits σ (W + V) (Z + U) := by
  obtain ⟨ι, _, x, hx, J, hJ, e⟩ := h
  obtain ⟨κ, _, y, hy, K, hK, d⟩ := h'
  have h := stitch hx hy
  refine ⟨_, _, _, h, _, hJ.add hK, fun i f hf => ⟨fun p hp => ?_, fun p hp => ?_⟩⟩
  · change _ = W i f p + V i f p
    rw [← (e i f hf).1 hp, ← (d i f hf).1 hp]
    exact total_sum (stress_varying h i f hf p hp)
  · have a : weave ((J + K) i p) (f p.2) = weave (J i p) (f p.2) + weave (K i p) (f p.2) :=
      funext fun _ => Matrix.add_mulVec ..
    change _ = Z i f p + U i f p
    rw [← (e i f hf).2 hp, ← (d i f hf).2 hp]
    dsimp only
    rw [a, add_add_add_comm (x.thread i f p)]
    exact congrArg (· + _) (total_sum (thread_varying h i f hf p hp))

end

/-- Aggregate, summing over κ. -/
def roll (A : Atoms κ E) : Map E :=
  fun i f p => total fun k => A i f k p

/-- Agreement termwise. -/
def Same {E : Type} (σ : Leg) (A B : Atoms κ E) : Prop :=
  ∀ i f, σ.Test f → ∀ k, ∀ p ∈ b.dom, A i f k p = B i f k p

omit [NormedAddCommGroup E] in
theorem Same.varying {A B : Atoms κ E} (e : Same σ A B) (h : Varying σ B) :
    Varying σ A :=
  fun i f hf p hp => (funext (fun k => e i f hf k p hp)).symm ▸ h i f hf p hp

theorem Same.roll {A B : Atoms κ E} (e : Same σ A B) (i f) (hf : σ.Test f) :
    EqOn (roll A i f) (roll B i f) b.dom :=
  fun p hp => congrArg _ (funext (fun k => e i f hf k p hp))

/-- We can emit an aggregate, with its terms varying internally.
These certificates combine by pointwise addition. Thus, though we
often emit a standard sum of indexed aggregates, we can manipulate
the standard sum pointwise at each index. -/
structure Forms (σ : Leg) (W : Atoms κ AsymptoticMatrix3) (Z : Atoms κ Spindle) : Prop where
  stress : Varying σ W
  thread : Varying σ Z
  emits : Emits σ (roll W) (roll Z)

theorem Local.zero : Local σ 0 where
  bill := Bill.zero.mono ((zero_le_one.trans (one_le_cost _)))
  support _ := .zero
  clock _ _ _ hn := (hn rfl).elim
  silent _ := rfl

namespace Forms

variable {W V : Atoms κ AsymptoticMatrix3} {Z U : Atoms κ Spindle}

theorem congr (h : Forms σ W Z) (e : Same σ V W) (d : Same σ U Z) :
    Forms σ V U :=
  ⟨e.varying h.stress, d.varying h.thread, h.emits.congr e.roll d.roll⟩

section
variable [Projection]

theorem add (h : Forms σ W Z) (h' : Forms σ V U) :
    Forms σ (W + V) (Z + U) :=
  ⟨fun i f hf p hp => (h.stress i f hf p hp).add (h'.stress i f hf p hp),
    fun i f hf p hp => (h.thread i f hf p hp).add (h'.thread i f hf p hp),
    (h.emits.add h'.emits).congr
      (fun i f hf p hp => total_add (h.stress i f hf p hp) (h'.stress i f hf p hp))
      (fun i f hf p hp => total_add (h.thread i f hf p hp) (h'.thread i f hf p hp))⟩

theorem both (h : Forms σ W 0) (h' : Forms σ 0 Z) : Forms σ W Z := by
  simpa using h.add h'

theorem ofRack {x : Rack κ} (h : x.OK σ.cap σ.guardTime) :
    Forms σ (stressAtoms σ x) (threadAtoms x) :=
  ⟨stress_varying h, thread_varying h,
    κ, inferInstance, x, h, 0, .zero, fun _ _ _ =>
      ⟨fun _ _ => rfl, fun _ _ => funext fun _ => by simp [weave]; rfl⟩⟩

end
end Forms

end

section

/-!
## Elementary shuttles with one static recipe

All usage on an inner index κ starts from a mask and index-size
certificate (`Lead`). The singleton recipe is a priced way,
whose static metadata (stations etc.) are uniform across κ.
-/

open Scatter

section

variable {ι : Type} [Index ι] {p q : Terminal} {w : Way (Family ι)}

private theorem cap_zero : Scatter.cap v (fun _ : ι => 0) :=
  ⟨Bill.zero.mono (zero_le_one.trans (one_le_cost _)), fun _ => .zero⟩

private theorem fees (h : w.OK (Scatter.cap v) p q) (k : ℕ) :
    Thread (Box.jet Ω (ball (cost 560))) v.Q (cost 560) (fun i => wire (w.pick i) k) := by
  induction w generalizing p k with
  | nil =>
    simp only [wire, Way.pick, Way.mapCols, List.map_nil, List.getElem?_nil, Option.getD_none]
    exact ⟨.const _, .const _, .const _, .const _, cap_zero, cap_zero⟩
  | cons e w ih =>
    cases k with
    | zero =>
      exact ⟨.const _, .const _, .const _, .const _, h.2.1.pre, h.2.1.post⟩
    | succ k =>
      simpa [wire, Way.pick, Way.mapCols] using ih h.2.2 k

theorem strand_of_priced [HarmonicTransfer.FarApart] (h : Priced v q w) :
    Strand fabBox v.Q fabricPrice (fun _ => hub) (fun _ => q) w.pick := by
  have hw : (Box.jet Ω (ball (cost 560))).Gives fabBox := by
    have e : (design (cost 560) graphPace).Gives fabSpec :=
      .design (by tfast) fun _ => Subset.rfl
    exact e.spatial
  exact ⟨fun _ => h.1.mapCols (fun _ _ => trivial),
    fun _ => by simpa [Way.pick, Way.mapCols] using h.2,
    by simp only [Way.pick, Way.mapCols, List.length_map]; exact .const _,
    fun k => (fees h.1 k).relax hw (by tfast)⟩

theorem blank : ∃ w : Way (Family ι), Priced v hub w :=
  ⟨[⟨hub, hub, 2, 0, fun _ => 0, fun _ => 0⟩],
    ⟨rfl, ⟨by simp [hub], by simp [hub], by simp, by simp [hub], by simp, cap_zero, cap_zero⟩, rfl⟩,
    by simp⟩
end

variable {σ : Leg} {κ : Type} [Index κ]

/-- Certificate for the input masks. -/
structure Lead (σ : Leg) (m : Node × κ → Input) : Prop where
  size : ‖Index.size κ‖ ≤ cost 660
  mask : Mask σ.mask m (cost 660)

/-- Masked test. -/
def dye (m : Node × κ → Input) (i : Node) (f : Input) (k : κ) (x : AsymptoticVector3) : 𝓡 :=
  m (i, k) x ⬝ᵥ f x

/-- Route over κ at each node, varying only the column fields. -/
abbrev Route (κ : Type) := Way (Family (Node × κ))

/-- Scalar result of following the path. -/
def ride (m : Node × κ → Input) (w : Route κ) (i : Node) (f : Input) (k : κ) :=
  (w.pick (i, k)).run (pic i) Ω (dye m i f k)

/-- Price for profiles before emission. -/
abbrev spoolPrice := cost 666

theorem Shape.clock {E : Type} {E₀ : ℕ → Type}
    [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {ι : Type} [Index ι] {u : ι → Node} {f : ι → FieldOn E} {K A}
    (h : Shape σ u K f A) (i p) (hp : p ∈ b.slab wide) (hn : f i p ≠ 0) :
    σ.guardTime (u i) p.1 :=
  by_contra fun no => hn (h.waits i _ hp.1 no _ hp.2)

variable [HarmonicTransfer.FarApart] [Projection]

namespace Lead

variable {m : Node × κ → Input} (h : Lead σ m) {w : Route κ}
include h

/-- Elementary emission. -/
theorem make {q} {P : Node × κ → FieldOn Duo} {H : Node × κ → FieldOn Spindle}
    (hw : Priced v q w)
    (hp : Shape σ Prod.fst v.R P spoolPrice)
    (hz : Shape σ Prod.fst v.Q H spoolPrice)
    (mode : (q = hub ∧ P = 0) ∨ (q.level = 5 ∧ H = 0)) :
    Forms σ
      (fun i f k p => ride m w i f k p.2 •
        g.L.cmd σ.anchor (fun _ => fixed q.station) (P (i, k)) p)
      (fun i f k p => ride m w i f k p.2 • H (i, k) p) := by
  refine Forms.ofRack (x := fun z => ⟨m z, w.pick z, q, P z, H z⟩) ?_
  exact ⟨h.size.trans (by tfast), .const q, strand_of_priced hw,
    (h.mask.bill.restrict web_fab.spatial).mono (by tfast),
    (hp.bill.restrict web_fab.box).mono (by tfast),
    (hz.bill.restrict web_fab.box).mono (by tfast),
    fun i => (h.mask.inside i).mono (maskCap σ), hp.holds, hz.holds,
    fun i => mode.imp (fun s => ⟨s.1, congrFun s.2 i⟩) (fun s => ⟨s.1, congrFun s.2 i⟩),
    hp.clock, hz.clock⟩

theorem out {d} {P : Node × κ → FieldOn Duo}
    (hw : Priced v ⟨d, 5⟩ w) (hp : Shape σ Prod.fst v.R P spoolPrice) :
    Forms σ (fun i f k p => ride m w i f k p.2 •
        g.L.cmd σ.anchor (fun _ => fixed d) (P (i, k)) p) 0 :=
  (h.make hw hp (.zero (by tfast)) (.inr ⟨rfl, rfl⟩)).congr (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => (smul_zero _).symm)

theorem home {H : Node × κ → FieldOn Spindle}
    (hw : Priced v hub w)
    (hz : Shape σ Prod.fst v.Q H spoolPrice) :
    Forms σ 0 (fun i f k p => ride m w i f k p.2 • H (i, k) p) := by
  refine (h.make hw (.zero (by tfast)) hz (.inl ⟨rfl, rfl⟩)).congr
    (fun i f _ k p hp => ?_) (fun _ _ _ _ _ _ => rfl)
  exact ((congrArg (_ • ·)
    ((station_natural day (anchor_mem σ) hub.station).zero hp)).trans (smul_zero _)).symm

end Lead

omit [HarmonicTransfer.FarApart] [Projection] in
theorem Mask.single {m : Node → Input} (h : Mask σ.mask m (cost 660)) :
    Lead σ (fun z : Node × Fin 1 => m z.1) :=
  ⟨by simpa [Index.size_fin] using one_le_cost 660, h.pull Change.id.fst⟩

theorem Emits.zero : Emits σ 0 0 := by
  have h : Mask σ.mask (fun _ : Node => (0 : Input)) (cost 660) :=
    ⟨Bill.zero.mono (by tfast), fun _ => .zero⟩
  obtain ⟨w, hw⟩ := blank (ι := Node × Fin 1)
  have e := (h.single.home hw (.zero (by tfast))).emits
  exact e.congr (fun _ _ _ _ _ => total_zero.symm)
    (fun _ _ _ _ _ => by simp [roll, total_zero])

/-- Direct local reading. -/
theorem Emits.read {J} (h : Local σ J) :
    Emits σ 0 (fun i f p => weave (J i p) (f p.2)) := by
  obtain ⟨ι, _, x, hx, K, hk, e⟩ := Emits.zero (σ := σ)
  refine ⟨ι, inferInstance, x, hx, _, hk.add h,
    fun i f hf => ⟨(e i f hf).1, fun p hp => ?_⟩⟩
  funext k
  have y := congrFun ((e i f hf).2 hp) k
  simp only [weave, Pi.add_apply, Pi.zero_apply] at y ⊢
  rw [Matrix.add_mulVec, ← add_assoc, y, zero_add]

namespace Forms

theorem zero : Forms (κ := κ) σ 0 0 :=
  ⟨fun _ _ _ _ _ => .const _, fun _ _ _ _ _ => .const _,
    Emits.zero.congr (fun _ _ _ _ _ => total_zero) (fun _ _ _ _ _ => total_zero)⟩

variable {ι : Type} {W : ι → Atoms κ AsymptoticMatrix3} {Z : ι → Atoms κ Spindle}

theorem sum (s : Finset ι) (h : ∀ j, Forms σ (W j) (Z j)) :
    Forms σ
      (fun i f k p => ∑ j ∈ s, W j i f k p)
      (fun i f k p => ∑ j ∈ s, Z j i f k p) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert j s e ih =>
    simp only [Finset.sum_insert e]
    exact (h j).add ih

variable [Fintype ι]

theorem stress_sum (h : ∀ j, Forms σ (W j) 0) :
    Forms σ (fun i f k p => ∑ j, W j i f k p) 0 :=
  (sum Finset.univ h).congr (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => by simp)

theorem thread_sum (h : ∀ j, Forms σ 0 (Z j)) :
    Forms σ 0 (fun i f k p => ∑ j, Z j i f k p) :=
  (sum Finset.univ h).congr (fun _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ => rfl)

end Forms

end

section

/-!
## Outward emission: printing the stress

Serif modes prepare duo profiles, one per station-tag component.
Outward paths land with controlled station moments. This is exactly
what's needed for birth tensors to sum to the craft profile times the
addressed scalar: a column combination, passed through bloom. The
aggregate therefore emits precisely the desired reduced stress times
that scalar.

All identities combine modes *before* billing/pricing any result, and
are exact. (No spatial cost for a sum over modes.)
-/

open Matrix Scatter

variable {σ : Leg} {κ : Type} [Index κ]

/-- Scalar operation family. -/
abbrev Op (κ : Type) := Scatter.Op (Node × κ)

/-- Geometry frozen at the node. -/
abbrev frozen {κ : Type} (z : Node × κ) := pic z.1

/-- Emit a profile modulated by an addressed scalar, computed by
the operation T on a dyed input. -/
def tone {E : Type} [SMul 𝓡 E] (m : Node × κ → Input) (T : Op κ)
    (P : Node × κ → FieldOn E) : Atoms κ E :=
  fun i f k p => T (i, k) (dye m i f k) p.2 • P (i, k) p

theorem Lead.source {m : Node × κ → Input} (h : Lead σ m)
    (i f k) (hf : RegularOn f Ω) :
    Source Ω (dye m i f k) ∧ Inside Ω r.desk (dye m i f k) := by
  have v := h.mask.source (i, k)
  refine ⟨v.dot_right hf, .of_zero fun x hx hn => ?_⟩
  rw [dye, (h.mask.inside _).zero_at hx (fun hy =>
    hn (room.core.subset (inkR (maskInk σ hy)))), zero_dotProduct]

namespace Serifs

/-- Serif duo profile. -/
def cut (j : Fin 3) (S : FieldOn AsymptoticMatrix3) (p : Event) : Duo :=
  (g.L p).serif j (S p)

theorem cut_shape [HarmonicTransfer.FarApart] (j : Fin 3) {S : Node × κ → FieldOn AsymptoticMatrix3}
    (h : Shape σ Prod.fst v.R S (cost 661)) :
    Shape σ Prod.fst v.R (fun z => cut j (S z)) spoolPrice := by
  exact h.modify
    (((Bill.const lantern).serif h.bill (one_le_cost _) j).mono (by tfast))
    (fun _ _ hp => by rw [cut, hp, Lamp.serif_zero])

theorem reg_birth (d : Station) {P : FieldOn Duo} (h : RegularOn P b.dom) :
    RegularOn (g.L.birth (fun _ => fixed d) P) b.dom :=
  (Performs.birth.natural board start_mem (z := (g.L, fun _ => fixed d))
    (vie.regL.prod (.const _))).reg h

/-- Combine all modes at a column with the same scalar. -/
theorem combine {n : Fin 3 → ℕ}
    {S : FieldOn AsymptoticMatrix3} (hs : RegularOn S b.dom)
    (hp : ∀ j, RegularOn (cut j (g.craft σ.anchor S)) b.dom)
    (r : 𝓡) (d : ∀ j, Fin (n j) → Station) (w : ∀ j, Fin (n j) → 𝓡)
    (e : ∀ j, r • asymptoticUnitVec j = ∑ i, w j i • tag (d j i))
    {p} (h : p ∈ b.dom) :
    r • g.reduce σ.anchor S p =
      ∑ z : Σ j, Fin (n j), w z.1 z.2 •
        g.L.cmd σ.anchor (fun _ => fixed (d z.1 z.2)) (cut z.1 (g.craft σ.anchor S)) p := by
  rw [← vie.bloom_craft board (anchor_mem σ) hs h]
  have nh := bloom_nat σ
  refine Eq.trans (nh.smul ((craft_nat σ).reg hs) r h).symm ?_
  refine nh.column_sum h
    (fun z : Σ j, Fin (n j) => reg_birth (d z.1 z.2) (hp z.1)) (c := fun z => w z.1 z.2)
    (fun t ht => ?_)
  have hq : (t, p.2) ∈ b.dom := ⟨ht, h.2⟩
  rw [Fintype.sum_sigma]
  exact (vie.spot _ hq).lamp.engrave (vie.craft_stf board (anchor_mem σ) hs hq) d w r e

end Serifs
open Serifs

/-- Outward emission of a modulated reduced stress. -/
theorem Lead.print [Projection] [HarmonicTransfer.FarApart]
    {m : Node × κ → Input} (h : Lead σ m)
    {T : Op κ} (ht : Outward v r.desk frozen T)
    {S : Node × κ → FieldOn AsymptoticMatrix3} (hs : Shape σ Prod.fst v.R S (cost 660)) :
    Forms σ (tone m T (fun z => g.reduce σ.anchor (S z))) 0 := by
  choose n w d hw he using ht
  have hp j := cut_shape j ((hs.performs Performs.craft scene_price).mono (by tfast))
  refine (Forms.stress_sum (fun z : Σ j, Fin (n j) =>
    h.out (hw z.1 z.2) (hp z.1))).congr ?_ (fun _ _ _ _ _ _ => rfl)
  intro i f hf k p q
  dsimp only [tone]
  by_cases hx : p.2 ∈ r.desk
  · have v := h.source i f k hf.reg
    exact combine (hs.bill.tab (i, k)).reg (fun j => ((hp j).bill.tab (i, k)).reg)
      _ d (fun j t => ride m (w j t) i f k p.2)
      (fun j => he j (i, k) _ v.1.reg v.2 p.2 hx) q
  · have hn : p.2 ∉ Loom.v.R := fun hy => hx (room.core.subset hy)
    rw [((reduce_nat σ).holds (hs.holds (i, k))).zero_at q hn, smul_zero]
    refine (Finset.sum_eq_zero fun z _ => ?_).symm
    rw [((station_natural day (anchor_mem σ) _).holds
      ((hp z.1).holds (i, k))).zero_at q hn, smul_zero]

/-- The inward counterpart: modulate a spindle via paths ending at
the hub itself. No printing needed. -/
theorem Lead.receive [Projection] [HarmonicTransfer.FarApart]
    {m : Node × κ → Input} (h : Lead σ m)
    {T : Op κ} (ht : Inward v r.desk frozen T)
    {H : Node × κ → FieldOn Spindle}
    (hs : Shape σ Prod.fst r.desk H spoolPrice) :
    Forms σ 0 (tone m T H) := by
  obtain ⟨n, w, hw, he⟩ := ht
  refine (Forms.thread_sum (fun j => h.home (hw j) (hs.widen deskQ))).congr
    (fun _ _ _ _ _ _ => rfl) ?_
  intro i f hf k p q
  dsimp only
  rw [tone, ← Finset.sum_smul]
  by_cases hx : p.2 ∈ r.desk
  · have v := h.source i f k hf.reg
    exact congrArg (· • H (i, k) p) (he (i, k) _ v.1.reg v.2 p.2 hx)
  rw [(hs.holds _).zero_at q hx, smul_zero, smul_zero]

end

section

/-!
## Routing addressed scalar operations

Newton-gradient and volume admit both inward and outward recipes;
the horizontal derivatives need only inward recipes. This is the
precise reach used to render the coil and reduced stress.
-/

open Scatter

variable {κ : Type} [Index κ] {σ : Leg}

/-- Scalar operation with sufficient inward and outward recipes. -/
structure Addressed (T : Op κ) : Prop where
  store : ∀ {f}, Store Ω f → (∀ z, Inside Ω v.R (f z)) →
    Store Ω (fun z => T z (f z))
  send : Outward v r.desk frozen T
  returnPath : ∀ j : Letter, j ≠ some 2 →
    Inward v r.desk frozen (fun z f => accent j (T z f))

section recipes

private theorem nibs {K L} (p : Pad v K L) : Nib v K L := by
  obtain ⟨u, hb, hi, e⟩ := p.mask
  exact ⟨u, hb, hi, fun x hx => (e x hx).self_of_nhds⟩

omit [Index κ] in
theorem margin : Margin v r.desk (frozen (κ := κ)) := by
  obtain ⟨x, hx, apart⟩ := room.space
  exact ⟨r.shelf, r.stash, room.desk, room.shelf.subset, room.stash.subset,
    nibs room.shelf, nibs room.stash, x, hx, fun z => apart z.1⟩

variable [ScatterTheory]

theorem recipes : Recipes v r.desk (frozen (κ := κ)) :=
  day.recipes (time_varies.pull Change.id.fst) (fun z => time_wide z.1) margin

theorem address_vol : Addressed (κ := κ) (fun z f _ => (frozen z).vol Ω f) where
  store hf hs :=
    ((vie.shot start_mem).varies_vol openΩ venue.inner RΩ hf hs).store.congr
      fun z _ _ => vie.vol_eq board (time_mem z.1) start_mem _
  send := recipes.vol_out
  returnPath j _ := by
    cases j with
    | none => exact recipes.vol_in
    | some k =>
      refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun _ _ _ _ _ _ => ?_⟩
      simp [accent, dirDerivWithin_const]

theorem address_newt [Projection] (i) :
    Addressed (κ := κ) (fun z => (frozen z).newt Ω i) where
  store :=
    (vie.asScene board).store_static (fun s => s.newt Ω i)
      (fun h => (h.newt_scene i).reg)
      (time_varies.pull Change.id.fst) (fun z => time_mem z.1) venue.inner RΩ
  send := recipes.newt_out i
  returnPath j he := by
    cases j with
    | none => exact recipes.newt_in i
    | some k => exact recipes.newt_d_in i k (fun h => he (congrArg _ h))

end recipes

namespace Addressed

variable {T : Op κ} (h : Addressed T)
variable {m : Node × κ → Input} (hm : Lead σ m)
include h hm

theorem store_dyed {f} (hf : Store Ω f) :
    Store Ω (fun z => T z (dye m z.1 (f z.1) z.2)) := by
  refine h.store (hm.mask.bill.store.dot3 (hf.pull Change.id.fst)) ?_
  intro z
  refine .of_zero fun x hx hn => ?_
  rw [dye, Prod.mk.eta, (hm.mask.inside z).zero_at hx (fun hy => hn (inkR (maskInk σ hy))),
    zero_dotProduct]

theorem reg_dyed {f} (hf : RegularOn f Ω) (i k) :
    RegularOn (T (i, k) (dye m i f k)) Ω :=
  (h.store_dyed hm (.const hf)).slice (i, k)

variable {S : Node × κ → FieldOn AsymptoticMatrix3} (hs : Shape σ Prod.fst v.R S (cost 660))
include hs

theorem store_tone {f} (hf : Store Ω f) :
    Store b.dom (fun z : Node × κ => tone m T S z.1 (f z.1) z.2) :=
  ((h.store_dyed hm hf).comp (Store.const RegularOn.id.snd) (fun _ _ hp => hp.2)).smul hs.bill.store

variable [HarmonicTransfer.FarApart] [Projection]

/-- Coil realization at one symbol letter (vertical: no need of paths!). -/
theorem thread_piece (j : Letter) : Forms σ 0
    (tone m (fun z f => accent j (T z f)) (fun z => coilSym σ j (S z))) := by
  by_cases e : j = some 2
  · subst j
    refine Forms.zero.congr (fun _ _ _ _ _ _ => rfl) (fun i f _ k p hp => ?_)
    rw [tone, coilSym_vertical σ (hs.bill.tab (i, k)).reg hp, Pi.zero_apply, smul_zero]
    rfl
  exact hm.receive (h.returnPath j e)
    (((hs.coilSym_shape j).widen room.core.subset).mono (by tfast))

/-- Realizing the coil (via symbol) and reduction (via printing). -/
theorem render_each :
    Forms σ
      (fun i f k => g.reduce σ.anchor (tone m T S i f k))
      (fun i f k => coil σ (tone m T S i f k)) :=
  ((hm.print h.send hs).both (Forms.thread_sum (h.thread_piece hm hs))).congr
    (fun i _ _ k _ hp => (reduce_nat σ).scale (hs.bill.tab (i, k)).reg _ hp)
    (fun i _ hf k _ hp => (coil_symbol σ).expand hp
      (h.reg_dyed hm hf.reg i k) (hs.bill.tab (i, k)).reg)

/-- Render an aggregate stress: reduction and coil of the *sum*. -/
theorem render : Makes σ (roll (tone m T S)) 0 where
  store _ hf := (h.store_tone hm hs hf).total board.isOpen
  holds i _ _ := .of_zero fun _ hp hn => Eq.trans
    (congrArg total (funext fun k => by rw [tone, (hs.holds (i, k)).zero_at hp hn, smul_zero]))
    total_zero
  emits := by
    have y {f} (hf : σ.Test f) (i) : Store b.dom (tone m T S i f) :=
      (h.store_tone hm hs (.const hf.reg)).pull ((Change.const i).prod Change.id)
    exact (h.render_each hm hs).emits.congr
      (fun i _ hf => (reduce_nat σ).total (y hf i))
      (fun i _ hf _ hp => (add_zero _).trans ((coil_duct σ).total (y hf i) hp))

end Addressed

end

section

/-!
## Towards primitive rules
-/

variable {σ : Leg} {S T : Map AsymptoticMatrix3} {Z U : Map Spindle}

theorem Makes.base (h : Emits σ 0 Z) : Makes σ 0 Z where
  store _ _ := .const (.const _)
  holds _ _ _ := .zero
  emits := h.congr (fun _ _ _ => (reduce_nat σ).zero) (fun _ _ _ _ hp => by
    simp only [Pi.add_apply, Pi.zero_apply, (coil_duct σ).zero hp, zero_add])

theorem Yields.thread (h : Emits σ 0 Z) :
    Yields σ 0 Z := by
  refine ⟨_, Makes.base h, ?_⟩
  intro _ _ _ _ hp
  rw [Pi.neg_apply, Pi.zero_apply, Pi.zero_apply, (vie.div board).zero (sub hp),
    Pi.zero_apply, neg_zero]
  rfl

variable [Projection]

theorem Makes.add (h : Makes σ S Z) (k : Makes σ T U) : Makes σ (S + T) (Z + U) where
  store _ hf := (h.store _ hf).add (k.store _ hf)
  holds i f hf := (h.holds i f hf).add (k.holds i f hf)
  emits := (h.emits.add k.emits).congr
    (fun i _ hf => (reduce_nat σ).add (h.reg i hf) (k.reg i hf))
    (fun i _ hf _ hp => by
      simp only [Pi.add_apply]
      rw [(coil_duct σ).add (h.reg i hf) (k.reg i hf) hp, Pi.add_apply]
      exact add_add_add_comm ..)

theorem Yields.add {F G} (h : Yields σ F Z) (k : Yields σ G U) :
    Yields σ (F + G) (Z + U) := by
  obtain ⟨S, hS, e⟩ := h
  obtain ⟨T, hT, d⟩ := k
  refine ⟨_, hS.add hT, ?_⟩
  intro i f hf p hp
  simp only [Pi.neg_apply, Pi.add_apply]
  rw [(vie.div board).add (hS.reg i hf) (hT.reg i hf) (sub hp),
    ← e i f hf hp, ← d i f hf hp]
  exact neg_add ..

variable [HarmonicTransfer.FarApart]

theorem Yields.reed {J : Node → FieldOn Reed}
    (h : Shape .minus id r.pen J (cost 650)) :
    Yields .minus 0 (fun i f p => weave (J i p) (f p.2)) := by
  have l : Local .minus J :=
    ⟨(h.bill.restrict web_fab.box).mono (by tfast), h.holds, h.clock, by simp⟩
  exact Yields.thread (.read l)

variable [ScatterTheory]

theorem Yields.rank {m : Node → Input} {H : Node → FieldOn Spindle}
    (hm : Mask σ.mask m (cost 650)) (hh : Shape σ id r.desk H (cost 650)) :
    Yields σ 0 (fun i f p => pay i (m i) f • H i p) := by
  have forms := (hm.mono (by tfast)).single.receive recipes.vol_in
    ((hh.pull Change.id.fst).mono (by tfast))
  refine Yields.thread (forms.emits.congr (fun _ _ _ _ _ => total_zero.symm) ?_)
  intro i f _ p _
  rw [roll, total_fintype, Fin.sum_univ_one]
  rfl

omit [ScatterTheory] in
/-- Basic render, without summation. -/
theorem Addressed.one {T : Op (Fin 1)} (h : Addressed T)
    {w : Node → Input} (hw : Mask σ.mask w (cost 660))
    {J} (hJ : Shape σ id v.R J (cost 660)) :
    Makes σ (fun i f p => T (i, 0) (fun y => w i y ⬝ᵥ f y) p.2 • J i p) 0 := by
  convert h.render hw.single (hJ.pull Change.id.fst) using 1
  funext i f p
  rw [roll, total_fintype, Fin.sum_univ_one]
  rfl

end

end Spool.Loom

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
