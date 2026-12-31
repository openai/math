module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Spool.RouterAndNodalStability
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.SpacetimeVolumeAndDivergence
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

namespace Spool

/-- Two legs of the spool construction. -/
inductive Leg
  | plus
  | minus

variable [Scale] [Params]

open Loom

variable [Loom]

/-- Also fix a latch design. -/
class Latched where
  l : Latch
  latch : l.OK

namespace Loom
export Latched (l latch)

/-- Spatial input. -/
abbrev Input := AsymptoticVector3 → AsymptoticVector3

/-- Operation on spatial inputs, one per node. -/
abbrev Map (E : Type) := Node → Input → FieldOn E

end Loom

open scoped Loom.QuickWeave

namespace Leg

/-- Endpoint used for temporal primitives. -/
def anchor : Leg → 𝓡
  | plus => start
  | minus => finish

/-- Allowed support of rack input masks; on the minus side
this restricts where a reading can affect memory. -/
def cap : Leg → Set AsymptoticVector3
  | plus => v.R
  | minus => r.pen

/-- Support of masks in the proof of the primitive rules. -/
def mask : Leg → Set AsymptoticVector3
  | plus => r.ink
  | minus => r.pen

/-- Required profile timing (delay). -/
def guardTime : Leg → Node → 𝓡 → Prop
  | plus => Late
  | minus => Early

/-- Admissible spatial input. -/
structure Test (σ : Leg) (f : Input) : Prop where
  reg : RegularOn f Ω
  support : σ = plus → Inside Ω r.pen f

end Leg

namespace Loom

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

section

/-- Local reading profiles. -/
structure Local (σ : Leg) (J : Node → FieldOn Reed) : Prop where
  bill : Bill (fabSpec.box b) J fabricPrice
  support : ∀ i, b.Holds r.pen (J i)
  clock : ∀ i, ∀ p ∈ b.slab wide, J i p ≠ 0 → Early i p.1
  silent : σ = .plus → J = 0

/-- Implementable pair of reduced stress and spool thread. -/
def Emits (σ : Leg) (W : Map AsymptoticMatrix3) (Z : Map Spindle) : Prop :=
  ∃ (ι : Type) (_ : Index ι) (rack : Rack ι), rack.OK σ.cap σ.guardTime ∧
    ∃ J, Local σ J ∧ ∀ i f, σ.Test f →
      EqOn (rack.stress σ.anchor i f) (W i f) b.dom ∧
      EqOn (fun p => rack.thread i f p + weave (J i p) (f p.2)) (Z i f) b.dom

/-! ### The specific thread -/

/-- Velocity correction for the potentials K, d. -/
def shift (K : FieldOn AsymptoticMatrix3) (d : FieldOn 𝓡) (p : Event) : AsymptoticVector3 :=
  (g.L p).normal *ᵥ g.div K p + (g.L p).proj *ᵥ g.div (fun q => d q • 1) p

/-- Triplet. -/
def bundle (u v w : FieldOn AsymptoticVector3) (p : Event) : Spindle :=
  ![u p, v p, w p]

/-- Spool thread determined by divergence and velocity correction. -/
def wind (d q : FieldOn AsymptoticVector3) : Leg → FieldOn Spindle
  | .plus => bundle (g.L.passive start (-d)) (g.L.bay start q) 0
  | .minus => bundle (-q) 0 0

/-- In the reduced equations, change of velocity under the state restoration. -/
def deltaV (σ : Leg) (S : FieldOn AsymptoticMatrix3) : FieldOn AsymptoticVector3 :=
  shift (g.reduceK σ.anchor S) (g.reduceD σ.anchor S)

/-- The thread accompanying an unreduced stress. On the positive leg,
state and displacement responses; on the negative leg, the
velocity correction itself, negated. -/
def coil (σ : Leg) (S : FieldOn AsymptoticMatrix3) : FieldOn Spindle :=
  wind (g.div (g.reduce σ.anchor S)) (deltaV σ S) σ

/-- Makes the unreduced stress S and extra thread Z. Stored families of
spatial inputs yield stored families for the stress (all nodes). -/
structure Makes (σ : Leg) (S : Map AsymptoticMatrix3) (Z : Map Spindle) : Prop where
  store : ∀ f, Store Ω f → Store b.dom (fun i => S i (f i))
  holds : ∀ i f, σ.Test f → b.Holds v.R (S i f)
  emits : Emits σ (fun i f => g.reduce σ.anchor (S i f))
    (fun i f => coil σ (S i f) + Z i f)

/-- Delivers force F and extra thread Z via some unreduced stress S. -/
def Yields (σ : Leg) (F : Map AsymptoticVector3) (Z : Map Spindle) : Prop :=
  ∃ S, Makes σ S Z ∧ ∀ i f, σ.Test f →
    EqOn (-g.div (S i f)) (F i f) (b.slab span)

/-! ### The primitive rules

* Local minus-only extra thread.
* Smooth rank-one extra thread.
* Local force plus rank-one force, in mean balance.

These use bills at a fixed width, and guard profiles through the wide
window.
-/

abbrev weavePlan := design (cost 645) plan.pace

/-- Box for intermediate profiles. -/
abbrev web := weavePlan.box b
/-- Corresponding spatial box. -/
abbrev leaf := weavePlan.spatial Ω

variable {ι : Type} [Index ι]

/-- Spatial family. -/
structure Mask (K : Set AsymptoticVector3) (f : ι → AsymptoticVector3 → E) (A : ℝ) : Prop where
  bill : Bill leaf f A
  inside : ∀ j, Inside Ω K (f j)

/-- Time guard of a profile, through the wide window. -/
def Guard (σ : Leg) (i : Node) (f : FieldOn E) : Prop :=
  ∀ t ∈ wide, ¬ σ.guardTime i t → ∀ x ∈ Ω, f (t, x) = 0

/-- Spacetime profile family, indexed at nodes according to u. -/
structure Shape (σ : Leg) (u : ι → Node) (K : Set AsymptoticVector3)
    (f : ι → FieldOn E) (A : ℝ) : Prop where
  bill : Bill web f A
  holds : ∀ j, b.Holds K (f j)
  waits : ∀ j, Guard σ (u j) (f j)

/-- Temporal family. -/
structure Chime (σ : Leg) (f : Node → 𝓡 → E) (A : ℝ) : Prop where
  bill : Bill (clock v) f A
  waits : ∀ i, ∀ t ∈ wide, ¬ σ.guardTime i t → f i t = 0

/-- The moment (of a masked input). -/
def pay (i : Node) (m f : Input) : 𝓡 :=
  (pic i).pairs Ω m f

/-- Local plus rank-one. -/
def castForce (m : Node → Input) (h : Node → 𝓡 → AsymptoticVector3)
    (H : Node → FieldOn AsymptoticVector3) : Map AsymptoticVector3 :=
  fun i f p => (m i p.2 ⬝ᵥ f p.2) • h i p.1 + pay i (m i) f • H i p

/-- Internal interface to the spatial synthesis: see Cut for proof. -/
class Rules : Prop where
  zero (σ) : Yields σ 0 0
  add {σ W Z W' Z'} :
    Yields σ W Z → Yields σ W' Z' → Yields σ (W + W') (Z + Z')
  reed {J : Node → FieldOn Reed} :
    Shape .minus id r.pen J (cost 650) →
    Yields .minus 0 (fun i f p => weave (J i p) (f p.2))
  rank {σ} {m : Node → Input} {H : Node → FieldOn Spindle} :
    Mask σ.mask m (cost 650) → Shape σ id r.desk H (cost 650) →
    Yields σ 0 (fun i f p => pay i (m i) f • H i p)
  balanced {σ} {m : Node → Input} {h : Node → 𝓡 → AsymptoticVector3}
    {H : Node → FieldOn AsymptoticVector3} :
    Mask σ.mask m (cost 650) →
    Chime σ h (cost 650) → Shape σ id r.ink H (cost 650) →
    (∀ i, ∀ t ∈ span, h i t + (g.shot t).vol Ω (slice (H i) t) = 0) →
    Yields σ (castForce m h H) 0

end

variable {σ : Leg}

section

/-!
## Loom background facts
-/

omit [Loom] in
theorem anchor_wide (σ : Leg) : σ.anchor ∈ wide := by
  cases σ
  · exact start_wide
  · exact finish_wide

theorem anchor_mem (σ : Leg) : σ.anchor ∈ b.U := venue.wide (anchor_wide σ)
theorem shot (i) : (pic i).OK Ω := vie.shot (time_mem i)

theorem maskInk (σ : Leg) : σ.mask ⊆ r.ink := by
  cases σ
  · exact Subset.rfl
  · exact room.pen.subset

theorem maskCap (σ : Leg) : σ.mask ⊆ σ.cap := by
  cases σ
  · exact inkR
  · exact Subset.rfl

/-! ### Boxes

The basic profile width is `weavePlan`, narrower than the
geometry and game widths. We pass to the even narrower fabric width
only at final emission.
-/

theorem speed : weavePlan.OK b := venue.design

variable [HarmonicTransfer.FarApart]

omit [Loom] in
theorem sunny_web : sunny.Gives weavePlan :=
  .design (by tfast) fun _ => pace_subset (hand_mono (by norm_num)) (by tfast) (by tfast)

omit [Loom] in
theorem plan_web : plan.Gives weavePlan :=
  .design (by tfast) fun _ => Subset.rfl

theorem old_leaf : (spaceOld v).Gives leaf := plan_web.spatial

omit [Loom] in
theorem web_fab : weavePlan.Gives fabSpec :=
  .design (by tfast) fun _ => pace_subset le_rfl (by tfast) le_rfl

theorem lift : Tab web a.P (cost 548) := game.price.restrict plan_web.box

/- Repeatedly used frozen geometry. -/
omit [HarmonicTransfer.FarApart] in
theorem freeze {S : FieldOn E} {A : ℝ} (h : Tab web S A) :
    Bill leaf (fun i => slice S (time i)) A :=
  (Bill.const h).atTime time_varies time_mem time_wide

omit [HarmonicTransfer.FarApart]

theorem volume_bill [ModelVectorSpace E E₀] {ι : Type} [Index ι] {f : ι → FieldOn E} {A : ℝ}
    (hf : Bill web f A) (hs : ∀ i, b.Holds v.R (f i)) :
    Bill (clock v) (fun i => g.volume Ω (f i)) (cost 545 ^ 3 * A) :=
  ⟨vie.store_volume board venue.inner RΩ hf.store hs, fun i =>
    vie.tab_volume board (Real.exp_pos _).le
      (fun p hp => day.rate.Y.norm (x := p) ⟨venue.wide hp.1, hp.2⟩ hp.1)
      ⟨_, venue.inner, RΩ, hs i⟩ (hf.tab i)⟩

/-! ### Basic yield rules -/

theorem Emits.congr {W W' : Map AsymptoticMatrix3} {Z Z' : Map Spindle} (h : Emits σ W Z)
    (e : ∀ i f, σ.Test f → EqOn (W' i f) (W i f) b.dom)
    (g : ∀ i f, σ.Test f → EqOn (Z' i f) (Z i f) b.dom) :
    Emits σ W' Z' := by
  obtain ⟨ι, k, rack, o, J, l', e'⟩ := h
  exact ⟨ι, k, rack, o, J, l', fun i f hf =>
    ⟨(e' i f hf).1.trans (e i f hf).symm, (e' i f hf).2.trans (g i f hf).symm⟩⟩

theorem Makes.reg {S : Map AsymptoticMatrix3} {Z} (h : Makes σ S Z) (i) {f} (hf : σ.Test f) :
    RegularOn (S i f) b.dom :=
  (h.store _ (.const hf.reg)).slice i

theorem Yields.congr {F F' : Map AsymptoticVector3} {Z Z' : Map Spindle} (h : Yields σ F Z)
    (e : ∀ i f, σ.Test f → EqOn (F' i f) (F i f) b.dom)
    (g' : ∀ i f, σ.Test f → EqOn (Z' i f) (Z i f) b.dom) :
    Yields σ F' Z' := by
  obtain ⟨S, hS, eq⟩ := h
  refine ⟨S, { hS with emits := ?_ },
    fun i f hf => (eq i f hf).trans ((e i f hf).mono sub).symm⟩
  exact hS.emits.congr (fun _ _ _ _ _ => rfl)
    (fun i f hf _ hp => congrArg (_ + ·) (g' i f hf hp))

theorem Yields.sum [Rules] {ι : Type} {u : Finset ι}
    {F : ι → Map AsymptoticVector3} {Z : ι → Map Spindle}
    (h : ∀ j ∈ u, Yields σ (F j) (Z j)) :
    Yields σ (fun i f p => ∑ j ∈ u, F j i f p) (fun i f p => ∑ j ∈ u, Z j i f p) := by
  classical
  induction u using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact Rules.zero σ
  | @insert j _ hj ih =>
    simp only [Finset.sum_insert hj]
    rw [Finset.forall_mem_insert] at h
    exact Rules.add h.1 (ih h.2)

end

section

/-!
## Shape bookkeeping
-/

variable {ι κ : Type} [Index ι] [Index κ] {u : ι → Node}
variable {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
variable {K K' : Set AsymptoticVector3} {A B : ℝ}

namespace Mask
variable {f : ι → AsymptoticVector3 → E}

theorem modify (h : Mask K f A) {g : ι → AsymptoticVector3 → F} (bill : Bill leaf g B)
    (h0 : ∀ i x, f i x = 0 → g i x = 0) : Mask K g B :=
  ⟨bill, fun i => .of_zero fun x hx hn => h0 i x ((h.inside i).zero_at hx hn)⟩

theorem mono (h : Mask K f A) (le : A ≤ B) : Mask K f B :=
  ⟨h.bill.mono le, h.inside⟩

theorem widen (h : Mask K f A) (sub : K ⊆ K') : Mask K' f A :=
  ⟨h.bill, fun i => (h.inside i).mono sub⟩

theorem pull (h : Mask K f A) {j : κ → ι} (hj : Change j) :
    Mask K (fun k => f (j k)) A :=
  ⟨h.bill.pull hj, fun k => h.inside (j k)⟩

end Mask

namespace Shape
variable {f : ι → FieldOn E}

theorem modify (h : Shape σ u K f A) {g : ι → FieldOn F} (bill : Bill web g B)
    (h0 : ∀ i p, f i p = 0 → g i p = 0) : Shape σ u K g B :=
  ⟨bill, fun i => .of_zero fun p hp hn => h0 i p ((h.holds i).zero_at hp hn),
    fun i t ht hn x hx => h0 i _ (h.waits i t ht hn x hx)⟩

theorem mono (h : Shape σ u K f A) (le : A ≤ B) : Shape σ u K f B :=
  ⟨h.bill.mono le, h.holds, h.waits⟩

theorem widen (h : Shape σ u K f A) (sub : K ⊆ K') : Shape σ u K' f A :=
  ⟨h.bill, fun i => (h.holds i).mono sub, h.waits⟩

theorem pull (h : Shape σ u K f A) {j : κ → ι} (hj : Change j) :
    Shape σ (fun k => u (j k)) K (fun k => f (j k)) A :=
  ⟨h.bill.pull hj, fun k => h.holds (j k), fun k => h.waits (j k)⟩

theorem zero (ha : 0 ≤ A) : Shape σ u K (fun _ _ => (0 : E)) A :=
  ⟨Bill.zero.mono ha, fun _ => .zero, fun _ _ _ _ _ _ => rfl⟩

theorem pi {τ : Type} [Fintype τ] {f : ι → FieldOn (τ → E)} (ha : 0 ≤ A)
    (h : ∀ t, Shape σ u K (fun i p => f i p t) A) :
    Shape σ u K f A :=
  ⟨.pi ha (fun t => (h t).bill), fun i => .of_zero fun _ hp hn =>
    funext fun t => ((h t).holds i).zero_at hp hn,
    fun i s hs hn x hx => funext fun t => (h t).waits i s hs hn x hx⟩

theorem bundle {f g h : ι → FieldOn AsymptoticVector3} (hf : Shape σ u K f A)
    (hg : Shape σ u K g A) (hh : Shape σ u K h A) :
    Shape σ u K (fun i => Loom.bundle (f i) (g i) (h i)) A := by
  refine pi hf.bill.nonneg ?_
  intro t
  fin_cases t
  · exact hf
  · exact hg
  · exact hh

variable [ModelVectorSpace E E₀]

theorem neg (h : Shape σ u K f A) : Shape σ u K (fun i p => -f i p) A :=
  h.modify h.bill.neg fun _ _ e => by rw [e, neg_zero]

theorem add {g : ι → FieldOn E} (hf : Shape σ u K f A) (hg : Shape σ u K g B) :
    Shape σ u K (fun i p => f i p + g i p) (max A B) :=
  ⟨hf.bill.add hg.bill, fun i => (hf.holds i).add (hg.holds i),
    fun i t ht hn x hx => by rw [hf.waits i t ht hn x hx, hg.waits i t ht hn x hx, add_zero]⟩

end Shape

theorem pad_mask [HarmonicTransfer.FarApart] (h : Pad v K K') :
    ∃ f : AsymptoticVector3 → 𝓡, Mask K' (fun _ : ι => f) (cost 548) ∧
      ∀ x ∈ K, f =ᶠ[nhds x] 1 := by
  obtain ⟨f, hf, hs, he⟩ := h.mask
  exact ⟨f, ⟨.const (hf.restrict old_leaf), fun _ => hs⟩, he⟩

namespace Chime
variable {f : Node → 𝓡 → E}

theorem mono (h : Chime σ f A) (le : A ≤ B) : Chime σ f B :=
  ⟨h.bill.mono le, h.waits⟩

theorem clock (h : Chime σ f A) : Bill web (fun i p => f i p.1) A :=
  Bill.clock (d := weavePlan) (b := b) h.bill

variable [ModelVectorSpace E E₀] {z : Node → 𝓡 → 𝓡}

theorem neg (h : Chime σ f A) : Chime σ (fun i t => -f i t) A :=
  ⟨h.bill.neg, fun i t ht hn => by rw [h.waits i t ht hn, neg_zero]⟩

theorem tone (h : Chime σ z A) (w : E) (hw : ‖w‖ ≤ 1) :
    Chime σ (fun i t => z i t • w) A :=
  ⟨by simpa only [mul_one] using h.bill.smul (.const ((Tab.const w).mono hw)),
    fun i t ht hn => by rw [h.waits i t ht hn, zero_smul]⟩

/-- Combined temporal and spatial masks. -/
theorem shape {w : Node → AsymptoticVector3 → E} (h : Chime σ z A) (hw : Mask K w B) :
    Shape σ id K (fun i p => z i p.1 • w i p.2) (A * B) :=
  ⟨h.clock.smul hw.bill.static, fun i => .of_zero fun _ hp hn =>
    by rw [(hw.inside i).zero_at hp.2 hn, smul_zero],
    fun i t ht hn _ _ => by rw [h.waits i t ht hn, zero_smul]⟩

end Chime

theorem P_mask [HarmonicTransfer.FarApart] (c : AsymptoticVector3) (hc : ‖c‖ = 1) :
    Mask r.base (fun i x => a.P (time i, x) *ᵥ c) (cost 548) := by
  have h := (freeze lift).mulVec (Bill.const (Tab.const c))
  rw [hc, mul_one] at h
  refine ⟨h, fun i => .of_zero fun x hx hn => ?_⟩
  rw [game.lift.zero_at (p := (time i, x)) ⟨time_mem i, hx⟩ hn, Matrix.zero_mulVec]

variable [HarmonicTransfer.FarApart]

omit [Loom] in
theorem clock_gap : gap 686 ≤ gap 642 :=
  (col_lt (cpowN_pos _).le (by rw [norm_cpowN, norm_cpowN]; tfast)).le

theorem early [Latched] : Chime .minus l.listen (cost 641) :=
  ⟨latch.ear, fun i t ht hn => by_contra fun ne =>
    hn ((latch.early i t ht ne).trans_le (sub_le_sub le_rfl clock_gap))⟩

omit [HarmonicTransfer.FarApart] in
theorem Mask.source {w : ι → Input} (hw : Mask σ.mask w A) (i : ι) :
    Source Ω (w i) :=
  Loom.source (hw.bill.tab i).reg ((hw.inside i).mono ((maskInk σ).trans inkR))

end

end Spool.Loom

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
