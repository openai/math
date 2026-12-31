module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Ratchet
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Masks
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Pantry
import OAI.Analysis.AsymptoticField.ElemBasic
public import OAI.Analysis.AsymptoticField.AnalyticBall.Definition


open OAI.Analysis.AsymptoticField.AnalyticBall OAI.Analysis.AsymptoticField.AnalyticDisc
open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField SymbolAlgebra DifferentialLayer
open scoped FastCol Matrix.Norms.Elementwise

section

variable [Scale] {I : Type} {J : ℕ}

/-- Static voice and participation flag. -/
structure Reed (I : Type) where
  v : Knurl I
  weak : Bool

namespace Reed
variable (r : Reed I)

/-- Effective rotation. On strong slots the dial is ignored. -/
def turn (x : Knurl I) : Knurl I := if r.weak then x.rotate else 1

def voice (x : Knurl I) : Knurl I := r.turn x * r.v

@[simp] theorem turn_zero : r.turn 0 = 1 := by
  have hz : Knurl.rotate (0 : Knurl I) = 1 := by
    funext z
    simp [Knurl.rotate]
  simp [turn, hz]

@[simp] theorem voice_zero : r.voice 0 = r.v := by simp [voice]

end Reed

variable [Fintype I] [DecidableEq I] {w : World I}

/-- All slots here use score with unit depth. -/
abbrev Banner.staff (b : Banner I J) (w : World I) :=
  b.score w 1

structure Jar (w : World I) where
  reed : Reed I
  cup : SingleAngleGeometry w

def World.vertical (w : World I) (v : Knurl I) : DifferentialLayer.Vec w.Sym :=
  Pi.single 2 (w.printZ v)

/-- Representation of one slot of a batch by some cup. -/
structure SingleAngleGeometry.Rep (u : SingleAngleGeometry w) (s : Score w J) (B : Batch w.Sym J)
    (i : Slot J) : Prop where
  good : u.Good s i
  settles : u.Settles
  launch : SingleAngleGeometry.Launch s i (B.m i)
  suits : u.Suits s i (B.F i.castSucc)
  seat : B.seat i = u.seat (B.m i) (B.F i.castSucc)

namespace Jar

variable (j : Jar w)

section
variable (x : Knurl I)

def m := w.vertical (j.reed.voice x)
def knob : LayerSplice.Knob w.Sym := (j.m x, j.cup.X (j.m x))
def back : DifferentialLayer.State w.Sym →
    LayerSplice.Knob w.Sym := fun y => (0, j.cup.undo (j.m x) y)
def offset := j.cup.offset (j.m x)
def seat (F : DifferentialLayer.Defo w.Sym) := j.cup.seat (j.m x) F
def load := j.cup.load (j.m x)

end

variable (b : Banner I J) (l : Pantry w) (t : Terms J) (i : Slot J)
local notation "s" => b.staff w

/-- Good standing for one slot.

`a` is a cheap tariff: we also charge the offset and the velocity at
that cost. All prices logarithmic. -/
structure Issue (a : ℝ) : Prop extends b.Heading l where
  voice : b.Voice i j.reed.v
  good : j.cup.Good s i
  tame {f} : (s).Early i.succ f → l.tame f
  bill : ∃ p c : ℝ, tax p ≤ t.p i ∧ tax c ≤ t.q ∧ tax c ≤ a ∧
    j.cup.Priced l.stock p c ∧ j.cup.Cheap l.stock c (j.m 0)

end Jar
end

/-!
## Islands of single-angle apertures

Paper III, leading stress calculation and Recipe RO. Repackages the
assembly so the recipes can verify their slot invariants and offers
even before they are spliced into a stack.

* **Island**: a consecutive range of slots with jars and their own
  leading reference. `shore` contains all aperture activity.
* Hypotheses are static (zero dial).
  At an angle where a weak aperture is active, all *later*
  apertures in the island are inactive.
  Thus issuing dynamic dials doesn't change the geometry where it
  matters.
* Accordingly, to splice in an island, we need the incoming
  leading deformation to match **only on shore**.
* Stress leading term from a slot: load in this slot; transmit
  through previous slots; then average. Computed in the island
  alone. Exactly affine in this slot's dial and independent of the
  rest. Remains the leading term in the spliced stack provided the
  preceding slots are of single-angle type and blank on shore.
-/

section

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}

/-- Aperture island, presented without its endpoint to work at any cut. -/
structure Isle (w : World I) (J : ℕ) where
  start : Node J
  base : DifferentialLayer.Defo w.Sym
  shore : Set AsymptoticVector3
  jar : Slot J → Jar w

variable {w : World I}

namespace Isle

variable (u : Isle w J)

def reach (n : Node J) : Finset (Slot J) :=
  {i | u.start ≤ i.castSucc ∧ i.succ ≤ n}

/-- Net deformation contribution up to node n. -/
def tide (x : Rack I J) (n : Node J) : DifferentialLayer.Defo w.Sym :=
  ∑ i ∈ u.reach n, (u.jar i).offset (x i)

def ref (x : Rack I J) (n : Node J) := u.base + u.tide x n

/-- Static stress from slot i, transmitted to the start (or earlier
in this island). **No** averages yet. -/
def roll (i : Slot J) : Node J → DifferentialLayer.Mat3 w.Sym :=
  SingleAngleGeometry.reel (fun k => (u.jar k).cup) (fun k => (u.jar k).m 0) i ((u.jar i).load 0)

def sound (i : Slot J) := u.roll i u.start

/-- Static weighted average, in slot units (wavelength squared
factored out). -/
def blast (i : Slot J) (x : Knurl I) : DifferentialLayer.Mat3 w.Sym :=
  (w.printZ x • u.sound i).map (w.avgList Finset.univ.toList)

/-- Reply to a dial increment, in slot units. -/
def reply (i : Slot J) (x : Knurl I) : DifferentialLayer.Mat3 w.Sym :=
  if (u.jar i).reed.weak then u.blast i x else 0

/-- Leading stress for one slot, in slot units. -/
def offer (i : Slot J) (x : Knurl I) : DifferentialLayer.Mat3 w.Sym :=
  u.blast i 1 + u.reply i x

variable (b : Banner I J) (l : Pantry w) (t : Terms J) (a : ℝ)
local notation "s" => b.staff w

/-- Legal dials through this cut. -/
def Legal (n : Node J) (x : Rack I J) : Prop :=
  ∀ i, u.start ≤ i.castSucc → i.succ ≤ n → b.Legal i (x i)

/-- Obligations for a slot, with logarithmic cheap tariff `a`. -/
structure Step (i : Slot J) : Prop where
  issue : (u.jar i).Issue b l t i a
  ref : (u.jar i).cup.F = u.ref 0 i.castSucc
  shore {z} : z.1 ∈ w.W → (s).Active i z → z.1 ∈ u.shore
  apart {z} :
    z.1 ∈ w.W → (s).Active i z →
    ∀ k, u.start ≤ k.castSucc → k < i → (u.jar k).reed.weak → ¬(s).Active k z

def Ready (n : Node J) : Prop :=
  ∀ i, u.start ≤ i.castSucc → i.succ ≤ n → u.Step b l t a i

/-- Spliced into a batch, with blank prior slots on shore. -/
structure Embedded (B : Batch w.Sym J) (x : Rack I J) (n : Node J) : Prop where
  prior (k : Slot J) : k.castSucc < u.start → ∃ c : SingleAngleGeometry w, c.Rep s B k
  blank {z} : z.1 ∈ w.W → z.1 ∈ u.shore →
    ∀ k, k.castSucc < u.start → ¬(s).Active k z
  inside (k : Slot J) : u.start ≤ k.castSucc → k.succ ≤ n →
    B.m k = (u.jar k).m (x k) ∧ (u.jar k).cup.Rep s B k

/-- Cheap root stress with log-price `p`. -/
structure Audible (v : DifferentialLayer.Mat3 w.Sym) (p : ℝ) : Prop where
  loc : DifferentialLayer.MPred ((s).stack.compactAt 0) v
  bound : l.stock.S.B v p

/-- Properties of the net offset at the cut. -/
structure TideFacts (n : Node J) : Prop where
  dormant {x} :
    u.Legal b n x → ∀ {z}, z.1 ∈ w.W → z.1 ∉ u.shore → ∀ t ∈ w.U,
    w.pathF z (u.tide x n) t = 0
  pref {x} :
    u.Legal b n x → DifferentialLayer.DPred ((s).stack.pref n) (u.tide x n)
  F {x} : u.Legal b n x → l.stock.F.B (u.tide x n) a
  lip {x y p} : u.Legal b n x → u.Legal b n y →
    (∀ i, u.start ≤ i.castSucc → i.succ ≤ n →
      ∀ z ∈ b.S, ‖x i z - y i z‖ ≤ Real.exp p) →
    l.stock.F.B (u.tide x n - u.tide y n) (p + a)
  disc {x : 𝓡 → Rack I J} :
    (∀ z : 𝓡, ‖z‖ < 1 → u.Legal b n (x z)) →
    (∀ i, u.start ≤ i.castSucc → i.succ ≤ n → b.DiscKnurl (fun z => x z i)) →
    Disc (fun z => u.tide (x z) n)

/-- Properties at a slot of a ready island. -/
structure Facts (i : Slot J) : Prop where
  suits {x F} :
    u.Legal b i.castSucc x →
    DifferentialLayer.DPred ((s).stack.pref i.castSucc) F →
    (∀ {z}, z.1 ∈ w.W → z.1 ∈ u.shore → ∀ t ∈ w.U,
      w.pathF z F t = w.pathF z (u.ref x i.castSucc) t) →
    (u.jar i).cup.Suits s i F
  embedded {B x} :
    u.Legal b i.succ x →
    u.Embedded b B x i.succ →
    lead (s).stack B i = u.offer i (x i)
  blast {x p} : b.Ratchet i x → (∀ z ∈ b.S, ‖x z‖ ≤ Real.exp p) →
    Audible b l (u.blast i x) (p + t.total)
  reply {x p} : b.Ratchet i x → (∀ z ∈ b.S, ‖x z‖ ≤ Real.exp p) →
    Audible b l (u.reply i x) (p + t.total)
  offer {x} : b.Legal i x → Audible b l (u.offer i x) t.total
  reply_zero : u.reply i 0 = 0
  congr {x y} : b.Nice x → b.Nice y → Set.EqOn x y b.S →
    u.offer i x = u.offer i y
  reply_move {x y} : b.Ratchet i x → b.Ratchet i y → ∀ c : 𝓡,
    u.reply i (x + c • y) = u.reply i x + c • u.reply i y
  disc {x : 𝓡 → Knurl I} :
    (∀ z : 𝓡, ‖z‖ < 1 → b.Legal i (x z)) → b.DiscKnurl x →
    Disc (fun z => u.offer i (x z))

/-! ## Advancing -/

section
variable {u b l t a} {i : Slot J} {m n : Node J}

theorem Facts.offer_zero (h : u.Facts b l t i) : u.offer i 0 = u.blast i 1 := by
  rw [Isle.offer, h.reply_zero, add_zero]

theorem Facts.transact (h : u.Facts b l t i) {x y} (hx : b.Ratchet i x)
    (hy : b.Ratchet i y) (c : 𝓡) :
    u.offer i (x + c • y) = u.offer i x + c • u.reply i y := by
  rw [Isle.offer, Isle.offer, h.reply_move hx hy c, add_assoc]

theorem Ready.mono (h : u.Ready b l t a m) (hle : n ≤ m) : u.Ready b l t a n :=
  fun j h₁ h₂ => h j h₁ (h₂.trans hle)

theorem Legal.mono {x} (h : u.Legal b m x) (hle : n ≤ m) : u.Legal b n x :=
  fun j h₁ h₂ => h j h₁ (h₂.trans hle)

theorem ready_of_le (h : n ≤ u.start) : u.Ready b l t a n :=
  fun _ h₁ h₂ => (Fin.castSucc_lt_succ.not_ge ((h₂.trans h).trans h₁)).elim

theorem ready_start : u.Ready b l t a u.start := ready_of_le le_rfl

theorem Ready.step (h : u.Ready b l t a i.castSucc) (h' : u.Step b l t a i) :
    u.Ready b l t a i.succ := by
  intro j h₁ h₂
  by_cases he : j = i
  · exact he.symm ▸ h'
  · exact h j h₁ (Fin.succ_le_castSucc_iff.mpr ((Fin.succ_le_succ_iff.mp h₂).lt_of_ne he))

end

variable {i : Slot J} (x : Rack I J)

theorem tide_of_le {n} (h : n ≤ u.start) : u.tide x n = 0 :=
  Finset.sum_eq_zero fun _ hi =>
    have ⟨h₁, h₂⟩ := (Finset.mem_filter.mp hi).2
    (Fin.castSucc_lt_succ.not_ge ((h₂.trans h).trans h₁)).elim

@[simp] theorem tide_start : u.tide x u.start = 0 := u.tide_of_le x le_rfl

theorem tide_succ (hi : u.start ≤ i.castSucc) :
    u.tide x i.succ = u.tide x i.castSucc + (u.jar i).offset (x i) := by
  have he : u.reach i.succ = insert i (u.reach i.castSucc) := by
    ext j
    simp only [reach, Finset.mem_filter_univ, Finset.mem_insert,
      Fin.succ_le_succ_iff, Fin.succ_le_castSucc_iff]
    constructor
    · rintro ⟨hj, hle⟩
      exact hle.eq_or_lt.imp_right (fun h => ⟨hj, h⟩)
    · rintro (rfl | ⟨hj, h⟩)
      · exact ⟨hi, le_rfl⟩
      · exact ⟨hj, h.le⟩
  unfold tide
  rw [he, Finset.sum_insert (by simp [reach, Fin.succ_le_castSucc_iff]), add_comm]

@[simp] theorem ref_start : u.ref x u.start = u.base := by simp [ref]

theorem ref_succ (hi : u.start ≤ i.castSucc) :
    u.ref x i.succ = u.ref x i.castSucc + (u.jar i).offset (x i) := by
  unfold ref
  rw [u.tide_succ x hi, add_assoc]

end Isle
end

/-!
## Purse for aperture dials

Actuator budget. One speed per slot; at speed zero differences are
required to vanish over the banner (no conditions off the workspace).
Plot: pointwise disc, likewise over the banner.
-/

namespace Banner

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}
variable (b : Banner I J) (speed : Fin (J + 1) → ℝ)

def wallet : AnalyticGauge (Rack I J) where
  B x r := ∀ i, b.Ratchet i (x i) ∧ ∀ z ∈ b.S, ‖x i z‖ ≤ speed i * r
  Plot x := ∀ i, b.DiscKnurl (fun t => x t i)

end Banner

/-!
## Leading stress billing

Paper III (§RO recipe application). Evaluate the explicitly programmed
term of an island (`blast`, thus `offer` and `reply`). For the atom
rule we use (cf. RO3 and §RD.l):

* weights — mean of product of angular functions, where single-angle
  factors have known integral;
* stroke chain — start with the stress per unit scalar launch
  (wavelength squared removed); transmit through previous slots.

Precisely, at a fixed label, the integrand of the angle average is the
transmitted stress times a multiplier q. For reply that is the dial
increment; for the static stress it is 1.

* Split multiplier into atoms, with near-internal dependence.
  Equality of multipliers only needed where emission amplitude
  is nonzero!
* Show weight per atom: mean of q times squared amplitude.
* Where both q and amplitude are nonzero, show the stroke chain for
  this atom, independent of angles to the extent its final output is
  independent.
* Sum the outputs times weights. No separate near-internality
  requirement on the atom output assignments, which are playing the
  role of known scripts.
-/

open Set
open scoped Matrix

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]

namespace Isle

export Masks (Weight mean)

namespace Weight
export Masks.Weight (const mode scale)
end Weight

variable {J : ℕ} {w : World I}

/-- Unit terminal stress of an instantaneous stroke. -/
def unit (s : Stroke) (t : 𝓡) : AsymptoticMatrix3 :=
  let v := s.F t *ᵥ (s.L t *ᵥ asymptoticUnitVec 2)
  Matrix.vecMulVec v v

variable (u : Isle w J) (i : Slot J)

def amp : Knurl I := (u.jar i).reed.v

/-- Stroke and deformation rate at zero dial. -/
def stroke := (u.jar i).cup.stroke ((u.jar i).m 0)
def rate (z : Venue I) := w.pathM z (u.jar i).cup.F.2

/-- Current payout through slots down to node n in this island
equals squared amplitude at slot i times S. -/
def Pays (z : Venue I) (n : Node J) (S : 𝓡 → AsymptoticMatrix3) : Prop :=
  ∀ t ∈ w.U, w.pathM z (u.roll i n) t = u.amp i z ^ 2 • S t

/-- Chain rules at a position where the voice is nonzero. -/
structure Chain (b : Banner I J) (z : Venue I) : Prop where
  active : (b.staff w).Active i z
  congr {n S T} : u.Pays i z n S → EqOn S T w.U → u.Pays i z n T
  terminal :
    (u.stroke i z).Flat w.U (u.rate i z) →
    u.Pays i z i.castSucc (unit (u.stroke i z))
  blank {k} :
    u.start ≤ k.castSucc → k < i →
    (¬(b.staff w).Active k z ∨ ∀ t ∈ w.U, (u.stroke k z).n t = 0) →
    ∀ {S}, u.Pays i z k.succ S → u.Pays i z k.castSucc S
  via {k} :
    u.start ≤ k.castSucc → k < i →
    (b.staff w).Active k z →
    ∀ {op}, (u.stroke k z).Solver w.U w.start (u.rate k z) op →
    ∀ {S}, u.Pays i z k.succ S →
    u.Pays i z k.castSucc ((u.stroke k z).via op w.start S)
  pass {k} :
    u.start ≤ k.castSucc → k < i →
    (b.staff w).Active k z →
    (u.stroke k z).Flat w.U (u.rate k z) →
    ∀ {S}, u.Pays i z k.succ S →
    u.Pays i z k.castSucc ((u.stroke k z).pass w.start S)

variable (x : AsymptoticVector3)

/-- Billing q times transmitted stress, after averaging. -/
structure Bill (q : (I → 𝓡) → 𝓡) (S : 𝓡 → AsymptoticMatrix3) : Prop where
  ni : NearlyInternalOn q univ
  avg : ∀ t ∈ w.U, mean (fun θ => q θ • w.pathM (x, θ) (u.sound i) t) = S t

/-- Billing rules at one label. -/
structure Book (b : Banner I J) : Prop where
  chain (θ) : u.amp i (x, θ) ≠ 0 → u.Chain i b (x, θ)
  atom {q c S} :
    NearlyInternalOn q univ →
    Weight (fun θ => q θ * u.amp i (x, θ) ^ 2) c →
    (∀ θ, q θ ≠ 0 → u.amp i (x, θ) ≠ 0 → u.Pays i (x, θ) u.start S) →
    u.Bill i x q (fun t => c • S t)
  sum {L : Type} (l : Finset L) {q : L → (I → 𝓡) → 𝓡} {S : L → 𝓡 → AsymptoticMatrix3} :
    (∀ h ∈ l, u.Bill i x (q h) (S h)) →
    u.Bill i x (fun θ => ∑ h ∈ l, q h θ) (fun t => ∑ h ∈ l, S h t)
  isum (a a' : 𝓡) {q : 𝓡 → (I → 𝓡) → 𝓡} {S : 𝓡 → 𝓡 → AsymptoticMatrix3} :
    NearlyInternalOn (fun p => q p.1 p.2) (irange a a' ×ˢ univ) →
    (∀ h ∈ irange a a', u.Bill i x (q h) (S h)) →
    u.Bill i x (fun θ => isum a a' fun h => q h θ)
      (fun t => isum a a' fun h => S h t)
  congr {q q' S S'} :
    u.Bill i x q S → NearlyInternalOn q' univ →
    (∀ θ, u.amp i (x, θ) ≠ 0 → q θ = q' θ) →
    EqOn S S' w.U →
    u.Bill i x q' S'
  collect {v S} :
    b.Nice v → u.Bill i x (fun θ => v (x, θ)) S →
    ∀ θ, EqOn (w.pathM (x, θ) (u.blast i v)) S w.U

class Theory : Prop where
  tide [Scale] {I : Type} [Fintype I] [DecidableEq I]
      {w : World I} {J} {u : Isle w J} {b : Banner I J} {l t a n} :
    u.Ready b l t a n → b.Heading l → u.TideFacts b l a n
  slot [Scale] {I : Type} [Fintype I] [DecidableEq I]
      {w : World I} {J} {u : Isle w J} {b : Banner I J} {l t a} {n} :
    u.Ready b l t a n →
    ∀ {i}, u.start ≤ i.castSucc → i.succ ≤ n → u.Facts b l t i
  book [Scale] {I : Type} [Fintype I] [DecidableEq I]
      {w : World I} {J} {u : Isle w J} {b : Banner I J} {l t a n} :
    u.Ready b l t a n →
    ∀ {i}, u.start ≤ i.castSucc → i.succ ≤ n →
    ∀ {x}, x ∈ w.W → u.Book i x b

alias Ready.tide := Theory.tide
alias Ready.slot := Theory.slot
alias Ready.book := Theory.book

end Isle
end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
