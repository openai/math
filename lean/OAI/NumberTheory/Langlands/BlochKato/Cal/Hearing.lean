module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Calibrated
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Exposure
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Channels
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Reaction

/-!
# Hearing a calibrated circuit

Main interface of the wiring theorem. Besides the hearing theorem, use:

* the channel table, for scalar and representation wires;
* `ExposureLaw` for J convergence, analytic laws;
* `Compression` with the dockable statements, for reaction bounds on
  arbitrary circuit readings without full rank hypotheses.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open EN Lab Probability.Langlands.Cov Filter

variable {I : Type} {X : I → Geo finiteKit} {Ω : I → Type}

/-- The album of snapshot rewards on all stacks. -/
def photo {κ : Type} {E : κ → Type} {W : I → Type}
    [∀ i, CommRing (W i)] [∀ i, Finite (W i)]
    (U : UFrame I) (r : ℝ) (c : Tapestry E W X)
    (e : ∀ i, Eye (X i) (Ω i)) (w : ∀ i, Ω i) : Album W E where
  j S := snapshot U r e w (fun i => c i S)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {D : Hub} (P : Pattern C D)
  (U : UFrame I) (k : I → ℕ) (r : ℝ)
  (pick : Crayon D k) (c : Loom P k X)
  (e : ∀ i, Eye (X i) (Ω i)) (w : ∀ i, Ω i)
  (L : LegList C k)

/-- Inputs to wiring at a phase family. May use any request list, e.g.
on axes the empty list. No pattern validity etc. needed. -/
structure Hears : Prop where
  resolves : ∀ᶠ i in U.f, Resolves (e i)
  weighs : Weighs U.f r c
  atSite : WeighsAt U.f r c e w
  base : BaseTable P k U.f pick (fun S T => Binds U.f c S T)
  leg {g z} : L g z → LegTable P k (fun S T => RingsAt U.f r c e w S T) g z

/-- Circuit and docking conclusions. -/
structure Heard : Prop where
  fulfills : (photo U r c e w).Fulfills (P.circuit U k pick L)
  dock {m : Type} [Fintype m] [DecidableEq m] (S : Stack P.shape m) :
    Dockable X r (P.circuit U k pick L) S
      (snapshot U r e w (fun i => c i S)) (fun _ => Port.std)
  dock_right {m : Type} [Fintype m] [DecidableEq m] (S : Stack P.shape m)
      {A : I → Lab finiteKit} (x : ∀ i, State (X i) (A i)) :
    Dockable X r (P.circuit U k pick L) S
      (snapshot U r e w (fun i Q => x i ⊗ₑ c i S Q)) (fun _ => Port.right)
  dock_gate {m : Type} [Fintype m] [DecidableEq m] (S : Stack P.shape m)
      {A B : I → Lab finiteKit} (x : ∀ i, State (X i) (A i))
      (g : ∀ i, Gate ((A i).prod (Strip (D.W (k i)) m)) (B i)) :
    Dockable X r (P.circuit U k pick L) S
      (snapshot U r e w (fun i Q => push (g i) (x i ⊗ₑ c i S Q)))
      (fun i => Port.right.pull (g i).symm.toEquiv)

/-- The wiring theorem for calibrated charts. -/
class Hearing : Prop where
  heard {K I : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {X : I → Geo finiteKit} {Ω : I → Type}
    {C : Reel K} {D : Hub} {P : Pattern C D}
    {U : UFrame I} {k : I → ℕ} {r : ℝ}
    {pick : Crayon D k} {c : Loom P k X}
    {e : ∀ i, Eye (X i) (Ω i)} {w : ∀ i, Ω i}
    {L : LegList C k} (h : Hears P U k r pick c e w L) :
    Heard P U k r pick c e w L

variable {P U k r pick c e w L}
variable (h : Hears P U k r pick c e w L)

namespace Hears

include h

theorem wordRate : WordRate U.f X r (fun i => D.W (k i)) :=
  ⟨h.weighs.pos,h.weighs.rate⟩

theorem heard [Hearing] : Heard P U k r pick c e w L :=
  Hearing.heard h

variable {m : Type} [Fintype m] [DecidableEq m] (S : Stack P.shape m)

theorem exposure : Exposure U r e w (fun i => c i S) where
  resolves := h.resolves
  pos := h.weighs.pos
  metric := h.weighs.metric S
  solar P Q _ hs := h.atSite S P Q hs tendsto_const_nhds

theorem reaction [Hearing] [Compression] {t d}
    (fit : Fits U.f X (fun _ => Port.std) t d) :
    Reaction (P.circuit U k pick L) S (fun _ => Port.std) t d
      (snapshot U r e w (fun i => c i S) t) :=
  Compression.reaction h.wordRate (h.heard.dock S) fit

variable {A B : I → Lab finiteKit} (x : ∀ i, State (X i) (A i))

theorem reaction_right [Hearing] [Compression] {t d}
    (fit : Fits U.f X (fun _ => Port.right) t d) :
    Reaction (P.circuit U k pick L) S (fun _ => Port.right) t d
      (snapshot U r e w (fun i Q => x i ⊗ₑ c i S Q) t) :=
  Compression.reaction h.wordRate (h.heard.dock_right S x) fit

theorem reaction_gate [Hearing] [Compression]
    (g : ∀ i, Gate ((A i).prod (Strip (D.W (k i)) m)) (B i)) {t d}
    (fit : Fits U.f X (fun i => Port.right.pull (g i).symm.toEquiv) t d) :
    Reaction (P.circuit U k pick L) S (fun i => Port.right.pull (g i).symm.toEquiv) t d
      (snapshot U r e w (fun i Q => push (g i) (x i ⊗ₑ c i S Q)) t) :=
  Compression.reaction h.wordRate (h.heard.dock_gate S x g) fit

end Hears

end OAI.NumberTheory.Langlands.BlochKato.Cal
