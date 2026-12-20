module

public import OAI.NumberTheory.EllipticRank.IPC.Slide

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

/-- Bid with viability from reference test. Convenient for repeated extensions. -/
structure Tab (τ : E.Trace) (G X : Exact E.Ω) (x : ℝ) : Prop where
  good : τ.Good G
  bid : τ.Bid none X x
  known : τ.Knows X G

namespace Tab

variable {τ : E.Trace} {G X Y Z : Exact E.Ω} {x y : ℝ} {F : Type} {f : E.Ω → F}

lemma mono (h : Tab τ G X x) (l : x ≤ y) : Tab τ G X y :=
  ⟨h.good,h.bid.mono l,h.known⟩

lemma down (h : Tab τ G X x) (l : Y ≤ X) : Tab τ G Y x :=
  ⟨h.good,h.bid.down l,h.known.down l⟩

lemma append (h : Tab τ G X x) (m : τ.May Y Z y) (l : Z ≤ X)
    (k : τ.Knows Y G) : Tab τ G (X + Y) (x+y) :=
  ⟨h.good,h.bid.use m l,h.known.add k⟩

lemma extendOne (h : Tab τ G X x) (k : τ.Live G f) (l : tap f ≤ X) :
    Tab τ G (X + tap f 1) (x + τ.H G f) :=
  ⟨h.good,h.bid.extendOne (by simpa using h.known) h.good k l,h.known.add (Live.tap k 1)⟩

/-- Stitch something onto this bid. -/
lemma grow (h : Tab τ G X x) (b : τ.Bid none Y y) (m : G.stamp 0 ≤ Y)
    (s : X.Stitch Y Z) (k : τ.Knows Z G) : Tab τ G (X+Z) (x+y) :=

  ⟨h.good,h.bid.preserve b m (by simpa using h.known) s,h.known.add k⟩

end Tab
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
