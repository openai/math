module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh.Snow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Row
import OAI.NumberTheory.Langlands.LatticeModifications.TillLink

/-!
# Sampling from strand and funded stencil
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh

open LatticeModifications PIT Lab _root_.CategoryTheory DG _root_.Filter

variable {I J D ι : Type} [AddCommGroup D] {S : I → Type} {M : Machine J}
  {p : ∀ i, S i → J} {U : UFrame I}

open Probe

def StableHeading (s : Sleigh U M p D ι) : Prop :=
  ∀ x d, s.head.live x d → ∀ᶠ v in nhds 0,
    s.flat.hedge.st.F.supports v → 0 ≤ v → s.head.live (x + v) d

variable {σ : Type} [Fintype σ] {d : σ → ℕ}
    {L : Lab ι}

/-- Abacus is usable for the station and permit policy. -/
structure Funded (L : Lab ι) (n : ℕ) (x : Stencil σ ι)
    (X : Lobby M D ι) (a : Abacus M D (Line ℚ d)) (f : Allow M D) : Prop where
  polished : X.full.Polished L n
  valid : a.Valid X.full x 1 (.id _)
  safe : (fullLeg X.full a f).Safe
  enters : x.route.Enters (orthant σ) X.full.test.cone

-- Control projection unfolding for scene models
set_option backward.isDefEq.lazyProjDelta false

variable [CastLaw] [CanvasLaw] [Test.RFLaw] [PackLaw] [PileLaw]
    [Serre.Available.{0}] [U.CI]

theorem timely_strand
    {s : Sleigh U M p D ι} {a : Abacus M D (Line ℚ d)} {x : Stencil σ ι} {n : ℕ}
    {f : Allow M D} {g : ∀ i, Allow (M.retake (p i)) D}
    (v : s.clip.Valid) (z : s.StableHeading)
    (c : x.Covers L)
    (h : Funded L n x s.flat a f)
    (j : ∀ᶠ i in U.f, Funded L n x (s.row i) (a.retake (p i)) (g i))
    (w : Strand U p (fullLeg s.flat.full a f).desk
      (fun i => (fullLeg (s.row i).full (a.retake (p i)) (g i)).desk)) :
    s.Timely L :=
  let t : Tapestry s.clip s.head s.flat.full (fun i => (s.row i).full) a f g :=
    ⟨v,h.safe,j.mono fun _ i => i.safe,z⟩
  timely (t.panes w) w.scales v c (h.valid.high h.polished.toStocked h.enters)
    tendsto_const_nhds h.polished (j.mono fun _ i => i.polished)
    h.valid (j.mono fun _ i => i.valid)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh
