module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Blink
public import OAI.NumberTheory.Langlands.LatticeModifications.FaceTime

/-! Find snapshot with aligned widths. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications PIT Supply Cuisine Emission

open Lab Filter Probe
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ} {c : Seal.Mode}
variable {F : Face} {m : S.Records} {n : T.Records} {r : ℝ}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {st : Stencil σ F}

/-- Bare sparse graph. -/
abbrev branch (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records) :=
  (x.lot U F m).core.seeds F.plainHead.eff
abbrev gather (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records) :
    (branch x U F m).Map (program x U F m).seeds :=
  (x.lot U F m).take F.plainHead.eff
abbrev sends (a : (k.projector F m n).Admits) : Signal (branch x U F m) (branch y V F n) :=
  a.signal F.plainHead.eff

theorem float_width {L : Daylot σ} (d : x.Floatwheel p m L)
    (stamp : Stamp (x.machine m)) (v : seed x U F m) (t : Line ℚ L.degree) :
    ((Abacus.mk stamp d.ruler).plate (program x U F m) v t).tag.width =
      0 + v.1.val.width + L.width t.level := by
  change 0 + v.1.val.width + (d.ruler.tag t).width = _
  rw [d.tag_net]
  rfl

def FlatSnap (z : k.Snapshot F m n r d st) :=
  ∀ (a : (k.projector F m n).Admits) (v : (branch x U F m).Obj) (t),
    (z.src.plate (program x U F m) ((gather x U F m).obj v) t).tag.width =
    (z.tgt.plate (program y V F n) ((gather y V F n).obj ((sends a).v v)) t).tag.width

theorem even_snap [PairMintLaw] [Forge.DialLaw]
    (h : k.Air p q s F m n r) {L : Daylot σ} (ok : L.Ok F s) :
    ∃ z : k.Snapshot F m n r L.degree (L.stencil F), FlatSnap z := by
  obtain ⟨blink⟩ := h.blink ok
  obtain ⟨cue⟩ := h.couplet
  refine ⟨blink.snap h cue, ?_⟩
  intro a v t
  exact (float_width blink.src cue.src ((gather x U F m).obj v) t).trans
    (float_width blink.tgt cue.tgt ((gather y V F n).obj ((sends a).v v)) t).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
