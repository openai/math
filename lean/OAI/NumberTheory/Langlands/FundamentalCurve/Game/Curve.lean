module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OrdersCurve
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.StageFiber
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Approved
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Retained

/-!
# The setups on the curve

We only need X, C and powers of C (including C in the unrestricted site).
Use X in modes of different approval sets. In particular:

* `xSetup` uses all approved clock components (intrinsic to X).
* `xVia` restricts approvals from C. It is a tool to compare Ω sections with C.
  Indeed X has a display map to C, via the unary label. Denominators as
  well as approvals match upon restriction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open CategoryTheory Sites Context Forms HeckeLFunctions
open scoped CompactlySupported

variable {k : Type} [Field k] {G : Ground} (g : Game G k) (r : Bool)
  {A : Arena G} (s : Scores A g.R) (o : G.Retained)

/-- Map X to C. -/
abbrev enter : DisplayMap (g.stack (free G.Z 1)) ((g.curve r).stage true (free G.Z 1)) :=
  ((g.curve r).returnHome (fun X => g.good_close r (fun i j => by
    rw [Subsingleton.elim i j]) X)).comp ((g.curve r).quot _)

/-- Numbered open complements of retained loci on X. -/
def xMarks : Markings (g.stack (free G.Z 1)) :=
  fun i => (g.xOrders s).patch (o.slot i)

/-- Numbered open complements of retained loci on C. -/
def cMarks : Markings ((g.curve r).stage true (free G.Z 1)) :=
  fun i => (g.yOrders r s true).patch (o.slot i)

/-- Approvals on X via C. -/
abbrev viaAp : Approvals (g.stack (free G.Z 1)) :=
  (g.cMarks r s o).approvals.restrict (g.enter r)

/-- Approvals on a power, using some leg. -/
def powAp (n : ℕ) : Approvals ((g.curve r).stage true (free G.Z n)) :=
  Approvals.union fun i : Fin n => (g.cMarks r s o).approvals.restrict
    ((g.curve r).sub true (coord _ i).toOne)

/-- Setup on X in any mode. -/
abbrev xMode (α) := (g.xOrders s).setup α

/-- Intrinsic setup on X. -/
abbrev xSetup := g.xMode s (g.xMarks s o).approvals

/-- Setup on X via C. -/
abbrev xVia := g.xMode s (g.viaAp r s o)

/-- Intrinsic setup on C. -/
abbrev cSetup := (g.yOrders r s true).setup (g.cMarks r s o).approvals

/-- Setup on a power of C. -/
abbrev powerSetup (P : Permission G.Z) :=
  (g.powerOrders r s true P).setup (g.powAp r s o _)

variable {g s}

lemma mem_powAp (r : Bool) (o : G.Retained) {n : ℕ} (X c) :
    c ∈ (g.powAp r s o n).approved X ↔
      ∃ i, c ∈ (g.cMarks r s o).approvals.approved
        (((g.curve r).sub true (coord _ i).toOne).obj X) :=
  Set.mem_iUnion

lemma powAp_one (r : Bool) (o : G.Retained) (X) :
    (g.powAp r s o 1).approved X = (g.cMarks r s o).approvals.approved X := by
  have he (i : Fin 1) : (coord (free G.Z 1) i).toOne = 𝟙 _ :=
    Context.hom_ext (fun j => by rw [Subsingleton.elim j i]; rfl)
  ext c
  rw [mem_powAp]
  constructor
  · rintro ⟨i,h⟩
    rw [he i, Frame.sub_id] at h
    exact h
  · intro hc
    use 0
    rw [he 0, Frame.sub_id]
    exact hc

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
