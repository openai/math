module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Solver
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Arena.ProbeLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Arms
public import OAI.NumberTheory.Langlands.TFun.Coeff
import OAI.NumberTheory.Langlands.ChangeCoeff
import OAI.NumberTheory.Langlands.ActionA.RestrictCoherent
import OAI.NumberTheory.Langlands.ActionA.RankRestrict
import OAI.NumberTheory.Langlands.LawObservations

/-!
# Realization from a solver

Two applications:
* HC (single arena).
* Externality across two arenas.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open Law

variable {N I L A K E : Ac.{0}} [Tensor N] [Tensor I] [Tensor L]
    [Tensor K] [Tensor E]
    {i : TFun N I} {l : TFun N L}
    {k : Arena i l K} {e : Arena i l E}

noncomputable def Arena.Compatible.fmt {a : Arm k.wire e.wire}
    (h : k.Compatible e a) {ι : Type} (q : Probe i l ι) :
    Fmt.Iso ((q.fmt k).map a.leg.toAF) (q.fmt e) :=
  ⟨a.link.app _,a.link.app _,fun j =>
    ((a.cast_sq (k.sub.eval (q.word j))).symm.trans
      (congrArg _ (h.eval (q.word j))))⟩

theorem Arena.Compatible.response {a : Arm k.wire e.wire}
    (h : k.Compatible e a)
    {ι κ : Type} [Fintype ι] (q : κ → Probe i l ι)
    {D : Ac.{0}} [Abel D] [Measured D] (S : ActionA D E) (p : Fmt D ι) :
    k.response q (S.restrict a.leg).toBiAF p = e.response q S.toBiAF p :=
  Reply.ext rfl rfl fun t => (len _).respectsSplit.sq _ _
    (Fmt.pair_iso S.toBiAF (.refl p) (h.fmt (q t)))

variable [Abel K] [Measured K] [TensorMeasured K] [AllLengths K]
    [Tensor A] [Abel A] [Measured A]
    [PortExtension] [Calc]

theorem Solver.hc [EnvelopeAPI] [TensorMeasured A] {j : TFun A K}
    (h : Solver j k k) (d : k.field.Detects) (hj : j.ArrowCofinal) : j.HC := by
  apply TFun.MeasuredHC.hc _ hj
  intro D _ _ S m c r
  let P : Bench K := ⟨_,_,c,m⟩
  exact k.criterion d S m (fun q _ hx => h q P r hx)

variable {B : Ac.{0}} [Tensor B] [Abel B] [Measured B]
    [Abel E] [Measured E] [TensorMeasured E]

theorem Solver.external {j : TFun A B} {b : Arena i l B}
    (h : Solver j b k) (d : k.field.Detects)
    {v : Arm b.wire e.wire} {w : Arm k.wire e.wire}
    (v' : b.Compatible e v) (w' : k.Compatible e w)
    (mv : v.leg.toAF.Scales 1) (mw : w.leg.toAF.Scales 1)
    (r : (j.seq v.leg).External) : w.leg.External := by
  let S := ActionA.regular E
  have c : S.Coherent := ActionA.regular_coherent E
  have m : S.IsMeasured := ActionA.regular_isMeasured E
  let P : Bench B := ⟨E,_,c.restrict v.leg,m.restrict mv⟩
  apply k.criterion d _ (m.restrict mw)
  intro ι κ _ _ q X hx x
  rw [w'.response, ← v'.response]
  exact h q P r hx x

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
