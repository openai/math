module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Festival
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Runner
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.TicketBooth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.BoundaryProof
import OAI.NumberTheory.Langlands.LMS.Disintegration.JointIntegrate

/-! # Chamber comparison package across hosted spindles -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open CategoryTheory.Langlands

open Arith Persistence Mixed Reel

variable [HaveSun] {B : Base} [Full B.R]

/-- Blade assertion for chorus as generators. -/
structure Gallery {p : Nat.Primes} [IsAlgClosed (C p)] (n : Marking B)
    {a : Params p} (D : Chamber a) (v : B.R.Place) : Prop where
  joint : Rack.Joint D.test v.system (chorus n D v)
  evaluated (e : v.Eval) : Rack.Joint D.test e.system (fun A =>
    (fun x i => v.sections.rep (x i) e) '' chorus n D v A)
  good {A x} : x ∈ chorus n D v A → ∀ i, v.sections.Good (x i)
  ramp {s : Spindle B.R} (w : Hosts p n s) {L : Belt p s} :
    L.Fits a → v.Under (B.place L.b.F (.finite L.b.v)) → ∀ hx,
      D.frozen (L.atPlace v hx) ∈ chorus n D v (L.X.row hx)
  runner {s : Spindle B.R} (w : Hosts p n s) {T : PlaceTower} {P : Portable B T} :
    P.Correct → P.marking ≤ n → ∀ (r : Runner a) {ε}, r.Still ε → (∀ z, D.r z < ε) →
      (fun i => r.measurement P v (r.u (D.location i) (D.height i))) ∈
        chorus n D v (P.row r.rate r.d.lab)

/-- Conclusions available for one large joint marking. -/
structure Pavilion (p : Nat.Primes) [IsAlgClosed (C p)] (n : Marking B) : Prop where
  blade {a : Params p} (D : Chamber a) {v : B.R.Place} (hv : v.SectorOf (B.prime p)) :
    Gallery n D v
  festival [GenericKit.{0}] [SlopeTensor B.R] [(B.prime p).Central]
    (e : (B.prime p).Eval)
    {N : Ac.{0}} [Abel N] [TauDepth N] [Measured N] [LocalCore N]
    [SemTensor N] [TailTensor N] [Subsingleton (Eval N)] [LengthComplete N]
    {F : STFun (B.prime p).Tors N} (h : F.LocalTensor) (k : ∀ X, len N (F X) = e.length X)
    {q} (b : TicketBooth n h e k q) :
    ∃ G : Festival q,
      (∀ V, G.gens V = (q.screen n h e k (Study.line _) V).gens V) ∧
      ∀ {s}, Hosts p n s → ∀ {m}, m ≤ n → G.OpenFor s m e (h.emb e k)

theorem pavilionOf [B.Regular] [GroupingKit B.R] [SolarGrouping B.R] [EvalRank] [Digit.API]
    [Rack.NatTransferWorks.{0,0}] [Rack.TransferAPI.{0,0}]
    {p : Nat.Primes} [IsAlgClosed (C p)] {n : Marking B} (j : n.JointAt p)
    (adm : (Study.line (C p)).Admissible) : Pavilion p n where
  festival e _ _ _ _ _ _ _ _ _ _ h k _ b := seal_booth e h k adm b
  blade D v hv := by
    have dom : (Study.line (C p)).Domain D.box.trunk :=
      ⟨adm, D.box.isOpen_trunk, Set.subset_univ _⟩
    have ev := chorus_joint j dom hv
    refine ⟨v.sections.integrate_joint_rep ev, ev, good_sectorize hv, ?_, ?_⟩
    · intro _ w _ hl u hx
      apply w.ordinary_le j le_rfl dom _
      obtain ⟨_,_,a,_⟩ := w
      exact a.ramp_ordinary hl D hv u hx n
    · intro s w _ _ h l r _ still rad
      apply w.ordinary_le j l dom _
      exact r.measurement_ordinary h (j.mono (l p)) s dom still rad _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
