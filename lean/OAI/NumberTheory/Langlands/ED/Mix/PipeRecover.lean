module

public import OAI.NumberTheory.Langlands.ED.Mix.Device
public import OAI.NumberTheory.Langlands.ED.Mix.PipeExact
public import OAI.NumberTheory.Langlands.ED.Landing
public import OAI.NumberTheory.Langlands.ED.Mix.CircuitRecover
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.LiftOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArrivesBipro

/-!
# Soundness of the pipe kernel
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections Arith
open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
  [RelAPI]

private abbrev many (J : Type) [Finite J] {X A} (a : Bridge p X A) :
    Bridge p (fun i => copies J (X i)) (copies J A) :=
  Bridge.bipro (fun _ : J => a)

private theorem arrival {X A Y B} {a : Bridge p X A} {b : Bridge p Y B}
    {J K : Type} [Fintype J] [Fintype K]
    {r : ∀ i, K → J → RelA (X i).gen (Y i).gen}
    {f : K → J → Mor A.inB B.inB}
    (h : ∀ k j, a.Lifts b (fun i => r i k j) (f k j)) :
    (many J a).Lifts (many K b) (fun i => relMatrix (X i) (Y i) (r i))
      (S.obj.map (bipro.matrix f)) := by
  erw [matrix_sum, AF.map_sum]
  apply Bridge.Lifts.sum
  intro k _
  erw [AF.map_sum]
  apply Bridge.Lifts.sum
  intro j _
  exact (Bridge.arrives_proj (fun _ => a) j).lifts.seq ((h k j).seq
    (Bridge.arrives_incl (fun _ => b) k).lifts)

private theorem diagonal {X A} {a : Bridge p X A}
    (J : Type) [Fintype J]
    {r} {f : Mor A.inB A.inB} (h : a.Lifts a r f) :
    (many J a).Lifts (many J a) (fun i => relDiag J (X i) (r i))
      (S.obj.map (diag J f)) := by
  erw [diag_sum, AF.map_sum]
  apply Bridge.Lifts.sum
  intro j _
  exact (Bridge.arrives_proj (fun _ => a) j).lifts.seq (h.seq
    (Bridge.arrives_incl (fun _ => a) j).lifts)

variable [Division] [PencilExtension.{0}] {d e : Type} [Fintype d] [Fintype e]

public theorem Panel.Laws.sound
    {A : Diagram d S.B} {B : Diagram e S.B}
    {F : Panel A B} {s : Scalar S} (h : F.Laws s)
    (hs : s.target.Effective) (ht : s.target.PreservesTensor)
    {L : Shape d e} (T : Pattern L)
    (D : ∀ i, Pipe L (R i))
    (x : Landing p (fun i => (D i).X) A) (y : Landing p (fun i => (D i).Y) B)
    (hp : ((x.bridge 0).tensor (y.bridge 0)).Lifts ((x.bridge 0).tensor (y.bridge 0))
      (fun i => (D i).p) F.p)
    (hc : ((x.bridge (up L.left)).tensor (y.bridge 0)).Lifts
      ((x.bridge (up L.left)).tensor (y.bridge 0))
      (fun i => (D i).c) (S.obj.map (aid _ - F.q _))) :
    Patch.Sound U (fun i => (D i).patch T)
      (S.rk (S.obj.map (F.E L.cost)).range.obj)
      (S.deg (S.obj.map (F.E L.cost)).range.obj) := by
  let a := (x.bridge 0).tensor (y.bridge 0)
  let b := (x.bridge (up L.left)).tensor (y.bridge 0)
  let c := (x.bridge (up L.left)).tensor (y.bridge (up L.right))
  apply (h.grid T hs ht).circuit.sound_cut
    (a := many Bool a) (b := many T.N b) (c := many Bool c)
    (r := fun i => relDiag Bool (D i).s (D i).p ≫ᵣ (D i).first T)
    (e := fun i => relDiag T.N (D i).m (D i).c)
    (g := fun i => (D i).second T)
  · apply (diagonal Bool (f := F.p) hp).seq
    apply arrival
    intro k j
    exact (x.lifts _).right _
  · have r := diagonal T.N (f := aid _ - F.q _) hc
    rw [diag_compl] at r
    exact r
  · apply arrival
    intro i k
    exact (y.lifts _).left _

end OAI.NumberTheory.Langlands.ED.Mix
