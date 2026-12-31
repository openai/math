module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Good
public import OAI.CategoryTheory.Langlands.Aud.SeatPack
public import OAI.NumberTheory.Langlands.Under
import OAI.NumberTheory.Langlands.AF.ExtendsNaturals.Naturals
import OAI.NumberTheory.Langlands.ResolveLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodProbe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LiftBundle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleTI
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.FunctorStrict
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent

/-!
# Square of limit functors on the good categories
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}


open Filter

variable {L : Arith}

namespace GoodSeq

private theorem extend_TI {D : Ac} [Abel D] [Tensor D] [TensorRightExact D]
    [∀ i, Coherent (R i)]
    {h : GoodClosed U R} {k : UIClosed U R}
    {F G : TFun (GoodSeq h) D} (f : RightExact F.toAF) (g : RightExact G.toAF)
    (e : TI ((h.ofBundle k).seq F) ((h.ofBundle k).seq G)) :
    ∃ p : TI F G, ∀ X, p.app ((h.ofBundle k) X) = e.app X := by
  have ef : (inclusion h k).ExtendsNaturals (RightExact (D := D)) := {
    ext _ _ hf _ α β eq := AT.ext fun _ => (hf.probed k).jointly fun _ => by
      rw [α.natural, β.natural, eq]
    lift _ _ hf _ := (hf.probed k).lift }
  obtain ⟨u,hu⟩ := ef.lift_iso f g e.toAI
  obtain ⟨p,rfl⟩ := TI.of_pre u e hu fun X =>
    let ⟨_,_,a,b,hp⟩ := exists_presentation k X
    ⟨_,b,(f.ses (v := (inclusion h k).map a) hp).2⟩
  exact ⟨p,hu⟩

end GoodSeq

@[instance_reducible]
def GoodModel.aud {p : Passage U R L} (m : GoodModel p) :
    Aud U.f (fun i => (R i).C) L.C where
  s := m.closed.sub
  t := m.f
  congr _ _ := m.cong

variable [Serre.Available.{0}]
namespace ALim
variable {T : Arith} {s : Map T L} (l : ALim U R s) {X Y Z : GSeq U R}

include l in
theorem g_cong (a b : Mor X Y) (h : ∀ᶠ i in U.f, playerCoord a i = playerCoord b i) :
    l.g.map a = l.g.map b := by
  rw [← l.under_q_map, ← l.under_q_map]
  let p := plan U R
  exact congrArg _ (p.map_congr_ae (p.q X) (p.q Y) h)

theorem g_short {a : Mor X Y} {b : Mor Y Z}
    (h : ∀ᶠ i in U.f, ShortExactA (playerCoord a i) (playerCoord b i)) :
    ShortExactA (l.g.map a) (l.g.map b) := by
  rw [← l.under_q_map, ← l.under_q_map]
  let p := plan U R
  exact l.under_exact (p.map_short (p.q X) (p.q Y) (p.q Z) h)

@[instance_reducible]
def aud : Aud U.f (fun i => (R i).G) L.G where
  s := U.seqSub _
  t := l.g
  congr := l.g_cong

end ALim

namespace GoodModel

variable {l : ALim U R (Map.id L)} (m : GoodModel l.pass)

theorem aud_restrict : m.aud.Restricts l.aud (fun i => (R i).ηT) := by
  intro X
  obtain ⟨c,h⟩ := exists_gt (L.rank (L.η (m.f X)))
  exact ⟨c,(m.rank X).eventually (ge_mem_nhds h)⟩

@[instance_reducible]
def seqFiber : TFun (GoodSeq m.closed) (GSeq U R) :=
  m.aud.restrict l.aud _ m.aud_restrict

private theorem seq_iso :
    Nonempty (TI ((m.closed.ofBundle l.closed).seq m.seqFiber) l.closed.genT) := by
  refine ⟨{ app := fun X => (U.seqSub _).liftIso (Ac.piIso
              (fun i => ((R i).genFiberTI).app (UISeq.bd X i)))
            natural := ?_, mul := ?_, unit := ?_ }⟩
  · intro X Y f
    exact (U.seqSub _).incl_faithful (Mor.pi_ext fun i =>
      (R i).genFiberTI.natural ((l.closed.sub.incl.map f).coord i))
  · intro X Y
    exact (U.seqSub _).incl_faithful (Mor.pi_ext fun i =>
      (R i).genFiberTI.mul (UISeq.bd X i) (UISeq.bd Y i))
  · exact (U.seqSub _).incl_faithful (Mor.pi_ext fun i => (R i).genFiberTI.unit)

private theorem ui_iso :
    Nonempty (TI ((m.closed.ofBundle l.closed).seq (m.seqFiber.seq l.g))
      ((m.closed.ofBundle l.closed).seq (m.f.seq L.ηT))) := by
  let p := l.pass.bundleT
  have i : Nonempty (TI (p.seq L.genT) (l.closed.genT.seq l.g)) := by
    change Nonempty (TI ((l.b.seq (Map.id L).bundleT).seq L.genT) _)
    rw [TFun.seq_assoc]
    exact ⟨(TI.pre l.b (Map.id L).bundleGenTI).trans
      (l.fiber.copyEnds (TFun.seq_assoc ..) rfl)⟩
  obtain ⟨i⟩ := i
  obtain ⟨e⟩ := m.seq_iso
  rw [← TFun.seq_assoc, ← TFun.seq_assoc _ m.f]
  exact ⟨(e.post l.g).trans <| i.symm.trans <|
    ((TI.pre p L.genFiberTI).copyEnds (TFun.seq_assoc ..).symm rfl).symm.trans
      (m.iso.post L.ηT)⟩

theorem aud_square :
    Nonempty (m.aud.Square l.aud (fun i => (R i).ηT) L.ηT) := by
  obtain ⟨i⟩ := m.ui_iso
  have := l.coherent_src
  have src : GoodSeq.RightExact (m.seqFiber.seq l.g).toAF := {
    congr h := l.g_cong _ _ (h.mono fun i hi => congrArg (R i).η.map hi)
    ses {_ _ _ v w} h :=
      let t := l.g_short (a := m.seqFiber.map v) (b := m.seqFiber.map w)
        (h.mono fun i hi => (R i).exact hi)
      ⟨t.exact,t.epic⟩ }
  have dst : GoodSeq.Exact m.f.toAF := ⟨m.cong,m.mono,m.ses⟩
  obtain ⟨e,_⟩ := GoodSeq.extend_TI src (dst.right.seq L.exact.rightExact) i
  exact ⟨⟨m.aud_restrict,e⟩⟩

end GoodModel
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
