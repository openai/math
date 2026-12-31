module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Refinable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ALim.Retrim
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
import OAI.NumberTheory.Langlands.ArithPortBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful
import OAI.NumberTheory.Langlands.AmpReflect

/-!
# Links in the unrestricted diagonal descend after trimming

Given a stack of cuts, its placement by a diagonal consists of a
placement on the canonical limit bundle followed by an isomorphism.
Two placements (in the trim and without trimming) thus differ by an
isomorphism over the unrestricted arithmetic.

This permits applying the trim's diagonal retraction even though
our construction uses the unrestricted arithmetic.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Epoch

variable {I J : Type} {U : UFrame I} {R T L : Arith} {s : Map T L}
  {l : ALim U (fun _ => R) s} {m : Map R T}
  (d : Diagonal l.pass m)

private theorem pair_runs (a : Epoch.Stack R J)
    (x : J → (l.bundle (d.bridge a.bundle).ui).Cut)
    (eq : ∀ i, s.g.sub (x i) = l.wideCut (d.bridge a.bundle).ui (fun _ => a.x i)) :
    Epoch.Stack.Runs ⟨_,x⟩ (a.map m) ∧
      Epoch.Stack.Runs (a.map m) ⟨_,x⟩ := by
  let A := l.bundle (d.bridge a.bundle).ui
  let B := m.bundle a.bundle
  let b := d.bridge a.bundle
  let e : IsoA A.inB B.inB := isoObj b.iso
  have rb : (T.gen.iso e).hom = b.right.hom :=
    (congrArg (β := Mor A.gen B.gen) (fun i => ({ A with iso := i } : T.Bundle).map B b.iso.hom)
      (Map.id_bundle_iso A)).symm
  have push i : (T.gen.iso e).hom.push (x i) = (a.map m).x i := by
    rw [rb]
    obtain ⟨z,hz,h⟩ := d.cut a.bundle (a.x i)
    have : z = x i := s.faithfulG.sub_injective (hz.trans (eq i).symm)
    rw [← this]
    exact (congrArg b.right.hom.push (AF.id_sub z).symm).trans h
  refine ⟨⟨Port.ofIso e,?_⟩,⟨Port.ofIso e.symm,?_⟩⟩
  · intro i; exact (Port.cut_ofIso _ _).trans (push i)
  · intro i
    erw [← push,Port.cut_ofIso]
    change (T.gen.iso e).inv.push ((T.gen.iso e).hom.push (x i)) = x i
    rw [← Mor.seq_push,IsoA.hom_inv,Mor.aid_push]

variable {w : Map R L} (e : Diagonal l.widen.pass w)
include d e

private theorem chain (a : Epoch.Stack R J) :
    ∃ x : Epoch.Stack T J, (a.map m).Runs x ∧ (x.map s).Runs (a.map w) := by
  choose x hx using fun i => d.cut a.bundle (a.x i)
  refine ⟨⟨_,x⟩,(pair_runs d a x fun i => (hx i).1).2,
    (pair_runs e a (fun i => s.g.sub (x i)) ?_).1⟩
  intro i
  refine (AF.id_sub _).trans ((hx i).1.trans ?_)
  change l.wideCut _ _ = l.widen.wideCut _ _
  rw [ALimData.wideCut,ALimData.wideCut,l.widen_iso]
  rfl

theorem Diagonal.ofWide {a b : Epoch.Stack R J}
    (h : (a.map w).Link (b.map w)) :
    (a.map m).Link (b.map m) := by
  obtain ⟨x,p,q⟩ := chain d e a
  obtain ⟨y,r,t⟩ := chain d e b
  exact (Epoch.Stack.reflect_bundle (s.bundle_equiv l.same) l.strong (h.runs q t)).runs p r

omit d in
theorem Diagonal.refinable [U.CI] [T.Full] [T.Trimmed] [T.Ambient] [DiagonalAPI] :
    Packet.Refinable w := by
  intro _ _ _ _ _ _ h
  obtain ⟨m,⟨f⟩⟩ := DiagonalAPI.diag l.pass
  exact ⟨_,_,inferInstance,inferInstance,inferInstance,f.strong,DiagRet.ret f,
    f.ofWide e h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
