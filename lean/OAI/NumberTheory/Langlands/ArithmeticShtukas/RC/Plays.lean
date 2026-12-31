module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Bench
public import OAI.NumberTheory.Langlands.RCStage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Cue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Strip
import OAI.NumberTheory.Langlands.ActionA.Orbit

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open ArithmeticIntersections Arith Law
variable {R : Arith} [R.NeutralTensor]
  {N M I : Ac.{0}} [Tensor N] [Tensor M] [Tensor I]
  {m : TFun N M} {c : Corner R m} {i : TFun N I} {U V : N} {q : Cue c i U V}

variable {B : Ac.{0}} [Abel B] [Tensor B] [Measured B]
  {b : TFun N B} {P : Bench B} {X : P.H} {ι : Type} [Fintype ι]

namespace Strip

variable {w v : N → B} {A : Program i U V w} {D : Program i U V v}
    {s : Strip i U V ι} {x : ι → Mor X X}

@[expose] def Plays (s : Strip i U V ι) (A : Program i U V w) (P : Bench B)
    {X : P.H} (x : ι → Mor X X) : Prop :=
  s.OK (A.post (P.S.left X)) (fun j => (P.S.right (w s.Y)).map (x j))

private theorem convolve {W W' Y Y' : B} {a : Mor W Y} {d : Mor W' Y'}
    {i : Mor W W'} {j : Mor Y Y'} (e : a ≫ₐ j = i ≫ₐ d) (f : Mor X X) :
    P.S.map f a ≫ₐ (P.S.left X).map j = (P.S.left X).map i ≫ₐ P.S.map f d := by
  change _ ≫ₐ P.S.map _ _ = P.S.map _ _ ≫ₐ _
  rw [← BiAF.map_seq,← BiAF.map_seq,e,Mor.seq_aid,Mor.aid_seq]

theorem Plays.iso (h : s.Plays A P x) (t : ∀ Y, IsoA (w Y) (v Y))
    (act : ∀ {Y Z} (a : Mor (i Y) (i Z)),
      A.act a ≫ₐ (t Z).hom = (t Y).hom ≫ₐ D.act a)
    (gate : A.gate ≫ₐ (t V).hom = (t U).hom ≫ₐ D.gate) :
    s.Plays D P x := by
  refine OK.iso (fun Y => (P.S.left X).map (t Y).hom) ?_ ?_ ?_ h ?_
  · exact fun a => convolve (P := P) (act a) (aid X)
  · exact convolve (P := P) gate (aid X)
  · exact fun j => convolve (P := P) (by simp) (x j)
  · exact ((P.S.left X).iso (t s.Y)).hom_isIso

private theorem twist {Y Z : B} (f : Mor Y Z) (X : P.H) (b : B) :
    (P.S.right b).map ((P.S.left X).map f) ≫ₐ (P.S.swap X Z b).hom =
      (P.S.swap X Y b).hom ≫ₐ (P.S.left (P.S X b)).map f := by
  have e := P.S.swap_nat (aid X) f (aid b)
  rw [BiAF.map_aid] at e
  exact e

theorem Plays.amp (h : s.Plays A P x) (b : B) :
    s.Plays A P (fun j => (P.S.right b).map (x j)) := by
  refine OK.iso (fun Y => (P.S.swap X (w Y) b).hom) ?_ ?_ ?_ (OK.post h (P.S.right b)) ?_
  · exact fun a => twist (P := P) (A.act a) X b
  · exact twist (P := P) A.gate X b
  · exact fun j => P.S.swap_nat (x j) (aid _) (aid b)
  · exact IsoA.hom_isIso _

end Strip


variable [Abel M] [Measured M]

section
variable [Abel I] [Measured I]

/-- Wire change from active to low. -/
@[expose] def Stage.tie (p : Stage i m b) : Arm m (i.seq p.act.emb) :=
  ⟨p.low.emb,p.low.iso.trans p.act.iso.symm⟩

theorem Stage.tie_cast (p : Stage i m b) (f : Mor (m U) (m V)) :
    p.low.arm.cast f ≫ₐ (p.act.iso.app V).inv = (p.act.iso.app U).inv ≫ₐ p.tie.cast f := by
  simp [Arm.cast,tie]

end

namespace Cue

@[expose] def on (q : Cue c i U V) (p : Stage c.wire m b) :
    Program i U V b where
  act a := p.act.arm.cast (q.x.cast a)
  gate := p.low.arm.cast q.g

@[expose] def within (q : Cue c i U V) (p : Stage c.wire m b) :
    Program i U V (fun Y => p.act.emb (c.wire Y)) where
  act a := p.act.emb.map (q.x.cast a)
  gate := p.tie.cast q.g

end Cue

theorem Strip.Plays.within {s : Strip i U V ι} {x : ι → Mor X X}
    {p : Stage c.wire m b} (h : s.Plays (q.on p) P x) :
    s.Plays (q.within p) P x := by
  refine h.iso (fun Y => (p.act.iso.app Y).symm) ?_ (p.tie_cast q.g)
  intro Y Z a
  simp [Cue.within,Cue.on,Arm.cast,WireSquare.arm]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
