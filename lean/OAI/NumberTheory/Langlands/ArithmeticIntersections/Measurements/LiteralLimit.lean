module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.EscapeAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Play
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RecoveryUI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HubLimit

/-!
# Panel splitting passes to arithmetic limits

All spectators in the identity are bundles. Hence they lift,
and so do arbitrary flags, so we may preserve a universal identity.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Elim Arith
open scoped Ac

variable {I : Type}

namespace Panel

open Bridge

variable {U : UFrame I} {R : I → Arith} [∀ i, Coherent (R i)]
  {S L : Arith} [Coherent S] {s : Map S L} {l : ALim U R s}
  {C X Y Z M : ∀ i, (R i).Bundle} {c x y z m : S.Bundle}
  (bc : Bridge l.pass C c)
  (bx : Bridge l.pass X x)
  (by' : Bridge l.pass Y y)
  (bz : Bridge l.pass Z z)
  (bm : Bridge l.pass M m)
  (P : ∀ i, Panel (C i).gen (X i).gen (Y i).gen (Z i).gen (M i).gen)
  (p : Panel c.gen x.gen y.gen z.gen m.gen)
  (pairing : (bx.tensor by').GenMor bz (fun i => (P i).pair.hom) p.pair.hom)
  (roofing : (bc.tensor bz).GenMor bm (fun i => (P i).roof.hom) p.roof.hom)
  (gate : bm.GenMor bm (fun i => (P i).gate.hom) p.gate.hom)
  {K : ∀ i, (R i).Bundle} {H : S.Bundle}

include roofing gate in
private theorem laser (k : Bridge l.pass K H) {f g} (e : (k.tensor bz).Play f g) (a : Kite.Weights) :
    (k.tensor bm).Play (fun i => (P i).beam (R i).wireSys (f i) a)
      (p.beam S.wireSys g a) := by
  have rise : (k.tensor bz).Lines (k.tensor bm)
      (fun i => (P i).up (R i).wireSys _) (p.up S.wireSys _) :=
    (Lines.iso_left k roofing).comp (Lines.cyl13 k bz bc)
  have stop := e.map rise
  exact (stop.scale a.1).add ((stop.map (Lines.iso_left k gate)).scale a.2)

include pairing roofing gate

private theorem laserL (k : Bridge l.pass K H) {f g} (e : (k.tensor bx).Play f g) (a) :
    ((k.tensor k).tensor bm).Play (fun i => (P i).left (R i).wireSys (f i) a)
      (p.left S.wireSys g a) := by
  have rise : (k.tensor bx).Lines ((k.tensor k).tensor bz)
      (fun i => (P i).lhs (R i).wireSys _) (p.lhs S.wireSys _) :=
    (Lines.iso_left (k.tensor k) pairing).comp
      ((Lines.cyl12 (k.tensor k) bx by').comp (Lines.fore k bx k))
  exact laser bc bz bm P p roofing gate _ (e.map rise) a

private theorem laserR (k : Bridge l.pass K H) {f g} (e : (k.tensor by').Play f g) (a) :
    ((k.tensor k).tensor bm).Play (fun i => (P i).right (R i).wireSys (f i) a)
      (p.right S.wireSys g a) := by
  have rise : (k.tensor by').Lines ((k.tensor k).tensor bz)
      (fun i => (P i).rhs (R i).wireSys _) (p.rhs S.wireSys _) :=
    (Lines.iso_left (k.tensor k) pairing).comp
      ((Lines.cyl13 (k.tensor k) by' bx).comp (Lines.aft k by' k))
  exact laser bc bz bm P p roofing gate _ (e.map rise) a

public theorem splits_limit (hs : ∀ i (K : (R i).Bundle), (P i).Splits (R i).wireSys K.gen)
    (H : S.Bundle) :
    p.Splits S.wireSys H.gen := by
  obtain ⟨K,⟨k⟩⟩ := l.exists_bridge H
  intro f f' g g' a a' b b'
  obtain ⟨F,hf⟩ := Play.lift (k.tensor bx) f
  obtain ⟨F',hf'⟩ := Play.lift (k.tensor bx) f'
  obtain ⟨G,hg⟩ := Play.lift (k.tensor by') g
  obtain ⟨G',hg'⟩ := Play.lift (k.tensor by') g'
  have A := laserL bc bx by' bz bm P p pairing roofing gate k hf a
  have B := laserR bc bx by' bz bm P p pairing roofing gate k hg b
  have A' := laserL bc bx by' bz bm P p pairing roofing gate k hf' a'
  have B' := laserR bc bx by' bz bm P p pairing roofing gate k hg' b'
  apply ((A.add B).add (A'.add B')).unique
  have eq := funext fun i => hs i (K i) (F i) (F' i) (G i) (G' i) a a' b b'
  exact eq.symm ▸ (A.add A').add (B.add B')

end Panel

variable {c : Clock I} {O : Arith} {F : Frame c O.B}

public theorem Literal.stable (h : F.Ground) :
    (Literal h).Stable := by
  intro ι U _ K sp k l p H
  let b := l.diag.bridge
  have mul (X Y) : ((b (F X)).tensor (b (F Y))).GenMor (b (F (X.tensor Y)))
      (fun i => ((F.field (K i)).mul X Y).hom) ((F.field k).mul X Y).hom := by
    simp only [Frame.field_mul]
    exact (l.genMor_mul (F X) (F Y)).seq (l.genMor_F (F.mul X Y).hom)
  exact Panel.splits_limit (l := l.core)
    (b (F p.C)) (b (F p.X)) (b (F p.Y)) (b (F (p.X.tensor p.Y))) (b (F p.wire))
    (fun i => p.panel h (K i)) (p.panel h k)
    (mul p.X p.Y) (mul p.C _) (l.genMor_F (p.gate.iso h.toLaw).hom)
    (fun i => sp i p) H

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
