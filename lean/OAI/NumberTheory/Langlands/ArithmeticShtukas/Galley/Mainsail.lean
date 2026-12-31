module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Stereo

import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Grade.LensMat

/-! # Palm calculus: active and passive wire arrows -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications PIT Emission Filter
open scoped Ac

variable {K : Ac} [Tensor K] {I J : Type} [Serre.Available.{0}]
    {x : Cruise K I} {y : Cruise K J} {b : x.U.Branch y.U}

namespace Palm

variable {H : Helm x y b}
variable {X Y Z : x.Cables} {X' Y' Z' : y.Cables}
    {r : Palm H X X'} {s : Palm H Y Y'} {t : Palm H Z Z'}
    {f : x.Active X Y} {g : y.Active X' Y'}

theorem Rel.seq (hf : r.Rel s f g) {m n} (hm : s.Rel t m n) :
    r.Rel t (fun i => f i ≫ₐ m i) (fun j => g j ≫ₐ n j) := by
  let D := (r.console.zip s.console).zip t.console
  exact Stereo.mix
    (D.patch (fun _ u => u.1) (r.channel s))
    (D.patch (fun _ u => (u.1.2, u.2)) (s.channel t))
    (D.patch (fun _ u => (u.1.1, u.2)) (r.channel t))
    hf hm (fun _ _ f g => f ≫ₐ g) (fun h k => Lens.Rel.seq h k)

theorem Rel.congr (hf : r.Rel s f g) {m n}
    (l : ∀ᶠ i in x.U.f, f i = m i) (e : ∀ᶠ j in y.U.f, g j = n j) :
    r.Rel s m n :=
  Stereo.Plays.congr (P := r.channel s) hf l e

theorem Rel.add (hf : r.Rel s f g) {m n} (hm : r.Rel s m n) :
    r.Rel s (fun i => f i + m i) (fun j => g j + n j) :=
  (r.channel s).mix (r.channel s) (r.channel s) hf hm
    (fun _ _ => (·+·)) (fun h k => Lens.Rel.add h k)

theorem Rel.neg (hf : r.Rel s f g) : r.Rel s (fun i => -f i) (fun j => -g j) :=
  (r.channel s).pan (r.channel s) hf
    (fun _ _ => (-·)) (fun h => Lens.Rel.neg h)

variable (t)

theorem Rel.wr (hf : r.Rel s f g) :
    (r.zip t).Rel (s.zip t) (fun i => (x.day i).bench.A.wr (f i) _)
      (fun j => (y.day j).bench.A.wr (g j) _) := by
  let D := (r.console.zip s.console).zip t.console
  exact Stereo.pan (D.patch (fun _ u => u.1) (r.channel s))
    (D.patch (fun _ u => (u.1.1 ⊗ₒ u.2, u.1.2 ⊗ₒ u.2)) ((r.zip t).channel (s.zip t)))
    hf (fun d u a => d.bench.A.wr a _) (fun h => Lens.Rel.wr h _)

theorem Rel.wl (hf : r.Rel s f g) :
    (t.zip r).Rel (t.zip s) (fun i => (x.day i).bench.A.wl _ (f i))
      (fun j => (y.day j).bench.A.wl _ (g j)) := by
  let D := t.console.zip (r.console.zip s.console)
  exact Stereo.pan (D.patch (fun _ u => u.2) (r.channel s))
    (D.patch (fun _ u => (u.1 ⊗ₒ u.2.1, u.1 ⊗ₒ u.2.2)) ((t.zip r).channel (t.zip s)))
    hf (fun d u a => d.bench.A.wl _ a) (fun h => Lens.Rel.wl h _)

variable (r s)

theorem rel_aid : r.Rel r (fun _ => aid _) (fun _ => aid _) :=
  (r.console.patch (fun _ u => (u, u)) (r.channel r)).dry
    (fun _ _ => aid _) (fun _ _ => Lens.rel_aid ..)

theorem rel_zero : r.Rel s (fun _ => 0) (fun _ => 0) :=
  (r.channel s).dry (fun _ _ => 0) (fun _ _ => Lens.rel_zero ..)

theorem pas_aid : r.Pas r (fun _ => aid _) (fun _ => aid _) :=
  r.rel_aid.congr (.of_forall fun _ => (AF.map_aid ..).symm)
    (.of_forall fun _ => (AF.map_aid ..).symm)

theorem assoc : ((r.zip s).zip t).Pas (r.zip (s.zip t))
    (fun _ => (tAssoc ..).hom) (fun _ => (tAssoc ..).hom) := by
  let D := (r.console.zip s.console).zip t.console
  exact Stereo.dry
    (D.patch (fun _ u => ((u.1.1 ⊗ₒ u.1.2) ⊗ₒ u.2, u.1.1 ⊗ₒ u.1.2 ⊗ₒ u.2))
      (((r.zip s).zip t).channel (r.zip (s.zip t))))
    (fun d _ => d.bench.F.map (tAssoc ..).hom) (fun _ _ => Lens.assoc ..)

theorem braid : (r.zip s).Pas (s.zip r)
    (fun _ => (tBraid ..).hom) (fun _ => (tBraid ..).hom) :=
  ((r.console.zip s.console).patch (fun _ u => (u.1 ⊗ₒ u.2, u.2 ⊗ₒ u.1))
    ((r.zip s).channel (s.zip r))).dry
    (fun d _ => d.bench.F.map (tBraid ..).hom) (fun _ _ => Lens.braid ..)

theorem lunit : (H.unit.zip r).Pas r
    (fun _ => (tLUnit _).hom) (fun _ => (tLUnit _).hom) :=
  (r.console.patch (fun _ u => (tUnit _ ⊗ₒ u, u)) ((H.unit.zip r).channel r)).dry
    (fun d _ => d.bench.F.map (tLUnit _).hom) (fun _ _ => Lens.lunit ..)

theorem runit : (r.zip H.unit).Pas r
    (fun _ => (tRUnit _).hom) (fun _ => (tRUnit _).hom) :=
  (r.console.patch (fun _ u => (u ⊗ₒ tUnit _, u)) ((r.zip H.unit).channel r)).dry
    (fun d _ => d.bench.F.map (tRUnit _).hom) (fun _ _ => Lens.runit ..)

namespace Pas

variable {r s t} {f : x.Thin X Y} {g : y.Thin X' Y'}

theorem rel (hf : r.Pas s f g) : r.Rel s (x.act f) (y.act g) := hf

theorem congr (hf : r.Pas s f g) {m n}
    (l : ∀ᶠ i in x.U.f, f i = m i) (e : ∀ᶠ j in y.U.f, g j = n j) :
    r.Pas s m n :=
  hf.rel.congr (l.mono fun _ => congrArg _) (e.mono fun _ => congrArg _)

theorem seq (hf : r.Pas s f g) {m n} (hm : s.Pas t m n) :
    r.Pas t (fun i => f i ≫ₐ m i) (fun j => g j ≫ₐ n j) :=
  (hf.rel.seq hm.rel).congr (.of_forall fun _ => (AF.map_seq ..).symm)
    (.of_forall fun _ => (AF.map_seq ..).symm)

variable (t)

theorem wr (hf : r.Pas s f g) :
    (r.zip t).Pas (s.zip t) (fun i => f i ▷ₐ _) (fun j => g j ▷ₐ _) :=
  (hf.rel.wr t).congr (.of_forall fun _ => Active.wr_passive ..)
    (.of_forall fun _ => Active.wr_passive ..)

theorem wl (hf : r.Pas s f g) :
    (t.zip r).Pas (t.zip s) (fun i => _ ◁ₐ f i) (fun j => _ ◁ₐ g j) :=
  (hf.rel.wl t).congr (.of_forall fun _ => Active.wl_passive ..)
    (.of_forall fun _ => Active.wl_passive ..)

variable {t} {W : x.Cables} {W' : y.Cables} {q : Palm H W W'}

theorem tensor (hf : r.Pas s f g) {m n} (hm : t.Pas q m n) :
    (r.zip t).Pas (s.zip q) (fun i => f i ⊗ₐ m i) (fun j => g j ⊗ₐ n j) :=
  ((hf.wr t).seq (hm.wl s)).congr (.of_forall fun _ => wr_seq_wl ..)
    (.of_forall fun _ => wr_seq_wl ..)

end Pas
end Palm

namespace Folio

variable {H : Helm x y b}
variable {p q u : Batch x.M.N} {p' q' u' : Batch y.M.N}
    {r : Folio H p p'} {s : Folio H q q'} {t : Folio H u u'}
    {f : Tape x.M p q} {g : Tape y.M p' q'}

open Lens.Grade

theorem Trades.seq (hf : r.Trades s f g) {m n} (hm : s.Trades t m n) :
    r.Trades t (f.seq m) (g.seq n) := by
  let D := (r.console.zip s.console).zip t.console
  exact Stereo.mix
    (D.patch (fun _ u => u.1) (r.channel s))
    (D.patch (fun _ u => (u.1.2, u.2)) (s.channel t))
    (D.patch (fun _ u => (u.1.1, u.2)) (r.channel t))
    hf hm (fun _ _ => Mat.seq) (fun h k => MatRel.seq h k)

theorem Trades.congr (hf : r.Trades s f g) {m : Tape x.M p q} {n : Tape y.M p' q'}
    (l : ∀ᶠ i in x.U.f, f.val i = m.val i) (e : ∀ᶠ j in y.U.f, g.val j = n.val j) :
    r.Trades s m n :=
  Stereo.Plays.congr (P := r.channel s) hf l e

theorem Trades.add (hf : r.Trades s f g) {m n} (hm : r.Trades s m n) :
    r.Trades s (fun i => f.val i + m.val i) (fun j => g.val j + n.val j) :=
  (r.channel s).mix (r.channel s) (r.channel s) hf hm
    (fun _ _ => (·+·)) (fun h k => MatRel.add h k)

theorem Trades.neg (hf : r.Trades s f g) :
    r.Trades s (fun i => -f.val i) (fun j => -g.val j) :=
  (r.channel s).pan (r.channel s) hf
    (fun _ _ => (-·)) (fun h => MatRel.neg h)

theorem Trades.fire (hf : r.Trades s f g) :
    r.wire.Rel s.wire f.fire g.fire :=
  (r.channel s).pan
    ((r.console.zip s.console).patch (fun d u => (d.wire u.1, d.wire u.2))
      (r.wire.channel s.wire))
    hf (fun d _ => d.M.fire d.i) (fun {_ e _ _} h => via_fire _ e.closed _ _ h)

variable (t)

theorem Trades.wr (hf : r.Trades s f g) :
    (r.mul t).Trades (s.mul t) (f.wr _) (g.wr _) := by
  let D := (r.console.zip s.console).zip t.console
  exact Stereo.pan (D.patch (fun _ u => u.1) (r.channel s))
    (D.patch (fun _ u => (u.1.1.mul u.2, u.1.2.mul u.2)) ((r.mul t).channel (s.mul t)))
    hf (fun _ _ f => Mat.wr f _) (fun h => MatRel.wr h _)

theorem Trades.wl (hf : r.Trades s f g) :
    (t.mul r).Trades (t.mul s) (f.wl _) (g.wl _) := by
  let D := t.console.zip (r.console.zip s.console)
  exact Stereo.pan (D.patch (fun _ u => u.2) (r.channel s))
    (D.patch (fun _ u => (u.1.mul u.2.1, u.1.mul u.2.2)) ((t.mul r).channel (t.mul s)))
    hf (fun _ _ f => Mat.wl _ f) (fun h => MatRel.wl h _)

variable (r s)

theorem trades_id : r.Trades r (Tape.id _ _) (Tape.id _ _) :=
  (r.console.patch (fun _ u => (u, u)) (r.channel r)).dry
    (fun _ _ => Mat.id _ _ _) (fun _ _ => mat_id _ _)

theorem trades_zero : r.Trades s (fun _ => 0) (fun _ => 0) :=
  (r.channel s).dry (fun _ _ => 0) (fun _ _ => mat_zero _ _ _)

theorem mult : (r.wire.zip s.wire).Pas (r.mul s).wire
    (fun i => x.M.mult i _ _) (fun j => y.M.mult j _ _) :=
  ((r.console.zip s.console).patch
    (fun d u => (d.wire u.1 ⊗ₒ d.wire u.2, d.wire (u.1.mul u.2)))
    ((r.wire.zip s.wire).channel (r.mul s).wire)).dry
    (fun d _ => d.bench.F.map (d.M.mult d.i _ _)) (fun _ h => via_mult _ h.closed ..)

end Folio

namespace Bud

variable {H : Helm x y b}
variable {a c v : Grain x.M.N} {a' c' v' : Grain y.M.N}
    {r : Bud H a a'} {s : Bud H c c'} {t : Bud H v v'}
    {f : Shoot x.M a c} {g : Shoot y.M a' c'}

open Lens.Grade

theorem Trades.seq (hf : r.Trades s f g) {m n} (hm : s.Trades t m n) :
    r.Trades t (f.seq m) (g.seq n) := by
  let D := (r.console.zip s.console).zip t.console
  exact Stereo.mix
    (D.patch (fun _ u => u.1) (r.channel s))
    (D.patch (fun _ u => (u.1.2, u.2)) (s.channel t))
    (D.patch (fun _ u => (u.1.1, u.2)) (r.channel t))
    hf hm (fun d u => Ent.seq (A := d.bench.A) (x := u.1.1) (y := u.1.2) (z := u.2))
    (fun h k => EntRel.seq h k)

theorem Trades.congr (hf : r.Trades s f g) {m n}
    (l : f.Same x.U m) (e : g.Same y.U n) :
    r.Trades s m n :=
  Stereo.Plays.congr (P := r.channel s) hf l e

theorem Trades.add (hf : r.Trades s f g) {m n} (hm : r.Trades s m n) :
    r.Trades s (f+m) (g+n) :=
  (r.channel s).mix (r.channel s) (r.channel s) hf hm
    (fun _ _ => (·+·)) (fun h k => EntRel.add h k)

theorem Trades.neg (hf : r.Trades s f g) : r.Trades s (-f) (-g) :=
  (r.channel s).pan (r.channel s) hf
    (fun _ _ => (-·)) (fun h => EntRel.neg h)

theorem Trades.tape (hf : r.Trades s f g) : r.box.Trades s.box f.tape g.tape :=
  (r.channel s).pan
    ((r.console.zip s.console).patch (fun _ u => (Pkt.single u.1, Pkt.single u.2))
      (r.box.channel s.box))
    hf (fun _ _ v _ _ => v) (fun h => EntRel.single h)

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Folio.Trades.shoot
    {f : Tape x.M a.box c.box} {g : Tape y.M a'.box c'.box}
    (hf : r.box.Trades s.box f g) : r.Trades s f.shoot g.shoot :=
  ((r.console.zip s.console).patch (fun _ u => (Pkt.single u.1, Pkt.single u.2))
    (r.box.channel s.box)).pan (r.channel s)
    hf (fun _ _ m => Mat.at m () ()) (fun h => MatRel.ent h () ())

variable (r s)

theorem trades_id : r.Trades r (Shoot.id _ _) (Shoot.id _ _) :=
  (r.console.patch (fun _ u => (u, u)) (r.channel r)).dry
    (fun d u => Ent.id d.R d.bench.A u) (fun _ _ => ent_id ..)

theorem trades_zero : r.Trades s 0 0 :=
  (r.channel s).dry (fun _ _ => 0) (fun _ _ => ent_zero ..)

variable {s}
    {p q : Batch x.M.N} {p' q' : Batch y.M.N}
    (m : Folio H p p') (n : Folio H q q')

abbrev spool := (m.mul r.box).mul n

@[instance_reducible] def bare :
    Bud H {a with aux := x.unit} {a' with aux := y.unit} :=
  ⟨H.unit, r.sync⟩

private abbrev wp (d : Day) (s p) (a) :=
  d.wire ((Pkt.mul s (Pkt.single a)).mul p)

theorem gain : (r.aux.zip (r.bare.spool m n).wire).Pas (r.spool m n).wire
    (fun i => (Rollout.gain x.M i (p i) (q i) (a.atom i)).hom)
    (fun j => (Rollout.gain y.M j (p' j) (q' j) (a'.atom j)).hom) := by
  let D := r.console.zip (m.console.zip n.console)
  exact Stereo.dry
    (D.patch (fun d u =>
      (u.1.aux ⊗ₒ wp d u.2.1 u.2.2 ⟨u.1.g, tUnit _⟩, wp d u.2.1 u.2.2 u.1))
      ((r.aux.zip (r.bare.spool m n).wire).channel (r.spool m n).wire))
    (fun d u => d.bench.F.map (Rollout.gain d.M d.i u.2.1 u.2.2 u.1).hom)
    (fun _ h => via_gain _ h.closed ..)

theorem step {X X'} (z : Palm H X X') :
    ((r.spool m n).wire.zip z).Pas ((r.wr z).spool m n).wire
      (fun i => (Rollout.step x.M i (p i) (a.atom i) (X i) (q i)).hom)
      (fun j => (Rollout.step y.M j (p' j) (a'.atom j) (X' j) (q' j)).hom) := by
  let D := (r.console.zip z.console).zip (m.console.zip n.console)
  exact Stereo.dry
    (D.patch (fun d u =>
      (wp d u.2.1 u.2.2 u.1.1 ⊗ₒ u.1.2, wp d u.2.1 u.2.2
        ⟨u.1.1.g, u.1.1.aux ⊗ₒ u.1.2⟩))
      (((r.spool m n).wire.zip z).channel ((r.wr z).spool m n).wire))
    (fun d u => d.bench.F.map (Rollout.step d.M d.i u.2.1 u.1.1 u.1.2 u.2.2).hom)
    (fun _ h => via_step _ h.closed ..)

end Bud
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
