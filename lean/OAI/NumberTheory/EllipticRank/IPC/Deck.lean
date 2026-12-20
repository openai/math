module

public import OAI.NumberTheory.EllipticRank.IPC.Arm

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

namespace Arm
variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)}
  {A : D.Arm a} {T : D.Stage}

namespace Loaded
variable (h : A.Loaded T)
include h

omit h in
lemma foyer (A : D.Arm a) (T : D.Stage) :
    A.cut.foyer T = (T.τ.enlarge {A.f.root}).enlarge {A.p.root} := by
  rw [Cut.foyer,← enlarge_union,Finset.singleton_union]; rfl

lemma small : I.vol ≤ P.s.H := by
  have i := h.size
  rw [Shape.vol_prod] at i
  linarith only [i,K.vol_nonneg,I.vol_nonneg]

lemma fuel : A.f.root ∉ T.τ.roots := Finset.disjoint_right.mp h.dis (by simp [cut])
lemma pad : A.p.root ∉ T.τ.roots := Finset.disjoint_right.mp h.dis (by simp [cut])

lemma second : A.p.root ∉ (T.τ.enlarge {A.f.root}).roots := by simp [h.pad,h.ne.symm]
lemma first : A.f.root ∉ (T.τ.enlarge {A.p.root}).roots := by simp [h.fuel,h.ne]

lemma prep {G} (g : T.τ.Good G) (d e) :
    (A.cut.foyer T).Good (G + tap A.f.sym d + tap A.p.sym e) := by
  rw [foyer]; exact A.p.add_good (A.f.add_good g h.fuel d) h.second e

lemma boot {G} (g : T.τ.Good G) (d e) :
    (A.cut.foyer T).Bid none (G + tap A.f.sym d + tap A.p.sym e)
      (T.τ.p G + d * E.rate D.machine.fuel + e * I.vol) := by
  have b := (h.prep g d e).bid
  rw [foyer,A.p.add_p (A.f.add_good g h.fuel d) h.second,A.f.add_p g h.fuel,
    h.R.works.dummy_rate,← foyer] at b
  exact b

lemma boot_zero (d e) :
    (A.cut.foyer T).Bid none (T.foot + tap A.f.sym d + tap A.p.sym e)
      (d * E.rate D.machine.fuel + e * I.vol) := by
  have z := h.g.good.zero
  rw [T.foot_stamp] at z
  simpa [z] using h.boot h.g.good d e

lemma bootW {G} (g : T.τ.Good G) (v d e) :
    (A.cut.foyer T).Bid v (widen (G + tap A.f.sym d + tap A.p.sym e))
      (T.τ.q v (widen G) + d * E.rate D.machine.fuel + e * I.vol) := by
  have b := (h.prep g d e).bidW v
  have g' := (A.f.add_good g h.fuel d).valid v
  simp [tap] at g' b ⊢
  rw [foyer,A.p.add_q g' h.second,A.f.add_q (g.valid v) h.fuel,
    h.R.works.dummy_rate,← foyer] at b
  exact b

lemma good : (A.cut.foyer T).Good (A.deck T) := h.prep h.g.good 0 0

omit h in
@[simp] lemma deck_stamp : (A.deck T).stamp 0 = A.deck T := by simp [deck]

set_option linter.unusedSectionVars false in
lemma promote {F : Type} {x : E.Ω → F} (l : T.τ.Live T.foot x) :
    (A.cut.foyer T).Live (A.deck T) x :=
  (l.persist (A.cut.extends_pre T)).up (Test.fst_le.trans Test.fst_le)

lemma H {F : Type} {x : E.Ω → F} (l : T.τ.Live T.foot x) :
    (A.cut.foyer T).H (A.deck T) x = T.τ.H T.foot x := by

  rw [foyer,deck,(A.f.add_good h.g.good h.fuel 0).H_left (A.p.good 0) (by simpa using h.second)
    (Live.enlarge_left l _ _)]
  exact h.g.good.H_left (A.f.good 0) (by simpa using h.fuel) l

lemma H_burn {F : Type} {x : E.Ω → F} (l : (T.Fueled A.f).Live (T.burner A.f) x) :
    (A.cut.foyer T).H (A.deck T) x = (T.Fueled A.f).H (T.burner A.f) x := by
  rw [foyer]; exact (A.f.add_good h.g.good h.fuel 0).H_left (A.p.good 0)
    (by simpa using h.second) l

lemma src : tap A.src ≤ T.foot := A.x.at_zero a h.sub

lemma img : tap A.img ≤ T.foot := tap_right h.src

lemma y : (A.cut.foyer T).Live (A.deck T) A.y :=
  (h.live_y _).trans (.add (h.promote (.le h.img)) (.le (Test.snd_le.trans Test.fst_le)))

lemma z : (A.cut.foyer T).Live (A.deck T) A.z :=
  (h.live_z _).up (by unfold deck; skim)

set_option linter.unusedSectionVars false in
lemma spark : T.τ.p (T.foot + tap A.img 1) = A.spark T := by
  simp [Trace.H, Arm.spark]

lemma fire (d) : T.τ.Good (T.foot + tap A.img d) :=
  h.g.good.tap (.le h.img) d

lemma foot {d Y} (m : T.base A.x.box ≤ Y) (i : tap A.img ≤ Y) (o : tap A.out d ≤ Y)
    (p : 0 ≤ d) : T.foot ≤ Y :=
  (A.x.reset a h.sub).trans (Test.both m (tap_zip (Test.subtap (tap_left (a := A.out) o) p) i))

omit h in
lemma tape (A : D.Arm a) (T : D.Stage) :
    A.cut.tape T = tap A.img + tap A.f.sym (m D) + tap A.p.sym 1 + tap A.z 1 +
      (T.base A.x.box + tap A.out) := by
  rw [Cut.tape,Cut.hold,tray_give]; rfl

lemma do_tape {Y}
    (t : T.foot ≤ Y) (f : tap A.f.sym (m D) ≤ Y)
    (p : tap A.p.sym 1 ≤ Y) (y : tap A.y ≤ Y) (z : tap A.z 1 ≤ Y) :
    A.cut.tape T ≤ Y := by
  rw [tape]
  exact Test.both (Test.both (Test.both (Test.both (h.img.trans t) f) p) z)
    (Test.both ((T.base_le _).trans t) (tap_zip (tap_left (h.src.trans t)) y))

end Loaded
end Arm
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
