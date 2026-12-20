module

public import OAI.NumberTheory.EllipticRank.IPC.Deck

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

lemma Ready.T_zip {α β : Shape P.g} {x y} (R : D.Ready)
    (hx : D.machine.Typed α x) (hy : D.machine.Typed β y) (f) :
    Mist (D.machine.T f (α.prod β) (zip x y))
      (zip (D.machine.T f α x) (D.machine.T f β y)) := by
  intro τ d
  have g := R.typed_zip hx hy
  have b := ((R.T_left f g).symm τ d).add ((R.T_right f g).symm τ d)
  rw [add_zero] at b
  have u := b.down (tap_zip Test.fst_le Test.snd_le)
  exact u

namespace Arm
variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)}
  {A : D.Arm a} {T : D.Stage}

namespace Loaded
variable (h : A.Loaded T)
include h

private lemma recoup :
    (A.cut.foyer T).Bid none
      (T.foot + tap A.f.sym (m D) + tap A.y + tap A.p.sym + tap A.z)
      (A.cut.charge T - I.vol + P.s.dust) := by
  let B d s := T.foot + tap A.f.sym d + tap A.y + tap A.p.sym s + tap A.z s
  have l : (A.cut.foyer T).Bid none (B (m D) 1) (A.cut.charge T) := by
    refine ((h.feasible.good h.g.toSafe).bid).down ?_
    rw [tape]
    exact Test.both (Test.both (Test.both (Test.both
      (h.foot (d := 0) (by skim) (by skim) (by skim) le_rfl) (by skim))
      (of_zip_right (left A.src) (by change tap A.out ≤ _; skim))) (by skim)) (by skim)

  have r : (A.cut.foyer T).Bid none (B 0 (-1)) (-I.vol + P.s.dust) := by
    have j := h.R.forward I h.small A.f _ h.type_p (-1) 0 (A.cut.foyer T)

    rw [add_zero,mul_zero,abs_neg,abs_one,abs_zero,add_zero,one_mul] at j
    have k := Live.at_depth (h.live_y (A.cut.foyer T)) 0
    simp only [Test.add_stamp,tap,Test.exact_stamp] at k
    have i := h.boot_zero 0 (-1)
    rw [zero_mul,zero_add,neg_one_mul] at i
    unfold B
    rw [add_right_comm _ _ (tap A.p.sym _)]
    exact (i.free k (Test.both (h.img.trans (by skim)) (by skim))).use j (by skim)

  unfold B at l r
  refine (l.stitch r (.add (.add (.add (.add
    (.retain_plain (by skim) (by rw [T.foot_stamp]; skim))
    (by skim; simp)) (by skim; simp)) (by skim; simp)) (by skim; simp))).mono (by linarith only)

lemma floor :
    A.spark T + dues D I ≤ A.cut.charge T + 16 * P.s.fee I.vol := by
  let x := zip A.img A.p.sym
  let y := D.machine.T A.f (I.prod I) x
  let σ := T.τ.enlarge {A.p.root}
  have hx := h.R.typed_zip h.type_img h.type_p
  have v : (I.prod I).vol ≤ P.s.H := by
    have n := h.size
    rw [Shape.vol_prod] at n ⊢
    linarith only [n,K.vol_nonneg,P.s.H_pos]
  have l (d) : T.foot + tap x d ≤ T.foot + tap A.img d + tap A.p.sym d :=
    Test.both (by skim) (tap_zip (by skim) (by skim))
  have r (d) : T.foot + tap A.img d + tap A.p.sym d ≤ T.foot + tap x d :=
    Test.both (Test.both Test.fst_le (of_zip_left A.p.sym Test.snd_le))
      (of_zip_right A.img Test.snd_le)
  have a (d) := A.p.add_good (h.fire d) h.pad d
  have g (d) : σ.Good (T.foot + tap x d) :=
    (a d).transfer (.le (l d)) (.le (r d))

  have lower : A.spark T + I.vol ≤ σ.p (T.foot + tap x 1) := by
    have i := ((g 1).bid.down (r 1)).cold (a 1)
    rwa [A.p.add_p (h.fire _) h.pad,h.spark,h.R.works.dummy_rate,one_mul] at i

  let G := T.foot + tap x + tap A.f.sym (m D) + tap y
  have price :
      (σ.enlarge {A.f.root}).p G ≤ A.cut.charge T - I.vol + P.s.dust := by
    refine Bid.cold ?_ ((A.f.add_good (g 0) h.first (m D)).tap
      ((h.R.works.known A.f _ _ hx _).trans
        (.blind (by simp only [Test.add_stamp,tap,Test.exact_stamp]
                    change tap x + tap A.f.sym ≤ _; skim))) 0)
    rw [show σ.enlarge {A.f.root} = A.cut.foyer T by rw [foyer,enlarge_comm]]
    refine (h.recoup.free ((h.R.T_zip h.type_img h.type_p A.f).may _ 0)
      (tap_zip (by change tap A.y ≤ _; skim) (by change tap A.z ≤ _; skim))).down ?_
    exact Test.both (Test.both (Test.both (by skim)
      (tap_zip (h.img.trans (by skim)) (by skim))) (by skim)) Test.snd_le

  have bounce := (h.R.trampoline v A.f hx (b := -1) (by norm_num)).bounce
    σ h.first T.foot (g 0)
  rw [add_neg_cancel] at bounce
  have estimate : A.spark T + I.vol + m D * E.rate D.machine.fuel ≤
      A.cut.charge T - I.vol + P.s.dust + (P.s.fee (I.prod I).vol + 3*(2*P.s.dust)) :=
    (add_le_add lower le_rfl).trans (bounce.trans (add_le_add price le_rfl))
  rw [Shape.vol_prod] at estimate
  unfold dues
  pay [estimate,I.vol_nonneg]

end Loaded
end Arm
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
