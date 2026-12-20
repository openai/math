module

public import OAI.NumberTheory.EllipticRank.IPC.Temper
public import OAI.NumberTheory.EllipticRank.IPC.Plank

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

namespace Press
variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)} {img : Bool} {n : ℕ}

variable {T : D.Stage}

lemma live_src {A : D.Press a img n} (h : A.Fit T) (i : Fin n) :
    T.τ.Live T.foot (A.src i) :=
  (A.x.nth i).live_beam a (h.ith i)

lemma live_out (A : D.Press a img n) (T : D.Stage) (i : Fin n) :
    (A.post T).τ.Live (A.post T).foot (A.out i) :=
  .le ((A.post T).in_foot (A.cut.mint T (A.mem i)))

open Stage
namespace Fit

lemma burn_peel {A : D.Press a img n} (h : A.Fit T)
    {f : E.Seat D.machine.fuel} (m : f.root ∉ T.τ.roots)
    {F : Type} {z : E.Ω → F}
    (l : ((A.post T).Fueled f).Live ((A.post T).burner f) z)
    {p : ℝ} (b : (T.Fueled f).Bid none (A.cut.tape T + tap f.sym + tap z 1) p) :
    ((A.post T).Fueled f).H ((A.post T).burner f) z ≤ p - A.full := by
  have m' : f.root ∉ (A.post T).τ.roots := by rwa [A.step,roots_step]
  have d := Finset.disjoint_singleton_right.mpr m
  have e : _ = (A.post T).Fueled f := (h.ready.step_enlarge (f.good 0) d).trans
    (by rw [Fueled,A.step])
  have g := (h.safe.burn m').tap l 1
  rw [H,burner_stamp]
  rw [← e] at g ⊢

  refine ((b.down ?_).peel_cold (s := 1) g).trans ?_
  · rw [Test.dil_one,burner,h.feasible.foot,Cut.tape]
    exact le_of_eq (by ac_rfl)
  · rw [Fueled,h.ready.charge_enlarge (f.good 0) d,h.charge,one_mul]

variable {A : D.Press a false n} (h : A.Fit T)
include h

lemma foot_le_rest (i) : T.foot ≤ A.rest i T := by
  unfold rest Draw.panel
  rw [← T.restore ((A.x.boxes_sub (Finset.univ.erase i)).trans h.sub),A.x.tray_boxes]
  refine add_le_add le_rfl (Finset.sum_le_sum (fun j _ => ?_))
  change _ ≤ A.film j
  rw [film_eq]; exact Test.fst_le

lemma coverage (i) : A.cut.tape T ≤ A.rest i T + tap (right (A.src i)) 1 := by
  rw [tape]
  refine Test.both (((T.base_le _).trans (h.foot_le_rest i)).trans Test.fst_le)
    (Test.sum_le.mpr fun j _ => ?_)
  by_cases n : j = i
  · subst j
    exact Test.both Test.snd_le
      (tap_left ((((A.x.nth i).at_zero a (h.ith i)).trans (h.foot_le_rest i)).trans Test.fst_le))
  exact ((other_tile n).trans Test.snd_le).trans Test.fst_le

lemma read_gap {i j} (ne : i ≠ j) {f : E.Seat D.machine.fuel} (m : f.root ∉ T.τ.roots) :
    (T.Fueled f).Bid none
      (A.rest i T + tap f.sym + tap (A.src i - D.machine.T f _ (A.src j)) 1)
      (T.τ.p (A.rest i T) + (wr a + we a)) := by
  have b := (f.add_good (h.rest_good i) m 0).bid
  rw [f.add_p (h.rest_good i) m,zero_mul,add_zero] at b
  refine (b.addH ?_ (h.g.toSafe.burn m)
    (burn_live h.R (h.type_src j) (live_src h i) (live_src h j)) ?_).mono
    (add_le_add le_rfl (h.g.bundle a h.nh h.R _ _ (h.ith i) (h.ith j) (A.x.nth_dis ne) m))
  · apply Knows.blind
    simpa [burner,rest] using add_le_add
      (A.x.panel_stamp (blueprint a false) h.sub (Finset.univ.erase i))
      (le_refl (tap f.sym))
  · rw [burner_stamp]
    simpa [burner] using add_le_add (h.foot_le_rest i) (le_refl (tap f.sym))

lemma recover {i j} (ne : i ≠ j) {f : E.Seat D.machine.fuel} (m : f.root ∉ T.τ.roots) :
    (T.Fueled f).Bid none
      (A.cut.tape T + tap f.sym + tap (A.out i - D.machine.T f _ (A.out j)) 1)
      (T.τ.p (A.rest i T) + (wr a + we a) + P.s.dust) := by
  have v : I.vol ≤ P.s.H := by
    have z := h.size; rw [Shape.vol_prod] at z; pay [z,K.vol_nonneg]
  have F := (h.R.T_right f (h.type_src j)).symm.tap
    (h.R.forward I v f _ (typed_right h.R (h.type_src j)) 1 0 (T.Fueled f))
  simp at F
  have Y : tap (right (A.src j)) 1 ≤ A.rest i T :=
    Test.fst_le.trans ((other_tile (A := A) ne.symm).trans Test.snd_le)
  have b := (h.read_gap ne m).use F ((add_le_add Y le_rfl).trans Test.fst_le)
  have b := b.free (((Mist.refl (left (A.src i))).sub
    (h.R.T_left f (h.type_src j))).may _ 1) (tap_left (a := A.src i - D.machine.T f _ (A.src j)) (by skim))
  refine b.down (Test.both (Test.both ((h.coverage i).trans ?_) (by skim)) Test.snd_le)
  exact Test.both (by skim)
    (Test.tap_of_sub _ (tap_right (a := A.src i - D.machine.T f _ (A.src j)) (by skim)) (Test.snd_le.trans Test.fst_le))

lemma kernel_abs {i j} (ne : i ≠ j) : (A.post T).Absorbs (A.tag i) (A.tag j) := by
  intro f m'
  have m : f.root ∉ T.τ.roots := by rwa [A.step,roots_step] at m'
  refine (h.burn_peel m (burn_live h.R (h.type_out j) (A.live_out T i) (A.live_out T j))
    (h.recover ne m)).trans ?_
  change _ ≤ wr a - A.b + A.stamp.err
  have p := h.rest_price i; rw [kernel_score] at p
  pay [p,A.fines,we_nn a]

end Fit
end Press
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
