module

public import OAI.NumberTheory.EllipticRank.IPC.Floor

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

lemma send {x} (hx : D.machine.Typed I x) (t r : ℝ) (p : 0 ≤ r) :
    (A.cut.foyer T).May (tap (D.machine.T A.f I x) (t-r))
      (tap x t + tap A.f.sym (r*m D)) ((|t| + r)*P.s.dust) := by
  have i := h.R.forward I h.small A.f _ hx t (-r) (A.cut.foyer T)
  rw [abs_neg,abs_of_nonneg p,show D.machine.delay * -r = r*m D by unfold m; ring] at i
  exact i

lemma launch (d r : ℝ) (p : 0 ≤ r) (q : 0 ≤ d+r) :
    (A.cut.foyer T).May
      (A.cut.freeze.dil r + (T.base A.x.box + tap A.out d))
      (T.base A.x.box + tap A.src d + tap A.img (d+r) +
        tap A.f.sym (r*m D) + tap A.p.sym (2*r)) ((d+5*r) * P.s.dust) := by
  let X := T.base A.x.box + tap A.src d + tap A.img (d+r) +
        tap A.f.sym (r*m D) + tap A.p.sym (2*r)
  have l : (A.cut.foyer T).May (tap A.y d) X ((d+r+r) * P.s.dust) := by
    have u := h.send h.type_img (d+r) r p
    rw [add_sub_cancel_right,abs_of_nonneg q] at u
    exact u.up (by unfold X; skim)

  have k : (A.cut.foyer T).May (tap A.z r) X ((2*r+r) * P.s.dust) := by
    have u := h.send h.type_p (2*r) r p
    rw [show 2*r-r=r by ring,abs_of_nonneg (by positivity : 0 ≤ 2*r)] at u
    exact u.up (by unfold X; skim)
  refine ((l.add k).keep.down ?_).mono (by linarith only)
  refine Test.both ?_ (Test.both (by unfold X; skim)
    (tap_zip (tap_left (by unfold X; skim)) (by skim)))
  simp only [cut,tap,Test.add_dil,Test.exact_dil,mul_zero,mul_one]
  unfold X
  skim <;> linarith only [p,q]

/-- Pre price for a moved output. -/
lemma lift {d : ℝ} (j : |d| ≤ 1) :
    (A.cut.foyer T).Bid none (A.cut.freeze.dil 1 + (T.base A.x.box + tap A.out d))
      (d * wr a + we a + A.spark T + dues D I + (d+5*1) * P.s.dust) := by
  let X := T.base A.x.box + tap A.src d
  have k : T.τ.Knows X T.foot := .add (.le (T.base_le _)) (Live.tap (.le h.src) d)
  have l : T.τ.Live X A.img :=
    live_right (x := A.src) ((knows_tap (d := d)).mp (.le Test.snd_le))
  have g : T.τ.Good X := A.x.slide_good a h.g.toSafe h.sub d
  have u : T.τ.Live T.foot A.img := .le h.img
  have b := A.x.slide a h.g h.sub j

  change T.τ.Bid none X _ at b
  have b' : T.τ.p (X + tap A.img (d+1)) ≤ d*wr a + we a + A.spark T := by
    have t := b.extend (by simpa using k) h.g.good u
      (tap_right (a := A.src) (d := d) Test.snd_le) (d+1) (by linarith only)
    rw [show d+1-d=1 by ring,one_mul] at t
    exact t.cold (g.tap l _)
  refine (((h.boot (g.tap l _) _ _).use (h.launch d 1 zero_le_one
    (by linarith only [(abs_le.mp j).1])) le_rfl).down Test.snd_le).mono ?_
  unfold dues
  linarith only [b']

lemma linear : (A.cut.post T).Linear A.head.ticket := by
  intro d j
  have f := h.feasible
  have g := (f.safe h.g.toSafe).slide (A.cut.mint T (Finset.mem_singleton_self _)) d
  rw [Stage.slide,show {A.head.ticket} = A.cut.give from rfl,f.base] at g ⊢
  change _ ≤ d * wr a + (we a + purse (P := P) K I)
  refine (Cut.secant (h.lift j) g).trans ?_
  unfold purse
  rw [Shape.vol_prod]
  pay [h.floor,K.vol_nonneg,I.vol_nonneg,(abs_le.mp j).2]

lemma sound : A.cut.Sound T where
  toFeasible := h.feasible
  stable := h.stable
  linear _ l := (Finset.mem_singleton.mp l).symm ▸ h.linear
  absorb _ _ _ l r n := (n ((Finset.mem_singleton.mp l).trans (Finset.mem_singleton.mp r).symm)).elim
  swaps l r n := (n ((Finset.mem_singleton.mp l).trans (Finset.mem_singleton.mp r).symm)).elim

end Loaded
end Arm
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
