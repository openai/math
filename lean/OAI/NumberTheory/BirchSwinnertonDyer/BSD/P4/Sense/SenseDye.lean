module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Stain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Lift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat

/-!
# Transporting étale coordinates and lifts

Uses scalarized coordinate certificates on points.
-/


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable {J K : Type} [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable (T : Sense R p J) (U : Sense R p K)
variable {x : Wrd I} {y : Wrd J} {z : Wrd K}
variable {B : AxBlock (Refinement.Axis 0) J} {C : AxBlock (Refinement.Axis 0) K}

theorem grow_eta_impl (e : I ↪ J) (h : S.B.Sub e B) (x : Wrd I)
    (g) (hg : (S.basis x).Clears g) (a) :
    (S.grow e h x).Rel (S.grow e h 1) ((S.eta x).out g hg a)
      (((S.withB B).eta (x.reaxis e)).out _ (S.carry_basis B e hg) a) := by
  refine Txn.rel_pt (LegTwist.inflateTMap_rays _ _ _) ((S.withB B).isPMat 1).toIsWeak
    (S.isPMat x).spannedHigh (S.isPMat 1).spannedHigh fun v => Eq.le ?_
  obtain ⟨k,w,p⟩ := S.exists_stain (((S.eta x).out g hg a).pt v) ()
  refine (Stamp.stain (S.stamp_grow h 1) p).eq_eta _ ?_ ?_
  · rw [leg_grow, leg_grow, leg_eta]
  · rw [← map_add]
    exact Stamp.stain (S.stamp_grow h x) p.eta

theorem red_eta_impl {n} (h : n ≤ S.n) (x : Wrd I) (g) (hg : (S.basis x).Clears g) (a) :
    (S.red h x).Rel (S.red h 1) ((S.eta x).out g hg a)
      (((S.withN n).eta x).out _ (S.red_basis h hg) a) := by
  refine Txn.rel_pt (.id _) ((S.withN n).isPMat 1).toIsWeak
    (S.isPMat x).spannedHigh (S.isPMat 1).spannedHigh fun v => Eq.le ?_
  obtain ⟨k,w,p⟩ := S.exists_stain (((S.eta x).out g hg a).pt v) ()
  exact (p.red h).eq_eta _ (by rw [leg_red, leg_red, leg_eta]) (p.eta.red h)


theorem stack_eta_impl (e : I ↪ K) (f : J ↪ K) (h : S.B.Sub e C) (k : B.Sub f C)
    (hd : Disjoint S.B.s B.s) (x : Wrd I) (y : Wrd J)
    (v : Pt (S.X x)) (w : Pt ((S.withB B).X y))
    (i j) (hi : (S.basis x).Clears i) (hj : ((S.withB B).basis y).Clears j) (a b) :
    (((S.withB C).eta (x.reaxis e * y.reaxis f)).out _
        (S.join_basis B C e f hi hj) (a,b)).pt
        ((S.stack e f h k hd x y).pt v w) =
      (S.square e f h k hd).pt
        (((S.eta x).out i hi a).pt v) ((((S.withB B).eta y).out j hj b).pt w) := by
  obtain ⟨l,t,p⟩ := S.exists_stain (((S.eta x).out i hi a).pt v) ()
  obtain ⟨m,r,q⟩ := (S.withB B).exists_stain ((((S.withB B).eta y).out j hj b).pt w) ()
  refine (Stamp₂.stain (S.stamp_square h k hd) p q).eq_eta _ ?_ ?_
  · rw [leg_stack, leg_square, leg_eta, leg_eta]
  · rw [add_add_add_comm, ← map_add, ← map_add]
    exact Stamp₂.stain (S.stamp_stack h k hd x y) p.eta q.eta


open LegTwist
variable {d : SBase p I} {f : Sat S.mat S.mat d}

theorem sat_tilt (g : Sat (S.X x) (S.X x) (plain d))
    {l} (w : Pt (S.slice x l)) :
    g.pt (S.tiltPt w) = S.tiltPt ((S.onSlice l g).pt w) :=
  have e : (S.tiltPt w).deg + plain d = ⟨w.deg + d,l⟩ :=
    LegTwist.ext rfl (add_zero _)
  Pt.eq_of_le (Sat.pt_le_iff _ |>.mpr ⟨e.le, rfl⟩) e

variable {S}

theorem Stain.lift {v k a t} (p : S.Stain v k a t) {g} (h : S.Lifts x f g) :
    S.Stain (g.pt v) k a (f.pt t) := by
  obtain ⟨l,w,rfl⟩ := exists_tiltPt v
  rw [sat_tilt]
  obtain ⟨p,q⟩ := p; subst t
  refine ⟨p, ?_⟩
  rw [stain_tilt, stain_tilt, ← Sat.pt_comp, ← Sat.pt_comp, (h l k p a).eq]
  symm
  apply Pt.eq_of_le (Sat.pt_relax ..)
  rw [Sat.deg_pt, Sat.deg_pt, add_comm d]

theorem Lifts.red_impl {g} (h : S.Lifts x f g) {n} (hn : n ≤ S.n)
    {f' : Sat (S.withN n).mat (S.withN n).mat d} {g'}
    (h' : (S.withN n).Lifts x f' g')
    (e : (S.matReduce hn).Rel (S.matReduce hn) f f') :
    (S.red hn x).Rel (S.red hn x) g g' := by
  refine Txn.rel_pt (.id _) ((S.withN n).isPMat x).toIsWeak
    (S.isPMat x).spannedHigh (S.isPMat x).spannedHigh fun v => Eq.le ?_
  obtain ⟨k,p,_⟩ := S.pass_above x v.deg 0
  have pg : S.Pass x (g.pt v).deg k := by
    change (S.grid x (v.deg.leg + 0)).Clears k
    rw [add_zero]; exact p
  refine (S.withN n).stain_cancel rfl (S.red_grid hn pg) (S.red_grid hn pg) (fun a => ?_)
  have pv : S.Stain v k a _ := ⟨p,rfl⟩
  exact ((pv.red hn).lift h').eq.trans
    ((Pt.eq_of_le (e.pt (S.stainPt v p a)) rfl).trans (((pv.lift h).red hn).eq.symm))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
