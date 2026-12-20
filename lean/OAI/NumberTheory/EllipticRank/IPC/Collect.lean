module

public import OAI.NumberTheory.EllipticRank.IPC.Launch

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

lemma Stage.Model.project {S T : D.Stage} (g : S.Model T)
    {K I : Shape P.g} (a : Bundle P.W (K.prod I)) (x : D.Draw a.slots) (u : x.box ⊆ T.box) (v r) :
    S.wallet.q.cost v (a.proj 0 r) =
      T.τ.q (D.mode v) (widen (T.foot + tap (right (x.beam a)) r)) := by
  rw [g.cost v (a.proj 0 r) x u,watch,Draw.show_starts]
  simp only [Bundle.proj]
  erw [x.starts_const 0,test_exact,Test.exact_pull,← add_assoc,← map_add,T.restore u]
  simp only [map_add,tap,widen_exact]
  rfl

namespace Arm
variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)}
  {A : D.Arm a} {T : D.Stage}

namespace Loaded
variable (h : A.Loaded T)
include h

lemma hot (v : E.Mode) {r : ℝ} (p : 0 ≤ r) :
    (A.cut.foyer T).q v (widen ((A.cut.tape T).dil r)) ≤
      T.τ.q v (widen (T.foot + tap A.img r)) + r * dues D I + 5*r*P.s.dust := by
  have g := ((h.feasible.good h.g.toSafe).dil r).valid v
  rw [Cut.tape_dil,Cut.hold,tray_give] at g ⊢
  have b := h.bootW (h.fire r) v (r*m D) (2*r)
  have j := h.launch 0 r p (by simpa)
  rw [zero_add,zero_add] at j
  have c := b.useW j (Test.widen_mono (add_le_add (add_le_add
    (add_le_add (Test.both (T.base_le _) h.src) le_rfl) le_rfl) le_rfl))
  refine ((c.down Test.snd_le).bound g).trans ?_
  unfold dues
  exact le_of_eq (by ring)

lemma gain (v : E.Place) {r : ℝ} (p : 0 ≤ r) :
    T.τ.gap (T.foot + tap A.img r) v ≤
      (A.cut.foyer T).gain (A.cut.tape T) v + 21*r*P.s.fee I.vol := by
  have j : T.τ.p (T.foot + tap A.img r) = r * A.spark T := by
    simpa [Arm.spark] using h.g.good.H_at (.le h.img) p
  have g := h.feasible.good h.g.toSafe
  have k := g.le_gain v p
  rw [gap,g.scale p,← Cut.charge] at k
  rw [gap,j]
  have q : 5*r*P.s.dust ≤ 5*r*P.s.fee I.vol := mul_le_mul_of_nonneg_left
    (by pay [I.vol_nonneg]) (by positivity)
  linarith only [k,h.hot (some v) p, mul_le_mul_of_nonneg_left h.floor p, q]

lemma rebate {S : D.Stage} (g : S.Model T) :
    S.wallet.q.rebate P.s.B a ≤ A.cut.rebate T + purse (P := P) K I := by
  calc
    _ ≤ ∑ v, P.K.wt v * ((A.cut.foyer T).gain (A.cut.tape T) (D.place v) +
        21*P.s.B*P.s.fee I.vol) := by
      apply Finset.sum_le_sum
      intro v _
      refine mul_le_mul_of_nonneg_left ?_ (P.wt_nn v)
      rw [g.project a A.x h.sub,g.project a A.x h.sub]
      have c := h.gain (D.place v) P.s.B_pos.le
      rw [gap] at c
      let X := T.foot + tap A.img P.s.B
      have e : T.τ.q none (widen X) = T.τ.p X := congrArg (T.τ.q none) (Test.widen_plain X)
      change T.τ.q none (widen X) - T.τ.q (some (D.place v)) (widen X) ≤ _
      rwa [e]
    _ ≤ _ := by
      simp only [mul_add,Finset.sum_add_distrib, ← Finset.sum_mul]
      refine add_le_add le_rfl ?_

      have i : 0 ≤ 21*P.s.B*P.s.fee I.vol :=
        mul_nonneg (by have := P.s.B_pos; positivity) (by pay [I.vol_nonneg])
      refine (mul_le_mul_of_nonneg_right P.wt_le i).trans ?_
      have f : 0 ≤ P.s.fee I.vol := by pay [I.vol_nonneg]
      unfold purse
      rw [← mul_assoc,Shape.vol_prod]
      exact mul_le_mul (by pay [P.s.B_le]) (by pay [K.vol_nonneg]) f (by positivity)

end Loaded
end Arm
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
