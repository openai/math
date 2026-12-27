module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Curve

/-!
# Hop and prepayment

For one hop the input may already sag. Before crossing,
use a prepaid guard to restore the critical width
at the departing axis.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat Msg Node Tile

variable {C : Context} {W : WX C} {m : Msg} {ℓ : Nat.Primes}
  {b : m.Bind ℓ} {R : Reel W b} {n : ℕ}
variable {i j : W.I} {E : Cut Seam} {t : W.T}
open Postal
variable {K J d e : Cut ℝ} {c cut : ℝ}

structure Hop (m : Msg) (E : Cut Seam)
    (e K : Cut ℝ) (c : ℝ) (d J : Cut ℝ) (cut : ℝ) where
  pre : Cut ℝ
  fare : Cut ℝ
  extra : Cut Pole
  sum : pre + fare = d
  off (a) : apart (m.depthCut a).val extra.val
  pay : Pays m.A E true (pin m.p fare + extra.val)
  forward : Forward E cut c
  bridge : Bridges m.p (revCut E) e pre
  hold : Bridges m.p E (J+d) K

@[simp]
lemma Tile.Up.chain {X Y Z : Tile W} (h : X.Up Y) (k : Y.Up Z) {w} (x : X.col R w) :
    k.go (h.go x) = (h.via k).go x :=
  (Category.assoc ..).trans (congrArg _ (h.turn.hom_trans ..))

private lemma Tile.Up.drift_zero {X Y : Tile W} (h : X.Up Y) (a : Cut ℝ)
    (fee : X.t + m.drift j a.val = Y.t)
    (k : m.DialsAll Y.sh j a)
    {w} (x : X.col R w) : h.go x = 0 := by
  have z : h.turn.hom w = 0 := by
    funext v
    change (h.turn.sense v).hom _ = 0
    rw [Page.Turn.hom,QSlot.Step.hom_eq_zero _
      ((k v).killed (List.mem_singleton_self _) w),Functor.map_zero]
    rw [← fee,TMap.add]
    refine add_le_add le_rfl (Eq.le (Eq.symm ?_))
    exact congrArg Subtype.val (W.tw_pinCut v j ⟨Ctrl.const _ (m.depthCut a).val, fun _ => (m.depthCut a).2⟩)
  exact (congrArg _ z).trans Limits.comp_zero

variable [Subsingleton W.α]
namespace Route

variable (r : Route i j E)
include r

lemma hears_i : ((r.booth m t K).node R n).Hears i :=
  ⟨b.ne,_,r.dials m K _⟩

lemma hears_j (g : Bridges m.p E K J) :
    ((r.booth m t K).node R n).Hears j :=
  ⟨b.ne,_,r.dials_bridge m g _⟩

lemma boost {u} (h : t ≤ u) : (r.booth m t K).Up (r.booth m u K) :=
  .up _ h

lemma arrive (g : Bridges m.p E K J) :
    (r.flip.booth m t J).Up (r.booth m t K) := by
  refine Sheet.Edge.turn ?_ _
  intro w
  have b : ((r.flip.joint m J).page w).Edge ((r.joint m K).page w) := by
    rw [Page.Edge,r.flip.page_joint,LegTwist.edgeCut_rev]
    exact w.sense.restr_cons.mpr ⟨r.killed m K w,r.dials_bridge m g w⟩
  exact b

/-- Shift from the incoming window, prepaying at the
opposite axis. In this lemma the incoming axis is `i`. -/
private lemma prepay {q : Cut ℝ} (bridge : Bridges m.p E e q)
    {x : (m.sag i t e K).col R (m.word i c)} (wx : Wrote x) :
    ∃ y : (r.booth m (t + m.drift j q.val) K).col R (m.word i c), Wrote y ∧
      ∀ (n) (B : b.Lane) (f), Straight B (recd (here n x)) f →
        ∀ r₀, B.ok r₀ → Meet (f r₀) (recd (here n y) r₀)
          ((r.booth m (t + m.drift j q.val) K).node R n) := by
  let u := t + m.drift j q.val
  have l : t ≤ u := le_add_of_nonneg_right (bump_pos _ _ q.2)
  let long := r.booth m (u + m.drift i e.val) (K+e)
  let head := r.booth m long.t e
  have st : Stripe (r.booth m (t + m.drift j q.val) K) long head := ⟨rfl,r.stripe m u K e⟩
  have a : (r.booth m (t + m.drift j q.val) K).Up long := .of_stamp st.shape.fst
  have d : long.Up head := r.shut (show e.val ≤ _ from le_add_of_nonneg_left K.2)
  have h : (m.sag i t e K).Up long :=
    (r.board m _).via (r.boost (add_le_add l le_rfl))

  obtain ⟨y,wy,hy⟩ := st.mend a d (h.write wx) (by
    rw [Tile.Up.chain]
    exact (h.via d).drift_zero q (add_right_comm t _ _) (r.dials_bridge m bridge) x)
  refine ⟨y,wy,fun n B f k row hr => ?_⟩
  have eq : a.see.go (here n y) = h.see.go (here n x) := by
    rw [← a.here_go, ← h.here_go,hy]
  apply Meet.cancel a.see (st.inj a) (((r.board m K).via (r.boost l)).see) (.refl _)
  exact ((k.meet row hr).up h.see).trans ((h.see.meet_recd m.hears r.hears_i rfl row).trans
    (a.see.meet_recd r.hears_i r.hears_i eq row).symm)

end Route

namespace Hop
variable (a : Hop m E e K c d J cut) (r : Route i j E) (t : W.T)

abbrev seed (i : W.I) (t : W.T) := t + m.drift i a.pre.val
abbrev late (_ : Hop m E e K c d J cut) (i : W.I) (t : W.T) := t + m.drift i d.val

abbrev dock := r.booth m (a.seed i t) (J+d)

/-- Prepayment law, at a sensor and on a lane. -/
def Begun (B : b.Lane) (x : (R.win n j t K).RowVals)
    (y : ((a.dock r t).node R n).Val (m.word j c)) : Prop :=
  ∀ row, B.ok row → Meet (x row) (recd y row) ((a.dock r t).node R n)

lemma prep {x : (m.sag j t e K).col R (m.word j c)} (wx : Wrote x) :
    ∃ y : (a.dock r t).col R (m.word j c), Wrote y ∧
      ∀ (n) (B : b.Lane) (f), Straight B (recd (here n x)) f →
        a.Begun r t B f (here n y) := by
  obtain ⟨u,wu,h⟩ := r.flip.prepay a.bridge wx
  have stage : (r.flip.booth m (t + m.drift i a.pre.val) K).Up (a.dock r t) := r.arrive a.hold
  refine ⟨_,stage.write wu,fun n B f st row hr => ?_⟩
  rw [Tile.Up.here_go]
  exact ((h n B f st row hr).up stage.see).trans
    (stage.see.meet_recd r.flip.hears_i (r.hears_j a.hold) rfl _)

end Hop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
