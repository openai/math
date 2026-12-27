module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SashTransport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SashZone

/-! # The four comparisons -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Impl
open LegTwist P2 P3 Log SharedCat
open scoped Kronecker

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I J K : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {B : AxBlock (Refinement.Axis 0) J} {C : AxBlock (Refinement.Axis 0) K}

lemma pt_eval_grow_le (e : I ↪ J) (h : S.B.Sub e B)
    {x y : Wrd I}
    {ps : List (Cut (STw p I))} {qs : List (Cut (STw p J))}
    (rx : QSlot.Regular (S.X x) ps)
    (dx : (S.grow e h x).Descends ps qs)
    (dy : (S.grow e h y).Descends ps qs)
    {r : WZone I} (hr : r.WFAt p) (hrp : S.Restr (r.scuts p) ps)
    (hrq : (S.withB B).Restr ((r.reaxis e).scuts p) qs)
    {f : WOp x y} {g : WOp (x.reaxis e) (y.reaxis e)}
    (hf : f.Ready S) (hg : g.Ready (S.withB B))
    (kf : ∀ a ∈ f.keys, r.Fits a) (kg : ∀ a ∈ g.keys, (r.reaxis e).Fits a)
    (hm : ∀ t, (r.reaxis e).Labels t →
      g.testMat p S.n t = f.testMat p S.n (t ∘ e))
    {d : STw p I} {d' : STw p J}
    (df : STw.ofTT p f.cost ≤ d) (dg : STw.ofTT p g.cost ≤ d')
    (le : LegTwist.extendHom e d ≤ d')
    (v : Pt (S.slot x ps)) :
    ((S.grow e h y).qslot dy).pt (((f.eval S ps).relax df).pt v) ≤
      ((g.eval (S.withB B) qs).relax dg).pt
        (((S.grow e h x).qslot dx).pt v) := by
  obtain ⟨t⟩ := S.sash_grow e h x y dx dy
  exact t.compare_zone rx hr hrp hrq hf hg kf kg
    (fun s hs => (hm s hs).trans (flank_unit _).symm) df dg le v

lemma pt_eval_red_le {n} (h : n ≤ S.n)
    {x y : Wrd I}
    {ps : List (Cut (STw p I))} {qs : List (Cut (STw p I))}
    (rx : QSlot.Regular (S.X x) ps)
    (dx : (S.red h x).Descends ps qs)
    (dy : (S.red h y).Descends ps qs)
    {r : WZone I} (hr : r.WFAt p) (hrp : S.Restr (r.scuts p) ps)
    (hrq : (S.withN n).Restr (r.scuts p) qs)
    {f : WOp x y} {g : WOp x y}
    (hf : f.Ready S) (hg : g.Ready (S.withN n))
    (kf : ∀ a ∈ f.keys, r.Fits a) (kg : ∀ a ∈ g.keys, r.Fits a)
    (hm : ∀ t, r.Labels t →
      g.testMat p n t = f.testMat p n t)
    {d : STw p I} {d' : STw p I}
    (df : STw.ofTT p f.cost ≤ d) (dg : STw.ofTT p g.cost ≤ d')
    (le : d ≤ d')
    (v : Pt (S.slot x ps)) :
    ((S.red h y).qslot dy).pt (((f.eval S ps).relax df).pt v) ≤
      ((g.eval (S.withN n) qs).relax dg).pt
        (((S.red h x).qslot dx).pt v) := by
  obtain ⟨t⟩ := S.sash_red h x y dx dy
  have eq : r.reaxis (Function.Embedding.refl I) = r := by cases r <;> rfl
  exact t.compare_zone rx hr hrp (by rw [eq]; exact hrq) hf hg kf
    (by rw [eq]; exact kg)
    (by rw [eq]; exact fun s hs => (hm s hs).trans (flank_unit _).symm)
    df dg ((extend_refl d).le.trans le) v

lemma pt_eval_stack_left_le (e : I ↪ K) (l : J ↪ K) (h : S.B.Sub e C) (k : B.Sub l C)
    (hd : Disjoint S.B.s B.s)
    {x y : Wrd I} {z : Wrd J} {ms : List (Cut (STw p J))}
    {ps : List (Cut (STw p I))} {qs : List (Cut (STw p K))}
    (rx : QSlot.Regular (S.X x) ps) (rz : QSlot.Regular ((S.withB B).X z) ms)
    (dx : (S.stack e l h k hd x z).Descends ps ms qs)
    (dy : (S.stack e l h k hd y z).Descends ps ms qs)
    {r : WZone I} (hr : r.WFAt p) (hrp : S.Restr (r.scuts p) ps)
    (hrq : (S.withB C).Restr ((r.reaxis e).scuts p) qs)
    {f : WOp x y} {g : WOp (x.reaxis e * z.reaxis l) (y.reaxis e * z.reaxis l)}
    (hf : f.Ready S) (hg : g.Ready (S.withB C))
    (kf : ∀ a ∈ f.keys, r.Fits a) (kg : ∀ a ∈ g.keys, (r.reaxis e).Fits a)
    (hm : ∀ t, (r.reaxis e).Labels t →
      g.testMat p S.n t = f.testMat p S.n (t ∘ e) ⊗ₖ 1)
    {d : STw p I} {d' : STw p K}
    (df : STw.ofTT p f.cost ≤ d) (dg : STw.ofTT p g.cost ≤ d')
    (le : LegTwist.extendHom e d ≤ d')
    (v : Pt (S.slot x ps)) (w : Pt ((S.withB B).slot z ms)) :
    ((S.stack e l h k hd y z).qslot dy).pt (((f.eval S ps).relax df).pt v) w ≤
      ((g.eval (S.withB C) qs).relax dg).pt
        (((S.stack e l h k hd x z).qslot dx).pt v w) := by
  refine Pt.le_slot ((S.withB B).isPMat z) rz ((S.withB C).slot_weak _ _)
    (Stack.flow_left _ _ (joinMap_left_rays _ _ _ (atlas _) _))
    ((Stack.flow_left _ _ (joinMap_left_rays _ _ _ (atlas _) _)).trans (Sat.flow _ _)) ?_ w
  intro w'
  obtain ⟨t⟩ := S.sash_stack_left e l h k hd x y z dx dy w'
  exact t.compare_zone rx hr hrp hrq hf hg kf kg hm df dg le v

lemma pt_eval_stack_right_le (e : I ↪ K) (l : J ↪ K) (h : S.B.Sub e C) (k : B.Sub l C)
    (hd : Disjoint S.B.s B.s)
    {x y : Wrd J} {z : Wrd I} {ms : List (Cut (STw p I))}
    {ps : List (Cut (STw p J))} {qs : List (Cut (STw p K))}
    (rx : QSlot.Regular ((S.withB B).X x) ps) (rz : QSlot.Regular (S.X z) ms)
    (dx : (S.stack e l h k hd z x).Descends ms ps qs)
    (dy : (S.stack e l h k hd z y).Descends ms ps qs)
    {r : WZone J} (hr : r.WFAt p) (hrp : (S.withB B).Restr (r.scuts p) ps)
    (hrq : (S.withB C).Restr ((r.reaxis l).scuts p) qs)
    {f : WOp x y} {g : WOp (z.reaxis e * x.reaxis l) (z.reaxis e * y.reaxis l)}
    (hf : f.Ready (S.withB B)) (hg : g.Ready (S.withB C))
    (kf : ∀ a ∈ f.keys, r.Fits a) (kg : ∀ a ∈ g.keys, (r.reaxis l).Fits a)
    (hm : ∀ t, (r.reaxis l).Labels t →
      g.testMat p S.n t = 1 ⊗ₖ f.testMat p S.n (t ∘ l))
    {d : STw p J} {d' : STw p K}
    (df : STw.ofTT p f.cost ≤ d) (dg : STw.ofTT p g.cost ≤ d')
    (le : LegTwist.extendHom l d ≤ d')
    (v : Pt ((S.withB B).slot x ps)) (w : Pt (S.slot z ms)) :
    ((S.stack e l h k hd z y).qslot dy).pt w (((f.eval (S.withB B) ps).relax df).pt v) ≤
      ((g.eval (S.withB C) qs).relax dg).pt
        (((S.stack e l h k hd z x).qslot dx).pt w v) := by
  refine Pt.le_slot (S.isPMat z) rz ((S.withB C).slot_weak _ _)
    (Stack.flow_right _ _ (joinMap_right_rays _ _ _ (atlas _) _))
    ((Stack.flow_right _ _ (joinMap_right_rays _ _ _ (atlas _) _)).trans (Sat.flow _ _)) ?_ w
  intro w'
  obtain ⟨t⟩ := S.sash_stack_right e l h k hd x y z dx dy w'
  exact t.compare_zone rx hr hrp hrq hf hg kf kg
    (fun s hs => (hm s hs).trans (flank_right _).symm) df dg le v

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Impl
