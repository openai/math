module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Reactor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Raise

/-!
# Raising residue to strong depth
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
namespace BSD.P4.Rec
open Depth

variable {D : Type*} [Category* D] [Preadditive D] [RankCat D] [IntegralCat D]
  {T : TameSys D} {r : Regime}
  [T.Law] [T.RankComplete]

namespace Slots
variable (R : Slots (RCat T r))

structure Potent : Prop where
  sum (i : ℤ) : (R.sum i).Potent

lemma Potent.lane {R} (h : (R : Slots (RCat T r)).Potent) (i : ℤ) :
    (R.lane i).Integral := (h.sum i).right

lemma Potent.term {R} (h : (R : Slots (RCat T r)).Potent) (i : ℤ) :
    (R.term i).Integral := (h.sum i).pt

variable [T.integral.RankComplete]

@[instance_reducible]
def raiseStrong (p : R.Potent) : Slots (SCat T r) where
  lane i := (R.lane i).raiseStrong (p.lane i)
  sum i := (R.sum i).raiseStrong (p.sum i)

lemma forget_raiseStrong (p : R.Potent) :
    (R.raiseStrong p).image (SCat.forget T r) = R := rfl

lemma forget_d0 (p : R.Potent) (i : ℤ) :
    (SCat.forget T r).map ((R.raiseStrong p).d0 i) = R.d0 i :=
  (R.raiseStrong p).map_d0 _ _

end Slots

lemma zero_raiseStrong [T.integral.RankComplete] {X : RCat T r}
    (p : X.Integral) (z : IsZero X) : IsZero (X.raiseStrong p) := by
  rw [IsZero.iff_id_eq_zero] at *
  exact viaForget z

namespace Stack
variable (R : Stack (RCat T r))

structure Potent : Prop where
  slot (s : ℝ) : (R.slot s).Potent
  move (s t : ℝ) (i : ℤ) : (R.move s t i).Potent
  lie (s : ℝ) : (R.lie s).hom.Potent
  lie_inv (s : ℝ) : (R.lie s).inv.Potent

variable [T.integral.RankComplete]

@[instance_reducible]
def raiseStrong (p : R.Potent) : Stack (SCat T r) where
  base := R.base
  gain := R.gain
  gain_nonneg := R.gain_nonneg
  J := R.J.raiseStrong (p.lie 0).source
  slot s := (R.slot s).raiseStrong (p.slot s)
  move s t i := (R.move s t i).raiseStrong (p.move s t i)
  move_id s i := viaForget (R.move_id s i)
  move_comp h i := viaForget (R.move_comp h i)
  neg s _ hi := zero_raiseStrong ((p.slot _).lane _) (R.neg s hi)
  low h _ hi := zero_raiseStrong ((p.slot _).lane _) (R.low h hi)
  lie s := raiseIso (R.lie s) (p.lie s) (p.lie_inv s)
  lie_move s t := viaForget (R.lie_move s t)

lemma forget_raiseStrong (p : R.Potent) :
    (R.raiseStrong p).image (SCat.forget T r) = R := rfl

lemma forget_slide (p : R.Potent) (s t : ℝ) (i : ℤ) :
    (SCat.forget T r).map ((R.raiseStrong p).slide s t i) = R.slide s t i := rfl

lemma Potent.slide {R} (p : (R : Stack (RCat T r)).Potent) (s t : ℝ) (i : ℤ) :
    (R.slide s t i).Potent := potent_forget ((R.raiseStrong p).slide s t i)

end Stack

namespace Reactor
variable {R : Stack (RCat T r)} (q : Reactor R)

structure Potent : Prop where
  stack : R.Potent
  d (s : ℝ) (i : ℤ) : (q.d s i).Potent
  zeta (s : ℝ) : (q.zeta s).Potent

variable [T.integral.RankComplete]

@[instance_reducible]
def raiseStrong (p : q.Potent) : Reactor (R.raiseStrong p.stack) where
  d s i := (q.d s i).raiseStrong (p.d s i)
  sq s i := viaForget (q.sq s i)
  pad s := viaForget (q.pad s)
  trunc h i := viaForget (q.trunc h i)
  reach hs h h' i := viaForget (q.reach hs h h' i)
  gap {s t} h h' i := by
    apply viaForget
    rw [Functor.map_comp, Functor.map_sub, Functor.map_sub,
      ((R.raiseStrong p.stack).slot t).map_d0]
    exact q.gap h h' i
  zeta s := (q.zeta s).raiseStrong (p.zeta s)
  zeta_lieπ s := viaForget (q.zeta_lieπ s)
  zeta_d s := viaForget (q.zeta_d s)

lemma forget_raiseStrong (p : q.Potent) :
    (q.raiseStrong p).image (SCat.forget T r) = q := rfl

end Reactor
end BSD.P4.Rec

namespace BSD.P4.Rec
open Depth

variable {D : Type*} [Category* D] [Preadditive D] [IntegralCat D]

/-- Integrity and tameness for a system of core terms, in both lanes
and slots, including the chosen four sum arrows. -/
structure Slots.CoreLaw (R : Slots D) (T : TameSys D) : Prop where
  lane : T.integral.GoodObj (fun i : ℤ => (i : ℝ)) R.lane
  term : T.integral.GoodObj (fun i : ℤ => (i : ℝ)) R.term
  fst : T.integral.GoodMap (fun i : ℤ => (i : ℝ)) (fun i => (R.sum i).fst)
  snd : T.integral.GoodMap (fun i : ℤ => (i : ℝ)) (fun i => (R.sum i).snd)
  inl : T.integral.GoodMap (fun i : ℤ => (i : ℝ)) (fun i => (R.sum i).inl)
  inr : T.integral.GoodMap (fun i : ℤ => (i : ℝ)) (fun i => (R.sum i).inr)

structure Stack.CoreLaw (R : Stack D) (T : TameSys D) : Prop where
  J : IntObj R.J
  slot (s : ℝ) : (R.slot s).CoreLaw T
  lie (s : ℝ) : ∃ d : ℕ, 0 < d ∧ IntMap (d • (R.lie s).hom)
  lie_inv (s : ℝ) : ∃ d : ℕ, 0 < d ∧ IntMap (d • (R.lie s).inv)
  move (s t : ℝ) : T.strong.GoodMap (fun i : ℤ => (i : ℝ)) (R.move s t)

structure Reactor.CoreLaw {R : Stack D} (q : Reactor R) (T : TameSys D) : Prop where
  stack : R.CoreLaw T
  d (s : ℝ) : T.strong.GoodMap (fun i : ℤ => (i : ℝ)) (q.d s)
  zeta (s : ℝ) : ∃ d : ℕ, 0 < d ∧ IntMap (d • q.zeta s)

variable [RankCat D] {T : TameSys D} [T.Law] [T.RankComplete]
  [T.AllObj] [T.AllMap]

lemma Slots.CoreLaw.potent {R : Slots D} (h : R.CoreLaw T) (r : Regime) :
    (R.image (RCat.core T r)).Potent where
  sum i := {
    fst := RCat.potent_core_integral _ _ (h.term.2 _) (h.lane.2 _) (h.fst.2 i)
    snd := RCat.potent_core_integral _ _ (h.term.2 _) (h.lane.2 _) (h.snd.2 i)
    inl := RCat.potent_core_integral _ _ (h.lane.2 _) (h.term.2 _) (h.inl.2 i)
    inr := RCat.potent_core_integral _ _ (h.lane.2 _) (h.term.2 _) (h.inr.2 i)
  }

lemma Stack.CoreLaw.potent {R : Stack D} (h : R.CoreLaw T) (r : Regime) :
    (R.image (RCat.core T r)).Potent where
  slot s := (h.slot s).potent r
  move s t i := by
    obtain ⟨_,p,g⟩ := (h.move s t).2.at_index i
    exact RCat.potent_core _ _ ((h.slot s).lane.2 _) ((h.slot t).lane.2 _) p g
  lie s := by
    obtain ⟨_,p,g⟩ := h.lie s
    exact RCat.potent_core _ _ h.J ((h.slot s).lane.2 _) p g
  lie_inv s := by
    obtain ⟨_,p,g⟩ := h.lie_inv s
    exact RCat.potent_core _ _ ((h.slot s).lane.2 _) h.J p g

lemma Reactor.CoreLaw.potent {R : Stack D} {q : Reactor R} (h : q.CoreLaw T) (r : Regime) :
    (q.image (RCat.core T r)).Potent where
  stack := h.stack.potent r
  d s i := by
    obtain ⟨_,p,g⟩ := (h.d s).2.at_index i
    exact RCat.potent_core _ _ ((h.stack.slot s).term.2 _) ((h.stack.slot s).term.2 _) p g
  zeta s := by
    obtain ⟨_,p,g⟩ := h.zeta s
    exact RCat.potent_core _ _ h.stack.J ((h.stack.slot s).term.2 _) p g

end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
