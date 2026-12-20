module

import OAI.NumberTheory.BSD.C11.F.Built.Chart
public import OAI.NumberTheory.BSD.C11.F.Opt.Penalty
public import OAI.NumberTheory.BSD.C05.Energy.EI
public import OAI.NumberTheory.BSD.C11.B.Rinse
public import OAI.NumberTheory.BSD.C11.H.W.QNeutral
import OAI.NumberTheory.BSD.Prob.Energy.Area
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Transport
import OAI.NumberTheory.BSD.Prob.Degree.Opt

set_option autoImplicit false
public section
noncomputable section

namespace OAI.NumberTheory.BSD.Paints.MatrixDegree
open HeckeWeil.AR

variable {P : Paint} {M : Type*} [RankLat M] {D : MatrixDegree P M}
    {X Y : P.Swatch}

set_option maxHeartbeats 800000 in
lemma Basic.exactMinorant_bid (h : D.Basic 0) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hn : (D.view Y).Neutral)
    {ι : Type} [Fintype ι] (U : ι → M) (hr : ∀ i, D.reg (U i))
    (hz : ∀ i, (D.view Y).d (U i) = 0)
    {a : ι → ℝ} (ha : 0 ≤ a)
    (hc : (D.channel (bid (X+Y) U a)).Closed) :
    (D.channel (bid (X+Y) U a)).ExactMinorant (D.channel (bid X U a)) := by
  have d {u} (hu : D.reg u) :
      (D.channel (bid (X+Y) U a)).d u =
        (D.channel (bid X U a)).d u + (D.view Y).d u := by
    rw [D.d_channel_bid (add_nonneg hx hy) _ ha hu, D.d_channel_bid hx _ ha hu,
      Paint.dot_add_left, D.d_view hy, add_right_comm]
  have le {u} (hu : D.reg u) := (d hu).trans_le (add_le_of_nonpos_right (hn.nonpos u))
  refine ⟨hc, fun _ => id, le, fun t => le_of_eq (congrFun (Eq.symm ?_) t)⟩
  apply (h.finite.ok (bid_nonneg U hx ha)).finite.call_eq_of_le rfl
  · rw [d D.reg_top, hn.top, add_zero]
  · intro s
    apply Degree.call_le
    intro u hu
    have bound := (D.channel (bid X U a)).le_call hu s
    exact le_trans (sub_le_sub (le hu) le_rfl) bound
  · have hp : D.pay 0 (bid X U a) (bid Y U 0) = 0 := by
      rw [pay_bid]
      simp [← D.d_view hy, hz]
    have hh := h.dec hr hx hy ha (le_refl 0)
    rwa [hp, add_zero, bid_zero, bid_add_bare] at hh

theorem Basic.exactMinorant (h : D.Basic 0) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hn : (D.view Y).Neutral) (hc : (D.view (X+Y)).Closed)
    {L : Type*} [RankLat L] {E F : Degree L} {f : L → M}
    (he : E.AsStep (D.view (X+Y)) f)
    (hf : F.AsStep (D.view X) f)
    (hb : (D.view Y).d (f ⊥) = 0)
    (ht : (D.view Y).d (f ⊤) = 0)
    {K : L} (hK : F.reg K) (hz : (D.view Y).d (f K) = 0) (s : ℝ) :
    (E.bonus s K).ExactMinorant (F.bonus s K) := by
  apply (he.bonus ..).exactMinorant (hf.bonus ..)
  · rw [Degree.d_bonus _ _ _ he.reg_bot, Degree.d_bonus _ _ _ hf.reg_bot,
      D.d_view (add_nonneg hx hy), D.d_view hx, Paint.dot_add_left, ← D.d_view hy, hb, add_zero]
  intro t
  let U : Fin 3 → M := ![f K, f ⊥, f ⊤]
  let a : Fin 3 → ℝ := ![max s 0, max t 0, max t 0]
  have ha : 0 ≤ a := by
    intro i
    fin_cases i <;> exact le_max_right ..
  have hr (i) : D.reg (U i) := by
    fin_cases i
    · exact hf.reg.mpr hK
    · exact hf.reg_bot
    · exact hf.reg.mpr F.reg_top
  have hnU (i) : (D.view Y).d (U i) = 0 := by
    fin_cases i
    · exact hz
    · exact hb
    · exact ht
  have eq {Z} (hZ : 0 ≤ Z) : D.channel (bid Z U a) =
      (((D.view Z).bonus s (f K)).bonus t (f ⊥)).bonus t (f ⊤) := by
    refine Degree.ext _ _ (fun _ => Iff.rfl) (fun x hx => ?_)
    rw [D.d_channel_bid hZ U ha hx, Fin.sum_univ_three, Degree.d_bonus,
      Degree.d_bonus, Degree.d_bonus, D.d_view hZ]
    · simp [U, a, add_assoc]
    all_goals exact hx
  rw [← eq hx, ← eq (add_nonneg hx hy)]
  apply h.exactMinorant_bid hx hy hn U hr hnU ha
  rw [eq (add_nonneg hx hy)]
  exact ((hc.bonus ..).bonus ..).bonus ..

end OAI.NumberTheory.BSD.Paints.MatrixDegree

namespace OAI.NumberTheory.BSD.Degree.AsStep
open HeckeWeil.AR

variable {L M : Type*} [RankLat L] [RankLat M]
    {D : Degree L} {E : Degree M} {f : L → M}

lemma neutral (h : D.AsStep E f) (hn : E.Neutral)
    (hb : E.d (f ⊥) = 0) (ht : E.d (f ⊤) = 0) : D.Neutral where
  top := by rwa [h.d D.reg_top, hb, zero_add] at ht
  nonpos x := by
    by_cases hx : D.reg x
    · simpa only [h.d hx, hb, zero_add] using hn.nonpos (f x)
    · exact (D.d_eq_zero hx).le

end OAI.NumberTheory.BSD.Degree.AsStep

namespace OAI.NumberTheory.BSD.QDegree
open HeckeWeil.AR QHerm
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {β : Set.Ioc (0 : ℝ) 1}
    {L M : Type*} [RankLat L] [RankLat M]
    {D : QDegree ι L} {E : QDegree ι M} {f : L → M}

/-- Degree-preserving identification with an interval. -/
structure AsStep (D : QDegree ι L) (E : QDegree ι M) (f : L → M) : Prop where
  scalar {A} (ha : 0 ≤ A) : (D.scalar A ha).AsStep (E.scalar A ha) f

namespace AsStep

lemma refl (D : QDegree ι L) : D.AsStep D id := ⟨fun _ => .refl _⟩

lemma trans {N : Type*} [RankLat N] {F : QDegree ι N} {g : M → N} (h : D.AsStep E f)
    (k : E.AsStep F g) : D.AsStep F (g ∘ f) :=
  ⟨fun ha => (h.scalar ha).comp (k.scalar ha)⟩

variable (h : D.AsStep E f)
include h

lemma reg (x) : E.reg (f x) ↔ D.reg x :=
  (h.scalar (le_refl 0)).reg

lemma d {x} (hx : D.reg x) : E.d (f x) = E.d (f ⊥) + D.d x := by
  apply QHerm.ext_eval
  intro z
  rw [eval_add, ← inner_rankOne, ← inner_rankOne, ← inner_rankOne]
  exact (h.scalar (rankOne_nonneg z)).d hx

lemma closed (he : E.Closed) : D.Closed :=
  D.closed_iff_scalar.mpr fun _ ha => (h.scalar ha.nonneg).closed (he.scalar ha)

lemma neutral (he : E.Neutral) (hb : E.d (f ⊥) = 0) (ht : E.d (f ⊤) = 0) : D.Neutral := by
  refine D.neutral_iff_scalar.mpr fun _ ha => (h.scalar ha).neutral (he.scalar ha) ?_ ?_
  · rw [d_scalar, hb, inner_zero_left]
  · rw [d_scalar, ht, inner_zero_left]

end AsStep

structure Level (D : QDegree ι L) (β : Set.Ioc (0 : ℝ) 1) : Prop where
  closed : D.Closed
  neutral : D.Neutral
  ei : (D.real β).EI 0

def Halo (D : QDegree ι L) (β : Set.Ioc (0 : ℝ) 1) (Y : QHerm ι) : Prop :=
  0 ≤ Y ∧ ∃ (N : Type 1) (_ : RankLat N) (E : QDegree ι N) (f : L → N),
    E.Level β ∧ D.AsStep E f ∧ ⟪E.d (f ⊥), Y⟫ = 0 ∧ ⟪E.d (f ⊤), Y⟫ = 0

variable {X Y Z : QHerm ι}

lemma Level.halo {N : Type 1} [RankLat N] {T : QDegree ι N} (h : T.Level β) (hy : 0 ≤ Y) :
    T.Halo β Y :=
  ⟨hy, N, inferInstance, T, id, h, .refl _, by simp, by simp [h.neutral.top]⟩

lemma AsStep.halo (h : D.AsStep E f) (k : E.Halo β Y)
    (hb : ⟪E.d (f ⊥), Y⟫ = 0) (ht : ⟪E.d (f ⊤), Y⟫ = 0) : D.Halo β Y := by
  obtain ⟨hy, N, i, T, g, ht', hg, hb', _⟩ := k
  refine ⟨hy,N,i,T,_,ht',h.trans hg,?_,?_⟩
  · rw [Function.comp_apply, hg.d ((h.reg _).mpr D.reg_bot), inner_add_left, hb, hb', add_zero]
  · rw [Function.comp_apply, hg.d ((h.reg _).mpr D.reg_top), inner_add_left, ht, hb', add_zero]

namespace Halo

variable (h : D.Halo β Y)
include h

lemma nonneg : 0 ≤ Y := h.1

lemma neutral : (D.scalar Y h.nonneg).Neutral := by
  obtain ⟨_, N, i, T, g, ht', hg, hb, ht⟩ := h
  exact (hg.scalar _).neutral (ht'.neutral.scalar _) hb ht

lemma agree (he : ∀ A : QHerm ι, A ≤ 0 → ⟪A,Y⟫ = 0 → ⟪A,X⟫ = ⟪A,Z⟫)
    {x : L} (hx : ⟪D.d x,Y⟫ = 0) :
    ⟪D.d x,X⟫ = ⟪D.d x,Z⟫ := by
  by_cases hr : D.reg x
  · obtain ⟨_, N, i, T, g, ht, hg, hb, _⟩ := h
    have eq := he _ (ht.neutral.nonpos (g x)) (by
      rw [hg.d hr, inner_add_left, hx, hb, add_zero])
    rwa [hg.d hr, inner_add_left, inner_add_left, he _ (ht.neutral.nonpos _) hb,
      add_right_inj] at eq
  · simp [D.d_eq_zero hr]

variable (hx : 0 ≤ X) (hp : (X+Y).PD)
    {K : L} (hr : D.reg K) (hk : ⟪D.d K,Y⟫ = 0)
include hr hk

lemma minorant (s : ℝ) :
    ((D.scalar _ hp.nonneg).bonus s K).ExactMinorant ((D.scalar X hx).bonus s K) := by
  obtain ⟨hy, N, i, T, g, ht', hg, hb, ht⟩ := h
  refine ht'.ei.toBasic.exactMinorant (f := g) (rinse_nonneg β hx) (rinse_nonneg β hy)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ s
  · rw [view_real_rinse T β hy]
    exact ht'.neutral.scalar _
  · rw [← map_add, view_real_rinse T β hp.nonneg]
    exact ht'.closed.scalar hp
  · rw [← map_add, view_real_rinse T β hp.nonneg]
    exact hg.scalar _
  · rw [view_real_rinse T β hx]
    exact hg.scalar _
  · rw [view_real_rinse T β hy]; exact hb
  · rw [view_real_rinse T β hy]; exact ht
  · exact hr
  · rw [view_real_rinse T β hy, d_scalar, hg.d hr, inner_add_left, hk, hb, add_zero]

include hp

lemma opt_weak (s t : ℝ) :
    ((D.scalar X hx).bonus s K).Opt t (((D.scalar X hx).bonus s K).weak t) :=
  (h.minorant hx hp hr hk s).opt_weak t

lemma weak_flat (s t : ℝ) :
    ⟪D.d (((D.scalar X hx).bonus s K).weak t), Y⟫ = 0 := by
  have m := h.minorant hx hp hr hk s
  have ho := m.closed.opt_weak t
  have eq := m.d_opt ho
  have reg := ho.reg
  rw [Degree.reg_bonus, reg_scalar] at reg
  rw [← m.weak]
  rwa [Degree.d_bonus _ _ _ reg, Degree.d_bonus _ _ _ reg, add_left_inj, d_scalar, d_scalar,
    inner_add_right, add_eq_left] at eq

variable (hz : 0 ≤ Z) (hpz : (Z+Y).PD)
    (he : ∀ A : QHerm ι, A ≤ 0 → ⟪A,Y⟫ = 0 → ⟪A,X⟫ = ⟪A,Z⟫)
include he

private lemma weak_value (s t : ℝ) :
    let x := ((D.scalar X hx).bonus s K).weak t
    ((D.scalar Z hz).bonus s K).d x - t * len x = ((D.scalar X hx).bonus s K).call t := by
  have ho := h.opt_weak hx hp hr hk s t
  have reg := ho.reg
  rw [Degree.reg_bonus, reg_scalar] at reg
  dsimp only
  rw [← ho.eq, Degree.d_bonus _ _ _ reg, Degree.d_bonus _ _ _ reg, d_scalar, d_scalar,
    h.agree he (h.weak_flat hx hp hr hk s t)]

include hpz

private lemma weak_le (s t : ℝ) :
    ((D.scalar X hx).bonus s K).weak t ≤ ((D.scalar Z hz).bonus s K).weak t := by
  apply Degree.Opt.le_weak
  apply Degree.Opt.of_ge
  · exact (h.opt_weak hx hp hr hk s t).reg
  rw [h.weak_value hx hp hr hk hz he,
    ← h.weak_value hz hpz hr hk hx (fun a b c => (he a b c).symm)]
  apply Degree.le_call
  exact (h.opt_weak hz hpz hr hk s t).reg

lemma weak_eq (s : ℝ) :
    ((D.scalar X hx).bonus s K).weak = ((D.scalar Z hz).bonus s K).weak :=
  funext fun t => le_antisymm (h.weak_le hx hp hr hk hz hpz he s t)
    (h.weak_le hz hpz hr hk hx hp (fun a b c => (he a b c).symm) s t)

end Halo
end OAI.NumberTheory.BSD.QDegree

/-! ## AsSteps via chart maps -/

namespace OAI.NumberTheory.BSD
open ShaFiniteness Stage Obj HeckeWeil.AR

variable {G : Stage} [G.Full] {P : Palette G} {x y : P.Expr} {f : P.obj x ⟶ₒ P.obj y}

variable {ι : Type} [Fintype ι]

lemma QDegree.AsStep.of_probe
    {L M : Type*} [RankLat L] [RankLat M]
    {D : QDegree ι L} {E : QDegree ι M} {g : L → M}
    (h : ∀ z, (D.probe z).AsStep (E.probe z) g) :
    D.AsStep E g where
  scalar {_} ha := {
    le_iff := (h 0).le_iff
    rank := (h 0).rank
    convex := (h 0).convex
    reg := (h 0).reg
    d := fun {x} hx => by
      have eq : E.d (g x) = E.d (g ⊥) + D.d x := by
        apply QHerm.ext_eval
        intro z
        rw [QHerm.eval_add, ← d_probe, ← d_probe, ← d_probe]
        exact (h z).d hx
      rw [d_scalar, d_scalar, d_scalar, eq, inner_add_left]
  }

namespace QChart
variable {D : QChart ι P}

lemma asStep_map (hf : ∀ z, (D.probe z).SatMono x y f) :
    (D.d x).AsStep (D.d y) f.map :=
  .of_probe fun z => (hf z).asStep

lemma asStep_comap (hf : ∀ z, (D.probe z).StrictEpi x y f) :
    (D.d y).AsStep (D.d x) f.comap :=
  .of_probe fun z => (hf z).asStep

open scoped RealInnerProductSpace

variable {β : Set.Ioc (0 : ℝ) 1} {Y : QHerm ι}

lemma halo_of_satMono (hf : ∀ z, (D.probe z).SatMono x y f)
    (hy : (D.d y).Halo β Y) (hx : ⟪(D.d x).d ⊤, Y⟫ = 0) :
    (D.d x).Halo β Y := by
  refine (asStep_map hf).halo hy ?_ ?_
  · rw [Hom.map_bot, QDegree.d_bot, inner_zero_left]
  · rw [(asStep_map hf).d (D.d x).reg_top, Hom.map_bot, QDegree.d_bot, zero_add, hx]

lemma halo_of_strictEpi (hf : ∀ z, (D.probe z).StrictEpi x y f)
    (hx : (D.d x).Halo β Y) (hy : ⟪(D.d y).d ⊤, Y⟫ = 0) :
    (D.d y).Halo β Y := by
  have ht : ⟪(D.d x).d (f.comap ⊤), Y⟫ = 0 := by
    rw [Hom.comap_top]
    exact hx.neutral.top
  refine (asStep_comap hf).halo hx ?_ ht
  rwa [(asStep_comap hf).d (D.d y).reg_top, inner_add_left, hy, add_zero] at ht

end QChart
end OAI.NumberTheory.BSD
