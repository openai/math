module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Separation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthAPI
public import OAI.NumberTheory.Langlands.LengthRanked

import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthCost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sandwich
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Focus
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Upper charge estimate for a separator

In arithmetic terms we need to control the degree of a subcut in
a quotient. Pull that quotient back to an earlier width. Transport
costs depth times rank, and the entire degree there is an upper
bound by generic surjectivity from a neutral bundle.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Rational

open scoped Ac

variable {R : Arith} {A B N : R.Bundle}
variable {v : R.Place} {d : ℝ} {f : Mor A.obj B.obj}
variable (cap : v.CapturesLoss f d) (hd : 0 ≤ d)
variable (iso : (R.η.map f).IsIso)
variable {g : Mor N.obj A.obj} (neutral : N.Neutral) (ep : (N.map A g).Epic)

include cap hd iso neutral ep

private lemma charge_upper₀ {Y} (y : B.Rational Y) :
    (B.d Y).toReal ≤ A.deg + v.weight * d * rk Y := by
  have x := y.pull A f
  have iq := (A.map_genIso_iff B f).mpr iso
  have sub := x.sub_upper y iso rfl cap hd
  have rank : x.subbundle.rank = rk Y := by
    have r := (len R.G).sb_push_monic iq.monic ((A.map B f).pull Y)
    rw [iq.epic.push_pull] at r
    exact r.symm
  rw [rank,x.deg_sub,y.deg_sub] at sub
  have early := x.quot_nonneg_of_epi neutral _ ep
  rw [x.deg_quot] at early
  linarith only [sub,early]

private lemma charge_upper {X Y T} (x : A.Rational X) (y : B.Rational Y)
    (e : (A.map B f).pull Y = X)
    (t : B.Rational T) (le : Y ≤ T) :
    (B.d T).toReal - (B.d Y).toReal ≤
      (A.deg - (A.d X).toReal) + v.weight * d * gap T Y := by
  have t' : y.quotBundle.Rational (Y.proj.push T) := by
    rw [← y.map_quotProj]
    exact t.push _ _
  have cap' := (x.tailLE_quot y v iso e).capturesLoss cap hd
  have iso' : (R.η.map (x.quotLift y f)).IsIso :=
    (map_genIso_iff _ _ _).mp (x.quotLiftG_iso y
      ((map_genIso_iff _ _ _).mpr iso).epic e)
  have ep' : (N.map x.quotBundle (g ≫ₐ x.quotProj)).Epic := by
    rw [N.map_seq _ _ _ _,x.map_quotProj]
    exact ep.seq X.proj_epic
  have bd := charge_upper₀ cap' hd iso' neutral ep' t'
  have pull := y.d_proj_pull (Y.proj.push T)
  rw [Mor.pull_push,Sb.ker_proj,sup_eq_left.mpr le] at pull
  have rank : gap T Y = rk (Y.proj.push T) := by
    have z := Y.proj.gap_gc T ⊥
    rw [Mor.pull_bot,Sb.ker_proj,gap,inf_bot_eq,Sb.rk_bot,sub_zero] at z
    exact z.symm
  rw [rank, ← x.deg_quot,pull,EReal.toReal_add (B.d_ne_top _)
    (d_ne_bot.mpr y) (d_ne_top _ _) (d_ne_bot.mpr t'),
    add_sub_cancel_left]
  exact bd

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Rational

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.IsSeparator

open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable [LengthComplete R.G] [HaveTapeDepth]
variable {l : t.Label G} (hl : l.Valid) (ht : t.Valid)
variable {B : Box L} {K U : Set G} {c : ℝ} {f : Profile G}

include hl ht

/-- Upper interval charge, through a width at which the slot is
already generically filled. -/
private lemma charge_upper (h : l.IsSeparator B K U c f)
    {q} (hq : q ∈ t.uses) {w} (wide : B.age * logPrime q ≤ w)
    {T} (rt : (t.S B w).Rational T) (le : l.slotK B w f ≤ T) :
    ((t.S B w).d T).toReal - ((t.S B w).d (l.slotK B w f)).toReal ≤
      B.band.lower *
      (B.age * (t.mult * (c + B.age * logPrime q * Real.exp B.band.len)) +
        w * Real.exp B.band.len * gap T (l.slotK B w f)) := by
  let u := B.age * logPrime q
  have hu : 0 ≤ u := (mul_pos B.pos (logPrime_pos q)).le
  have bd := Bundle.Rational.charge_upper
    (ht.depth.capture hq B wide) (B.upperDepth_nonneg _ (sub_nonneg.mpr wide))
    (ht.sharp B hq wide).generic (ht.neutral hu) (ht.evG_epic hq le_rfl)
    (h.regular B u) (h.regular B w) (hl.slot_rad_pull ht hq B wide f) rt le
  have up : B.band.upper = B.band.lower * Real.exp B.band.len := by
    rw [FBand.upper,FBand.lower,FBand.len,← Real.exp_add,add_sub_cancel]
  have cost := h.qdeg_le hl ht u
  have m := moment_le_moment h.fit
  rw [Box.moment_profile,Box.moment,FBand.moment] at m
  have m' := m.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ B.band.lower_pos.le) B.pos.le)
  have cheap := cost.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left m' hu))
  dsimp only [Label.qdeg] at cheap
  rw [div_le_iff₀ ht.mult_pos] at cheap
  rw [ht.places.weight hq,one_mul,Box.upperDepth, sub_add_cancel] at bd
  refine bd.trans ((add_le_add cheap le_rfl).trans ?_)
  rw [up]
  exact le_of_eq (by dsimp [u]; ring)


omit hl [LengthComplete R.G] [HaveTapeDepth] in
private lemma aggregate [Excess R] {A B : R.Bundle} (n : A.Neutral)
    (f : Mor A.obj B.obj) {X : A.Cut} {Y : B.Cut} (hx : A.Rational X) (hy : B.Rational Y)
    {s : Finset Nat.Primes} (sub : ↑s ⊆ t.uses) (cost : Nat.Primes → ℝ)
    (pay : ∀ p ∈ s, ∃ a b, cost p ≤ (P.spec p).excessMap a b A B f X Y) :
    ∑ p ∈ s, cost p ≤
      (B.d ((A.map B f).push X ⊔ Y)).toReal - (B.d Y).toReal - (A.d X).toReal := by
  have : ∀ p : s, (P.spec p).Good := fun p => ht.places.spec (sub p.2)
  have co : Pairwise fun i j : s => (P.place i).Coprime (P.place j) :=
    fun i j hij => ht.places.coprime (sub i.2) (sub j.2) (fun e => hij (Subtype.ext e))
  choose a b le using fun p : s => pay p p.2
  rw [← Finset.sum_attach]
  refine le_trans (Finset.sum_le_sum ?_) ((sum_weight_mul_excessMap_le co (fun p => P.spec p)
    s.attach a b f hx hy).trans ?_)
  · intro p _
    rw [ht.places.weight (sub p.2),one_mul]
    exact le p
  · have neg := EReal.toReal_nonpos (n.nonpos (X ⊓ (A.map B f).pull Y))
    linarith only [neg]

/-- Arithmetic charge inequality, taking individual excess payments
as input. -/
public lemma charge [Excess R] (h : l.IsSeparator B K U c f) (mk : MeasurableSet K)
    {q} (hq : q ∈ t.uses) {w} (wide : B.age * logPrime q ≤ w)
    {F} (reg : l.Regular F)
    {s : Finset Nat.Primes} (sub : ↑s ⊆ t.uses) (cost : Nat.Primes → ℝ)
    (pay : ∀ p ∈ s, ∃ a b,
      B.band.lower * gap ((t.evG B w).push (l.kernel w F)) (l.slotK B w f) * cost p ≤
        (P.spec p).excessMap a b (t.T w) (t.S B w) (t.ev B w) (l.kernel w F) (l.slotK B w f))
    {ε : ℝ} (he : 0 ≤ ε) (total : w * Real.exp B.band.len + ε ≤ ∑ p ∈ s, cost p) :
    gap ((t.evG B w).push (l.kernel w F)) (l.cell B w Kᶜ) * ε ≤
      B.age * (t.mult * (c + B.age * logPrime q * Real.exp B.band.len)) +
        (-((t.T w).d (l.kernel w F)).toReal) / B.band.lower := by
  let Z := (t.evG B w).push (l.kernel w F)
  let Y := l.slotK B w f
  have hw := (mul_pos B.pos (logPrime_pos _)).le.trans wide
  have hx := reg.kernel_rat hl ht hw
  have hy := h.regular B w
  have agg := aggregate ht (ht.neutral hw) (t.ev B w) hx hy sub _ pay
  rw [← Finset.mul_sum] at agg
  have lb := (mul_le_mul_of_nonneg_left total
    (mul_nonneg B.band.lower_pos.le (gap_nonneg Z Y))).trans agg
  have rt : (t.S B w).Rational (Z ⊔ Y) := (hx.push _ _).sup hy
  have ub := h.charge_upper hl ht hq wide rt le_sup_right
  have eq : gap (Z ⊔ Y) (l.slotK B w f) = gap Z Y := by
    rw [gap_eq,gap_eq]; simp [Y]
  rw [eq] at ub
  have mask : Y ≤ l.cell B w Kᶜ := by
    rw [← hl.slot_bar_self ht B w mk]
    exact (hl.slot_laws ht B w).of_ae_le (h.le_ae mk)
  refine (mul_le_mul_of_nonneg_right (gap_anti_right mask Z) he).trans ?_
  rw [← sub_le_iff_le_add', le_div_iff₀ B.band.lower_pos]
  linarith only [ub,lb]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.IsSeparator
