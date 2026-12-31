module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorRack
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketResolver
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCrossAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorUtilities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorStateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import Mathlib.Tactic.Abel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI

/-!
# Lifting the slot resolver

We solve with a gentle source on the full cylinder (EAssign).
For the parametrix we need `GentleSolver` (Interior.Bridge).
The special estimates also need this for the mixed problem.
We use the slot resolver (see Third.Packet.Resolution) and
`SmallLift`.

Specifically:

* Ordinary certificate u with input f: L u ≈ f.
* Mixed certificate pair with inputs (f,g) and base z:
  L u ≈ f and L w ≈ g − Q(z,u), with Q the cross operator
  (Engine.CrossDefs). Under cap hypotheses we can add pairs;
  also rescale with z fixed.
* We get ordinary certificates by lifting resolver replies;
  when the input is slot-class at weight zero, we can use a clean
  reply and get a good base z for subsequent mixed problems.
* For such z, we get mixed certificate pairs with gentle inputs.
  After normalizing, first lift a resolver reply to get u as usual.
  Now we need to solve on full against −Q(z,u) (we're also allowing
  the independent g). But on wedge z and u are first replies, in powers;
  so this step again works by lifting, this time using a mixed resolver reply.
* Price budgets here are for certificates: ≈ allows a high accuracy debt
  (not claiming nullity). Normalizations when using the resolver are
  important (inputs of cost 0).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I

set_option autoImplicit false
open scoped Accelerate

public section
noncomputable section

open scoped Tactic.Generic

open Ep (K Weight eps0 State SView root XState crossState)

section
open scoped Price
variable [Epoch]

/-- Assumptions for gentle solves at a given rate. -/
structure Log (γ : ℋ ℝ) : Prop extends Weight γ, Forward .nominal γ where
  lift : SmallLift .nominal γ
  book : Ep.Resolver.Book

/-- At rate zero we will consider also the mixed problem. -/
structure CrossLog : Prop extends Log 0 where
  cross : Ep.CrossRules (zone 0) fine
  wedge : Ep.CrossRules (wedS 20 0) fine

/-- A base for mixed solves: normalized band budget, agreement with a clean reply. -/
structure Seed (z : ℋ XState) : Prop where
  band : (zone 0).Band root (5 * Ep.p) 0.013 z
  clean : ∃ s : ℋ XState, Ep.Resolver.Clean s ∧ (wedS 20 0).Null (z - s)

/-- For the mixed problem with base z, we want a certificate u for f,
and a certificate for g coupled to u. -/
@[expose] def CertPair (x c : ℝ) (z f g : ℋ XState) : Prop :=
  ∃ u w : ℋ XState, Cert 0 x c f u ∧ Cert 0 x c (g - crossState z u) w

/-! ### Rescaling -/

@[expose] def kpay (d : ℝ) : ℋ ℝ := K.val ^ d

omit [Epoch] in
lemma kpay_bd (d : ℝ) : K.Bd d (kpay d) :=
  .of_dom .refl

lemma kpay_cancel [Cur] (d : ℝ) (u : Ep.XState) :
    kpay d • (kpay (-d) • u) = u := by
  rw [smul_smul]
  unfold kpay
  rw [← Real.rpow_add K.pos, add_neg_cancel, Real.rpow_zero, one_smul]

/-! ### Certificate algebra -/

variable {γ : ℋ ℝ} {x y c d : ℝ} {f g u v : ℋ XState}

namespace Cert

lemma grow (h : Cert γ x c f u) (le : c ≤ d) : Cert γ x d f u :=
  ⟨h.band.grow le, h.err.grow (sub_le_sub_right le _)⟩

lemma widen (h : Cert γ x c f u) (le : x ≤ y) : Cert γ y c f u :=
  ⟨h.band.widen le, h.err.widen le⟩

lemma adjust (h : Cert γ x c f u)
    (e : (zone γ).Null (g - f)) : Cert γ x c g u :=
  ⟨h.band, (e.band.add h.err).congr (Ev.all (sub_add_sub_cancel ..))⟩

lemma congr (h : Cert γ x c f u) (e : Ev (f = g)) : Cert γ x c g u :=
  ⟨h.band, h.err.congr (e.mono fun e => congrArg (· - _) e)⟩

lemma add (h : Cert γ x c f u) (k : Cert γ x c g v) (l : Log γ) (hi : x ≤ 2) :
    Cert γ x c (f + g) (u + v) := by
  refine ⟨h.band.add k.band, ?_⟩
  rw [← Job.nominal_top] at hi
  have a := l.add (h.band.cap.mono hi) (k.band.cap.mono hi)
  apply ((h.err.add k.err).sub a.band).congr
  evt []
  dsimp only [Job.L]
  abel

lemma smul (h : Cert γ x c f u) {r : ℋ ℝ} (hr : K.Bd d r)
    (l : Log γ) (hi : x ≤ 2) : Cert γ x (d+c) (r • f) (r • u) := by
  refine ⟨h.band.const_smul hr, ?_⟩
  rw [← Job.nominal_top] at hi
  have a := l.smul l.toWeight (h.band.cap.mono hi) hr.modt
  rw [add_sub_assoc]
  apply ((h.err.const_smul hr).sub a.band).congr
  evt []
  dsimp only [Job.L]
  rw [smul_sub]
  abel

lemma pay (h : Cert γ x c (kpay (-d) • f) u) (l : Log γ) (hi : x ≤ 2) :
    Cert γ x (d+c) f (kpay d • u) :=
  (h.smul (kpay_bd d) l hi).congr (Ev.all (kpay_cancel ..))

end Cert

namespace CertPair
variable {z f' g' : ℋ XState}

lemma grow (h : CertPair x c z f g) (le : c ≤ d) : CertPair x d z f g := by
  obtain ⟨_, _, a, b⟩ := h
  exact ⟨_, _, a.grow le, b.grow le⟩

lemma widen (h : CertPair x c z f g) (le : x ≤ y) : CertPair y c z f g := by
  obtain ⟨_, _, a, b⟩ := h
  exact ⟨_, _, a.widen le, b.widen le⟩

lemma congr (h : CertPair x c z f g) (e : Ev (f = f')) (e' : Ev (g = g')) :
    CertPair x c z f' g' := by
  obtain ⟨_, _, a, b⟩ := h
  exact ⟨_, _, a.congr e, b.congr (e'.mono fun p => congrArg (· - _) p)⟩

lemma add (h : CertPair x c z f g) (k : CertPair x c z f' g') (hz : (zone 0).Cap x z)
    (l : CrossLog) (hi : x ≤ 2) : CertPair x c z (f + f') (g + g') := by
  obtain ⟨_, _, a, b⟩ := h
  obtain ⟨_, _, a', b'⟩ := k
  have q := l.cross.add_right hz a.band.cap a'.band.cap
  refine ⟨_, _, a.add a' l.toLog hi, (b.add b' l.toLog hi).adjust ?_⟩
  apply q.neg.congr
  evt []
  abel

lemma pay (h : CertPair x c z (kpay (-d) • f) (kpay (-d) • g))
    (l : CrossLog) (hi : x ≤ 2) : CertPair x (d+c) z f g := by
  obtain ⟨u, _, a, b⟩ := h
  refine ⟨_, _, a.pay l.toLog hi, (b.smul (kpay_bd d) l.toLog hi).congr ?_⟩
  evt [l.cross.scale_right (kpay d) z u] with e
  rw [smul_sub, kpay_cancel, e]

end CertPair

/-! ### Changing both entries of Q -/

section
variable {D : SView} {ε : ℝ} (q : Ep.CrossRules D ε) (lo : 2 * Ep.p ≤ x)
include q lo

lemma cross_cap (hu : D.Cap x u) (hv : D.Cap x v) : D.Cap x (crossState u v) := by
  obtain ⟨_, a⟩ := hu.band root
  obtain ⟨_, b⟩ := hv.band root
  exact (q.band lo a b).cap

/-- For simultaneous changes, price old first entry and new second entry. -/
lemma cross_diff {c' d' : ℝ} (hu : D.Band root x c u) (hg : D.Band root x d g)
    (hf : D.Band root x c' (f-u)) (hv : D.Band root x d' (g-v)) :
    D.Band root x (max (c'+d + 4*x + ε) (c+d' + 4*x + ε))
      (crossState f g - crossState u v) := by
  have cv : D.Cap x v := (hg.cap.sub hv.cap).congr (Ev.all (sub_sub_cancel ..))
  have e := q.add_left hf.cap hu.cap hg.cap
  have e' := q.add_right hu.cap hv.cap cv
  apply (((q.band lo hf hg).add_max (q.band lo hu hv)).add (e.add e').band).congr
  evt []
  rw [sub_add_cancel, sub_add_cancel]
  abel

lemma cross_free (hu : D.Cap x u) (hg : D.Cap x g)
    (hf : D.Null (f-u)) (hv : D.Null (g-v)) :
    D.Null (crossState f g - crossState u v) := by
  obtain ⟨c, a⟩ := hu.band root
  obtain ⟨d, b⟩ := hg.band root
  refine (SView.null_iff_band root x).mpr fun i => ?_
  have t := cross_diff q lo (c' := i-ε-4*x-d) (d' := i-ε-4*x-c) a b hf.band hv.band
  exact t.grow (by price)

end

/-! ### Normalizing input -/

section
open Ep.Resolver (Input Wide)

lemma Gentle.normalize [Packet.IsChorale] (h : Gentle γ c f) :
    Gentle γ 0 (kpay (-c) • f) :=
  (h.smul (kpay_bd _)).grow (neg_add_cancel c).le

private lemma normalize_slot [Packet.IsChorale] (h : Ep.SlotState c f) :
    Input 0 (kpay (-c) • f) := by
  have q := (Gentle.of_slot h).normalize
  exact ⟨Packet.CPField.grow (slot_smul h.h (kpay_bd _)) (neg_add_cancel c).le, q.F, q.M⟩

/-- Replace the possibly local slow ingredient by a global one. -/
private lemma wide [Ground] (w : Weight γ) (h : Gentle γ 0 f) :
    ∃ g : ℋ XState, Wide γ g ∧ (zone γ).Null (f-g) := by
  obtain ⟨s, slot, b⟩ := h.h
  let ex := full_domain w at20

  let g : ℋ XState := plug f s + State.field (ex.extend (f.h - s))
  have p : Input γ (plug f s) := ⟨slot, h.F, h.M⟩
  refine ⟨g, ⟨_, ex.band (b.lower (Nat.zero_le _)), ?_⟩, ?_⟩
  · simpa only [g, add_sub_cancel_right] using p
  · have n := SView.Null.field (d := zone γ) (ex.error b.cap)
    apply n.neg.congr
    evt []
    dsimp only [g]
    rw [plug_sub, State.field_sub]
    abel

end

/-! ### Lifting replies -/

variable [Ladder] [Ground]

open Ep (Resolver.Reply Resolver.First)

/-- Lift a resolver reply. The full input f may differ from the resolver
input g; agreement on this wedge suffices. -/
private lemma lift_reply (l : Log γ)
    (lo : 4 * Ep.p ≤ x) (hi : x ≤ eps0) (cost : 0 ≤ c)
    (hf : (zone γ).Band root x c f)
    (diff : (wedS 20 γ).Null (f-g))
    (h : Resolver.Reply γ c u g) :
    ∃ v : ℋ XState,
      Cert γ (x + Ep.p / 100) (c + 5*fine) f v ∧ (wedS 20 γ).Null (v-u) := by
  have le : 2 * Ep.p ≤ x := by price only [lo]
  have err := (h.error.restrict wed20_subS).widen le
  have r : WithDebt .nominal {} (wedS 20 γ) x c (-50 * Ep.theta) f u :=
    ⟨(h.band.restrict wed20_subS).widen le,
      (diff.band.sub err).congr (Ev.all (sub_sub_sub_cancel_right ..)), by rintro ⟨⟩⟩
  obtain ⟨v, eqv, p⟩ := l.lift {} lo hi (by price only [cost]) hf Start.always r
  exact ⟨v, ⟨p.band, p.err.grow (by price only [cost])⟩, eqv⟩

/-- Unit-price first replies. -/
private lemma unit_lift [Packet.IsChorale] (l : Log γ)
    (hf : Gentle γ 0 f) (diff : (zone γ).Null (f-g))
    (h : Resolver.Reply γ 0.011 u g) :
    ∃ v : ℋ XState, Cert γ (5 * Ep.p) 0.013 f v ∧ (wedS 20 γ).Null (v-u) := by
  obtain ⟨v, p, n⟩ := lift_reply l le_rfl (by price) (by price)
    (hf.band.mono le_rfl (by price) (by price))
    (diff.restrict wedge20S) h
  exact ⟨v, (p.grow (by price)).widen (by price), n⟩

/-- A certificate on any gentle source. -/
lemma Log.solve [Packet.IsChorale] (l : Log γ) : GentleSolver γ := by
  intro c f h
  obtain ⟨_, wg, diff⟩ := wide l.toWeight h.normalize
  obtain ⟨_, p⟩ := l.book.solve l.toWeight wg
  obtain ⟨_, q, _⟩ := unit_lift l h.normalize diff p
  exact ⟨_, (q.pay l (by price)).widen (by price)⟩

/-- For a Slot input f we can moreover lift a clean response z.
We keep z normalized while certifying a multiple of it. -/
lemma Log.seed [Packet.IsChorale] (l : Log 0) (h : Ep.SlotState c f) :
    ∃ z : ℋ XState, Seed z ∧ Cert 0 eps0 (c + 0.013) f (kpay c • z) := by
  obtain ⟨_, clean, p⟩ := l.book.clean (normalize_slot h)
  obtain ⟨z, q, n⟩ := unit_lift l (Gentle.of_slot h).normalize
    (SView.Null.zero.congr (Ev.all (sub_self _).symm)) p
  exact ⟨z, ⟨q.band, _, clean, n⟩, (q.pay l (by price)).widen (by price)⟩

/-! ### Mixed problem -/

namespace CrossLog
variable {z t : ℋ XState}

/-- With z as above, lift the mixed reply against it.
Here t is another first reply and u is its lift. -/
private lemma lift_mixed (l : CrossLog) (hz : Seed z)
    (ht : Resolver.First t)
    (hu : (zone 0).Band root (5 * Ep.p) 0.013 u)
    (agree : (wedS 20 0).Null (u - t)) :
    ∃ w : ℋ XState, Cert 0 eps0 0.038 (-crossState z u) w := by
  obtain ⟨s, clean, agree'⟩ := hz.clean
  have hs := l.book.first_of_clean clean
  obtain ⟨_, p⟩ := l.book.mixed hs ht

  have lo : 2 * Ep.p ≤ 5 * Ep.p := by price
  have band := (l.cross.band lo hz.band hu).neg
  have diff : (wedS 20 0).Null (crossState z u - crossState s t) :=
    cross_free l.wedge lo (((l.book.band hs).restrict wed20_subS).cap.mono lo)
      (hu.cap.restrict wedge20S) agree' agree

  obtain ⟨_, q, _⟩ := lift_reply l.toLog (by price) (by price) (by price)
    (band.grow (by price))
    (diff.neg.congr (Ev.all (neg_sub' ..))) p
  exact ⟨_, (q.grow (by price)).widen (by price)⟩

variable [Packet.IsChorale]

private lemma pair_unit (l : CrossLog) (hz : Seed z)
    (hf : Gentle 0 0 f) (hg : Gentle 0 0 g) :
    CertPair eps0 0.038 z f g := by
  obtain ⟨_, wg, diff⟩ := wide l.toWeight hf
  obtain ⟨_, first, p⟩ := l.book.first wg
  obtain ⟨_, q, n⟩ := unit_lift l.toLog hf diff p
  obtain ⟨_, m⟩ := l.lift_mixed hz first q.band n
  obtain ⟨_, r⟩ := l.solve hg
  have diag := r.grow (show (0 : ℝ) + 0.013 ≤ 0.038 by price)
  exact ⟨_, _, (q.widen (by price)).grow (by price),
    (diag.add m l.toLog (by price)).congr (Ev.all (sub_eq_add_neg ..).symm)⟩

/-- Mixed solve for gentle sources. -/
lemma pair (l : CrossLog) (hz : Seed z)
    (hf : Gentle 0 c f) (hg : Gentle 0 c g) :
    CertPair eps0 (c + 0.038) z f g :=
  (l.pair_unit hz hf.normalize hg.normalize).pay l (by price)

end CrossLog

end

/-- Certificate solver for the ordinary nominal parametrix. -/
theorem gentle_solver : Usually (
    ∀ γ : ℋ ℝ, Ep.Weight γ → Forward .nominal γ →
      SmallLift .nominal γ → GentleSolver γ) := by
  generic e =>
    have := demand% ladder
    have : Ground := ⟨demand% Ep.wedges⟩
    have := demand% Packet.isChorale
    exact fun γ w f lift => Log.solve ⟨w, f, lift, demand% Ep.resolver⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I
