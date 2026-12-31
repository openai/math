module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Cfg.Trace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Rotary
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Ret
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.PastTest
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcElementaryODE
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSymCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafeExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear

/-!
# Tilt bounds and exact effects

State of a trim job; upgrade by a tilt (or by a change of voice).
Once the change in trace is estimated, the new state follows at once
using persistence of safety and ODE stability.

The tilt estimate pays one spend step, as the new trace can read up to
arity derivatives of the changed metric. Comparing *residuals* spends
an additional step for a time derivative.

Each spend step pays for `arity` derivatives. `PB` bounds at the step's
size, vanishing identically at center if pinned; thus center values
are strictly negligible, allowing ordinary safety and ODE stability
to persist.

Bonus: if the incoming trace is smooth (genuinely) at final time,
we carry this property along too.
Main results: `State.refit`,
`State.tilt`, `State.tilt_pose`, `State.turn`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open scoped Dominance EO

open Filter Topology Set Function Source Cyl ER Gauge Ode

variable {c : Config}

namespace Wheel

/-! ## Jobs, sizes and basic rules -/

/-- Setup for both trim estimate and lift. -/
structure Job (c : Config) (P ι : Type) extends Dial P ι where
  b : Rates
  f : ℋ (P → Frozen)
  σ : ℋ ℝ
  pin : Prop
  bonus : Prop
  ok : toDial.Ok
  good : Source.Good c b
  budget : G.Dom (σ * R ^ c.W) 1
  tiny : (¬ G.Dom (1 : ℋ ℝ) (σ * R ^ c.W)) ∨ pin

namespace Job
variable {P ι : Type} (m : Job c P ι)

def spend (i : ℕ) : ℋ ℝ := m.σ * m.R ^ (i * c.arity)

@[simp] lemma spend_zero [Cur] : m.spend 0 = m.σ := by simp [spend]

lemma cap_one (G : Gauge) {r : ℋ ℝ} (hr : Ev (1 ≤ r)) : G.Dom (1 : ℋ ℝ) r :=
  .of_le (hr.mono fun h ↦ by simpa using h.trans (le_abs_self _))

lemma spend_mono {i j : ℕ} (h : i ≤ j) : m.G.Dom (m.spend i) (m.spend j) := by
  unfold spend
  dominance only [cap_one m.G m.ok.cap, Nat.mul_le_mul_right c.arity h]

lemma spend_end {i : ℕ} (hi : i ≤ 50) : m.G.Dom (m.spend i) (m.σ * m.R ^ c.W) := by
  simpa [spend, Config.W, Config.arity, ← mul_assoc] using m.spend_mono hi

lemma spend_ok {i : ℕ} (hi : i ≤ 50) : m.G.Dom (m.spend i) 1 :=
  (m.spend_end hi).trans m.budget

lemma spend_next {i : ℕ} [Cur] : m.spend (i+1) = m.spend i * m.R ^ c.arity := by
  simp [spend, add_mul, pow_add, mul_assoc]

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Over a parameter neighborhood, through entire past. -/
def Germ (A : ℋ (P → ℝ → Prop)) : Prop :=
  Ev (∀ᶠ q in 𝓝 (m.p, m.endTime), ∀ t ≤ q.2, A q.1 t)

/-- Past regularity + symbol estimates + bonus regularity at final time. -/
structure Fine (u : ℋ (P → ℝ → E)) (s : ℋ ℝ) : Prop extends m.Bd u s where
  final : m.bonus → Ev (CAt ⊤ (u m.p) m.endTime)

/-- Paid bound: at given spend step, also require zero values at
center if pinned. -/
structure PB (i : ℕ) (u : ℋ (P → ℝ → E)) : Prop extends m.Fine u (m.spend i) where
  fixed : m.pin → Ev (∀ t ≤ m.endTime, u m.p t = 0)

/-- Unit bounds with safety. -/
structure Secure (S : Set E) (u : ℋ (P → ℝ → E)) : Prop extends m.Fine u 1 where
  safe (t : ℋ ℝ) (ht : Ev (t ≤ m.endTime)) : ordinary.Safe S (u m.p t)

variable {m} {S : Set E} {u r : ℋ (P → ℝ → E)} {s : ℋ ℝ} {i : ℕ}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Germ
omit [NormedSpace ℝ P] [Axes P ι]
variable {A B : ℋ (P → ℝ → Prop)}

lemma all (h : ∀ [Cur] p t, A p t) : m.Germ A :=
  Ev.all (Eventually.of_forall fun _ t _ ↦ h _ t)

lemma mono (h : m.Germ A) (f : ∀ [Cur] p t, A p t → B p t) : m.Germ B := by
  evt [h]
  exact Eventually.mono h fun _ h t ht ↦ f _ t (h t ht)

lemma and (h : m.Germ A) (g : m.Germ B) : m.Germ fun p t ↦ A p t ∧ B p t := by
  evt [h, g]
  exact (Eventually.and h g).mono fun _ h t ht ↦ ⟨h.1 t ht, h.2 t ht⟩

lemma loc (h : m.Germ A) {t : ℋ ℝ} (ht : Ev (t ≤ m.endTime)) :
    Ev (∀ᶠ q in 𝓝 (m.p, t), A q.1 q.2) := by
  evt [h, ht] with h ht
  exact local_past h ht
end Germ

lemma Fine.congr (h : m.Fine u s) (e : m.Germ fun p t ↦ r p t = u p t) : m.Fine r s := by
  refine ⟨⟨?_, fun t ht ↦ (h.sym t ht).congr (e.loc ht)⟩, fun hb ↦ ?_⟩
  · intro n hn
    evt [h.past n hn, e] with h e
    exact h.congr e
  · evt [h.final hb, e.loc (t := m.endTime) (by simp)] with h e
    exact h.congr_of_eventuallyEq ((continuousAt_const.prodMk continuousAt_id).eventually e)

lemma PB.congr (h : m.PB i u) (e : m.Germ fun p t ↦ r p t = u p t) : m.PB i r := by
  refine ⟨h.toFine.congr e, fun pin ↦ ?_⟩
  evt [h.fixed pin, e] with h e
  intro t ht
  exact (e.self_of_nhds t ht).trans (h t ht)

lemma Fine.mono {s' : ℋ ℝ} (h : m.Fine u s) (hs : m.G.Dom s s') : m.Fine u s' :=
  ⟨⟨h.past, fun t ht ↦ (h.sym t ht).mono hs⟩, h.final⟩

lemma PB.up {j} (h : m.PB i u) (hle : i ≤ j) : m.PB j u :=
  ⟨h.toFine.mono (m.spend_mono hle), h.fixed⟩

lemma PB.ok (h : m.PB i u) (hle : i ≤ 50) : m.Fine u 1 :=
  h.toFine.mono (m.spend_ok hle)

lemma PB.tiny (h : m.PB i u) (hi : i ≤ 50) {t : ℋ ℝ} (ht : Ev (t ≤ m.endTime)) :
    ¬m.G.Dom (1 : ℋ ℝ) ‖u m.p t‖ := by
  intro bd
  rcases m.tiny with tiny | pin
  · exact tiny ((bd.trans (h.sym t ht).val.norm).trans (m.spend_end hi))
  · refine Ev.not_iff.mp (bd.ne_of_ne (by simp)) ?_
    evt [h.fixed pin, ht] with h ht
    simp [h t ht]

variable [Fintype ι]

lemma Fine.clm (h : m.Fine u s) (L : E →L[ℝ] F) : m.Fine (fun p t ↦ L (u p t)) s := by
  refine ⟨⟨?_, fun t ht ↦ (h.sym t ht).clm L⟩, fun hb ↦ (h.final hb).mono
    fun h ↦ L.contDiff.comp_contDiffAt _ h⟩
  intro n hn
  evt [h.past n hn] with h
  exact pastReg_from_tests fun hp ht ↦ (h.test hp ht).clm L

variable {v : ℋ (P → ℝ → F)}

lemma PB.clm (h : m.PB i u) (L : E →L[ℝ] F) : m.PB i (fun p t ↦ L (u p t)) :=
  ⟨h.toFine.clm L, fun pin ↦ (h.fixed pin).mono fun h t ht ↦ by rw [h t ht, map_zero]⟩

lemma Fine.pair (hu : m.Fine u s) (hv : m.Fine v s) : m.Fine (fun p t ↦ (u p t, v p t)) s := by
  refine ⟨⟨?_, fun t ht ↦ (hu.sym t ht).prodMk (hv.sym t ht)⟩, fun hb ↦ ?_⟩
  · intro n hn
    evt [hu.past n hn, hv.past n hn] with hu hv
    exact pastReg_from_tests fun hp ht ↦ (hu.test hp ht).prodMk (hv.test hp ht)
  · evt [hu.final hb, hv.final hb] with hu hv
    exact hu.prodMk hv

lemma PB.pair (hu : m.PB i u) (hv : m.PB i v) : m.PB i (fun p t ↦ (u p t, v p t)) := by
  refine ⟨hu.toFine.pair hv.toFine, fun pin ↦ ?_⟩
  evt [hu.fixed pin, hv.fixed pin] with hu hv
  exact fun t ht ↦ Prod.ext (hu t ht) (hv t ht)

lemma PB.zero : m.PB i (fun _ _ ↦ (0:E)) := by
  refine ⟨⟨⟨?_, fun _ _ ↦ Sym.zero⟩, fun _ ↦ Ev.all contDiffAt_const⟩, by simp⟩
  exact fun _ _ ↦ Ev.all (pastReg_from_tests fun _ _ ↦ Sym.zero)

lemma Fine.neg (h : m.Fine u s) : m.Fine (fun p t ↦ -u p t) s :=
  h.clm (-ContinuousLinearMap.id ℝ E)

lemma Fine.add (h : m.Fine u s) (g : m.Fine r s) : m.Fine (fun p t ↦ u p t + r p t) s :=
  (h.pair g).clm (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)

lemma Fine.sub (h : m.Fine u s) (g : m.Fine r s) : m.Fine (fun p t ↦ u p t - r p t) s :=
  (h.pair g).clm (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)

lemma Fine.fst {w : ℋ (P → ℝ → E × F)} (h : m.Fine w s) : m.Fine (fun p t ↦ (w p t).1) s :=
  h.clm (ContinuousLinearMap.fst ℝ E F)

lemma Fine.snd {w : ℋ (P → ℝ → E × F)} (h : m.Fine w s) : m.Fine (fun p t ↦ (w p t).2) s :=
  h.clm (ContinuousLinearMap.snd ℝ E F)

lemma PB.neg (h : m.PB i u) : m.PB i (fun p t ↦ -u p t) :=
  h.clm (-ContinuousLinearMap.id ℝ E)

lemma PB.add (h : m.PB i u) (g : m.PB i r) : m.PB i (fun p t ↦ u p t + r p t) :=
  (h.pair g).clm (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)

lemma PB.sub (h : m.PB i u) (g : m.PB i r) : m.PB i (fun p t ↦ u p t - r p t) :=
  (h.pair g).clm (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)

lemma PB.fst {w : ℋ (P → ℝ → E × F)} (h : m.PB i w) : m.PB i (fun p t ↦ (w p t).1) :=
  h.clm (ContinuousLinearMap.fst ℝ E F)

lemma PB.snd {w : ℋ (P → ℝ → E × F)} (h : m.PB i w) : m.PB i (fun p t ↦ (w p t).2) :=
  h.clm (ContinuousLinearMap.snd ℝ E F)

section
variable [FiniteDimensional ℝ E]

theorem Secure.germ (h : m.Secure S u) (ho : IsOpen S) : m.Germ fun p t ↦ u p t ∈ S := by
  evt [h.past.inner h.safe ho, h.past 1 le_top] with b hp
  exact b.germ (by simpa using hp) ho

theorem Secure.map (h : m.Secure S u) (ho : IsOpen S) {φ : E → F}
    (hr : COn ⊤ φ S) {T : Set F} (hm : MapsTo φ S T) :
    m.Secure T (fun p t ↦ φ (u p t)) := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, fun t ht ↦ (h.safe t ht).map (fun _ hx ↦
    (hr _ hx).continuousAt.continuousWithinAt) hm⟩
  · intro n hn
    evt [h.past.inner h.safe ho, h.past n hn] with b hp
    exact pastReg_from_tests fun hq ht ↦ (hp.test hq ht).smooth
      (fun x hx ↦ (hr x hx).lower le_top) (b hq ht)
  · intro t ht
    exact (h.sym t ht).smooth hr (h.safe t ht).liftFromOrdinary
  · intro hb
    evt [h.final hb, (h.safe m.endTime (by simp)).mem] with h e
    exact (hr _ e).comp _ h

theorem Secure.compose (h : m.Secure S u) (ho : IsOpen S) {φ : E → F}
    (hr : COn ⊤ φ S) : m.Fine (fun p t ↦ φ (u p t)) 1 :=
  (h.map ho hr (mapsTo_univ _ _)).toFine

theorem Secure.perturb (h : m.Secure S u) (ho : IsOpen S)
    (hd : m.PB i (fun p t ↦ r p t - u p t)) (hi : i ≤ 50) :
    m.Secure S r := by
  refine ⟨?_, fun t ht ↦ (h.safe t ht).perturb ho ?_⟩
  · simpa using (hd.ok hi).add h.toFine
  · simp only [dist_eq_norm]
    exact fun k ↦ hd.tiny hi ht k.of_ordinary

theorem Secure.compare [CompleteSpace F] (h : m.Secure S u)
    (g : m.Secure S r) (ho : IsOpen S)
    (hd : m.PB i (fun p t ↦ r p t - u p t))
    {φ : E → F} (hr : COn ⊤ φ S) :
    m.PB i (fun p t ↦ φ (r p t) - φ (u p t)) := by
  have base := (g.compose ho hr).sub (h.compose ho hr)
  refine ⟨⟨⟨base.past, ?_⟩, base.final⟩, fun pin ↦ ?_⟩
  · intro t ht
    exact (hd.sym t ht).compare_smooth (g.sym t ht) (h.sym t ht) ho hr
      (g.safe t ht).liftFromOrdinary (h.safe t ht).liftFromOrdinary
  · evt [hd.fixed pin] with h
    exact fun t ht ↦ sub_eq_zero.mpr (congrArg _ (sub_eq_zero.mp (h t ht)))
end

/-! ## Derivative and retarded evolution -/

lemma Fine.reg (h : m.Fine u s) (n : ℕ) : m.Germ fun p t ↦ CAt n (u p) t := by
  evt [h.past n le_top] with h
  filter_upwards [h.eventually (n := n) le_rfl] with q h t ht
  exact (h.mono ht).cat.comp t (contDiffAt_const.prodMk contDiffAt_id)

theorem Fine.deriv (h : m.Fine u s) : m.Fine (fun p ↦ deriv (u p)) (s * m.R) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro n hn
    evt [h.past (n+1) le_top] with h
    refine pastReg_from_tests fun hq ht ↦ ?_
    simpa using! Sym.pd_fiber (c := 1) (d := 1) (M := ⊤) (l := n) (k := (n+1:ℕ))
      (by rw [Sum.elim_one_one]; exact h.test hq ht) () (by simp)
  · intro t ht
    exact (h.sym t ht).pd_fiber () le_top
  · intro hb
    evt [h.final hb] with h
    exact h.pd () le_top

theorem PB.deriv (h : m.PB i u) : m.PB (i+1) (fun p ↦ deriv (u p)) := by
  refine ⟨h.toFine.deriv.mono ?_, fun pin ↦ ?_⟩
  · simp only [spend_next]
    have ha : 1 ≤ c.arity := by
      have := Cfg.Live.room_of_good m.good
      exact_mod_cast (show (1:ℕ∞) ≤ c.arity by enat_omega)
    dominance only [cap_one m.G m.ok.cap, ha]
  · evt [h.fixed pin, h.toFine.reg 1] with h d
    intro t ht
    have p := (d.self_of_nhds t ht).diff (by simp)
    apply (uniqueDiffWithinAt_Iic t).eq_deriv _ p.hasDerivAt.hasDerivWithinAt
    exact (hasDerivAt_const t (0:E)).hasDerivWithinAt.congr
      (fun _ hs ↦ h _ (le_trans hs ht)) (h _ ht)

lemma Fine.pasts (h : m.Fine u s) : m.Germ fun p t ↦ Past (u p) t := by
  evt [h.past 0 le_top] with h
  filter_upwards [h.eventually (n := 0) le_rfl] with q h t ht
  exact (h.mono ht).past

variable [CompleteSpace E] {A : ℋ (P → ℝ → E →L[ℝ] E)}

lemma Fine.stables (ha : m.Fine A 1) (hs : UStable m.G (A m.p) m.endTime) :
    m.Germ fun p t ↦ Stable (A p) t := by
  evt [ha.past 1 le_top, hs.stable] with h hs
  norm_num at h
  filter_upwards [hs.eventually h] with q s t ht
  exact s.mono ht

lemma Fine.ret_eq (h : m.Fine u s) (ha : m.Fine A 1) (hs : UStable m.G (A m.p) m.endTime) :
    m.Germ fun p t ↦ HasDerivAt (ret (A p) (u p)) (A p t (ret (A p) (u p) t) + u p t) t :=
  (h.pasts.and (ha.stables hs)).mono fun _ _ h ↦ h.2.hasDerivAt h.1

lemma Fine.ret (h : m.Fine u s) (ha : m.Fine A 1) (hs : UStable m.G (A m.p) m.endTime) :
    m.Fine (fun p ↦ ret (A p) (u p)) s := by
  have hp := h.past.ret le_top hs.stable ha.past
  refine ⟨⟨hp, ?_⟩, ?_⟩
  · intro t ht
    refine (hs.mono ht).sym_ret_poly (c := fun t ↦ Sum.elim (m.pc t) (fun _ ↦ m.R))
      le_top (ha.past.mono ht) (h.past.mono ht) ?_ ?_
    · intro r hr
      have le : Ev (r ≤ m.endTime) := by evt [hr, ht] with a b; exact a.trans b
      exact ⟨(ha.sym r le).drift, h.sym r le⟩
    · rintro (i|_)
      · obtain ⟨n, hn⟩ := (m.ok.prices i).power
        exact ⟨n, fun _ he ↦ hn he⟩
      · exact ⟨0, fun _ _ ↦ by simpa using Dom.refl⟩
  · intro hb
    evt [(h.ret_eq ha hs).loc (t := m.endTime) (by simp), h.final hb, ha.final hb] with e h ha
    refine ode_cAt (n := ⊤) (b := fun t y ↦ A m.p t y + u m.p t) ?_
      ((continuousAt_const.prodMk continuousAt_id).eventually e)
    exact ((CAt.thenPost contDiffAt_fst ha).clm_apply contDiffAt_snd).add
      (CAt.thenPost contDiffAt_fst h)

theorem PB.ret (h : m.PB i u) (ha : m.Fine A 1) (hs : UStable m.G (A m.p) m.endTime) :
    m.PB i (fun p ↦ ret (A p) (u p)) := by
  refine ⟨h.toFine.ret ha hs, fun pin ↦ ?_⟩
  evt [h.fixed pin, hs.stable, h.past.past] with h s p
  intro t ht
  symm
  refine (s.mono ht).eq_ret (y := fun _ ↦ 0) (p.mono ht) ?_ ⟨0, by simp⟩
  intro r hr
  simpa [h _ (hr.trans ht)] using (hasDerivAt_const r (0:E)).hasDerivWithinAt (s := Iic t)

/-- A paid source drives only paid solutions (among fine ones). -/
lemma PB.solution (h : m.PB i u) (ha : m.Fine A 1) (hs : UStable m.G (A m.p) m.endTime)
    (hr : m.Fine r s) (he : m.Germ fun p t ↦ HasDerivAt (r p) (A p t (r p t) + u p t) t) :
    m.PB i r := by
  apply (h.ret ha hs).congr
  evt [he, h.toFine.pasts, ha.stables hs, hr.pasts] with e u a r
  filter_upwards [e, u, a, r] with q e u a r t ht
  exact (a t ht).eq_ret (u t ht) (fun _ h ↦ (e _ (h.trans ht)).hasDerivWithinAt) (r t ht).2

end Job
end Wheel

-- Steer finite-dimensionality searches via normed instances here, avoiding
-- repeated expensive diamond alignment for nested plot and tape spaces.

section
variable {E F ι : Type} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private theorem fdFun : FiniteDimensional ℝ (ι → E) := inferInstance
private theorem fdProd : FiniteDimensional ℝ (E × F) := inferInstance

end

attribute [local instance 2000] fdFun fdProd

/-! ## States

`State`: primed configuration + bonus for logbook (= trace).
`Upgrade`: moving from one state to another with paid difference.
`State.refit`: recover state from logbook difference.
-/

namespace Wheel.Job

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι] [Fintype ι]
variable (m : Job c P ι)
variable (x : ℋ (P → Cfg c)) (v : ℋ (P → ℝ → Voices c))

abbrev logbook : ℋ (P → ℝ → Cfg.Trace c) :=
  fun p ↦ (x p).trace (m.f p) (v p)

abbrev sys : ℋ (P → ℝ → Voices c →L[ℝ] Voices c) :=
  fun p ↦ (x p).system m.b (m.f p)

abbrev res : ℋ (P → ℝ → Slots c) :=
  fun p ↦ (x p).residual m.b (m.f p) (v p)

abbrev err : ℋ (P → ℝ → Frame c) :=
  fun p ↦ (x p).defect m.b

def Reads : Prop :=
  m.Germ fun p t ↦ Usable c.arity (m.f p) (x p).lab m.b t ((x p).tune (v p) t)

structure State : Prop where
  reads : m.Reads x v
  book : m.Secure (Cfg.arena c) (m.logbook x v)
  stable : Ode.UStable m.G (m.sys x m.p) m.endTime

structure Patched (i : ℕ) (h : ℋ (P → TenF)) : Prop where
  sym (z : ℋ (X 4)) (ht : Ev (z 0 ≤ m.endTime)) :
    m.G.Sym ⊤ (uncurry h) (m.p, z) (m.cost4 (z 0)) (m.spend i) m.mask.left
  fixed : m.pin → Ev (∀ z : X 4, z 0 ≤ m.endTime → h m.p z = 0)
  final : m.bonus → Ev (∀ z : X 4, z 0 = m.endTime → CAt ⊤ (h m.p) z)

structure Upgrade (y : ℋ (P → Cfg c)) (w : ℋ (P → ℝ → Voices c)) (i : ℕ) : Prop where
  state : m.State y w
  book : m.PB i (fun p ↦ m.logbook y w p - m.logbook x v p)
  rem : m.Patched i (fun p ↦ (y p).rem - (x p).rem)

abbrev tilted (a : ℋ (P → ℝ → Frame c)) : ℋ (P → Cfg c) :=
  fun p ↦ x p + (x p).tilt m.b (a p)

abbrev turnInput (d : ℋ (P → ℝ → ℝ)) : ℋ (P → ℝ → Frame c) :=
  fun p t ↦ (0, (x p).skewSolve m.b (d p) t)

abbrev turned (d : ℋ (P → ℝ → ℝ)) : ℋ (P → Cfg c) := m.tilted x (m.turnInput x d)

variable {m x v}
variable {y : ℋ (P → Cfg c)} {w : ℋ (P → ℝ → Voices c)} {i : ℕ}

open Cfg.Trace hiding rhs sys

omit [NormedSpace ℝ P] [Axes P ι] [Fintype ι] in
lemma Reads.sys (hr : m.Reads x v) :
    m.Germ fun p t ↦ m.sys x p t = linear m.b (m.logbook x v p t) :=
  hr.mono fun _ _ h ↦ Cfg.Trace.sys h

namespace State

variable (h : m.State x v)
include h

omit [Fintype ι] in
theorem primed : m.Primed m.b x m.f v :=
  ⟨m.ok, m.good, h.reads, h.book.toBd, h.book.safe, h.stable⟩

theorem sys : m.Fine (m.sys x) 1 :=
  (h.book.compose arena_open (linear_reg m.good)).congr h.reads.sys

theorem forcing : m.Fine (fun p t ↦ (x p).rhs m.b (m.f p) t 0) 1 := by
  apply (h.book.compose arena_open (source_reg m.good)).congr
  exact h.reads.mono fun _ _ h ↦ congrFun (Cfg.Trace.rhs h) 0

theorem tune : m.Fine (fun p ↦ (x p).tune (v p)) 1 := h.book.toFine.fst

theorem live : m.Germ fun p t ↦ (x p).Live m.b t := by
  exact (h.reads.and (h.tune.fst.reg c.arity)).mono fun _ _ ⟨k, r⟩ ↦
    ⟨m.good, k.valid, r, k.reg, k.temporal⟩

theorem diff : m.Germ fun p t ↦ DifferentiableAt ℝ ((x p).tune (v p)) t :=
  (h.tune.reg 1).mono fun _ _ h ↦ h.diff (by simp)

theorem frame_error : m.Germ fun p t ↦ (m.res x v p t).1 = m.err x p t := by
  refine h.diff.mono fun p t d ↦ ?_
  have e : deriv (x p).frame t = (deriv ((x p).tune (v p)) t).1 :=
    HasDerivAt.deriv d.hasDerivAt.fst
  unfold err Cfg.defect
  rw [e]
  rfl

theorem lens : m.Secure {l : Lens c | l.Valid} (fun p ↦ (x p).lens) :=
  h.book.map arena_open (φ := fun z ↦ (z.1.1.1, z.2.1))
    (fun _ _ ↦ contDiffAt_fst.fst.fst.prodMk contDiffAt_snd.fst)
    (fun _ h ↦ h)

theorem residual : m.Fine (m.res x v) m.R := by
  have vel := h.book.compose arena_open (rate_reg m.good)
  have cap := cap_one m.G m.ok.cap
  have d := h.tune.deriv
  simp only [one_mul] at d
  apply (d.sub (vel.mono cap)).congr
  exact h.reads.mono fun _ _ h ↦ congrArg (_ - ·) (velocity_eq h)

theorem refit (hy : m.Reads y w)
    (hd : m.PB i (fun p ↦ m.logbook y w p - m.logbook x v p))
    (hi : i ≤ 50) :
    m.State y w := by
  have k := h.book.perturb arena_open hd hi
  have sy := (k.compose arena_open (linear_reg m.good)).congr hy.sys
  have diff : m.PB i (fun p t ↦ m.sys y p t - m.sys x p t) := by
    apply (h.book.compare k arena_open hd (linear_reg m.good)).congr
    exact (hy.sys.and h.reads.sys).mono fun _ _ e ↦ congrArg₂ (· - ·) e.1 e.2
  refine ⟨hy, k, h.stable.perturb ?_ (fun _ ht ↦ diff.tiny hi ht)⟩
  exact sy.past.past.mono fun h ↦ h.1

theorem voice (hd : m.PB i (fun p ↦ w p - v p)) (hi : i ≤ 50) : m.Upgrade x v x w i := by
  have book : m.PB i (fun p ↦ m.logbook x w p - m.logbook x v p) := by
    apply ((PB.zero (E := Frame c) |>.pair hd).pair
      (PB.zero (E := GTape c.arity × DTape c.arity))).congr
    exact .all (fun _ _ ↦ Prod.ext (Prod.ext (sub_self _) rfl) (sub_self _))
  refine ⟨h.refit ?_ book hi, book, ?_⟩
  · exact h.reads.mono fun _ _ h ↦ h.change _
  · simp only [sub_self]
    exact ⟨fun _ _ ↦ Sym.zero, by simp, fun _ ↦ Ev.all fun _ _ ↦ CAt.const 0⟩

end State

namespace Upgrade
variable (u : m.Upgrade x v y w i)
include u

theorem res (h : m.State x v) : m.PB (i+1) (fun p ↦ m.res y w p - m.res x v p) := by
  have vel := h.book.compare u.state.book arena_open u.book (rate_reg m.good)
  apply (u.book.fst.deriv.sub (vel.up (by omega))).congr
  refine ((u.state.reads.and h.reads).and (u.state.diff.and h.diff)).mono
    fun _ _ ⟨⟨a, b⟩, c, d⟩ ↦ ?_
  erw [deriv_fun_sub c d]
  unfold Job.res Cfg.residual
  rw [Pi.sub_apply, velocity_eq a, velocity_eq b]
  exact sub_sub_sub_comm ..

theorem err (h : m.State x v) : m.PB (i+1) (fun p ↦ m.err y p - m.err x p) := by
  apply (u.res h).fst.congr
  exact (u.state.frame_error.and h.frame_error).mono fun _ _ e ↦ congrArg₂ (· - ·) e.1.symm e.2.symm

theorem frame : m.PB i (fun p ↦ (y p).frame - (x p).frame) := u.book.fst.fst

theorem trans {z s j} (u' : m.Upgrade y w z s j) (hle : i ≤ j) : m.Upgrade x v z s j := by
  refine ⟨u'.state, ?_, ?_⟩
  · simpa using! u'.book.add (u.book.up hle)
  · suffices m.Patched j (fun p ↦ ((z p).rem - (y p).rem) + ((y p).rem - (x p).rem)) from
      by simpa using this
    refine ⟨fun z ht ↦ (u'.rem.sym z ht).add ((u.rem.sym z ht).mono (m.spend_mono hle)),
      fun pin ↦ ?_, fun hb ↦ ?_⟩
    · evt [u'.rem.fixed pin, u.rem.fixed pin] with a b
      intro z ht
      rw [Pi.add_apply, a z ht, b z ht, add_zero]
    · evt [u'.rem.final hb, u.rem.final hb] with a b
      exact fun z ht ↦ (a z ht).add (b z ht)
end Upgrade

/-! ### Spatial field reads

For a smooth field formula depending on a secure input trajectory,
bound the spacetime tape of a field difference. We use a finite-order
symbol calculation both directly and to verify PastReg via ordinary
sequences. Spacetime prices here are anisotropic: time costs R, space
costs 1; required to move the spatial center.
-/

namespace Spatial

def prices (R : ℝ) : Fin 4 → ℝ := Fin.cases R (fun _ ↦ 1)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Set E}

def diff (φ : E × X 3 → Ten ℝ) (a b : ℝ → E) (z : X 4) : Ten ℝ :=
  φ (b (z 0), X.tail z) - φ (a (z 0), X.tail z)

def read (n : ℕ) (φ : E × X 3 → Ten ℝ) (χ : E → X 3) (a b : ℝ → E) (t : ℝ) :=
  tape n (diff φ a b) (X.cons t (χ (a t)))

section
variable {G : Gauge} {R s t : ℋ ℝ} {k : ℕ∞} {M : Mask ι} {C : ℋ (ι → ℝ)}
    {p : ℋ P} {a b : ℋ (P → ℝ → E)}
    {φ : E × X 3 → Ten ℝ} {χ : E → X 3}

lemma price_le (G : Gauge) (cap : Ev (1 ≤ R)) (i : Fin 4) : G.Dom (prices R i) R := by
  cases i using Fin.cases
  · exact Dom.refl
  · simpa only [prices, Fin.cases_succ] using cap_one G cap

private lemma inverse (G : Gauge) (cap : Ev (1 ≤ R)) : G.Dom (1 : ℋ ℝ) (R⁻¹ * R) :=
  Dom.refl.congr_right (cap.mono fun h ↦ (inv_mul_cancel₀ (by positivity)).symm)

lemma diff_bound (ho : IsOpen S) (hr : COn ⊤ φ (S ×ˢ univ)) (cap : Ev (1 ≤ R))
    {z : ℋ (X 4)}
    (ha : G.Sym k (uncurry a) (p, z 0) (Sum.elim C (fun _ ↦ R)) 1 M.left)
    (hb : G.Sym k (uncurry b) (p, z 0) (Sum.elim C (fun _ ↦ R)) 1 M.left)
    (hd : G.Sym k (uncurry fun p t ↦ b p t - a p t) (p, z 0) (Sum.elim C (fun _ ↦ R)) s M.left)
    (sa : G.Safe S (a p (z 0))) (sb : G.Safe S (b p (z 0)))
    (sz : G.Safe univ (X.tail z)) :
    G.Sym k (uncurry fun p ↦ diff φ (a p) (b p)) (p, z) (Sum.elim C (prices R)) s M.left := by
  have tm : G.Fits k (fun q ↦ q.2 0) (p, z) (Sum.elim C (prices R)) (fun _ ↦ R) M.left :=
    Fits.of_inv fun _ ↦ Drift.coord_self (Sum.inr 0) (inverse G cap)
  have y : G.Sym k (fun q ↦ X.tail q.2) (p, z) (Sum.elim C (prices R)) 1 M.left :=
    Drift.sym (Drift.pi fun j ↦ Drift.coord_self (Sum.inr j.succ)
      (by simpa [prices] using Dom.refl)) sz.dom
  refine Sym.compare_smooth ?_ ((hb.fiber tm).prodMk y) ((ha.fiber tm).prodMk y)
    (ho.prod isOpen_univ) (hr.lower le_top) (sb.prod sz) (sa.prod sz)
  simpa using! (hd.fiber tm).prodMk (Sym.zero (F := X 3))

omit [Fintype ι] in
lemma tape_cost (n : ℕ) (cap : Ev (1 ≤ R)) {z : ℋ (X 4)} {f : ℋ (P → TenF)}
    (hf : G.Sym (k+n) (uncurry f) (p, z) (Sum.elim C (prices R)) s M.left) :
    G.Sym k (uncurry fun p ↦ tape n (f p)) (p, z)
      (Sum.elim C (prices R)) (s * R^n) M.left := by
  refine Sym.pi ?_
  rintro ⟨w, hw⟩
  change G.Sym k (uncurry fun p ↦ pds w (f p)) _ _ _ _
  induction w generalizing k n with
  | nil => exact (hf.lower le_self_add).mono (by dominance only [cap_one G cap])
  | cons i w ih =>
    obtain _|n := n
    · simp at hw
    have u := ih (k := k+1) n (hf.lower (by enat_omega)) (by simpa using hw)
    refine (u.pd_fiber i le_rfl).mono ?_
    simp only [pow_succ, ← mul_assoc]
    exact (price_le _ cap i).mul_left _

lemma read_bound (n : ℕ) (ho : IsOpen S) (hr : COn ⊤ φ (S ×ˢ univ)) (hx : COn ⊤ χ S)
    (cap : Ev (1 ≤ R))
    (ha : G.Sym (k+n) (uncurry a) (p, t) (Sum.elim C (fun _ ↦ R)) 1 M.left)
    (hb : G.Sym (k+n) (uncurry b) (p, t) (Sum.elim C (fun _ ↦ R)) 1 M.left)
    (hd : G.Sym (k+n) (uncurry fun p t ↦ b p t - a p t) (p, t) (Sum.elim C (fun _ ↦ R)) s M.left)
    (sa : G.Safe S (a p t)) (sb : G.Safe S (b p t)) :
    G.Sym k (uncurry fun p ↦ read n φ χ (a p) (b p)) (p, t)
      (Sum.elim C (fun _ ↦ R)) (s * R^n) M.left := by
  refine Sym.fiber (g := fun q ↦ X.cons q.2 (χ (a q.1 q.2)))
    (tape_cost n cap (diff_bound ho hr cap ha hb hd sa sb ?_)) ?_
  · simpa using sa.map hx.continuousOn (mapsTo_univ _ _)
  apply Fits.of_inv
  intro i
  cases i using Fin.cases with
  | zero => exact Drift.coord_self (Sum.inr ()) (inverse G cap)
  | succ i =>
    simp only [Axes.coord_pi, X.cons_succ, prices, Fin.cases_succ, inv_one]
    exact (((ha.lower (le_self_add ..)).smooth (hx.lower le_top) sa).apply i).drift

end

variable {φ : E × X 3 → Ten ℝ} {χ : E → X 3}
  {a b : ℋ (P → ℝ → E)}

lemma pb_read (ho : IsOpen S) (hr : COn ⊤ φ (S ×ˢ univ)) (hx : COn ⊤ χ S)
    (ha : m.Secure S a) (hb : m.Secure S b)
    (hd : m.PB i (fun p t ↦ b p t - a p t)) :
    m.PB (i+1) (fun p ↦ read c.arity φ χ (a p) (b p)) := by
  suffices hf : m.Fine (fun p ↦ read c.arity φ χ (a p) (b p)) (m.spend (i+1)) by
    refine ⟨hf, fun pin ↦ ?_⟩
    evt [hf.reg 0, hd.fixed pin] with reg h
    intro t ht
    apply tendsto_nhds_unique
      ((reg.self_of_nhds t ht).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio t)))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    symm
    refine (tape_congr ?_).trans tape_zero
    filter_upwards [(continuous_apply (0 : Fin 4)).continuousAt.eventually
      (gt_mem_nhds (show X.cons r (χ (a m.p r)) 0 < t from hr))] with z hz
    simp [diff, sub_eq_zero.mp (h (z 0) (le_trans (le_of_lt hz) ht))]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro n _
    evt [ha.past (n+c.arity) le_top, hb.past (n+c.arity) le_top, hd.past (n+c.arity) le_top,
      ha.past.inner ha.safe ho, hb.past.inner hb.safe ho] with pa pb pd sa sb
    refine pastReg_from_tests fun {q t} hq ht ↦ ?_
    let x := a
    let y := b
    have h := read_bound (p := q) (t := t) (a := x) (b := y)
      (G := ordinary) (k := n) (R := 1) (M := ⊤) (C := 1) (s := 1) c.arity ho hr hx (by simp)
    simp only [one_pow, one_mul, ← Nat.cast_add, ← Pi.one_def, Sum.elim_one_one] at h
    exact h (pa.test hq ht) (pb.test hq ht) (pd.test hq ht) (sa hq ht) (sb hq ht)
  · intro t ht
    simp only [spend_next]
    exact read_bound c.arity ho hr hx m.ok.cap (ha.sym t ht) (hb.sym t ht) (hd.sym t ht)
      (ha.safe t ht).liftFromOrdinary (hb.safe t ht).liftFromOrdinary
  · intro bonus
    evt [ha.final bonus, hb.final bonus, (ha.safe m.endTime (by simp)).mem,
      (hb.safe m.endTime (by simp)).mem] with ra rb sa sb
    refine CAt.chain (f := fun t ↦ X.cons t (χ (a m.p t))) (CAt.tape (k := ⊤) ?_ _ le_top)
      (X.contDiff_cons.comp_contDiffAt _ (contDiffAt_id.prodMk ((hx _ sa).comp _ ra)))
    have tm : CAt ⊤ (fun z : X 4 ↦ z 0) (X.cons m.endTime (χ (a m.p m.endTime))) :=
      by unfold CAt; fun_prop
    have post {u : ℝ → E} (r : CAt ⊤ u m.endTime) (s : u m.endTime ∈ S) :=
      CAt.thenPost ((tm.thenPost r).prodMk X.contDiff_tail.contDiffAt) (hr _ ⟨s, trivial⟩)
    exact (post rb sb).sub (post ra sa)

end Spatial

/-! ## Applying a tilt -/

def baseSet (c : Config) : Set (Lens c × Frame c) := {l | l.Valid} ×ˢ univ
lemma base_open : IsOpen (baseSet c) := Lens.open_valid.prod isOpen_univ

lemma with_signal {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {S : Set E} {u : ℋ (P → ℝ → E)} {a : ℋ (P → ℝ → F)}
    (h : m.Secure S u) (ho : IsOpen S) (hd : m.PB i a) (hi : i ≤ 50) :
    m.Secure (S ×ˢ univ) (fun p t ↦ (u p t, (0:F))) ∧
    m.Secure (S ×ˢ univ) (fun p t ↦ (u p t, a p t)) ∧
    m.PB i (fun p t ↦ (u p t, a p t) - (u p t, 0)) := by
  have hb := h.map ho (φ := fun x ↦ (x, (0:F)))
    (fun _ _ ↦ contDiffAt_id.prodMk contDiffAt_const)
    (T := S ×ˢ univ) (fun _ h ↦ ⟨h, trivial⟩)
  have diff : m.PB i (fun p t ↦ (u p t, a p t) - (u p t, 0)) := by
    simpa using (PB.zero (E := E)).pair hd
  exact ⟨hb, hb.perturb (ho.prod isOpen_univ) diff hi, diff⟩

variable {a : ℋ (P → ℝ → Frame c)}

/-- Global estimate on the local metric patch. Use anisotropic estimate
inside a fixed spatial compact set (outside it, support); can relax
conclusion to uniform cost R. -/
lemma patched {l : ℋ (P → ℝ → Lens c)}
    (hl : m.Secure {l | l.Valid} l) (hd : m.PB i a) {j} (hi : i ≤ 50) (hij : i ≤ j) :
    m.Patched j (fun p z ↦ (l p (z 0)).patch m.b (a p (z 0)) (X.tail z)) := by
  obtain ⟨hb, hf, d⟩ := with_signal hl Lens.open_valid hd hi
  have reg : COn ⊤ (fun q ↦ q.1.1.patch m.b q.1.2 q.2) (baseSet c ×ˢ univ) :=
    fun _ h ↦ Lens.Valid.patch_reg _ _ h.1.1 _
  have valid := hl.germ Lens.open_valid
  constructor
  · intro z ht
    have g : Ev (∀ᶠ q in 𝓝 (m.p, z), (l q.1 (q.2 0)).Valid) := by
      evt [valid.loc ht] with h
      exact (show ContinuousAt (fun q ↦ (q.1, q.2 0)) (m.p, z) by fun_prop).eventually h
    by_cases hz : Ev (2 < ‖X.tail z - focus‖)
    · apply Sym.zero.congr
      evt [g, hz] with g hz
      have co : ContinuousAt (fun q ↦ ‖X.tail q.2 - focus‖) (m.p, z) := by fun_prop
      filter_upwards [g, co.eventually (lt_mem_nhds hz)] with q h hq
      exact h.patch_support _ _ (le_of_lt hq)
    have sz : m.G.Safe univ (X.tail z) := by
      refine (Safe.of_compact (isCompact_closedBall focus 2) ?_).univ
      evt [Ev.not_iff.mpr hz] with hz
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have bnd := Spatial.diff_bound (z := z) base_open reg m.ok.cap (hb.sym _ ht) (hf.sym _ ht)
      (d.sym _ ht) (hb.safe _ ht).liftFromOrdinary (hf.safe _ ht).liftFromOrdinary sz
    refine (((bnd.mono (m.spend_mono hij)).cost ?_).congr ?_)
    · rintro (_|i)
      · exact Dom.refl
      · exact Spatial.price_le _ m.ok.cap i
    · evt [g] with g
      filter_upwards [g] with q h
      simp [uncurry, Spatial.diff, h.patch_zero]
  · intro pin
    evt [hd.fixed pin, valid] with h v
    intro z ht
    rw [h _ ht]
    exact (v.self_of_nhds _ ht).patch_zero _ _
  · intro bonus
    evt [hf.final bonus, valid] with h v
    intro z e
    have co : CAt ⊤ (fun y ↦ y 0) z := by unfold CAt; fun_prop
    rw [← e] at h
    exact CAt.thenPost ((co.thenPost h).prodMk X.contDiff_tail.contDiffAt)
      (reg _ ⟨⟨v.self_of_nhds _ e.le, trivial⟩, trivial⟩)

open Spatial

def graftFn (b : Rates) (q : (Lens c × Frame c) × X 3) :=
  q.1.1.graft b q.1.2 q.2

lemma tilt_exact {b : Rates} {x : Cfg c} {f : Frozen} {t : ℝ} {v : ℝ → Voices c} {a : ℝ → Frame c}
    (h : x.Live b t) (r : Usable c.arity f x.lab b t (x.tune v t))
    (hl : CAt c.arity x.lens t) (ha : CAt c.arity a t) :
    let y := x + x.tilt b a
    Usable c.arity f y.lab b t (y.tune v t) ∧
    y.trace f v t - x.trace f v t =
      (((0, (x.lens t).bend b (a t) - (x.lens t).bend b 0), 0),
        Spatial.read c.arity (graftFn b) (fun q ↦ q.1.1.center)
          (fun t ↦ (x.lens t, 0)) (fun t ↦ (x.lens t, a t)) t, 0) := by
  intro y
  have k : y.Live b t := h.tilt_live hl ha
  have pose : y.pose = x.pose := Cfg.pose_add_tilt
  refine ⟨⟨r.good, k.valid, k.temporal, k.metric, ?_⟩, ?_⟩
  · change CAt _ _ ((y.pose t).event t)
    rw [pose]
    exact r.data
  unfold Cfg.trace
  rw [pose, h.lens_valid.bend_zero, sub_zero]
  have ym := k.metric
  rw [pose] at ym
  refine Prod.ext (Prod.ext ?_ (sub_self _)) (Prod.ext ((tape_sub ym h.metric).symm.trans
    (tape_congr ?_)) (sub_self _))
  · exact add_sub_cancel_left (x.frame t) _
  · have co : Tendsto (fun z ↦ z 0) (𝓝 ((x.pose t).event t)) (𝓝 t) :=
      (continuous_apply _).continuousAt
    filter_upwards [co.eventually h.nearby] with z hz
    have e := Cfg.lab_add_tilt (b := b) (a := a) hz.valid (X.tail z)
    rw [X.cons_tail] at e
    simpa [Spatial.diff, graftFn, hz.lens_valid.graft_zero] using
      (sub_eq_iff_eq_add'.mpr e)

namespace State
variable (h : m.State x v)
include h

theorem tilt (hd : m.PB i a) (hi : i+1 ≤ 50) : m.Upgrade x v (m.tilted x a) v (i+1) := by
  have n : i ≤ 50 := by omega
  have e := ((h.live.and h.reads).and
    ((h.lens.toFine.reg c.arity).and (hd.toFine.reg c.arity))).mono
    fun _ _ ⟨⟨l, r⟩, g, a⟩ ↦ tilt_exact l r g a
  have hy : m.Reads (m.tilted x a) v := e.mono fun _ _ h ↦ h.1
  have book : m.PB (i+1) (fun p ↦ m.logbook (m.tilted x a) v p - m.logbook x v p) := by
    obtain ⟨hb, hf, d⟩ := with_signal h.lens Lens.open_valid hd n
    have bend := hb.compare hf base_open d (φ := fun q ↦ q.1.bend m.b q.2)
      (fun _ h ↦ Lens.Valid.bend_reg _ _ h.1)
    have graft := pb_read base_open (φ := graftFn m.b) (χ := fun q ↦ q.1.1.center)
      (fun _ h ↦ Lens.Valid.graft_reg _ _ h.1.1 _)
      (fun _ h ↦ CAt.thenPost contDiffAt_fst.fst (center_reg h.1.1)) hb hf d
    apply (((PB.zero (E := Pose c) |>.pair (bend.up (Nat.le_succ i))).pair
      (PB.zero (E := Voices c))).pair (graft.pair (PB.zero (E := DTape c.arity)))).congr
    exact e.mono fun _ _ h ↦ h.2
  refine ⟨h.refit hy book hi, book, ?_⟩
  change m.Patched _ (fun p ↦ (x p).rem + _ - (x p).rem)
  simp only [add_sub_cancel_left]
  exact patched h.lens hd n (Nat.le_succ _)

theorem tilt_pose (hy : m.State (m.tilted x a) v) :
    m.Germ (fun p t ↦ (m.err (m.tilted x a) p t).1 = (m.err x p t).1 + (a p t).1) :=
  (h.live.and hy.live).mono fun _ _ e ↦ e.1.defect_tilt e.2
end State

lemma damper_stable {G : Gauge} {T : ℋ ℝ} {b} (hb : 0 < gap b) : UStable G (damper b) T := by
  refine ⟨Ev.all (fun _ _ ↦ contDiffAt_const), gap b, hb, fun t _ s _ ↦ Dom.of_le ?_⟩
  apply Ev.all
  intro
  have h : Coeff (damper b) s t := fun _ _ ↦ contDiffAt_const
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
  intro x
  have e := h.eq_prop_apply (f := fun r ↦ Real.exp (-gap b * (r-s)) * x) (by
    intro r _
    apply HasDerivAt.hasDerivWithinAt
    change HasDerivAt _ (-gap b * (_ * x)) _
    rw [← mul_assoc, mul_comm (-gap b) _]
    simpa only [mul_one] using
      (((hasDerivAt_id' r).sub_const s).const_mul (-gap b)).exp.mul_const x)
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at e
  rw [← e, norm_mul]
  simp

lemma fine_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    m.Fine (fun _ _ ↦ x) 1 :=
  ⟨⟨fun _ _ ↦ Ev.all (pastReg_from_tests fun _ _ ↦ Sym.const (Dom.const x)),
    fun _ _ ↦ Sym.const (Dom.const x)⟩, fun _ ↦ Ev.all contDiffAt_const⟩

/-- Pose already exact. Prescribe angle defect increment by solving
for a shear; stable because angular gap positive. -/
theorem State.turn (h : m.State x v) {d : ℋ (P → ℝ → ℝ)} (hd : m.PB i d) (hi : i+1 ≤ 50)
    (hp : m.Germ fun p t ↦ (m.err x p t).1 = 0) :
    m.Upgrade x v (m.turned x d) v (i+1) ∧
    m.Germ (fun p t ↦ m.err (m.turned x d) p t = m.err x p t + (0, d p t)) := by
  obtain ⟨hb, hf, k⟩ := with_signal h.lens Lens.open_valid hd (by omega)
  have drive : m.PB i (fun p t ↦ ((x p).marker t).scale * d p t) := by
    simpa using! hb.compare hf (Lens.open_valid.prod isOpen_univ) k
      (φ := fun q ↦ q.1.marker.scale * q.2)
      (fun q h ↦ (CAt.thenPost (CAt.thenPost contDiffAt_fst (Lens.marker_reg _))
        (Marker.Valid.scale_reg h.1)).mul contDiffAt_snd)
  have ha : m.Fine (fun _ ↦ damper m.b) 1 := fine_const (damper m.b 0)
  have stable : UStable m.G (damper m.b) m.endTime := by
    apply damper_stable
    have h := lt_trans (by unfold Config.α; positivity : (0:ℝ) < c.α ^ 3 / 4) m.good.gap
    unfold Rates.α at h
    rw [← sub_div, div_pos_iff_of_pos_right m.good.pos] at h
    exact h
  have input : m.PB i (m.turnInput x d) := PB.zero.pair (drive.ret ha stable)
  have up := h.tilt input hi
  refine ⟨up, ?_⟩
  exact ((h.live.and up.state.live).and (hp.and (drive.toFine.ret_eq ha stable))).mono
    fun _ _ ⟨⟨l, r⟩, p, e⟩ ↦ l.defect_shear r p rfl _ e

end Wheel.Job

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
