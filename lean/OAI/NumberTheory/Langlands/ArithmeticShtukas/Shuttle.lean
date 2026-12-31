module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Excursion.ExcursionOps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Road
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Tracing compact motions through pairs of excursions

A compact stabilizing right motion decomposes as a product of
single-packet motions. Each such step can be matched to two excursions
(old palette and moved palette) with the *same donor* whose pre-motions
match exactly after prepending that step. Thus we can specialize both
excursions with identical lag, donor, clocks and total motion.

Device: choose Frobenius inducing the right action of the single-packet
motion on the splitter; a minus-one turn then lets us use kernel
missions for both.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {s : Stage g.d.N} {S : Finset Nat.Primes}

namespace Excursion

/-- Coupled excursions with exact pre-motion change. -/
structure Leads (e : Excursion g K s I) (h : I → s.Packet → TimeGroup K)
    (e' : Excursion g K s I) : Prop where
  donor : e.d = e'.d
  pre : e.pre = h * e'.pre

variable {e e' : Excursion g K s I} {h : I → s.Packet → TimeGroup K}
    {x : Ramp g.clock I}

lemma Leads.hue (w : e.Leads h e') (i : I) (t) :
    e.hue i t = e'.hue i (g.clock.shift (g.lag s (h i)) t) := by
  simp [Excursion.hue, w.pre, g.lag_mul, ClockData.shift_shift]

lemma Leads.roll (w : e.Leads h e') (i : I) (k) :
    e.roll i k = h i * e'.roll i k := by
  simp [Excursion.roll, w.donor, w.pre, mul_assoc]

lemma Leads.color (w : e.Leads h e') {t : I → g.clock.Color} :
    e.Color U t ↔ e'.Color U (g.relag s h t) := by
  unfold Color
  rw [w.donor]
  simp_rw [w.hue, Config.relag]

lemma Leads.eligible (w : e.Leads h e') (ho : e.OK S U)
    (he' : e'.Eligible S U (g.relagRamp s h x)) : e.Eligible S U x :=
  ⟨⟨he'.nonempty, fun _ ha => w.color.mpr (he'.all _ ha)⟩, ho⟩

lemma Leads.ok (w : e.Leads h e') (he' : e'.OK S U)
    (hw : g.Weave s U h)
    (hk : ∀ᶠ i in U.f, ∀ a, g.frob (e.curr i a) = 1) : e.OK S U := by
  have he : g.Weave s U e.pre := w.pre.symm ▸ hw.mul he'.weave
  refine ⟨w.donor.symm ▸ he'.prime, ?_, hk, he.lim⟩
  obtain ⟨i, hi, hj⟩ := (hk.and he.stabilizes).exists
  have hc : g.Stabilizes s (e.curr i) := by
    intro j
    simp [Config.perm_apply, hi]
  simpa [curr] using hj.inv.mul hc

variable [HasDonors g K]

lemma exists_leads (S) (hw : g.Weave s U h) (hx : g.Variegated s U x)
    (a : s.Packet) (hs : ∀ i b, b ≠ a → h i b = 1) :
    ∃ e e' : Excursion g K s I, e.Eligible S U x ∧
      e'.Eligible S U (g.relagRamp s h x) ∧ e.Leads h e' := by
  obtain ⟨z, hz⟩ := hw.lim
  obtain ⟨r, hr, hd, hp, _⟩ :=
    Road.picked (K := K) (S := S) (hw.relagRamp hx) (g.frob (z a))
  let e : Excursion g K s I :=
    ⟨r.d, fun b => if b = a then -1 else 0, h * (r.excursion I).pre⟩
  have w : e.Leads h (r.excursion I) := ⟨rfl, rfl⟩
  refine ⟨_, _, w.eligible (w.ok hr.ok hw ?_) hr, hr, w⟩
  have he := (g.frob.continuous.tendsto _).comp (tendsto_pi_nhds.mp hz a)
  rw [nhds_discrete, tendsto_pure] at he
  filter_upwards [he] with i hi b
  change g.frob (h i a) = _ at hi
  by_cases hba : b = a
  · rw [hba]
    simp [curr, e, hi, hd, Road.excursion, hp]
  · simp [curr, e, hs i b hba, hba, Road.excursion, hp]

end Excursion

namespace Config.Weave

variable {x : Ramp g.clock I} {h : I → s.Packet → TimeGroup K}

omit [Evaluators K] in
lemma onPackets (hh : g.Weave s U h) (t : Finset s.Packet) :
    g.Weave s U (fun i a => if a ∈ t then h i a else 1) where
  stabilizes := by
    filter_upwards [hh.stabilizes] with i hi j
    dsimp
    split
    · exact hi j
    · simp
  lim := by
    obtain ⟨z, hz⟩ := hh.lim
    refine ⟨fun a => if a ∈ t then z a else 1, tendsto_pi_nhds.mpr fun a => ?_⟩
    by_cases ha : a ∈ t
    · simpa [ha] using tendsto_pi_nhds.mp hz a
    · simp [ha]

variable [HasDonors g K]

/-- It suffices to treat steps that exactly lead through two eligible excursions. -/
lemma by_leads (S)
    (P : Ramp g.clock I → (I → s.Packet → TimeGroup K) → Prop)
    (lead : ∀ x h (e e' : Excursion g K s I), g.Weave s U h →
      e.Eligible S U x → e'.Eligible S U (g.relagRamp s h x) →
      e.Leads h e' → P x h)
    (mul : ∀ x h k, g.Variegated s U x → g.Weave s U h → g.Weave s U k →
      P x h → P (g.relagRamp s h x) k → P x (h * k))
    (hh : g.Weave s U h) (hx : g.Variegated s U x) :
    P x h := by
  let m (t : Finset s.Packet) (i : I) (a : s.Packet) := if a ∈ t then h i a else 1
  suffices ∀ t, P x (m t) by
    rw [show h = m Finset.univ by funext i a; simp [m]]
    exact this _
  intro t
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨_, _, ho, ho', hl⟩ :=
      Excursion.exists_leads S (hh.onPackets ∅) hx s.tail (by simp)
    exact lead _ _ _ _ (hh.onPackets ∅) ho ho' hl
  | @insert a t ha ih =>
    have hit : m (insert a t) = m t * m {a} := by
      funext i b
      by_cases hba : b = a
      · simp [hba, m, ha]
      · simp [hba, m]
    rw [hit]
    refine mul _ _ _ hx (hh.onPackets t) (hh.onPackets {a}) ih ?_
    obtain ⟨_, _, ho, ho', hl⟩ := Excursion.exists_leads S (hh.onPackets {a})
      ((hh.onPackets t).relagRamp hx) a (fun i b hba => by simp [hba])
    exact lead _ _ _ _ (hh.onPackets {a}) ho ho' hl

end Config.Weave
end OAI.NumberTheory.Langlands.ArithmeticShtukas
