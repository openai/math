module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Excursion.Excursion
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.WindOps
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.CascadeMore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Topology

/-!
# Excursion operations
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

variable (e : Excursion g K s I)

lemma roll_eq (i : I) (k) : e.roll i k = e.curr i * e.d.frobs (k - e.n) := by
  rw [curr, mul_assoc, ← e.d.frobs_add, add_sub_cancel]
  rfl

lemma fold_hue (i : I) (k) (t : g.clock.Color) :
    g.clock.fold e.d.p (g.d.highFold (k ∘ s.pack))
      (g.clock.shift (g.lag s (e.roll i k)) t) = e.hue i t := by
  rw [roll, g.lag_mul, g.lag_frobs, ← ClockData.shift_shift, ← Lists.lag_highFold,
    ClockData.fold_shift]
  rfl

lemma fold_curr (i : I) (t : g.clock.Color) :
    g.clock.fold e.d.p (g.d.highFold (e.n ∘ s.pack))
      (g.clock.shift (g.lag s (e.curr i)) t) = e.hue i t :=
  e.fold_hue i e.n t

variable {e} {t : I → g.clock.Color} {x : Ramp g.clock I}

lemma OK.weave (h : e.OK S U) : g.Weave s U e.pre := by
  refine ⟨?_, h.lim⟩
  filter_upwards [h.kernel] with i hi
  have hc : g.Stabilizes s (e.curr i) := by
    intro j
    simp [Config.perm_apply, hi]
  simpa [curr] using hc.mul h.stabilizes.inv

lemma OK.packet (h : e.OK S U) (ht : e.Color U t) :
    g.Packet s U.f t := by
  obtain ⟨_, hc, hp⟩ := ht
  have hm : g.Packet s U.f (g.relag s e.pre t) :=
    ⟨_, hc, hp.regular.packets _⟩
  simpa only [Config.relag_relag, mul_inv_cancel, Config.relag_one] using
    hm.relag h.weave.inv.lim

lemma Eligible.variegated (h : e.Eligible S U x) : g.Variegated s U x :=
  ⟨h.nonempty, fun _ ha => h.ok.packet (h.all _ ha)⟩

lemma OK.map (h : e.OK S U) (r : V.Reindex U) : (e.map r).OK S V :=
  ⟨h.prime, h.stabilizes, r.tendsto.eventually h.kernel, (h.weave.map r).lim⟩

lemma Color.map (h : e.Color U t) (r : V.Reindex U) : (e.map r).Color V (t ∘ r) := by
  obtain ⟨_, ht, hp⟩ := h
  exact ⟨_, ht.comp r.tendsto, hp⟩

lemma Eligible.map (h : e.Eligible S U x) (r : V.Reindex U) :
    (e.map r).Eligible S V (x.reindex r) :=
  ⟨⟨h.nonempty, fun _ ha => (h.all _ ha).map r⟩, h.ok.map r⟩

lemma Color.congr (h : e.Color U t) {t'} (eq : t =ᶠ[U.f] t') :
    e.Color U t' := by
  obtain ⟨_, ht, hp⟩ := h
  exact ⟨_, ht.congr' (eq.mono fun _ => congrArg _), hp⟩

lemma straight_ok {d : Donor K} (hd : d.p ∉ S) :
    (straight g s I d).OK S U where
  prime := hd
  stabilizes := by simp [straight]
  kernel := .of_forall fun _ => by simp [straight, curr]
  lim := ⟨1, tendsto_const_nhds⟩

@[simp] lemma hue_straight (d : Donor K) (i : I) (t) :
    (straight g s I d).hue i t = t := by
  simp [straight, hue]

lemma straight_color {d : Donor K} : (straight g s I d).Color U t ↔
    ∃ c, Tendsto t U.f (𝓝 c) ∧ g.d.Range g.clock d.P c := by
  simp only [Color, hue_straight]
  rfl

variable {W : J → UFrame I}

lemma OK.cascade (h : e.OK S U) (c : V.Cascade U W) :
    ∀ᶠ j in V.f, e.OK S (W j) := by
  filter_upwards [c h.kernel, c.limit h.lim] with _ hk hl
  exact ⟨h.prime, h.stabilizes, hk, hl⟩

lemma Color.cascade (h : e.Color U t) (c : V.Cascade U W) :
    ∀ᶠ j in V.f, e.Color (W j) t := by
  obtain ⟨_, ht, hp⟩ := h
  exact c.open_limit ht hp.eventually

lemma Eligible.cascade (h : e.Eligible S U x) (c : V.Cascade U W) :
    ∀ᶠ j in V.f, e.Eligible S (W j) x := by
  filter_upwards [h.ok.cascade c, h.toVariegated.cascade (fun _ ht => ht.cascade c)]
    with _ ho hx
  exact ⟨hx, ho⟩

end Excursion
end OAI.NumberTheory.Langlands.ArithmeticShtukas
