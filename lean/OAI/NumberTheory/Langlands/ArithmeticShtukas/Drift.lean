module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Exposure
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Supplied clock displacements through specialization

For ramps with references, `Drift` is a limiting shift between the
relative colors of every name. The volume of this drift will be
the price scaling in unary calendar shifts. For multi-slot, raise it
to the number of participating slots.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {s : Stage g.d.N} {S : Finset Nat.Primes}

section Ramp

variable {Leg : Type} {c : ClockData Leg}

structure Drift (f : V.Reindex U)
    (r : I → Leg → ℝ) (x : Ramp c I) (t : J → Leg → ℝ) (y : Ramp c J)
    (d : Leg → ℝ) : Prop where
  shape : x.shape ⊆ y.shape
  limit : ∀ a ∈ x.shape,
    Tendsto (fun j => c.shift (-t j) (y.col a j) -
      c.shift (-r (f j)) (x.col a (f j))) V.f (𝓝 (c.shift d 0))

namespace Drift

variable {f : V.Reindex U}
    {r : I → Leg → ℝ} {x : Ramp c I} {t : J → Leg → ℝ} {y : Ramp c J}
    {d : Leg → ℝ}

/-- Specialization to a visit with lag operator `l`. -/
lemma visit {l : J → Leg → ℝ}
    (hr : Tendsto (fun j => r (f j) - l j) V.f (𝓝 d))
    (h : x.shape ⊆ y.shape)
    (hy : ∀ a ∈ x.shape, ∀ᶠ j in V.f, y.col a j = c.shift (-l j) (x.col a (f j))) :
    Drift f r x 0 y d where
  shape := h
  limit a ha := by
    refine ((c.continuous_shift.tendsto (d, 0)).comp
      (hr.prodMk_nhds tendsto_const_nhds)).congr' ?_
    filter_upwards [hy _ ha] with j hj
    rw [hj]
    funext k
    simp only [Function.comp_apply, Pi.sub_apply, Pi.zero_apply, neg_zero, ClockData.shift_zero,
      ClockData.shift_apply, ClockData.extend_neg, sub_eq_add_neg, ClockData.extend_add,
      Pi.neg_apply, Pi.add_apply]
    abel

lemma zero (hr : ∀ᶠ j in V.f, r (f j) = t j)
    (h : x.shape ⊆ y.shape)
    (hy : ∀ a ∈ x.shape, ∀ᶠ j in V.f, x.col a (f j) = y.col a j) :
    Drift f r x t y 0 where
  shape := h
  limit a ha := tendsto_const_nhds.congr' (by
    filter_upwards [hr, hy _ ha] with j hj hj'
    rw [ClockData.shift_zero, hj', hj, sub_self])

end Drift
end Ramp

namespace Config

variable {x : Ramp g.clock I} {y : Ramp g.clock J}
    {h : J → s.Packet → TimeGroup K}
    {e : Excursion g K s I} {k : J → s.Packet → ℤ}

variable {b : U.Branch V} {d : g.d.Leg → ℝ}

/-- Expected displacement, given target reference. -/
def DriftTo (g : Config F) (s : Stage g.d.N)
    (V : UFrame J) (h : J → s.Packet → TimeGroup K) (t : J → g.d.Leg → ℝ)
    (d : g.d.Leg → ℝ) : Prop :=
  Tendsto (fun j => g.lag s (h j) - t j) V.f (𝓝 d)

omit [Evaluators K] [GalCompact K] [Group K] in
lemma DriftTo.zero {z} (hz : Tendsto h V.f (𝓝 z)) :
    g.DriftTo s V h 0 (g.lag s z) := by
  simp only [DriftTo, Pi.zero_apply, sub_zero]
  exact ((g.continuous_lag s).tendsto z).comp hz

omit [Evaluators K] in
lemma Weave.driftTo (hh : g.Weave s V h) : ∃ d, g.DriftTo s V h 0 d :=
  let ⟨_, hz⟩ := hh.lim
  ⟨_, .zero hz⟩

lemma Flight.driftTo {p} (hh : g.Flight S s b h p) (hp : p.OK V) :
    ∃ d, g.DriftTo s V h p.r d := by
  obtain ⟨v, hv⟩ := hp.exists
  obtain ⟨q, rfl, hq⟩ := hh.visits _ hv
  obtain ⟨_, hr⟩ := hp.ref _ hv
  obtain ⟨z, hz⟩ := hq.offset
  refine ⟨_, ((((g.continuous_lag s).tendsto z).comp
    (b.limits hz)).sub hr).congr fun j => ?_⟩
  have hm : g.lag s (q.motion j) = q.visit.lag j := g.lag_frobs _ s _
  simp only [Function.comp_apply, lag_mul, lag_inv, hm, Pi.sub_apply]
  abel

omit [Evaluators K] [GalCompact K] [Group K] [TopologicalSpace K] in
lemma Twine.drift (ht : g.Twine s b h x y) {t} (hd : g.DriftTo s V h t d) :
    Drift b.reindex 0 x t y d where
  shape := ht.shape.subset
  limit a ha := by
    have he : Tendsto (fun j => y.col a j -
        g.clock.shift (g.lag s (h j)) (x.col a (b.reindex j))) V.f (𝓝 0) := by
      refine b.limits ((ht.weft _ ha).mono fun i hi => hi.congr' ?_)
      filter_upwards [b.back i] with j hj
      rw [← hj]
    refine ((g.clock.continuous_shift.tendsto (d,0)).comp
      (Tendsto.prodMk_nhds hd he)).congr fun j => ?_
    funext k
    simp only [Function.comp_apply, Pi.sub_apply, Pi.zero_apply, neg_zero, ClockData.shift_zero,
      ClockData.shift_apply, ClockData.extend_neg, sub_eq_add_neg, ClockData.extend_add,
      Pi.neg_apply, Pi.add_apply]
    abel

end Config

namespace Excursion

variable {x : Ramp g.clock I} {y : Ramp g.clock J}
    {h : J → s.Packet → TimeGroup K}
    {e : Excursion g K s I} {k : J → s.Packet → ℤ}

variable {b : U.Branch V}

lemma Exposure.twine (he : e.Exposure S b k x y) :
    g.Twine s b (e.pre ∘ b.base) x y where
  shape := he.redo.shape
  weft a ha := by
    filter_upwards [he.redo.cols a ha] with i hi
    have := hi.sub_const ((e.hues x).col a i)
    rw [sub_self] at this
    refine this.congr' ?_
    filter_upwards [b.back i] with j hj
    rw [← hj]
    rfl

lemma Exposure.drift (he : e.Exposure S b k x y)
    {z} (hz : Tendsto e.pre U.f (𝓝 z)) :
    Drift b.reindex 0 x 0 y (g.lag s z) :=
  he.twine.drift (.zero (hz.comp b.reindex.tendsto))

end Excursion
end OAI.NumberTheory.Langlands.ArithmeticShtukas
