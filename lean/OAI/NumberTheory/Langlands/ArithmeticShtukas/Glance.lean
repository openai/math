module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Peek
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Radiant.Radiance
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width

/-!
# Glances

Paint continuity along authoritative samples.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I M : Type} {J : M → Type} {U : UFrame I} {X : UFrame M}
    {V : ∀ k, UFrame (J k)} {f : (X.bind V).Reindex U}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

variable {H : Gov g W L} {q : Fuel} {d : District g W I} {e : ∀ k, District g W (J k)}

lemma glimpse {M' : Type*} [TopologicalSpace M'] [RegularSpace M'] {a : I → M'} {x}
    (ha : Tendsto a U.f (𝓝 x)) {b : M → M'}
    (hb : ∀ᶠ k in X.f, Tendsto (a ∘ f.piece k) (V k).f (𝓝 (b k))) :
    Tendsto b X.f (𝓝 x) := by
  intro s hs
  obtain ⟨t, hx, cl, sub⟩ := exists_mem_nhds_isClosed_subset hs
  change ∀ᶠ k in X.f, b k ∈ s
  filter_upwards [hb, (X.eventually_bind.mp (f.tendsto.eventually (ha.eventually hx)))] with k hk hm
  exact sub (cl.mem_of_tendsto hk hm)

namespace Gov

structure Glance (H : Gov g W L) (d : District g W I) (e : ∀ k, District g W (J k))
    (f : (X.bind V).Reindex U) : Prop where
  peek : ∀ᶠ k in X.f, H.Peek d (e k) (V k) (f.piece k)
  ci : X.CI
  bij : Function.Bijective f

namespace Glance

variable (p : H.Glance d e f)
include p

lemma paints {x : Ramp g.clock I} {y : ∀ k, Ramp g.clock (J k)}
    (r : ∀ᶠ k in X.f, readback (f.piece k) x (y k))
    (s : ∀ᶠ k in X.f, x.shape = (y k).shape)
    {c} (hc : Paints U d.r x c)
    {c' : M → Col → g.clock.Color}
    (h : ∀ᶠ k in X.f, Paints (V k) (e k).r (y k) (c' k))
    (z) :
    Tendsto (fun k => StarPower.polar (c' k) x.shape z) X.f
      (𝓝 (StarPower.polar c x.shape z)) := by
  suffices l : Tendsto (fun k (a : x.shape) => c' k a) X.f (𝓝 (fun a => c a)) from
    ((g.clock.continuous_polar continuous_id continuous_const).tendsto _).comp l
  refine tendsto_pi_nhds.mpr fun a => glimpse (f := f) (hc _ a.2) ?_
  filter_upwards [p.peek, r, s, h] with k pk rk sk hk
  refine (hk a (sk ▸ a.2)).congr' ?_
  rw [← rk a a.2]
  exact pk.agrees.mono fun _ h => congrArg (fun w => g.clock.shift (-w) _) h

end Glance
end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
