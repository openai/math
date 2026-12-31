module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Wind

/-!
# Gust: a weave-limit on each row of an ultrafilter
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {s : Stage g.d.N} {S : Finset Nat.Primes}

namespace Config

structure Gust (g : Config F) (s : Stage g.d.N) (U : UFrame I) (V : UFrame J)
    (h : I → J → s.Packet → TimeGroup K) (z : I → s.Packet → TimeGroup K) : Prop where
  stable : ∀ᶠ i in U.f, ∀ᶠ j in V.f, g.Stabilizes s (h i j)
  rows : ∀ᶠ i in U.f, Tendsto (h i) V.f (𝓝 (z i))
  lim : ∃ e, Tendsto z U.f (𝓝 e)

namespace Gust

variable {h : I → J → s.Packet → TimeGroup K} {z : I → s.Packet → TimeGroup K}
    (a : g.Gust s U V h z)
include a

lemma row_weave : ∀ᶠ i in U.f, g.Weave s V (h i) := by
  filter_upwards [a.stable, a.rows] with _ s l
  exact ⟨s, _, l⟩

lemma weave : g.Weave s U z where
  lim := a.lim
  stabilizes := by
    filter_upwards [a.stable, a.rows] with i st l
    obtain ⟨_, u, e⟩ := (st.and (g.stabilizes_eventually s l)).exists
    exact e.mp u

lemma flat : g.Weave s (U.bind (fun _ => V)) (fun x => h x.1 x.2) where
  stabilizes := U.eventually_bind.mpr a.stable
  lim := by
    obtain ⟨e, l⟩ := a.lim
    refine ⟨e, fun s hs => ?_⟩
    change ∀ᶠ x in (U.bind (fun _ => V)).f, h x.1 x.2 ∈ s
    rw [U.eventually_bind]
    filter_upwards [a.rows, l.eventually (eventually_eventually_nhds.mpr hs)] with i r m
    exact r.eventually m

lemma near :
    g.WindNear s (.left U (fun _ => V)) (z ∘ Sigma.fst) (fun x => h x.1 x.2) := by
  refine a.rows.mono fun i l => ?_
  suffices Tendsto (fun j => z i * (h i j)⁻¹) V.f (𝓝 1) from this
  simpa using Tendsto.mul (tendsto_const_nhds (x := z i)) l.inv

end Gust
end Config
end OAI.NumberTheory.Langlands.ArithmeticShtukas
