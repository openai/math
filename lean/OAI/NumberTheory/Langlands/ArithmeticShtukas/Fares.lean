module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carriage
import OAI.NumberTheory.Langlands.NormOneIdeleClassCompactness

/-!
# Excursions admit lifts
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

variable {s : Stage g.d.N} {S : Finset Nat.Primes}
  {r : TimeGroup K → Idele g.E → Prop}

omit [Evaluators K] in
lemma Config.RoundTrip.get_lim (hr : g.RoundTrip r)
    {x : I → TimeGroup K} {x₀}
    (hx : Tendsto x U.f (𝓝 x₀)) (hk : ∀ᶠ i in U.f, g.frob (x i) = 1) :
    ∃ t : I → Idele g.E, (∃ y, Tendsto t U.f (𝓝 y)) ∧ ∀ᶠ i in U.f, r (x i) (t i) := by
  obtain ⟨t,ht⟩ := U.eventually_exists.mp (hk.mono fun _ => hr.get)
  let f := IdeleClass.mk g.E
  let c := f ∘ t
  have hc : Tendsto (IdeleClass.time _ ∘ c) U.f (𝓝 x₀.1⁻¹) :=
    (continuous_fst.continuousAt.tendsto.comp hx).inv.congr' <| ht.mono fun i h => by
      change (x i).1⁻¹ = IdeleClass.time _ (IdeleClass.mk _ (t i))
      rw [IdeleClass.time_mk, hr.time h, inv_inv]
  obtain ⟨C,hC,hC₀⟩ := exists_compact_mem_nhds x₀.1⁻¹
  obtain ⟨c₀, _, hc₀⟩ := ((IdeleClass.isProperMap_time g.E).isCompact_preimage hC)
    |>.ultrafilter_le_nhds' (U.ultra.map c) (hc hC₀)
  change Tendsto c U.f (𝓝 c₀) at hc₀
  have hf := IdeleClass.isOpenQuotientMap_mk g.E
  obtain ⟨b,rfl⟩ := hf.surjective c₀
  obtain ⟨D,hD,hb⟩ := exists_compact_mem_nhds b
  have : ∀ᶠ i in U.f, ∃ z ∈ D, f z = c i :=
    hc₀ (hf.isOpenMap.image_mem_nhds hb)
  obtain ⟨z,hz⟩ := U.eventually_exists.mp this
  obtain ⟨y,_,hy⟩ := hD.ultrafilter_le_nhds' (U.ultra.map z)
    (hz.mono fun _ h => h.1)
  exact ⟨z,⟨y,hy⟩,(ht.and hz).mono fun _ h => hr.rep h.1 h.2.2.symm⟩

lemma Excursion.OK.exists_lift {e : Excursion g K s I}
    (h : e.OK S U) (hr : g.RoundTrip r) : ∃ x, e.Lift U r x := by
  obtain ⟨y,hy⟩ := h.lim
  have hcurr : Tendsto e.curr U.f (𝓝 (y * e.d.frobs e.n)) :=
    hy.mul tendsto_const_nhds
  choose t ht hk using fun a => hr.get_lim (tendsto_pi_nhds.mp hcurr a)
    (h.kernel.mono fun _ h => h a)
  choose z hz using ht
  exact ⟨fun i a => t a i, ⟨z,tendsto_pi_nhds.mpr hz⟩, eventually_all.mpr hk⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas
