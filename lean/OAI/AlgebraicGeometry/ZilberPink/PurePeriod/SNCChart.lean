module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SNCModelBasic
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Depth

/-!
# Analytic SNC charts
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG

lemma finer_zar {X : Type} [Var X] (x : X) : 𝓝 x ≤ znhds x :=
  tendsto_id'.mp (@Continuous.tendsto X X _ (zar X) id continuous_to_zar x)

namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {I : Type} [Fintype I]
    {z : C.T → I → ℂ} {b : Finset I} {x : C.T}

/-- Analytic SNC chart. -/
structure SNCChart (C : SNCModel V) (z : C.T → I → ℂ) (b : Finset I) (x : C.T) : Prop where
  iso : HolIsoAt z x
  base : ∀ᶠ y in 𝓝 x, y ∈ range C.u ↔ z y ∈ away b

lemma _root_.OAI.AlgebraicGeometry.ZilberPink.PurePeriod.GoodChart.sncChart (h : C.Chart z b x) : C.SNCChart z b x :=
  ⟨h.coord.holIsoAt, h.mem.filter_mono (finer_zar x)⟩

lemma exists_sncChart (C : SNCModel V) (x : C.T) :
    ∃ (I : Type) (_ : Fintype I), ∃ z, ∃ (b : Finset I), C.SNCChart z b x := by
  obtain ⟨I,inst,z,b,h⟩ := C.snc x
  exact ⟨I,inst,z,b,h.sncChart⟩

namespace SNCChart
variable (h : C.SNCChart z b x)
include h

omit [Fintype I] in
lemma eventually : ∀ᶠ y in 𝓝 x, C.SNCChart z b y :=
  (h.iso.eventually.and h.base.eventually_nhds).mono fun _ hy => ⟨hy.1,hy.2⟩

omit [Fintype I] in
lemma away_above : ∀ᶠ d in C.above x, z (C.p d) ∈ away b :=
  ((C.tendsto_above x).eventually h.base).mono fun d hd => hd.mp (C.p_mem d)

lemma through :
    ∃ a : Finset I, C.SNCChart z a x ∧ ∀ i, i ∈ a ↔ i ∈ b ∧ z x i = 0 := by
  classical
  let a := b.filter (fun i => z x i = 0)
  have m (i) : i ∈ a ↔ i ∈ b ∧ z x i = 0 := Finset.mem_filter
  have h' : ∀ᶠ y in 𝓝 x, ∀ i ∈ b, i ∉ a → z y i ≠ 0 := by
    simp only [eventually_all]
    exact fun i hi hn => (h.iso.holAt.apply i).continuousAt.eventually_ne
      fun he => hn ((m i).mpr ⟨hi,he⟩)
  refine ⟨a, ⟨h.iso,?_⟩,m⟩
  filter_upwards [h.base,h'] with y hy he
  exact hy.trans ⟨fun hh i hi => hh i ((m i).mp hi).1,
    fun hh i hi => if ha : i ∈ a then hh i ha else he i hi ha⟩

end SNCChart
end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
