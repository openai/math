module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.RegularSections
public import OAI.AlgebraicGeometry.ZilberPink.AG.LocalOps
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveModelAlg
import OAI.AlgebraicGeometry.ZilberPink.AG.EtaleOpen

/-!
# Moving within Zariski opens
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open Spec AG
namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {x : C.T}

variable {P : C.T → Prop}

lemma mem_range (hx : x ∈ range C.u) : ∀ᶠ y in znhds x, y ∈ range C.u :=
  C.openImm.zo_range.mem_znhds hx

lemma inward (h : ∀ᶠ y in znhds x, P y) :
    ∃ t, ∀ᶠ y in znhds t, y ∈ range C.u ∧ P y := by
  obtain ⟨t,ht,e⟩ := ((mem_closure_iff_frequently.mp (C.dense x)).and_eventually
    ((ez h).filter_mono nhds_le_znhds)).exists
  exact ⟨t,(mem_range ht).and e⟩

lemma avoid_in (h : ∀ᶠ y in znhds x, P y) (t) :
    ∃ a, Denom a t ∧ ∀ y, a y ≠ 0 → y ∈ range C.u ∧ P y :=
  let ⟨_,ht⟩ := inward h
  C.projModel.avoid ht t

end SNCModel

namespace GoodChart
variable {T I : Type} [Var T] [Finite I] {X : Set T}
  {z : T → I → ℂ} {b : Finset I} {x : T}

lemma eventually (h : GoodChart X z b x) :
    ∀ᶠ y in znhds x, GoodChart X z b y :=
  (h.coord.eventually.and (ez h.mem)).mono fun _ hy => ⟨hy.1,hy.2⟩

lemma through (h : GoodChart X z b x) :
    ∃ a, GoodChart X z a x ∧ ∀ i ∈ a, z x i = 0 := by
  classical
  let a := b.filter (fun i => z x i = 0)
  have m (i) : i ∈ a ↔ i ∈ b ∧ z x i = 0 := Finset.mem_filter
  have ev : ∀ᶠ y in znhds x, ∀ i ∈ b, i ∉ a → z y i ≠ 0 := by
    simp only [eventually_all]
    exact fun i hi hn => eventually_ne (h.coord.morphAt.apply i)
      fun he => hn ((m i).mpr ⟨hi,he⟩)
  refine ⟨a, ⟨h.coord,?_⟩,fun i hi => ((m i).mp hi).2⟩
  filter_upwards [h.mem,ev] with y hy he
  exact hy.trans ⟨fun hh i hi => hh i ((m i).mp hi).1,
    fun hh i hi => if ha : i ∈ a then hh i ha else he i hi ha⟩

lemma spoke_morph [DecidableEq I] (h : GoodChart X z b x) (i) :
    MorphAt (fun y => spoke b i (z y)) x := by
  unfold spoke
  split_ifs
  · exact h.coord.morphAt.apply i
  · exact .const _

end GoodChart
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
