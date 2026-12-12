module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SNCModel
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.PeriodQuotientBasic
public import OAI.AlgebraicGeometry.ZilberPink.AG.AnTopology
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.PolynomialGrowth

/-!
# Interior of compactification
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open AG

variable {s : PureDomain} {V : PeriodQuotient s} (C : SNCModel V)

namespace SNCModel

lemma p_mem (d) : C.p d ∈ range C.u := ⟨_,rfl⟩
lemma range_p : range C.p = range C.u := V.surj.range_comp _

lemma p_smul {g} (hg : g ∈ V.Γ) (d) : C.p (g • d) = C.p d :=
  congrArg C.u (V.p_smul hg d)

lemma fiber (x y) : C.p x = C.p y ↔ ∃ g ∈ V.Γ, g • x = y :=
  C.openImm.imm.injective.eq_iff.trans (V.fiber x y)

lemma dense_p : DenseRange C.p :=
  show Dense (range C.p) from C.range_p.symm ▸ C.dense

lemma u_holIsoAt (x) : HolIsoAt C.u x := by
  let i := Function.invFun C.u
  have hi : Function.LeftInverse i C.u :=
    Function.leftInverse_invFun C.openImm.imm.injective
  have eu : C.u ∘ i =ᶠ[𝓝 (C.u x)] id := by
    filter_upwards [C.openImm.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self x)]
    rintro _ ⟨y,rfl⟩
    exact congrArg C.u (hi y)
  exact ⟨C.openImm.morph.holAt x, i, C.openImm.imm.regAt_comp_iff.mp
    (regAt_id.congr eu.symm), .of_forall hi, eu⟩

lemma holIsoAt (d) : HolIsoAt C.p d := (C.u_holIsoAt _).comp (V.holIsoAt d)

lemma continuous : Continuous C.p :=
  C.openImm.morph.continuous.comp V.continuous

lemma dense_cm : Dense (C.p '' s.cm) :=
  C.dense_p.dense_image C.continuous s.dense_cm

end SNCModel

scoped instance : CompactSpace C.T :=
  C.closedImm.isClosedEmbedding.compactSpace

scoped instance : ConnectedSpace C.T := by
  rw [connectedSpace_iff_univ, ← C.dense_p.closure_range]
  exact (isConnected_range C.continuous).closure

namespace SNCModel

/-- Filter of all lifts of interior points tending to x. -/
def above (x : C.T) : Filter s.D := comap C.p (𝓝 x)

lemma tendsto_above (x) : Tendsto C.p (C.above x) (𝓝 x) := tendsto_comap

lemma tendsto_iff {Y : Type*} {l : Filter Y} {d : Y → s.D} {x : C.T} :
    Tendsto d l (C.above x) ↔ Tendsto (fun y => C.p (d y)) l (𝓝 x) :=
  tendsto_comap_iff

lemma eventually_above {x} {P : s.D → Prop} :
    (∀ᶠ d in C.above x, P d) ↔ ∀ᶠ y in 𝓝 x, ∀ d, C.p d = y → P d :=
  eventually_comap

lemma neBot_above (x) : NeBot (C.above x) :=
  comap_neBot fun _ hu => by
    obtain ⟨y,hy,d,rfl⟩ := mem_closure_iff_nhds.mp (C.dense_p x) _ hu
    exact ⟨d,hy⟩

lemma nhds_le (d) : 𝓝 d ≤ C.above (C.p d) :=
  C.continuous.continuousAt.tendsto.le_comap

lemma self_above {d} {P : s.D → Prop} (h : ∀ᶠ d' in C.above (C.p d), P d') : P d :=
  (h.filter_mono (C.nhds_le _)).self_of_nhds

lemma eventually_eventually {x} {P : s.D → Prop} (h : ∀ᶠ d in C.above x, P d) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ d in C.above y, P d := by
  simp only [C.eventually_above]
  exact (C.eventually_above.mp h).eventually_nhds

lemma smul_above (x) {g} (hg : g ∈ V.Γ) :
    Tendsto (fun d => g • d) (C.above x) (C.above x) :=
  C.tendsto_iff.mpr (by simp only [C.p_smul hg]; exact C.tendsto_above x)

end SNCModel
attribute [scoped instance] SNCModel.neBot_above

variable {C} in
lemma Soft.eventually_above {E : Type*} [Norm E] {B : s.D → ℝ} {f : s.D → E} {x : C.T}
    (h : Soft (C.above x) B f) : ∀ᶠ y in 𝓝 x, Soft (C.above y) B f := by
  obtain ⟨n,h⟩ := h
  exact (C.eventually_eventually h).mono fun _ hy => ⟨n,hy⟩

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
