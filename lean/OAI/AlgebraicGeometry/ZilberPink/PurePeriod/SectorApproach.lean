module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SemialgebraicApproach
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveSNCModel
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Radius
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Sector
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Piece

/-!
# Semialgebraic approach in sectors
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open AG Geo
namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {x : C.T}
variable {Y : Type} [SACoord Y] {k : Y → s.D}
  {u : Ultrafilter Y} {r : Y → ℝ} {U : Set C.T}
variable {I : Type} [Fintype I] {z : C.T → I → ℂ} {b : Finset I}

private lemma sweep_depth {q : Y → C.T} (h : C.projModel.Sweep U q r)
    [NeBot (comap q (𝓝 x))]
    (inter : U ⊆ range C.u) (hz : C.Chart z b x) :
    Soft (comap q (𝓝 x)) r (fun y => depth b (z (q y))) := by
  refine soft_depth.mpr fun i hi => ?_
  have m := hz.coord.morphAt.apply i
  have s := (h.approach (m.eventually.mono fun _ hy _ => hy)).1
  have mi : ∀ᶠ y in znhds x, y ∈ U → MorphAt (fun y => (z y i)⁻¹) y := by
    filter_upwards [m.eventually,hz.mem] with y my ny hy
    exact my.inv (ny.mp (inter hy) i hi)
  have t := (h.approach mi).1
  refine (s.norm.add t.norm).of_le (.of_forall fun y => ?_)
  simp only [Function.comp_apply, norm_inv,Real.norm_eq_abs]
  generalize z (q y) i = a
  have n := norm_nonneg a
  have ni := inv_nonneg.mpr n
  have l := Real.log_le_self ni
  rw [Real.log_inv] at l
  exact abs_le.mpr ⟨by linarith, by linarith [Real.log_le_self n]⟩

private lemma sweep_slitSector (h : C.projModel.Sweep U (C.p ∘ k) r)
    [NeBot (comap (C.p ∘ k) (𝓝 x))] (hz : C.Chart z b x) (σ : I → Bool) :
    ∃ W, SA univ W ∧ ∀ᶠ y in comap (C.p ∘ k) (𝓝 x), W y ↔ z (C.p (k y)) ∈ slitSector b σ := by
  choose v sa eq using fun i => (h.approach ((hz.coord.morphAt.apply i).eventually.mono
    fun _ hy _ => hy)).2
  refine ⟨fun y => (fun i => v i y) ∈ slitSector b σ,?_,?_⟩
  · refine SA.forall_finite (fun i => ?_)
    have a := (SA.const_univ (y := phase (σ i))).mul (sa i)
    exact SA.const_univ.imp ((SA.zero.lt a.re).or (a.im.eq SA.zero).not)
  · filter_upwards [eventually_all.mpr eq] with y hy
    rw [show (fun i => v i y) = z (C.p (k y)) from funext hy]

variable [TopologicalSpace Y] [SASpace univ Y]

-- Compare the lift with the small one on a preconnected piece.
lemma sweep_radius (h : C.projModel.Sweep U (C.p ∘ k) r)
    (inter : U ⊆ range C.u) (ck : Continuous k)
    (lim : Tendsto (C.p ∘ k) u (𝓝 x)) :
    Soft u r (fun y => s.radius (k y)) := by
  let q := C.p ∘ k
  have cq := C.continuous.comp ck
  have : NeBot (comap q (𝓝 x)) := NeBot.mono inferInstance lim.le_comap
  have t : Tendsto q (comap q (𝓝 x)) (𝓝[range C.u] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_comap
      (.of_forall fun _ => C.p_mem _)
  obtain ⟨I,inst,z,b,hz⟩ := C.snc x
  obtain ⟨σ,e⟩ := Ultrafilter.eventually_exists_iff.mp
    ((lim.eventually hz.sncChart.base).mono fun _ hy => exists_slitSector (hy.mp (C.p_mem _)))
  obtain ⟨f,sf,a⟩ := hz.sncChart.sector σ
  obtain ⟨W,sa,w⟩ := sweep_slitSector h hz σ
  obtain ⟨W',sa',e',a'⟩ := h.basis (w.and (t.eventually a))
  obtain ⟨P,c,ep,wp⟩ := piece (sa.and sa')
    ((((w.filter_mono lim.le_comap).and e).mono fun _ hy => hy.1.mpr hy.2).and
      (e'.filter_mono lim.le_comap))
  have p y (hy : y ∈ P) : C.p (f (q y)) = q y ∧ HolAt f (q y) :=
    let ⟨i,j⟩ := wp y hy
    let ⟨m,n,l⟩ := a' y j
    ⟨n,l (m.mp i)⟩
  obtain ⟨y,hy⟩ := ep.exists
  obtain ⟨g,hg,eq⟩ := (C.fiber _ _).mp (p y hy).1
  have cmp : EqOn (fun y => g • f (q y)) k P := by
    refine V.cover.eqOn_of_comp_eqOn c (fun a ha => ?_) ck.continuousOn
      (fun a ha => C.openImm.imm.injective ((C.p_smul hg _).trans (p a ha).1)) hy eq
    exact ((s.continuous_smul g).continuousAt.comp
      ((p a ha).2.continuousAt.comp cq.continuousAt)).continuousWithinAt
  have gr : Soft u r (fun y => s.radius (f (q y))) :=
    (sf.pull t (sweep_depth h inter hz)).mono lim.le_comap
  exact (Soft.radius_smul (Soft.const (s.size g)) gr).congr
    (ep.mono fun _ hy => congrArg _ (cmp hy))

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
