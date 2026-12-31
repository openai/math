module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Setup
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Valid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalPartition -- internal
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Germs of weak distributions

The germ API for valid representatives (`WAt`) and germ equality (`WEq`:
both valid, same distribution locally). These are local notions by
definition. For instance, to show two representatives give the same
limiting distribution on an open set, it suffices to show equality at
each germ — a partition of unity takes care of the gluing.
We also prove a converse gluing theorem (`exists_glue`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak

set_option autoImplicit false
set_option linter.unusedSectionVars false -- standard finite dimensional setting throughout

open scoped Accelerate FastAdditive
open MeasureTheory
open scoped ContDiff

open Filter Topology

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FDReal E]
  [Axes E ι] [Fintype ι]
  [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]
include ι
variable {D S : Set E} {x : E}

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FDReal V]
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FDReal W]

variable {u v u' v' w : 𝒲 (E → V)} {f g : E → V}

/-! ### Locality -/

theorem WAt.near (h : WAt u x) : ∀ᶠ y in 𝓝 x, WAt u y := by
  obtain ⟨D, hd, hv⟩ := h
  exact (eventually_eventually_nhds.2 hd).mono fun _ hy => ⟨D, hy, hv⟩

theorem WAt.smooth (h : WAt u x) [Tick] : CAt ⊤ u x := by
  obtain ⟨D, hd, hv⟩ := h
  exact hv.smooth x (mem_of_mem_nhds hd)

theorem WAt.congr (h : WAt u x)
    (hv : ∀ᶠ y in 𝓝 x, ∀ [Tick], u y = v y) : WAt v x := by
  obtain ⟨D, hd, hu⟩ := h
  exact ⟨_, inter_mem hd hv.eventually_nhds,
    (hu.mono Set.inter_subset_left).congr fun y hy =>
      hy.2.mono fun _ hz => hz⟩

theorem Valid.wAt (h : Valid D u) (hd : D ∈ 𝓝 x) : WAt u x :=
  ⟨D, hd, h⟩

theorem Valid.wOn (h : Valid D u) (hd : IsOpen D) : WOn u D :=
  fun _ hx => h.wAt (hd.mem_nhds hx)

theorem WOn.mono (h : WOn u D) (hs : S ⊆ D) : WOn u S :=
  fun x hx => h x (hs hx)

theorem WEq.near (h : WEq u v x) : ∀ᶠ y in 𝓝 x, WEq u v y := by
  obtain ⟨D, hd, he⟩ := h.pair_near
  filter_upwards [h.left.near, h.right.near, eventually_eventually_nhds.2 hd] with y l r hy
  exact ⟨l, r, D, hy, he⟩

theorem WAt.refl (h : WAt u x) : WEq u u x :=
  ⟨h, h, _, univ_mem, fun _ _ => rfl⟩

theorem WEq.symm (h : WEq u v x) : WEq v u x := by
  obtain ⟨D, hd, he⟩ := h.pair_near
  exact ⟨h.right, h.left, D, hd, fun _ t => (he t).symm⟩

theorem WEq.trans (h : WEq u v x) (g : WEq v w x) : WEq u w x := by
  obtain ⟨D, hd, he⟩ := h.pair_near
  obtain ⟨S, hs, he'⟩ := g.pair_near
  exact ⟨h.left, g.right, _, inter_mem hd hs, fun _ t =>
    (he (t.mono Set.inter_subset_left)).trans (he' (t.mono Set.inter_subset_right))⟩

theorem WAt.eq (h : WAt u x)
    (hv : ∀ᶠ y in 𝓝 x, ∀ [Tick], u y = v y) : WEq u v x :=
  ⟨h, h.congr hv, _, hv, fun _ => pair_congr (fun hy => hy)⟩

/-- Identify from representative-level equality, locally for all late representatives. -/
theorem wEq_of_late
    (hu : ∀ᶠ y in 𝓝 x, ∀ [Tick], CAt ⊤ u y) (hv : WAt v x)
    (he : ∀ᶠ z in 𝓝 x ×ˢ atTop, seq u z.2 z.1 = seq v z.2 z.1) :
    WEq u v x := by
  obtain ⟨p, hp, q, hq, e⟩ := eventually_prod_iff.mp he
  obtain ⟨D, hd, w⟩ := hv
  let S := {y | y ∈ D ∧ p y ∧ ∀ [Tick], CAt ⊤ u y}
  have hs : S ∈ 𝓝 x := inter_mem hd (hp.and hu)
  have lim {φ} (hφ : Test S φ) : Tendsto (seq (probe u φ)) atTop (𝓝 (pair v φ)) :=
    (w.conv (hφ.mono fun _ hy => hy.1)).congr'
      (hq.mono fun _ hn => probe_congr (fun _ hy => (e hy.2.1 hn).symm) hφ)
  exact ⟨⟨S, hs, fun _ hy => hy.2.2, fun hφ => converges_of_tendsto (lim hφ)⟩,
    ⟨_, hd, w⟩, S, hs, fun _ hφ => wlim_eq (lim hφ)⟩

theorem WEqOn.left (h : WEqOn u v D) : WOn u D :=
  fun x hx => (h x hx).left

theorem WEqOn.right (h : WEqOn u v D) : WOn v D :=
  fun x hx => (h x hx).right

theorem WEqOn.pair_eq (h : WEqOn u v D) {φ} (hφ : Test D φ) : pair u φ = pair v φ := by
  choose U hu he using (fun x : D => (h x x.property).pair_near)
  obtain ⟨s, f, t, rfl⟩ := hφ.partition (U := U) fun x hx => ⟨_, hu ⟨x, hx⟩⟩
  have ts : ∀ i ∈ s, Test D (f i) := fun i _ => (t i).mono Set.inter_subset_left
  rw [h.left.valid.pair_linear.sum ts, h.right.valid.pair_linear.sum ts]
  exact Finset.sum_congr rfl fun i _ => he i ((t i).mono Set.inter_subset_right)

theorem WEqOn.opPair_eq (h : WEqOn u v D) {θ : E → V →L[ℝ] W}
    (hθ : Test D θ) : opPair u θ = opPair v θ :=
  Weak.opPair_eq h.left.valid h.right.valid (fun _ => h.pair_eq) hθ

theorem wEqOn_iff (hd : IsOpen D) :
    WEqOn u v D ↔ Valid D u ∧ Valid D v ∧ ∀ ⦃φ⦄, Test D φ → pair u φ = pair v φ :=
  ⟨fun h => ⟨h.left.valid, h.right.valid, fun _ => h.pair_eq⟩,
    fun ⟨l, r, e⟩ x hx =>
      ⟨l.wOn hd x hx, r.wOn hd x hx, D, hd.mem_nhds hx, e⟩⟩

/-! ### Algebra -/

theorem wAt_fixed (hf : ∀ᶠ y in 𝓝 x, CAt ⊤ f y) : WAt f x :=
  ⟨_, hf, valid_fixed (fun _ hy => hy)⟩

theorem WAt.zero : WAt (fun _ => (0 : V)) x :=
  Valid.zero.wAt univ_mem

theorem WEq.add (h : WEq u u' x) (j : WEq v v' x) :
    WEq (u + v) (u' + v') x := by
  let D := {y | WEq u u' y ∧ WEq v v' y}
  have hd : D ∈ 𝓝 x := h.near.and j.near
  have a : WEqOn u u' D := fun _ hy => hy.1
  have b : WEqOn v v' D := fun _ hy => hy.2
  refine ⟨(a.left.valid.add b.left.valid).wAt hd, (a.right.valid.add b.right.valid).wAt hd,
    D, hd, fun _ t => ?_⟩
  rw [a.left.valid.pair_add b.left.valid t, a.right.valid.pair_add b.right.valid t,
    a.pair_eq t, b.pair_eq t]

theorem WEq.op (h : WEq u u' x) {A : E → V →L[ℝ] W}
    (ha : ∀ᶠ y in 𝓝 x, CAt ⊤ A y) :
    WEq (fun y => A y (u y)) (fun y => A y (u' y)) x := by
  let D := {y | WEq u u' y ∧ CAt ⊤ A y}
  have hd : D ∈ 𝓝 x := h.near.and ha
  have e : WEqOn u u' D := fun _ hy => hy.1
  have a : COn ⊤ A D := fun _ hy => hy.2
  refine ⟨(e.left.valid.op a).wAt hd, (e.right.valid.op a).wAt hd, D, hd, fun _ t => ?_⟩
  rw [e.left.valid.pair_op a t, e.right.valid.pair_op a t]
  exact e.opPair_eq (t.smul_right a)

theorem WEq.clm (h : WEq u u' x) (c : V →L[ℝ] W) :
    WEq (fun y => c (u y)) (fun y => c (u' y)) x :=
  h.op (A := fun _ => c) (Eventually.of_forall fun _ => CAt.const c)

theorem WEq.smul (h : WEq u u' x) {a : E → ℝ}
    (ha : ∀ᶠ y in 𝓝 x, CAt ⊤ a y) :
    WEq (fun y => a y • u y) (fun y => a y • u' y) x :=
  h.op (A := fun y => ContinuousLinearMap.lsmul ℝ ℝ (a y))
    (ha.mono fun _ hy => hy.clm _)

theorem WEq.neg (h : WEq u u' x) :
    WEq (-u) (-u') x :=
  h.clm (-ContinuousLinearMap.id ℝ V)

theorem WEq.sub (h : WEq u u' x) (j : WEq v v' x) :
    WEq (u - v) (u' - v') x := by
  simpa only [sub_eq_add_neg] using h.add j.neg

theorem WEq.pd (h : WEq u u' x) (i : ι) :
    WEq (StableAttractors.pd i u) (StableAttractors.pd i u') x := by
  have e : WEqOn u u' {y | WEq u u' y} := fun _ hy => hy
  refine ⟨(e.left.valid.pd i).wAt h.near, (e.right.valid.pd i).wAt h.near, _, h.near,
    fun _ t => ?_⟩
  rw [e.left.valid.pair_pd i t, e.right.valid.pair_pd i t, e.pair_eq (t.pd i)]

theorem WAt.add (h : WAt u x) (j : WAt v x) :
    WAt (u + v) x :=
  (h.refl.add j.refl).left

theorem WAt.neg (h : WAt u x) :
    WAt (-u) x :=
  h.refl.neg.left

theorem WAt.sub (h : WAt u x) (j : WAt v x) :
    WAt (u - v) x :=
  (h.refl.sub j.refl).left

theorem WAt.clm (h : WAt u x) (c : V →L[ℝ] W) :
    WAt (fun y => c (u y)) x :=
  (h.refl.clm c).left

theorem WAt.smul (h : WAt u x) {a : E → ℝ}
    (ha : ∀ᶠ y in 𝓝 x, CAt ⊤ a y) :
    WAt (fun y => a y • u y) x :=
  (h.refl.smul ha).left

theorem WAt.op (h : WAt u x) {A : E → V →L[ℝ] W}
    (ha : ∀ᶠ y in 𝓝 x, CAt ⊤ A y) :
    WAt (fun y => A y (u y)) x :=
  (h.refl.op ha).left

theorem WAt.pd (h : WAt u x) (i : ι) :
    WAt (StableAttractors.pd i u) x :=
  (h.refl.pd i).left

theorem WEq.pds (h : WEq u v x) (w : List ι) : WEq (pds w u) (pds w v) x := by
  induction w with
  | nil => exact h
  | cons i _ ih => exact ih.pd i

theorem WAt.pds (h : WAt u x) (w : List ι) : WAt (pds w u) x :=
  (h.refl.pds w).left

theorem WEq.sum {α : Type*} {F G : α → 𝒲 (E → V)} {s : Finset α}
    (h : ∀ i ∈ s, WEq (F i) (G i) x) :
    WEq (fun y => ∑ i ∈ s, F i y) (fun y => ∑ i ∈ s, G i y) x := /-impl-/ by
  simp only [← Finset.sum_apply]
  exact sum_induction₂ (fun u v => WEq u v x) WEq.add WAt.zero.refl h

theorem WAt.sum {α : Type*} {F : α → 𝒲 (E → V)} {s : Finset α}
    (h : ∀ i ∈ s, WAt (F i) x) : WAt (fun y => ∑ i ∈ s, F i y) x :=
  (WEq.sum (F := F) (G := F) (s := s) fun i hi => (h i hi).refl).left

theorem wEq_scalar
    (h : ∀ c : V →L[ℝ] ℝ, WEq (fun y => c (u y)) (fun y => c (v y)) x) :
    WEq u v x := by
  let b := Module.finBasis ℝ V
  let p i := Internal.coeff b i
  let c i := (ContinuousLinearMap.id ℝ ℝ).smulRight (b i)
  let F (w : 𝒲 (E → V)) i : 𝒲 (E → V) := fun y => c i (p i (w y))
  have eq (w : 𝒲 (E → V)) :
      (fun [Tick] y => ∑ i, F w i y) = @w :=
    funext fun _ => funext fun y => b.sum_repr _
  rw [← eq u, ← eq v]
  exact WEq.sum (F := F u) (G := F v) fun i _ => (h (p i)).clm _

theorem wAt_scalar
    (h : ∀ c : V →L[ℝ] ℝ, WAt (fun y => c (u y)) x) :
    WAt u x :=
  (wEq_scalar (u := u) (v := u) fun c => (h c).refl).left

/-- Equality in the case of constant representatives is ordinary equality, at germs. -/
theorem WEq.fixed (h : WEq f g x) : f x = g x := by
  have := IsAxesVolume.haar E
  let d := f - g
  let D := {y | WEq d (fun _ => 0) y}
  have e : WEqOn d (fun _ => 0) D := fun _ hy => hy
  have o : IsOpen D := isOpen_iff_mem_nhds.mpr fun y hy => (e y hy).near
  have hx : x ∈ D := by
    change WEq (f - g) 0 x
    simpa only [sub_self] using h.sub h.right.refl
  have c := (@e.left.valid.smooth ⟨0⟩).continuousOn
  apply sub_eq_zero.mp
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ o c continuousOn_const hx
  rw [Filter.EventuallyEq, ae_restrict_iff' o.measurableSet]
  refine o.ae_eq_zero_of_integral_contDiff_smul_eq_zero (c.locallyIntegrableOn o.measurableSet) ?_
  intro φ diff k s
  have eq := e.pair_eq (φ := φ) ⟨diff, k, s⟩
  rwa [pair_fixed, pair_zero] at eq

/-! ### Gluing

Use a partition of unity on the open union, locally finite there;
constructed from countably many bumps, by telescoping.
-/

/-- Compatible local representatives determine representatives on the union. -/
theorem exists_glue {α : Type} {U : α → Set E} {F : α → 𝒲 (E → V)}
    (hU : ∀ i, IsOpen (U i))
    (h : ∀ i j, WEqOn (F i) (F j) (U i ∩ U j)) :
    ∃ w : 𝒲 (E → V), ∀ i, WEqOn w (F i) (U i) := /-impl-/ by
  by_cases he : ¬(⋃ i, U i).Nonempty
  · exact ⟨fun _ => 0, fun i x hx => (he ⟨x, Set.mem_iUnion.mpr ⟨i, hx⟩⟩).elim⟩
  obtain ⟨i, p, t, cover⟩ := loc_partition hU (not_not.mp he)
  let G n j : 𝒲 (E → V) := fun y => p n y • F j y
  refine ⟨fun y => ∑ᶠ n, G n (i n) y, fun j x hx => ?_⟩
  obtain ⟨s, hs⟩ := cover x (Set.mem_iUnion.mpr ⟨j, hx⟩)
  have step n : WEq (G n (i n)) (G n j) x := by
    by_cases hn : x ∈ tsupport (p n)
    · exact (h (i n) j x ⟨(t n).2 hn, hx⟩).smul
        (a := p n) (Eventually.of_forall fun _ => (t n).1.contDiffAt)
    · have z k : WEq (fun _ => 0) (G n k) x :=
        WAt.zero.eq ((notMem_tsupport_iff_eventuallyEq.mp hn).mono fun y hy _ => by
          change p n y = 0 at hy
          simp [G, hy])
      exact (z _).symm.trans (z _)
  have e := WEq.sum (s := s) (F := fun n => G n (i n)) fun n _ => step n
  refine (e.left.eq ?_).symm.trans (e.trans (e.right.eq ?_))
  · refine hs.mono fun y hy _ => (finsum_eq_sum_of_support_subset _ ?_).symm
    intro n hn
    by_contra hns
    exact hn (by simp [G, hy.2 n hns])
  · exact hs.mono fun y hy _ => by simp [G, ← Finset.sum_smul, hy.1]

end

/-! ### Complex scalars -/

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FDReal V]
variable {u v : 𝒲 (E → V)}

theorem WEqOn.cPair_eq (h : WEqOn u v D) {φ : E → ℂ} (hφ : Test D φ) :
    cPair u φ = cPair v φ :=
  (h.opPair_eq (hφ.clm (ContinuousLinearMap.lsmul (E := V) ℝ ℂ)) :)

theorem WEq.csmul (h : WEq u v x) {a : E → ℂ}
    (ha : ∀ᶠ y in 𝓝 x, CAt ⊤ a y) :
    WEq (fun y => a y • u y) (fun y => a y • v y) x :=
  h.op (A := fun y => ContinuousLinearMap.lsmul ℝ ℂ (a y))
    (ha.mono fun _ hy => hy.clm _)

theorem WAt.csmul (h : WAt u x) {a : E → ℂ}
    (ha : ∀ᶠ y in 𝓝 x, CAt ⊤ a y) : WAt (fun y => a y • u y) x :=
  (h.refl.csmul ha).left

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak
