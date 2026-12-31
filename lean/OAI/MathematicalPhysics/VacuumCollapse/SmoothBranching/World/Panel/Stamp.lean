module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldPanelFoldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Facts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Shallow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Closed.RepairWeakPassage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchIFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESobolevBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceBasic

/-!
# Vacuum data and convergence at the fold

This file constructs the high-regularity *data* on the rounded
fold, and proves their convergence to station data. Cf. Am1.1,
Am1.3 and Za5.1. Along a sequence of late launches we have two
chambers; for E, in the closed-horizon case we use the whole-face
repair (Al2). We start with wave-data control at the top of E:
data agreement with the spacetime solution in a margin behind
the horizon, and convergence and constraints even through a
fixed margin. We switch, in a chamber overlap, to a rounding of
the fold corner; on the leg we continue with the launch data
themselves. The widths of convergence suffice for arguing from
the station. Spacetime margins needn't be uniform: we take a
radial trim (which may be further narrowed by the optics
construction).

For ADk we also need stability in a row, through the fixed margin.
Here we do not use a single parametrized prescription but prepare
for a lower-semicontinuity argument with the repair output.
Accordingly, we also give a continuity lemma at a chosen core as
one perturbs the chamber I and wave data.

* Local agreement and vacuum property of `foldData` for panels with
  a given pair of chambers and terminal data (`Fills`).
* Station and row convergence principle (`tends_fold`). In particular
  we give a version for the whole-face repair output, with terminal
  data extracted from wave data (`Echo.tends`).
* Guarantees `Stamp`, `Stamps` for actual launches in this case.
* `makeFoldsOK`, `evidenceC`, `evidenceA` for the main sequence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Panel

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith
open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff

open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

section

variable {gi ge : Metric} {d t : Data} {s : Trim} {Λ : ℝ} {k : ℕ∞ω}
variable {x z : V 3}

/-! ## Local data -/

/-- Vacuum and regularity through a point. -/
def Ready (Λ : ℝ) (k : ℕ∞ω) (d : Data) (z : V 3) : Prop :=
  ∀ᶠ x in 𝓝 z, ContDiffAt ℝ k d x ∧ d.VacAtΛ Λ x

theorem Ready.of_le {r : ℕ∞ω} (h : Ready Λ k d z) (le : r ≤ k) : Ready Λ r d z :=
  h.mono fun _ p => ⟨p.1.of_le le, p.2⟩

theorem Ready.congr [SecondAPI] (h : Ready Λ k d z) (he : t =ᶠ[𝓝 z] d) : Ready Λ k t z := by
  filter_upwards [h, he.eventuallyEq_nhds] with x hx e
  exact ⟨hx.1.congr_of_eventuallyEq e, hx.2.congr e⟩

theorem le_infty_succ (hk : k ≤ ∞) : k + 1 ≤ ∞ :=
  (add_le_add_left hk 1).trans (by decide)

theorem Ready.invert [CurvatureAPI] (h : Ready Λ k d (invert z)) (hk : k ∈ Icc 2 ∞)
    (hz : radClock z ∈ Ioo (-75) 75) : Ready Λ k (d.pullback invert) z := by
  filter_upwards [contDiff_invert.continuous.continuousAt.eventually h.eventually_nhds,
    continuous_radClock.continuousAt (isOpen_Ioo.mem_nhds hz)] with y hy hz
  obtain ⟨hcd, hv⟩ := hy.self_of_nhds
  refine ⟨Data.contDiffAt_pullback hcd
    (contDiff_invert.contDiffAt.of_le (le_infty_succ hk.2)),
    hv.pullback (hcd.of_le hk.1) (hy.mono fun _ p => p.2.toValidAt)
      (contDiff_invert.contDiffAt.of_le (by decide)) ?_⟩
  rw [jacmat_eq_jac]
  exact det_invert hz

theorem germ_leg (hz : 1 / 4 < radClock z) : foldData d gi t =ᶠ[𝓝 z] d := by
  filter_upwards [continuous_radClock.continuousAt (lt_mem_nhds hz)] with y hy using
    foldData_leg hy

theorem germ_top (hz : radClock z < -(1 / 4)) :
    foldData d gi t =ᶠ[𝓝 z] t.pullback invert := by
  filter_upwards [continuous_radClock.continuousAt (gt_mem_nhds hz)] with y hy using
    foldData_top hy

/-! ## Switching hypersurface data -/

theorem pull_here {u : V 3 → V 3} (e : d (u z) = t (u z)) :
    d.pullback u z = t.pullback u z := by
  simp only [Data.pullback, Coord.pullback, Data.h, Data.k, e]

theorem induced_congr [SurfaceAPI] {N : Mfd 4} {g g' : Lor N} {F F' : V 3 → N}
    (he : g.cone =ᶠ[𝓝 (F z)] g'.cone) (hf : F =ᶠ[𝓝 z] F') :
    g.induced F z = g'.induced F' z :=
  congr(($(Lor.first_congr he hf), $(Lor.dataK_congr he hf)))

theorem induced_pre [SurfaceAPI] {N : Mfd 4} {g : Lor N} {F : V 3 → N}
    {u : V 3 → V 3} {W : Set N}
    (hg : g.Regular 1 W)
    (hF : CdAt (flat 3) N 2 F (u z)) (hu : CdAt (flat 3) (flat 3) 2 u z)
    (hz : F (u z) ∈ W) (hp : (g.first (flat 3) F (u z)).PosDef)
    (hd : (jac (flat 3) (flat 3) u z).det ≠ 0) :
    g.induced (F ∘ u) z = (g.induced F).pullback u z := by
  simp only [Lor.induced, Data.pullback, Data.h, Data.k, Coord.pullback, jacmat_eq_jac,
    Prod.mk.injEq]
  have e₁ := g.first_precomp (hF.of_le (by decide)) (hu.of_le (by decide))
  have e₂ := Lor.dataK_precomp hg hF hu hz hp hd
  exact ⟨e₁, e₂⟩

theorem induced_across [SurfaceAPI] {N N' : Mfd 4} {g : Lor N} {g' : Lor N'}
    {U : Set N} {W : Set N'} {φ : N → N'} {F : V 3 → N} {F' : V 3 → N'}
    (i : g.LocalIso g' 1 U W φ) (hg : g'.Regular 1 W)
    (hf : CdAt (flat 3) N 2 F z) (hz : F z ∈ U) (ee : φ ∘ F =ᶠ[𝓝 z] F')
    {b} (hd : g'.induced F' z = b) (hp : b.1.PosDef) :
    g.induced F z = b := by
  have hq := (induced_congr (.refl ..) ee).trans hd
  have h₁ := i.first_comp (hf.of_le (by decide)) hz
  have hp₁ : (g.first (flat 3) F z).PosDef := by
    rw [← h₁]
    rw [← hq] at hp
    exact hp
  have h₂ := i.dataK_comp hg hf hz hp₁
  exact Eq.trans congr(($(h₁.symm), $(h₂.symm))) hq

theorem cd_cut (a : ℝ) : Cd (flat 3) (flat 4) ∞ (tx a) :=
  (cd_iff_contDiff (flat 3) (flat 4)).mpr (contDiff_const.tx contDiff_id)

/-- At the top, evaluate marked data by switching chambers. -/
theorem induced_mark_top [SecondAPI] [SurfaceAPI]
    (hz : -75 < radClock z) (hu : radClock z < -(1 / 20))
    {U : Set (V 4)} (hg : (Lor.ofSlice ge).Regular 1 U)
    (hx : tx 0 (invert z) ∈ U) (hs : Sliced (ge (tx 0 (invert z))))
    (ht : Coord.sliceData ge 0 (invert z) = t (invert z)) :
    (switched (Lor.ofSlice ge)).induced mark z = t.pullback invert z := by
  have hd := det_invert ⟨hz, by rarith [hu]⟩
  have hi := ((isoEmb_switch_symm (Lor.ofSlice ge)).toLocalIso.of_le
    (by decide : 1 ≤ (∞ : ℕ∞ω))).mono
      (hg.isOpen.preimage continuous_switch) (subset_univ _) (mapsTo_preimage switch U)
  have ee : switch ∘ mark =ᶠ[𝓝 z] tx 0 ∘ invert := by
    filter_upwards [eventually_mark_top hz hu] with y hy
    rw [Function.comp_apply, hy, switch_switch]
    rfl
  have hy : switch (mark z) ∈ U := (show switch (mark z) = _ from ee.eq_of_nhds) ▸ hx
  refine Eq.trans ?_ (pull_here ht)
  refine induced_across hi hg ((cd_mark _).of_le (by decide)) hy ee ?_ ?_
  · have he := Coord.sliceData_eq_induced hs
    have hp : ((Lor.ofSlice ge).induced (tx 0) (invert z)).1.PosDef := by
      rw [← he]
      exact hs.sliceMetric_posDef
    exact (induced_pre hg ((cd_cut 0 _).of_le (by decide)) ((cd_invert _).of_le (by decide))
        hx hp hd).trans (pull_here he.symm)
  · simp only [Data.pullback, Coord.pullback, jacmat_eq_jac]
    exact hs.sliceMetric_posDef.pull_of_det_ne hd

theorem germ_induced [SurfaceAPI] {N : Mfd 4} {g g' : Lor N} {F F' : V 3 → N}
    (he : g.cone =ᶠ[𝓝 (F z)] g'.cone) (hf : F =ᶠ[𝓝 z] F') (hc : ContinuousAt F z) :
    g.induced F =ᶠ[𝓝 z] g'.induced F' := by
  filter_upwards [hc.eventually he.eventuallyEq_nhds, hf.eventuallyEq_nhds] with x hx hx'
  exact induced_congr hx hx'

theorem fabric_bent [SurfaceAPI] (hr : radius (mark z) ≤ 1 / 2) :
    (fabric gi ge).induced mark =ᶠ[𝓝 z] bentData gi :=
  germ_induced (fabric_i hr) (.refl ..) contDiff_mark.continuous.continuousAt

theorem Fills.bent_leg [SurfaceAPI] [SecondAPI]
    (h : Fills Λ k gi ge s d t)
    (hl : 1 / 20 < radClock z) (hu : radClock z ≤ 1) :
    bentData gi z = d z := by
  have hs : Sliced (gi (tx 0 z)) := h.sliced _ (by rw [tau, tx_zero]) (by simpa [radius])
  rw [← h.bottom _ hu, Coord.sliceData_eq_induced hs]
  exact induced_congr (.refl ..) (eventually_mark_leg hl)

namespace Fills

variable [SurfaceAPI] [SecondAPI] [Lor.PathTheory]
variable (h : Fills Λ k gi ge s d t)
include h

theorem fabric_top (hk : 1 ≤ k)
    (hz : -75 < radClock z) (hu : radClock z < -(1 / 20))
    (hx : tx 0 (invert z) ∈ s.ann) :
    (fabric gi ge).induced mark =ᶠ[𝓝 z] t.pullback invert := by
  have hl : 0 < radClock (invert z) := by
    rw [radClock_invert ⟨hz.le, by rarith [hu]⟩]; rarith [hu]
  have hm : switch (mark z) ∈ s.ann := by rwa [mark_top hz.le hu.le, switch_switch]
  refine (germ_induced (h.wear.agree_e hm) (.refl ..)
    contDiff_mark.continuous.continuousAt).trans ?_
  have he := h.region _ hx
  obtain ⟨U, hz', hg⟩ := regular_near (he.mono fun _ p => ⟨p.1, p.2.1⟩)
  have hc := contDiff_invert.continuous.continuousAt (x := z)
  have hc' : ContinuousAt (fun z => tx 0 (invert z)) z := continuousAt_const.tx hc
  filter_upwards [continuous_radClock.continuousAt (Ioo_mem_nhds hz hu),
    hc' (hg.isOpen.mem_nhds hz'), hc'.eventually he,
    hc.eventually (h.top_through _ hx hl)] with y hy hy' hs he
  exact induced_mark_top hy.1 hy.2 (hg.of_le hk) hy' hs.2.1 he

theorem bent_top (hk : 1 ≤ k)
    (hl : -(1 / 2) ≤ radClock z) (hu : radClock z < -(1 / 20)) :
    bentData gi z = t.pullback invert z := by
  have hz : -75 < radClock z := by rarith [hl]
  have hr : radius (mark z) ≤ 1 / 2 :=
    radius_mark_le hz.le (by rarith) hl (by rarith [hu])
  have hx : tx 0 (invert z) ∈ s.ann := by
    refine h.trim.extent.small (by rw [tx_zero]) ?_
    rw [sp_tx, radClock_invert ⟨hz.le, by rarith [hu]⟩]
    exact ⟨by rarith [hu], by rarith [hl]⟩
  exact ((fabric_bent hr).symm.trans (h.fabric_top hk hz hu hx)).eq_of_nhds

/-- No formula break in the transition belt. -/
theorem belt (hk : 1 ≤ k) (hz : radClock z ∈ Icc (-(1 / 2)) (1 / 2)) :
    foldData d gi t z = bentData gi z := by
  rcases lt_or_ge (radClock z) (-(1 / 4)) with hl | hl
  · exact (foldData_top hl).trans (h.bent_top hk hz.1 (by rarith [hl])).symm
  rcases lt_or_ge (1 / 4) (radClock z) with hu | hu
  · exact (foldData_leg hu).trans (h.bent_leg (by rarith [hu]) (by rarith [hz.2])).symm
  exact foldData_bent ⟨hl, hu⟩

theorem germ_bent (hk : 1 ≤ k) (hz : radClock z ∈ Ioo (-(1 / 2)) (1 / 2)) :
    foldData d gi t =ᶠ[𝓝 z] bentData gi := by
  filter_upwards [continuous_radClock.continuousAt (isOpen_Ioo.mem_nhds hz)] with y hy
  exact h.belt hk (Ioo_subset_Icc_self hy)

omit [Lor.PathTheory] in
theorem bent_ready (hz : radClock z ∈ Ioo (-1) 1) : Ready Λ ∞ (bentData gi) z := by
  filter_upwards [continuous_radClock.continuousAt (isOpen_Ioo.mem_nhds hz)] with y hy
  obtain ⟨ht, hr⟩ := mark_bounds (Ioo_subset_Icc_self hy)
  have hp := h.spacelike (Ioo_subset_Icc_self hy)
  obtain ⟨U, hx, hg⟩ := regular_near (h.smooth _ ht hr.2)
  have hs := Lor.Regular.contDiffAt_induced (k := ∞)
    (hg.of_le (by decide)) ((cd_mark _).of_le (by decide)) hx hp
  refine ⟨hs, Lor.Regular.vacAtΛ_induced (hg.of_le (by decide))
    ((cd_mark _).of_le (by decide)) hx hp ?_⟩
  rw [Mfd.ricci_flat]
  exact (h.ric _ ht hr.2).self_of_nhds

/-- Given ready terminal and leg data where needed, one has ready
fold data. The point itself need **not** lie in the trim. -/
theorem ready [CurvatureAPI] (hk : k ∈ Icc 2 ∞)
    (hz : -75 < radClock z) (hd : Ready Λ k d z)
    (ht : radClock z < 0 → Ready Λ k t (invert z)) :
    Ready Λ k (foldData d gi t) z := by
  rcases lt_or_ge (1 / 4) (radClock z) with hu | hu
  · exact hd.congr (germ_leg hu)
  rcases lt_or_ge (radClock z) (-(1 / 4)) with hl | hl
  · exact ((ht (by rarith [hl])).invert hk ⟨hz, by rarith [hu]⟩).congr (germ_top hl)
  exact ((h.bent_ready ⟨by rarith [hl], by rarith [hu]⟩).of_le hk.2).congr
    (h.germ_bent ((by decide : (1 : ℕ∞ω) ≤ 2).trans hk.1) ⟨by rarith [hl], by rarith [hu]⟩)

end Fills

/-! ## Convergence -/

theorem small_clock (hz : radClock z ≤ 1) : rad z < 0.1302 := by
  refine ((radClock_le_iff (by rarith)).mp hz).trans_lt ?_
  have h := Real.add_one_le_exp (-(1 / 100))
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h
  unfold radiusAt rim
  linarith only [h]

variable {ι : Type*} {l : Filter ι} {D T : ι → Data} {G : ι → Metric}

theorem tends_bent [SurfaceAPI] (hk : k ≤ ∞)
    (hi : Round gi) (hG : ∀ᶠ i in l, Warm (G i))
    (hz : radClock z ∈ Ioo (-1) 1)
    (hs : ∀ᶠ y in 𝓝 (mark z), (gi y).IsSymm)
    (ht : TendsCAt (k + 1) l G gi (mark z)) :
    TendsCAt k l (fun i => bentData (G i)) (bentData gi) z := by
  -- When working in a row, we need no uniform margin of symmetry:
  -- symmetrize away from the surface.
  let J i q := symmMat (G i q)
  have hJ : TendsCAt (k + 1) l J gi (mark z) :=
    (ht.post symmMat.contDiff.contDiffAt).congr (.of_forall fun _ => rfl)
      (hs.mono fun _ => symmMat_of_isSymm)
  obtain ⟨ht₀, hr₀⟩ := mark_bounds (Ioo_subset_Icc_self hz)
  have hb : TendsCAt k l (fun i => bentData (J i)) (bentData gi) z :=
    hJ.induced_ofSlice
      (contDiff_mark.contDiffAt.of_le (le_infty_succ (le_infty_succ hk))).tendsCAt
      (hi.sliced _ ht₀ hr₀.2) hs
      (.of_forall fun _ => isSymm_symmMat _) (hi.spacelike (Ioo_subset_Icc_self hz))
  refine hb.congr ?_ (.refl ..)
  filter_upwards [tendsto_fst.eventually hG,
    tendsto_snd (continuous_radClock.continuousAt (isOpen_Ioo.mem_nhds hz))] with ⟨i, y⟩ hi hy
  obtain ⟨ht', hr⟩ := mark_bounds (Ioo_subset_Icc_self hy)
  exact induced_congr ((hi.smooth _ ht' hr.2).mono fun _ h =>
    congrArg Cone.ofSlice (symmMat_of_isSymm h.2.isSymm)) (.refl ..)

/-- Fold convergence at labels where we have convergence of the leg input.
For the limiting pair we require only the chamber I rounding signs, not an
actual matching hypothesis; belt agreement will follow by limits. -/
theorem tends_fold [SurfaceAPI] [SecondAPI] [Lor.PathTheory] [l.NeBot]
    (hk : k ≤ ∞)
    (hi : Round gi) (hs : ∀ q, 0 ≤ tau q → radius q ≤ 1 →
      ∀ᶠ y in 𝓝 q, (gi y).IsSymm)
    (hf : ∀ᶠ i in l, ∃ Λ k' ge s, 1 ≤ k' ∧ Fills Λ k' (G i) ge s (D i) (T i))
    (hG : ∀ q, 0 ≤ tau q → radius q ≤ 1 → TendsCAt (k + 1) l G gi q)
    (hD : ∀ x : V 3, radClock x ≤ 1 → TendsCAt k l D d x)
    (hT : ∀ x, TendsCAt k l T t x) (hd : TendsCAt k l D d z) :
    TendsCAt k l (fun i => foldData (D i) (G i) (T i)) (foldData d gi t) z := by
  rcases lt_or_ge (1 / 4) (radClock z) with hu | hu
  · refine hd.congr ?_ (germ_leg hu).symm
    filter_upwards [tendsto_snd (continuous_radClock.continuousAt (lt_mem_nhds hu))]
      with _ h using (foldData_leg h).symm
  have htop (x) : TendsCAt k l (fun i => (T i).pullback invert) (t.pullback invert) x :=
    (hT _).data_pullback (contDiff_invert.contDiffAt.of_le (le_infty_succ hk)).tendsCAt
  rcases lt_or_ge (radClock z) (-(1 / 4)) with hl | hl
  · refine (htop z).congr ?_ (germ_top hl).symm
    filter_upwards [tendsto_snd (continuous_radClock.continuousAt (gt_mem_nhds hl))]
      with _ h using (foldData_top h).symm
  let belt := Icc (-(1 / 2 : ℝ)) (1 / 2)
  have hn : ∀ᶠ x in 𝓝 z, radClock x ∈ belt :=
    continuous_radClock.continuousAt (Icc_mem_nhds (by rarith [hl]) (by rarith [hu]))
  have hb (x) (hx : radClock x ∈ belt) :
      TendsCAt k l (fun i => bentData (G i)) (bentData gi) x := by
    have hx' : radClock x ∈ Ioo (-1) 1 := ⟨by rarith [hx.1], by rarith [hx.2]⟩
    obtain ⟨ht, hr⟩ := mark_bounds (Ioo_subset_Icc_self hx')
    refine tends_bent hk hi ?_ hx' (hs _ ht hr.2) (hG _ ht hr.2)
    exact hf.mono fun _ ⟨_, _, _, _, _, e⟩ => e.toWarm
  have he : ∀ᶠ i in l, ∀ x : V 3, radClock x ∈ belt →
      bentData (G i) x = foldData (D i) (G i) (T i) x :=
    hf.mono fun _ ⟨_, _, _, _, hk, e⟩ _ hx => (e.belt hk hx).symm
  refine (hb _ hn.self_of_nhds).congr ?_ ?_
  · filter_upwards [tendsto_fst.eventually he, tendsto_snd.eventually hn] with _ h hx using h _ hx
  filter_upwards [hn] with x hx
  -- Agreement in the limit by pointwise convergence.
  have hpoint : Tendsto (fun i => foldData (D i) (G i) (T i) x) l (𝓝 (foldData d gi t x)) := by
    rcases lt_or_ge (radClock x) (-(1 / 4)) with hx' | hx'
    · simp_rw [foldData_top hx']
      exact (htop x).tendsto_apply tendsto_const_nhds
    rcases lt_or_ge (1 / 4) (radClock x) with h | h
    · simp_rw [foldData_leg h]
      exact (hD x (by rarith [hx.2])).tendsto_apply tendsto_const_nhds
    simp_rw [foldData_bent ⟨hx', h⟩]
    exact (hb x hx).tendsto_apply tendsto_const_nhds
  exact tendsto_nhds_unique_of_eventuallyEq ((hb x hx).tendsto_apply tendsto_const_nhds)
    hpoint (he.mono fun _ h => h x hx)

/-! ## Terminal data -/

/-- Extract terminal data from the wave pair. -/
def terminal (y : Repair.Data) : Data :=
  fun x => (PDE.Ein.dataH y.1 x, PDE.Ein.dataK y.1 y.2 x)

theorem finite_order (m : ℕ) : (m : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

variable {m n : ℕ} {R : ℝ} {y : Repair.Data} {Y : ι → Repair.Data}

private theorem ball_tends {u : V 3 → Mat 4 4} {U : ι → V 3 → Mat 4 4}
    (hle : m + 2 ≤ n)
    (hu : PDE.HBall n u R)
    (hs : PDE.Shrinks (PDE.HBall n) l (fun i => U i - u)) :
    TendsCAt m l U u x :=
  TendsCOn.of_sub_limit (hs.hBall_tendsCOn hle)
    (fun _ _ => (hu.contDiff hle).contDiffAt) _ (mem_univ x)

theorem terminal_tends [PDE.Ein.CauchyAPI]
    (hle : m + 3 ≤ n) (hy : Repair.DataBall n y R) (ht : Repair.DataTemporal y)
    (h : ∀ ε > 0, ∀ᶠ i in l, Repair.DataBall n (Y i - y) ε) :
    TendsCAt m l (fun i => terminal (Y i)) (terminal y) x := by
  have h₁ : TendsCAt ((m + 1 : ℕ) : ℕ∞ω) l (fun i => (Y i).1) y.1 x :=
    ball_tends (by omega) hy.1 (fun ε he => (h ε he).mono fun _ p => p.1)
  have h₂ : TendsCAt m l (fun i => (Y i).2) y.2 x :=
    ball_tends (by omega) hy.2 (fun ε he => (h ε he).mono fun _ p => p.2)
  rw [Nat.cast_add, Nat.cast_one] at h₁
  have hg : TendsCAt m l (fun i => grad (Y i).1) (grad y.1) x :=
    .pi fun _ => (h₁.fderiv_right le_rfl).clm_apply tendsCAt_fixed
  have hu := h₁.of_le le_self_add
  have hv := hu.post contDiffAt_id.sliceMetric
  have hk := (hu.prodMk (hg.prodMk h₂)).post
    ((PDE.Ein.CauchyAPI.contDiffAt_kJet (ht x)).of_le (finite_order _))
  exact hv.prodMk hk

theorem terminal_cd [PDE.Ein.CauchyAPI]
    (hle : m + 3 ≤ n) (hy : Repair.DataBall n y R) (ht : Repair.DataTemporal y) :
    ContDiff ℝ m (terminal y) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  refine (terminal_tends (l := (⊥ : Filter ℕ)) (Y := fun _ => y)
    hle hy ht (fun _ _ => eventually_bot)).contDiffAt

theorem terminal_vac [PDE.Ein.CauchyAPI] {S : V 3 → PDE.Ein.Settings}
    (ht : Repair.DataTemporal y) (hs : Repair.DataSymm y)
    (hc : PDE.Ein.ConstrainedAtΛ Λ S y.1 y.2 x) :
    (terminal y).VacAtΛ Λ x :=
  ⟨⟨(ht x).sliceMetric_posDef, PDE.Ein.CauchyAPI.isSymm_dataK _ (hs x).2⟩, hc.2.1, hc.2.2⟩

theorem terminal_congr [PDE.Ein.CauchyAPI] {y' : Repair.Data}
    (he : ∀ᶠ z in 𝓝 x, y.1 z = y'.1 z ∧ y.2 z = y'.2 z) :
    terminal y x = terminal y' x := by
  simp only [terminal, PDE.Ein.dataH]
  have q := PDE.Ein.CauchyAPI.dataK_congr (he.mono fun _ p => p.1) he.self_of_nhds.2
  rw [he.self_of_nhds.1, q]

theorem terminal_trace [PDE.Ein.CauchyAPI] {a : ℝ}
    (hg : Coord.IsMetricAt 1 gi (tx a x)) :
    terminal (Repair.traceData gi a) x = Coord.sliceData gi a x := by
  simp only [terminal, Repair.traceData, Coord.sliceData]
  rw [PDE.Ein.CauchyAPI.dataK_slice hg]
  rfl

/-! ## Actual launches with repair -/

/-- Positive actual margin and through-fold guarantees. Only the clearance for
the fold data need persist across launches; we don't ask for or use any uniform
regularity of the repaired metric. -/
structure Stamp (r : ℕ) (b Λ : ℝ) (d : Data) (gi ge : Metric) (h : Graph.Horizon)
    (y : Repair.Data) (s : Trim) : Prop where
  fills : Fills Λ ((r + 9900 : ℕ) : ℕ∞ω) gi ge s d (terminal y)
  wider : ∀ t ≤ (0 : ℝ), ∀ x, rad x = 1 →
    h.r (t, x) ∈ Ioo (radiusAt 1) (s.r (t, x))
  clear : ∀ x, rad x ∈ Ioo rim (h.r (0, angle x) + b) →
    Ready Λ ((r + 9900 : ℕ) : ℕ∞ω) (terminal y) x
  temporal : Repair.DataTemporal y
  ball : ∃ R, Repair.DataBall (r + 10000 + 20) y R

/-- More compact predicate for invoking stability. -/
def Echo (r : ℕ) (d : Data) (gi : Metric) (y : Repair.Data) : Prop :=
  ∃ b Λ ge h s, Stamp r b Λ d gi ge h y s

class Stamps [ECore] [Run] [Chambers] [Closed.Passage] [Folds] [WideTrims] : Prop where
  late : ∀ᶠ n in atTop, Stamp Run.r ECore.clearance (Run.lambda n) (Run.d n)
    (Chambers.gi n) (Closed.Passage.repaired n) (Closed.Passage.h n)
    (Closed.Passage.fold n) (WideTrims.wide n)
  eq : ∀ n, Folds.data n =
    foldData (Run.d n) (Chambers.gi n) (terminal (Closed.Passage.fold n))

variable {r : ℕ} {b : ℝ} {h : Graph.Horizon}

theorem Stamp.echo (hs : Stamp r b Λ d gi ge h y s) : Echo r d gi y :=
  ⟨_, _, _, _, _, hs⟩

theorem Stamp.ready [SurfaceAPI] [SecondAPI] [Lor.PathTheory] [CurvatureAPI]
    (hs : Stamp r b Λ d gi ge h y s)
    (hz : -75 < radClock z)
    (hm : radClock z < 0 → rad (invert z) < h.r (0, angle (invert z)) + b)
    (hd : Ready Λ ((r + 9900 : ℕ) : ℕ∞ω) d z) :
    Ready Λ ((r + 9900 : ℕ) : ℕ∞ω) (foldData d gi (terminal y)) z := by
  have hk : 2 ≤ ((r + 9900 : ℕ) : ℕ∞ω) := by exact_mod_cast (by omega : 2 ≤ r + 9900)
  refine hs.fills.ready ⟨hk, finite_order _⟩ hz hd fun hn => hs.clear _ ⟨?_, hm hn⟩
  rw [← not_le, ← radClock_nonpos, radClock_invert ⟨hz.le, by rarith [hn]⟩]
  rarith [hn]

/-- Row continuity through perturbed launches on the disk. -/
theorem Echo.tends [SurfaceAPI] [SecondAPI] [Lor.PathTheory] [PDE.Ein.CauchyAPI] [l.NeBot]
    (hs : Echo r d gi y)
    (hf : ∀ᶠ i in l, Echo r (D i) (G i) (Y i))
    (hb : ∀ ε > 0, ∀ᶠ i in l, Repair.DataBall (r + 10000 + 20) (Y i - y) ε)
    (hd : ∀ x : V 3, rad x < 0.14 → TendsCAt r l D d x)
    (hg : ∀ q : V 4, 0 ≤ q 0 → rad (sp q) < 0.1302 →
      TendsCAt ((r + 1 : ℕ) : ℕ∞ω) l G gi q)
    (hz : rad z < 0.14) :
    TendsCAt r l (fun i => foldData (D i) (G i) (terminal (Y i)))
      (foldData d gi (terminal y)) z := by
  obtain ⟨_, _, _, _, _, hs⟩ := hs
  obtain ⟨_, hy⟩ := hs.ball
  rw [Nat.cast_add, Nat.cast_one] at hg
  refine tends_fold (finite_order _) hs.fills.toRound
    (fun q ht hr => (hs.fills.smooth _ ht hr).mono fun _ p => p.2.isSymm)
    ?_ (fun q ht hr => hg q ht (small_clock hr))
    (fun _ hx => hd _ ((small_clock hx).trans (by norm_num)))
    (fun _ => terminal_tends (by omega) hy hs.temporal hb)
    (hd _ hz)
  have hk : 1 ≤ ((r + 9900 : ℕ) : ℕ∞ω) := by exact_mod_cast (by omega : 1 ≤ r + 9900)
  exact hf.mono fun _ ⟨_, _, _, _, _, h⟩ => ⟨_, _, _, _, hk, h.fills⟩

end

/-! ## Putting together a sequence of folds

`FoldEvidence` is our common intermediary between the claims about
the individual chambers and those about the sequence of fold data.
Only for passing from this evidence to the full `FoldsOK` do we ask
for data convergence and vacuum along the entire leg.
-/

open Merger
open scoped Assembly.Target Assembly.Merger

def band [ECore] : Set (V 3) :=
  {x | rim ≤ rad x ∧ rad x ≤ min stop (ECore.Γ.r (0, angle x)) + ECore.clearance / 2}

class FoldEvidence [BaseStation] [ECore] [Run] [Chambers] [Rear] [Folds] [WideTrims] :
    Prop where
  bound : ∀ x ∈ band, rad x ≤ 1 / 5
  tops : ∃ T : ℕ → Data,
    (∀ x, TendsCAt Run.foldOrder atTop T (Coord.sliceData BaseStation.ge 0) x) ∧
    (∀ n, Folds.data n = foldData (Run.d n) (Chambers.gi n) (T n)) ∧
    ∀ᶠ n in atTop,
      Fills (Run.lambda n) Run.foldOrder (Chambers.gi n) (Rear.g n) (WideTrims.wide n)
        (Run.d n) (T n) ∧
      ∀ x ∈ band, rim < rad x → Ready (Run.lambda n) Run.foldOrder (T n) x

section

variable [BaseStation]

theorem base_sliced [IBase] {q : V 4} (hr : rad (sp q) < 0.1304) : Sliced (BaseStation.gi q) :=
  (IBase.sliced _ hr).smul (Real.exp_pos _)

theorem base_round [IBase] : Round BaseStation.gi where
  sliced _ _ hr := base_sliced ((small_clock hr).trans (by norm_num))
  temporal q _ hr := by
    refine temporalAt_iff.mpr ⟨contDiff_time.contDiffAt.of_le (by decide),
      fun v hv => IBase.temporal q hr v ?_⟩
    change (Cone.ofSlice (Real.exp _ • BaseStation.i q)).causal v at hv
    rw [Cone.ofSlice_smul (Real.exp_pos _), Cone.scale_causal _ (Real.exp_pos _)] at hv
    exact hv

variable [Target] [ECore]

theorem e_sliced [BiGauge] [EBase] (p) : Sliced (BaseStation.ge p) :=
  (EBase.sliced _).smul (Real.exp_pos _)

end

private theorem two_fold [Run] : 2 ≤ (Run.foldOrder : ℕ∞ω) := by
  exact_mod_cast (by unfold Run.foldOrder; omega : 2 ≤ Run.foldOrder)

private theorem margin [IField] {q : V 4} (ht : 0 ≤ tau q) : -IField.margin < q 0 :=
  (neg_neg_of_pos IField.margin_pos).trans_le ht

theorem makeFoldsOK [BaseStation] [BaseOK] [IBase] [LaunchBase] [Stride] [ECore]
    [Run] [LaunchConvergence] [FlatRun] [IField] [IShallow] [EField]
    [Rear] [Folds] [WideTrims] [FoldEvidence]
    [SurfaceAPI] [SecondAPI] [Lor.PathTheory] [CurvatureAPI] : FoldsOK := by
  obtain ⟨T, ht, he, hf⟩ := FoldEvidence.tops
  refine ⟨fun z _ => ?_, ?_, ?_⟩
  · have hd (x) : TendsCAt Run.foldOrder atTop Run.d LaunchBase.ref x :=
      (LaunchConvergence.tendsC _).of_le (by
        exact_mod_cast (by unfold Run.foldOrder Launch.order; omega :
          Run.foldOrder ≤ Launch.order Run.r))
    rw [show Folds.data = _ from funext he]
    refine tends_fold (finite_order _) base_round ?_ ?_ ?_ (fun x _ => hd x) ht (hd z)
    · intro q _ hr
      filter_upwards [(continuous_rad.comp continuous_sp).continuousAt
        (gt_mem_nhds ((small_clock hr).trans
          (by norm_num : (0.1302 : ℝ) < 0.1304)))] with p hp using (base_sliced hp).isSymm
    · exact hf.mono fun _ h => ⟨_, _, _, _, (by decide : (1 : ℕ∞ω) ≤ 2).trans two_fold, h.1⟩
    · intro q ht hr
      exact (IShallow.local (margin ht) (small_clock hr)).of_le (by
        exact_mod_cast (by unfold Run.foldOrder order; omega : Run.foldOrder + 1 ≤ order Run.r))
  · have hb : ∀ x ∈ band, radClock x ∈ Ioo (-75) 75 :=
      fun _ hx => ⟨(show (-75 : ℝ) < 0 by rarith).trans_le (radClock_nonneg.mpr hx.1),
        radClock_lt_of_small (FoldEvidence.bound _ hx)⟩
    filter_upwards [hf, LaunchConvergence.wide] with n h hd
    rw [FlatRun.zero] at h
    intro z hz
    have hl := radClock_of_mem_exterior hb hz
    have p : Ready 0 Run.foldOrder (Folds.data n) z := by
      rw [he]
      refine h.1.ready ⟨two_fold, finite_order _⟩ hl
        (.of_forall fun _ => ⟨hd.cd.contDiffAt.of_le (finite_order _),
          Data.vacAtΛ_zero.mpr (hd.vac _)⟩) ?_
      intro hn
      apply h.2 _ (invert_of_mem_exterior hb hz hn)
      rw [← not_le, ← radClock_nonpos, radClock_invert ⟨hl.le, by rarith [hn]⟩]
      rarith [hn]
    exact ⟨p.self_of_nhds.1, Data.vacAtΛ_zero.mp p.self_of_nhds.2⟩
  · exact .of_forall fun n z hz => by rw [he, foldData_leg hz]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.World.Panel.makeFoldsOK

private theorem metric_of_sliced {k : ℕ∞ω} {g : Metric} {p : V 4}
    (hc : ContDiffAt ℝ k g p) (hs : ∀ᶠ q in 𝓝 p, Sliced (g q)) :
    Coord.IsMetricAt k g p :=
  ⟨hc, hs.mono (fun _ h => h.isSymm), hs.self_of_nhds.det_ne⟩

/-! ### Common input -/

private structure Fore (Λ : ℝ) (gi ge : Metric) (d : Data) : Prop extends Overlap gi ge where
  ric : ∀ q, 0 ≤ tau q → radius q ≤ 1 →
    ∀ᶠ y in 𝓝 q, Coord.ricci gi y = Λ • gi y
  bottom : ∀ z : V 3, radClock z ≤ 1 → Coord.sliceData gi 0 z = d z

private theorem late_fore [BaseStation] [Run]
    [IField] [EField] [IShallow] [IFacts] [EShallow] [PDE.Ein.CauchyAPI] :
    ∀ᶠ n in atTop, Fore (Run.lambda n) (IField.phys n) (EField.phys n) (Run.d n) := by
  filter_upwards [IShallow.temporal, IFacts.smooth, IFacts.vac, IFacts.data, EShallow.matched]
    with n ht hs hv hd hm
  have near q (ht : 0 ≤ tau q) (hr : radius q ≤ 1) :
      ∀ᶠ y in 𝓝 q, -IField.margin < y 0 ∧ rad (sp y) < 0.1302 := by
    filter_upwards [contDiff_tau.continuous.continuousAt (lt_mem_nhds (margin ht)),
      (continuous_rad.comp continuous_sp).continuousAt (gt_mem_nhds (small_clock hr))]
      with _ ht hr using ⟨ht, hr⟩
  refine {
    sliced := fun q ht hr => (hs _ (margin ht) (small_clock hr)).2
    temporal := fun q ha hr => temporalAt_iff.mpr
      ⟨contDiff_time.contDiffAt.of_le (by decide), ht q ha hr⟩
    smooth := fun q ht hr => (near q ht hr).mono fun _ h => hs _ h.1 h.2
    agrees := ?_
    ric := fun q ht hr => (near q ht hr).mono fun _ h => hv _ h.1 h.2
    bottom := ?_
  }
  · intro p ht hr
    filter_upwards [contDiff_tau.continuous.continuousAt (gt_mem_nhds
      (ht.trans_lt EField.o_pos)), contDiff_radius.continuous.continuousAt
      (Icc_mem_nhds ((neg_neg_of_pos EField.o_pos).trans_le hr.1) hr.2)]
      with _ ht hr using hm _ ht hr
  · intro z hz
    have hh := (near (tx 0 z) (by rw [tau, tx_zero]) (by simpa [radius])).mono
      fun _ h => hs _ h.1 h.2
    rw [← terminal_trace (metric_of_sliced (hh.self_of_nhds.1.of_le (by decide))
      (hh.mono fun _ p => p.2))]
    exact hd z (small_clock hz)

/-! ### Creased -/

@[instance_reducible] def foldsC [Run] [Chambers] : Folds :=
  ⟨fun n => foldData (Run.d n) (Chambers.gi n) (Coord.sliceData (Chambers.ge n) 0)⟩

theorem evidenceC
    [BaseStation] [BaseOK] [Stride] [Run] [ECore] [StopCore]
    [IField] [EField] [BiSeries] [BiGauge] [EBase]
    [ITracks] [IFacts] [ETracks] [ESuccess] [SecondAPI] [PDE.Ein.CauchyAPI] :
    @FoldEvidence _ _ _ chamberPair Crease.rear foldsC Crease.wideTrims := by
  let := Crease.rear
  let := foldsC
  let := Crease.wideTrims
  have hb {x} (hx : x ∈ band) : rad x ≤ ECore.through := by
    refine hx.2.trans ?_
    unfold ECore.through
    exact add_le_add (min_le_left ..) (by rarith [EBase.clearance_pos])
  have hs : stop ≤ ECore.through := le_add_of_nonneg_right EBase.clearance_pos.le
  refine ⟨?_, fun n => Coord.sliceData (EField.phys n) 0, ?_, fun _ => rfl, ?_⟩
  · intro x hx
    refine (hb hx).trans ?_
    unfold ECore.through
    linarith only [StopCore.lt, EBase.clearance_pos]
  · have h : (Run.foldOrder : ℕ∞ω) + 1 ≤ order Run.r := by
      exact_mod_cast (by unfold Run.foldOrder order; omega : Run.foldOrder + 1 ≤ order Run.r)
    exact fun _ => ((ETracks.local _).of_le h).sliceData tendsto_const_nhds (e_sliced _)
  · filter_upwards [late_fore, ETracks.reg, through_sealed] with n h hE hv
    refine ⟨⟨h.toOverlap, h.ric, h.bottom, Trim.good_full, ?_, fun _ _ _ => .refl ..⟩, ?_⟩
    · intro p hp
      have he := hv p (hp.1.1.trans_lt EField.o_pos) ⟨hp.1.2.1, hp.1.2.2.trans hs⟩
      exact he.mono fun _ e => ⟨e.1.of_le (finite_order _), hE.2 _, e.2.2⟩
    · intro x hx _
      have he := hv (tx 0 x) (by rw [tx_zero]; exact EField.o_pos)
        (by rw [sp_tx]; exact ⟨hx.1, hb hx⟩)
      filter_upwards [(continuousAt_const.tx continuousAt_id).eventually he] with y hy
      have hg := metric_of_sliced hy.1 (.of_forall hE.2)
      exact ⟨Coord.contDiffAt_sliceData (hg.of_le (le_infty_succ (finite_order _))) (hE.2 _),
        Coord.vacAtΛ_sliceData (hg.of_le (by decide)) (hE.2 _) hy.2.2⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.C] attribute [instance] SmoothBranching.World.Panel.foldsC SmoothBranching.World.Panel.evidenceC

/-! ### Repair: trim choice -/

private theorem clearance {U : Set (V 4)} (h : IsOpen U) :
    ∃ f : V 4 → ℝ, Continuous f ∧ ∀ x ∈ U, 0 < f x ∧ ∀ y, dist y x ≤ f x → y ∈ U := by
  by_cases hn : Uᶜ.Nonempty
  · refine ⟨_, (Metric.continuous_infDist_pt Uᶜ).div_const (2 : ℝ), fun x hx => ?_⟩
    have hp := (h.isClosed_compl.notMem_iff_infDist_pos hn).mp (not_not.mpr hx)
    refine ⟨half_pos hp, fun y hy => ?_⟩
    by_contra he
    have hle : Metric.infDist x Uᶜ ≤ dist y x := by
      rw [dist_comm]
      exact Metric.infDist_le_dist_of_mem he
    exact (half_lt_self hp).not_ge (hle.trans hy)
  exact ⟨fun _ => 1, continuous_const, fun _ _ =>
    ⟨one_pos, fun y _ => by_contra fun hy => hn ⟨y, hy⟩⟩⟩

/-- Trim through any collection of neighborhoods behind the horizon.
No rate from below needed. -/
theorem exists_trim {h : Graph.Horizon} {k : ℕ∞ω} (hb : h.Basic k (Iic 0))
    (hl : ∀ t ≤ (0 : ℝ), ∀ x, rad x = 1 → radiusAt 1 < h.r (t, x))
    {U : Set (V 4)} (hu : IsOpen U)
    (hp : ∀ p ∈ eCoords, h.gap p ≤ 0 → p ∈ U)
    {w : ℝ} (hw : 0 < w) :
    ∃ s : Trim, s.Good ∧
      (∀ t ≤ (0 : ℝ), ∀ x, rad x = 1 → h.r (t, x) ∈ Ioo (radiusAt 1) (s.r (t, x))) ∧
      ∀ p ∈ s.ann, p ∈ U ∧ h.gap p < w := by
  obtain ⟨f, hc, hf⟩ := clearance hu
  let s : Trim := { r := fun y => min stop (h.r y + min (w / 2) (f (h.pt y))) }
  have hi t (ht : t ≤ 0) x (hx : rad x = 1) : h.pt (t, x) ∈ U :=
    hp _ (hb.pt_mem ht hx) (hb.reg.gap_pt ht hx).le
  have hwider t (ht : t ≤ 0) x (hx : rad x = 1) :
      h.r (t, x) ∈ Ioo (radiusAt 1) (s.r (t, x)) :=
    ⟨hl t ht x hx, lt_min (hb.upper ht hx)
      (lt_add_of_pos_right _ (lt_min (half_pos hw) (hf _ (hi _ ht _ hx)).1))⟩
  refine ⟨s, ⟨?_, ?_⟩, hwider, fun p hp' => ?_⟩
  · rintro ⟨t, x⟩ ⟨ht, hx⟩
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_const.min ((hb.reg.cd ht hx).continuousAt.add
      (continuousAt_const.min (hc.continuousAt.comp (hb.reg.cd_pt ht hx).continuousAt)))
  · intro t x ht hx
    have h := hwider t ht x hx
    exact ⟨h.1.trans h.2, min_le_left ..⟩
  · have he : h.gap p ≤ min (w / 2) (f (h.proj p)) :=
      sub_le_iff_le_add'.mpr ((sub_nonpos.mp hp'.2).trans (min_le_right ..))
    refine ⟨?_, he.trans_lt ((min_le_left ..).trans_lt (half_lt_self hw))⟩
    rcases le_or_gt (h.gap p) 0 with hq | hq
    · exact hp p hp'.1 hq
    have hd := h.dist_proj_le p
    rw [abs_of_pos hq] at hd
    exact (hf _ (hi _ hp'.1.1 _ (rad_angle _))).2 p (hd.trans (he.trans (min_le_right ..)))

private theorem stamp_of_repair [PDE.Ein.CauchyAPI]
    {d : Data} {gi ge : Metric} {h : Graph.Horizon} {y : Repair.Data} {a : Repair.Setup}
    {r : ℕ} {b R : ℝ}
    (hb : h.Basic a.k (Iic 0))
    (hl : ∀ t ≤ (0 : ℝ), ∀ x, rad x = 1 → radiusAt 1 < h.r (t, x))
    (ho : 0 < a.o) (hk : r + 9900 ≤ a.k) (he : a.H = h.toRadGraph)
    (hi : Fore a.lam gi a.g d)
    (hr : a.Solved ge) (hm : a.ShortMatch ge b y)
    (hy : Repair.DataBall (r + 10000 + 20) y R) :
    ∃ s, Stamp r b a.lam d gi ge h y s := by
  let good : Set (V 4) := {p | ContDiffAt ℝ ((r + 9900 : ℕ) : ℕ∞ω) ge p ∧
    Sliced (ge p) ∧ Coord.ricci ge p = a.lam • ge p}
  have hd p : a.depth p ≤ h.gap p := by
    rw [a.depth_eq, he]
    exact min_le_left ..
  have ht : 0 < a.topTime := half_pos ho
  have hu p (hp : p ∈ eCoords) (hg : h.gap p ≤ 0) : p ∈ interior good := by
    rw [mem_interior_iff_mem_nhds]
    have hv := hr.vacuum (hp.1.trans_lt ht) hp.2.1 ((hd p).trans hg)
    have hw := hr.ricci (hp.1.trans_lt ht) hp.2.1 ((hd p).trans hg)
    filter_upwards [hv, hw] with _ h hr
    exact ⟨h.2.1.of_le (by exact_mod_cast hk), h.1, hr⟩
  have zone (c : ℝ) (x) (hx : rim ≤ rad x) (hg : h.gap (tx 0 x) < c) :
      Repair.zone (a.b 0) c ∈ 𝓝 x := by
    have hs : sp (tx 0 x) ≠ 0 := by
      rw [sp_tx]
      exact rad_pos_iff.mp (rim_pos.trans_le hx)
    have hc : ContinuousAt (fun x => h.gap (tx 0 x)) x :=
      (hb.reg.cd_gap (by rw [tx_zero]; exact mem_Iic.mpr le_rfl) hs).continuousAt.comp
        (continuousAt_const.tx continuousAt_id)
    filter_upwards [hc (gt_mem_nhds hg)] with z hz
    have hq := (hd (tx 0 z)).trans_lt hz
    rw [Repair.Setup.depth, sp_tx, tx_zero] at hq
    exact hq
  obtain ⟨w, hw, hmatch⟩ := hm.match_through
  obtain ⟨s, hs, hwide, hp⟩ := exists_trim hb hl isOpen_interior hu hw
  have region (p) (hq : p ∈ s.ann) : good ∈ 𝓝 p :=
    mem_interior_iff_mem_nhds.mp (hp p hq).1
  refine ⟨s, ⟨⟨hi.toWarm, ?_⟩, hi.ric, hi.bottom, hs, region, ?_⟩,
    hwide, ?_, hm.temporal, ⟨_, hy⟩⟩
  · intro p hp hg
    have neg : h.gap p < 0 :=
      sub_neg.mpr (((radClock_le_iff (by rarith)).mp hg.2.le).trans_lt
        (hl _ hp _ (rad_angle _)))
    refine EventuallyEq.trans ?_ (hi.agrees _ hp hg)
    filter_upwards [hb.reg.eventually_neg hp neg, contDiff_tau.continuous.continuousAt
      (gt_mem_nhds (hp.trans_lt ht))] with q hq ht
    exact hr.eq ht ((hd q).trans hq.le)
  · intro x hx hpos
    have hzone := zone w _ (radClock_nonneg.mp hpos.le) (hp _ hx).2
    have heq : ∀ᶠ z in 𝓝 x, y.1 z = (Repair.traceData ge 0).1 z ∧
        y.2 z = (Repair.traceData ge 0).2 z :=
      mem_of_superset hzone hmatch
    filter_upwards [(continuousAt_const.tx continuousAt_id) (eventually_mem_nhds_iff.mpr
        (region _ hx)), heq.eventually_nhds] with z hg he
    have hg' : ∀ᶠ q in 𝓝 (tx 0 z), q ∈ good := hg
    have hm := metric_of_sliced hg'.self_of_nhds.1 (hg'.mono fun _ h => h.2.1)
    have h₁ : 1 ≤ ((r + 9900 : ℕ) : ℕ∞ω) := by exact_mod_cast (by omega : 1 ≤ r + 9900)
    exact ((terminal_congr he).trans (terminal_trace (hm.of_le h₁))).symm
  · intro x hx
    have hz := zone b x hx.1.le (by rw [RadGraph.gap_tx]; rarith [hx.2])
    filter_upwards [hz, continuous_rad.continuousAt (lt_mem_nhds hx.1)] with z hz hl
    exact ⟨(terminal_cd (by omega) hy hm.temporal).contDiffAt,
      terminal_vac hm.temporal hm.symm (hm.valid z hz hl)⟩

/-! ### Closed horizon -/

open Closed

@[instance_reducible] def wideA [ECore] [Run] [Chambers] [Passage] : WideTrims where
  wide n :=
    letI : Nonempty Trim := ⟨Trim.full⟩
    Classical.epsilon <| Stamp Run.r ECore.clearance (Run.lambda n) (Run.d n)
      (Chambers.gi n) (Passage.repaired n) (Passage.h n) (Passage.fold n)

@[instance_reducible] def foldsA [Run] [Chambers] [Passage] : Folds :=
  ⟨fun n => foldData (Run.d n) (Chambers.gi n) (terminal (Passage.fold n))⟩

theorem makeStamps
    [BaseStation] [BaseOK] [Stride] [ECore] [Run] [IField] [EField] [BiGauge]
    [IShallow] [IFacts] [EShallow] [PDE.Ein.CauchyAPI]
    [Passage] [WeakPassage] :
    @Stamps _ _ chamberPair _ foldsA wideA := by
  let := wideA
  let := foldsA
  refine ⟨?_, fun _ => rfl⟩
  obtain ⟨lo, L, G, rep⟩ := WeakPassage.repair
  obtain ⟨R, hd⟩ := rep.regular
  filter_upwards [late_fore, WeakPassage.valid, rep.vac,
    rep.fold.1, rep.fold.2 _ one_pos] with n hi hg hr hm hb
  have hy := hb.add hd
  rw [sub_add_cancel] at hy
  have hk : Run.r + 9900 ≤ (situationWith lo L G n).k := by
    change _ ≤ Run.seamOrder
    unfold Run.seamOrder
    omega
  exact Classical.epsilon_spec (stamp_of_repair (a := situationWith lo L G n)
    hg.1 hg.2.1 Chambers.o_pos hk rfl hi hr hm hy)

theorem wideOKA [ECore] [Run] [Chambers] [Passage] [Folds] [WideTrims] [Stamps] :
    SmoothBranching.WideTrimsOK :=
  ⟨Stamps.late.mono fun _ h => h.fills.trim⟩

theorem widerA [ECore] [Run] [Chambers] [Passage] [Folds] [WideTrims] [Stamps] :
    Closed.WideTrimsOK :=
  ⟨Stamps.late.mono fun _ h => h.wider⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.A] attribute [instance] SmoothBranching.World.Panel.wideA SmoothBranching.World.Panel.foldsA
  SmoothBranching.World.Panel.makeStamps SmoothBranching.World.Panel.wideOKA SmoothBranching.World.Panel.widerA

theorem makeFoldOpt
    [Run] [ECore] [BaseStation] [Chambers] [BiGauge] [EBase] [ClosedZone]
    [Passage] [WeakPassage] :
    FoldOpt where
  bound θ hθ := by
    have hr : rim < radiusAt 1 := by
      rw [← radiusAt_zero]
      exact radiusAt_strictMono zero_lt_one
    exact ⟨by rarith [hr, EBase.lower 0 _ hθ, EBase.clearance_pos],
      by rarith [ClosedZone.upper 0 _ hθ, EBase.clearance_pos]⟩
  tends θ hθ := by
    have hg := WeakPassage.tends _ (rad_angle θ)
    have hc : ContDiffAt ℝ Run.seamOrder (fun x => ((0 : ℝ), angle x)) θ :=
      contDiffAt_const.prodMk (contDiffAt_angle (rad_pos_iff.mp (by rw [hθ]; exact zero_lt_one)))
    exact (hc.tendsCAt.andThen hg).of_le (by
      exact_mod_cast (by unfold Run.seamOrder; omega : Run.r + 4000 ≤ Run.seamOrder))

private theorem late_band [Run] [ECore] [Passage] [FoldOpt] (h : 0 < ECore.clearance) :
    ∀ᶠ n in atTop, ∀ x ∈ band, rad x < (Passage.h n).r (0, angle x) + ECore.clearance := by
  have ht : TendsCOn ((Run.r + 4000 : ℕ) : ℕ∞ω) atTop
      (fun n x => (Passage.h n).r (0, angle x)) (fun x => ECore.Γ.r (0, angle x))
      {x | rad x = 1} :=
    fun θ hθ => FoldOpt.tends θ hθ
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (ht.tendstoUniformlyOn (isCompact_rad_eq 1)) _ (half_pos h)] with n hn
  intro x hx
  have he := hn (angle x) (rad_angle x)
  rw [angle_angle, Real.dist_eq, abs_lt] at he
  have hl := hx.2.trans (add_le_add (min_le_right ..) le_rfl)
  rarith [hl, he.2]

private theorem terminal_deck [Target] [ECore] [BaseStation] [BiGauge] [EBase]
    [PDE.Ein.CauchyAPI] :
    terminal deck = Coord.sliceData BaseStation.ge 0 := by
  have hc : ContDiff ℝ 1 BaseStation.ge := by
    have hk : 1 ≤ (reserve Target.r : ℕ∞ω) := by
      exact_mod_cast (by unfold reserve; omega : 1 ≤ reserve Target.r)
    unfold BaseStation.ge expanding stamp
    simp only [Pi.zero_apply, neg_neg, add_zero]
    have hf : ContDiff ℝ 1 (fun p : V 4 => Real.exp (2 * p 0)) := by fun_prop
    exact hf.smul (EBase.cd.of_le hk)
  funext x
  exact terminal_trace (metric_of_sliced hc.contDiffAt (.of_forall e_sliced))

theorem evidenceA
    [Run] [ECore] [BaseStation] [Chambers] [BiGauge] [EBase] [ClosedZone]
    [Passage] [WeakPassage] [FoldOpt]
    [PDE.Ein.CauchyAPI] [Folds] [WideTrims] [Stamps] :
    @FoldEvidence _ _ _ _ rear _ _ := by
  let := rear
  have hc := EBase.clearance_pos
  refine ⟨?_, fun n => terminal (Passage.fold n), ?_, Stamps.eq, ?_⟩
  · intro x hx
    refine hx.2.trans ((add_le_add (min_le_right ..) le_rfl).trans ?_)
    refine le_trans ?_ (by norm_num [stop] : stop ≤ 1 / 5)
    rarith [hc, ClosedZone.upper 0 _ (rad_angle x)]
  · obtain ⟨_, _, _, rep⟩ := WeakPassage.repair
    obtain ⟨_, hd⟩ := rep.regular
    intro x
    rw [← terminal_deck]
    exact terminal_tends (by unfold Run.seamOrder Run.foldOrder; omega)
      hd rep.temporal rep.fold.2
  · filter_upwards [Stamps.late, late_band hc] with n hs hb
    exact ⟨hs.fills, fun x hx hr => hs.clear _ ⟨hr, hb _ hx⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.A] attribute [instance] SmoothBranching.World.Panel.makeFoldOpt SmoothBranching.World.Panel.evidenceA

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Panel
