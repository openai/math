module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EllReducedGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Forge.Imprint

/-!
# Global soft mean solve

First we check the regime for the perturbative compact solver:
Y prices reflect concentration at small meridian radius.

We then apply the meridian response estimate in the absence
of extra seam data. Its input uses the Poisson profile for the
slightly corrected sum of packets. We control this response
modulo a small Lipschitz field; we drop shear and coefficient
variation for the final model in the central region. This leads
to size, logs and the sharp signature. We can include seam sources
by a cheap solution-difference estimate.

We then check recovery, including chart covariance for densities
and divergence. A bound on the divergence defect on rings gains
a price in Y, thus controls the gauge (and the local density
defect) with gain.

See ADS `ttorus` (global soft solver and pp estimates).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Forge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ZoomCalc.ZMove KArith
open ZoomCalc hiding thin
open Ell Ell.Mer
open scoped Matrix

set_option linter.unusedSectionVars false

open Ell.Mer.PatchTheory Atlas.Geometry
open Flash (price_unit depth_nonneg)

variable [Request] [Design] [Block] [Ridge] [Ridge.Valid] [Atlas.Geometry]
  [IntegrationTheory] [LogTheory] [Cal.ZoomTheory] [ArcTheory] [ElemTheory]
  [PatchTheory] [KerrK.Theory] [Socket] [KRespond] [Mer.Theory] [LightTheory]

abbrev startWidth : ℝ := rVal + 2 * τVal

abbrev floorFee : ℝ := -0.01 * hVal

abbrev Loadout := Center → ProfileM

def cargo (p : Loadout) : ProfileM := ∑ j, source j (p j)

lemma pinpoint_swap (j x) : pinpoint j (swap x) = swap (pinpoint j x) := by
  apply ext2
  · rfl
  · simp [pinpoint, swap, loc]

lemma ring_price {j x} (h : Luma.Ring (pinpoint j x)) :
    Price rVal (x - loc j) := by
  have p := h.price
  unfold pinpoint at p
  zprice [p]

lemma ring_center {j x} (h : Luma.Ring (pinpoint j x)) : Price DVal x :=
  (pinpoint_mem_halo ..).mp (mem_halo h.price)

lemma pinpoint_wide (j x) :
    Set.MapsTo (pinpoint j) (disc startWidth x) (disc (2 * τVal) (pinpoint j x)) := by
  simpa [startWidth] using pinpoint_disc j x startWidth

lemma source_ring {j x p} (hp : Packet p) (hn : source j p x ≠ 0) :
    Luma.Ring (pinpoint j x) :=
  hp.ring (fun he => hn (by rw [source, he, toDen_zero]))

lemma source_price {t p} (hp : Price t p) (j) : Price (t - 4 * εVal) (source j p) :=
  price_pi_iff.mpr (fun _ => toDen_price (hp.apply _))

private lemma source_flash (j) {p} (hp : Packet p) (hr : Reversed p) :
    Flash startWidth (source j p) where
  width := by zprice []
  support hn := (ring_center (source_ring hp hn)).mono (by zprice [])
  symm _ _ := toDen_symm (hp.symm _)
  rev _ _ := by rw [source, pinpoint_swap, hr, toDen_switch, source]
  lifts :=
    (hp.lifts.comp ((pinpoint_lifts j).mono (Set.subset_univ _)) (Set.mapsTo_univ _ _)).linear toDenMap
  hol x _ := (((packet hp).reg.hol _ trivial).comp ((pinpoint_hol j).mono (Set.subset_univ _))
    (pinpoint_wide j x)).linear toDenMap

variable {p : Loadout}

lemma cargo_ne (hp : Batch p) {x} (hn : cargo p x ≠ 0) :
    ∃ j, Luma.Ring (pinpoint j x) := by
  by_contra! h
  exact hn (by
    rw [cargo, Finset.sum_apply]; apply Finset.sum_eq_zero
    intro j _
    by_contra k; exact h j (source_ring (hp.packet j) k))

private lemma cargo_flash (hp : Batch p) : Flash startWidth (cargo p) := by
  have k j := source_flash j (hp.packet j) (hp.rev j)
  refine { lifts := ?_, hol := ?_, rev := ?_, symm := ?_, width := by zprice [], support := ?_ }
  · rw [cargo, Finset.sum_fn]
    exact LiftsOn.sum (fun j _ => (k j).lifts)
  · intro _ hx; rw [cargo, Finset.sum_fn]; exact Hol.sum (fun j _ => (k j).hol _ hx)
  · intro x hx
    rw [cargo, Finset.sum_apply, Matrix.IsSymm, Matrix.transpose_sum]
    exact Finset.sum_congr rfl (fun j _ => (k j).symm x hx)
  · intro x hx
    change _ = switchL _
    simp only [cargo, Finset.sum_apply, map_sum]
    exact Finset.sum_congr rfl (fun j _ => (k j).rev x hx)
  · intro x hn
    obtain ⟨j, hj⟩ := cargo_ne hp hn
    zprice [ring_center hj]

lemma cargo_price {t} (hp : Price t p) : Price (t - 4 * εVal) (cargo p) := by
  rw [price_pi_iff]
  intro x; rw [cargo, Finset.sum_apply]
  exact Price.sum (fun j _ => (source_price (hp.apply j) j).apply x)

lemma payload_chart : Set.EqOn (pullS (payload p)) (cargo p) thin :=
  codecS.round _

lemma radius_least {y} (hy : y ∈ kBelt) {q}
    (hr : ExactPrice (10 * q) (radius10 hZ y)) : 0 ≤ q := by
  by_cases h : y ∈ cone
  · have hu := cone_tube h
    obtain ⟨d, hd, k⟩ := depth (project_maps hu)
    zprice [hr, hd, project_depth hu k]
  · zprice [hr, away hy h]

lemma core_fee {y j} (hy : y ∈ tube) (k : Luma.Ring (pinpoint j (project y))) {q}
    (hr : ExactPrice (10 * q) (radius10 hZ y)) : q = 0.9 * hVal := by
  have d : Depth (project y) hVal :=
    ⟨by zprice [ring_center k], le_rfl, .inr rfl⟩
  zprice [hr, project_depth hy d]

lemma payload_support (hp : Batch p) {y} (h : payload p y ≠ 0) :
    y ∈ tube ∧ ∃ j, Luma.Ring (pinpoint j (project y)) := by
  change injectS (cargo p) y ≠ 0 at h
  by_cases hy : y ∈ tube
  · exact ⟨hy, cargo_ne hp (fun he => h (by simp [injectS, hy, he]))⟩
  · exact (h (by simp [injectS, hy])).elim

lemma manifest (hp : Batch p) : Manifest p := by
  have f := cargo_flash hp
  have reg := sourceS f.width f.toPatch
    (interior (fun _ _ hn => by zprice [f.support hn]))
  refine ⟨reg, payload_support hp, ?_⟩
  intro t ht y _ q hq
  by_cases he : payload p y = 0
  · rw [he]; exact .zero
  obtain ⟨hy, j, k⟩ := payload_support hp he
  apply (codecS.bound (g := payload p) (fun y _ => reg.toric y) hy).mp
  rw [payload_chart (project_maps hy)]
  zprice [core_fee hy k hq, cargo_price ht]

/-! ## Compact solver and seam comparison -/

variable {w : ℝ} {S : KFieldM} {H : KFieldV}

private lemma source_add {S'} {b} (hb : b ≤ w) (hs : KSourceM b S) (hs' : KSourceM w S') :
    KSourceM w (S + S') where
  lifts := hs.lifts.add hs'.lifts
  hol y := ((hs.hol y).mono (disc_anti hb)).add (hs'.hol y)
  toric y := ⟨fun t => congrArg₂ (· + ·) ((hs.toric y).time t) ((hs'.toric y).time t), fun z => by
    rw [Pi.add_apply, Pi.add_apply, (hs.toric y).axial, (hs'.toric y).axial, mul_add, add_mul]⟩
  rev y := by
    unfold AxK.ReversibleAt
    rw [Pi.add_apply, Pi.add_apply, hs.rev y, hs'.rev y, mul_add, add_mul]
  symm y := (hs.symm y).add (hs'.symm y)
  support := by
    intro y hn
    by_cases h : S y = 0
    · exact hs'.support (fun k => hn (by rw [Pi.add_apply, h, k, add_zero]))
    · exact hs.support h

lemma coarse (hp : Batch p) : Price floorFee p :=
  price_pi_iff.mpr (fun j => (hp.packet j).price)

section Seam
variable (hs : Seam w S H)
include hs

private lemma seam_s : KY hZ (9 * w) S := by
  intro y hy q hq
  zprice [hs.priceS, radius_least hy hq, hs.width]

private lemma seam_h : KY1 hZ (9 * w) H where
  bound _ _ := by zprice [hs.priceH, hs.width]
  der i y hy q hq := ((hs.sourceH.hol y).price_difZ_disc (fun z _ => hs.priceH.apply z)
    mem_disc_self (price_unit i)).mono (by zprice [radius_least hy hq])

end Seam

lemma light (hp : Batch p) (hs : Seam w S H) :
    Light w hZ Atlas.spin 0 (payload p + S) H where
  pos := mon_pos _
  high := by zprice []
  width := by zprice [hs.width]
  spin := spin_high
  sourceS := source_add hs.width (manifest hp).reg hs.sourceS
  sourceH := hs.sourceH
  cosmo := .zero
  highH := ⟨_, by zprice [hs.width], seam_h hs⟩
  highS := ⟨0.4 * hVal, by zprice [], fun y hy _ hq =>
    (((manifest hp).Y (coarse hp) y hy _ hq).mono (by zprice [])).add
    ((seam_s hs y hy _ hq).mono (by zprice [hs.width]))⟩

lemma solution (hp : Batch p) (hs : Seam w S H) :
    KSol w Atlas.spin 0 (payload p + S) H (globalSolve p S H) :=
  LightTheory.sol (light hp hs)

def actual (p : Loadout) (S : KFieldM) (H : KFieldV) : ProfileM :=
  pullG (globalSolve p S H)

lemma actual_patch (hp : Batch p) (hs : Seam w S H) :
    Patch w (actual p S H) :=
  patchG (by zprice [hs.width]) (sol_local (solution hp hs))

abbrev naked (p : Loadout) : ProfileM := actual p 0 0

lemma naked_patch (hp : Batch p) : Patch startWidth (naked p) :=
  actual_patch hp (.zero le_rfl)

lemma diff_belt (hp : Batch p) (hs : Seam w S H) {y} (hy : y ∈ kBelt) :
    Price (9 * w) (globalSolve p S H y - globalSolve p 0 0 y) :=
  (LightTheory.lip (light hp hs) (light hp (.zero hs.width))
    (by rw [sub_self]; exact .zero)
    (by rw [add_zero, add_sub_cancel_left]; exact seam_s hs)
    (by rw [sub_zero]; exact seam_h hs)).bound _ hy

lemma actual_diff (hp : Batch p) (hs : Seam w S H) {x} (hx : x ∈ thin) :
    Price (9 * w) (actual p S H x - naked p x) := by
  simp only [naked, actual, pullG, ← sub_mul, ← mul_sub]
  zprice [diff_belt hp hs (tube_belt (point_tube hx)), jac_price hx]

/-! ## Poisson model -/

def naive (p : Loadout) : ProfileM := ∑ j, single (p j) ∘ pinpoint j
def model (p : Loadout) : ProfileM := pot (spark (cargo p))

private lemma wicks (hp : Batch p) (j) : Wick (p j) := packet (hp.packet j)

private lemma naive_price (hp : Batch p) {t} (ht : Price (t - 2 * τVal) p) (x) :
    Price (2 * hVal + t) (naive p x) := by
  rw [naive, Finset.sum_apply]
  exact Price.sum (fun j _ => single_price (wicks hp j) (ht.apply j) _)

private lemma naive_hol (hp : Batch p) (x) : Hol (naive p) (disc startWidth x) := by
  rw [naive, Finset.sum_fn]
  exact Hol.sum (fun j _ => (Hol.const _).smul (((wicks hp j).reg_pot.hol _ trivial).comp
    ((pinpoint_hol j).mono (Set.subset_univ _)) (pinpoint_wide j x)))

lemma rescale {f} (hf : Wick f) {s : K} (hs : s ≠ 0) :
    ∃ C, (∀ t, Price (t - 2 * τVal) f → Price (2 * hVal + t) C) ∧ ∀ x,
      (-4 * hZ ^ 2 * K.pi * s ^ 2) • pot (fun y => f (s • y)) x =
      single f (s • x) + C := by
  let m := (K.log s / (2 * K.pi)) • ∫ᶻ y, f y
  refine ⟨- ((-4 * hZ ^ 2 * K.pi) • m), ?_, fun x => ?_⟩
  · intro _ ht
    unfold m; zprice [Price.log s, (hf.gain ht.apply).mass]
  rw [← smul_smul, hf.laws.scale hs x, smul_sub, sub_eq_add_neg]
  rfl

private lemma source_pot {f} (hf : Wick f) (j) :
    ∃ C, (∀ t, Price (t - 2 * τVal) f → Price (2 * hVal + t) C) ∧ ∀ x,
      -dual (pot (source j f) x) = single f (pinpoint j x) + C := by
  obtain ⟨_, h, k⟩ := rescale hf (s := rZ⁻¹) (by zprice [])
  refine ⟨_, h, fun x => ?_⟩
  rw [pinpoint, ← k, sub_eq_add_neg, ← pot_translate]
  unfold source
  simp only [← toDenMap_apply, pot_map]
  rw [toDenMap_apply, toDen, dual_smul, dual_dual, ← neg_smul]
  simp only [pinpoint, sub_eq_add_neg]
  congr 1
  karith

private lemma model_eq (p : Loadout) (x) :
    model p x = ∑ j, pot (spark (source j (p j))) x := by
  rw [model, ← pot_sum]
  congr 2
  funext y
  let I : KMat 4 4 →+ KMat 4 4 :=
    { toFun := input y, map_zero' := input_zero _, map_add' := input_add _ }
  rw [spark, cargo, Finset.sum_apply]
  exact map_sum I _ _

private lemma error_model (hp : Batch p) {t} (ht : Price (t - 2 * τVal) p) :
    ∃ C : KMat 4 4, Price (2 * hVal + t) C ∧ ∀ x,
      Price (3 * hVal + t + 0.8 * εVal) (model p x - (naive p x + C)) := by
  choose c hc he using fun j => source_pot (wicks hp j) j
  refine ⟨∑ j, c j, .sum (fun j _ => hc j _ (ht.apply j)), fun x => ?_⟩
  rw [model_eq, naive, Finset.sum_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Price.sum (fun j _ => ?_)
  rw [Function.comp_apply, ← he j, sub_neg_eq_add]
  have ring := fun y hn => source_ring (hp.packet j) (j := j) (x := y) hn
  exact ((source_flash j (hp.packet j) (hp.rev j)).drop (source_price (ht.apply j) j) (loc j)
    (fun y k => ring_price (ring y k)) (by zprice []) (fun y k => ring_center (ring y k)) x).mono
    (by zprice [])

private lemma model_price (hp : Batch p) {t} (ht : Price (t - 2 * τVal) p) (x) :
    Price (2 * hVal + t) (model p x) := by
  obtain ⟨_, h, k⟩ := error_model hp ht
  zprice [naive_price hp ht x, h, k x]

/-! ## Estimated response -/

private def residual (p : Loadout) : ProfileM :=
  naked p - pullG refG - unshear (model p)

private lemma residual_reg (hp : Batch p) :
    LiftsOn (residual p) thin ∧ ∀ x ∈ thin, Hol (residual p) (disc startWidth x) := by
  have n := naked_patch hp
  have r := patchG le_rfl refG_local
  have u : Patch startWidth (model p) := (cargo_flash hp).charged.patch_pot
  constructor
  · refine (n.lifts.sub r.lifts).sub (u.lifts.sub ?_)
    unfold shear
    zmove [u.lifts]
  · intro x hx
    exact ((n.hol _ hx).sub ((r.hol _ hx).mono (disc_anti (by zprice [])))).sub
      ((u.hol _ hx).sub (hol_shear (u.hol _ hx)))

section
variable (hp : Batch p) {t : ℝ} (lo : floorFee ≤ t) (h : Price (t - 2 * τVal) p)
include hp lo h

private lemma error :
    Error (2 * hVal + t) (globalSolve p 0 0 - refG) (model p) := by
  apply Theory.start (by zprice [lo]) (light hp (.zero le_rfl)) _ .zero KY1_zero
  rw [add_zero]
  refine (cargo_flash hp).feed payload_chart ?_ ((cargo_price h).mono (by zprice []))
    (fun x hx _ hd => (model_price hp h x).mono (by zprice [depth_nonneg hx hd]))
  intro y _ hy
  rw [show payload p y = 0 from ?_]; exact .zero
  by_contra k
  obtain ⟨hu, _, hr⟩ := payload_support hp k
  exact hy ((project_cone hu).mp (by zprice [ring_center hr]))

private lemma residual_one {x} (hx : x ∈ thin) :
    One (2 * hVal + t) (2 * hVal + t) (residual p) x := by
  obtain ⟨_, _, d⟩ := depth hx
  have e := ((error hp lo h).near x hx _ d).toOne
  rw [pullG_sub] at e
  exact e

private lemma naked_price {x} (hx : x ∈ thin) :
    Price (2 * hVal + t) (naked p x - ref x) := by
  have r := (residual_one hp lo h hx).bound
  simp only [residual, Pi.sub_apply, pull_ref hx, unshear] at r
  have m := model_price hp h x
  zprice [r, m, shear_price (Shadows.price hx) m]

omit hp lo h in
lemma toric_sub {g f} (a : ToricM g) (b : ToricM f) : ToricM (g - f) :=
  fun y hy => ⟨fun t => congrArg₂ (· - ·) ((a y hy).time t) ((b y hy).time t),
    fun z => by rw [Pi.sub_apply, Pi.sub_apply, (a y hy).axial, (b y hy).axial, mul_sub, sub_mul]⟩

private lemma naked_belt {y} (hy : y ∈ kBelt) :
    Price (2 * hVal + t) (globalSolve p 0 0 y - refG y) := by
  by_cases hc : y ∈ cone
  · have u := cone_tube hc
    have x := project_maps u
    apply (codecG.bound
      (toric_sub (sol_local (solution hp (.zero le_rfl))).toric refG_local.toric) u).mp
    rw [pullG_sub, Pi.sub_apply, pull_ref x]
    exact naked_price hp lo h x
  · exact ((error hp lo h).outer y hy hc).bound

end

lemma size (hp : Batch p) (hs : Seam w S H) {t} (ht : t ≤ 0)
    (h : Price (t - 2 * τVal) p) : Size (globalSolve p S H) t := by
  let u := max floorFee t
  have hu : floorFee ≤ u := le_max_left ..
  have ht' : t ≤ u := le_max_right ..
  have k : Price (u - 2 * τVal) p := by unfold u; zprice [coarse hp, h]
  have chart x (hx : x ∈ thin) : Price (2 * hVal + t) (actual p S H x - ref x) :=
    cost (((actual_diff hp hs hx).mono (by zprice [hs.width, ht])).add
      ((naked_price hp hu k hx).mono (by zprice [ht']))) (sub_add_sub_cancel ..).symm
  exact ⟨fun y hy =>
    cost (((diff_belt hp hs hy).mono (by zprice [hs.width, ht])).add
      ((naked_belt hp hu k hy).mono (by zprice [ht']))) (sub_add_sub_cancel ..).symm,
    chart, fun j => reading_price ht _ (chart _ (loc_sh j))⟩

lemma actual_bound (hp : Batch p) (hs : Seam w S H) {x} (hx : x ∈ thin) :
    Price (1.99 * hVal) (actual p S H x - ref x) := by
  have k := size hp hs (t := floorFee) (by zprice []) (by zprice [coarse hp])
  exact (k.chart x hx).mono (by zprice [])

/-! ## Sharp signature -/

private lemma variation {f : ProfileM} (hl : LiftsOn f thin)
    (hf : ∀ x ∈ thin, HolAt f x)
    {q} (hd : ∀ x ∈ thin, ∀ i, Price q (Cal.D i f x))
    {x d} (h : Price d x) (hx : 0 < d) :
    Price (q + d) (f x - f 0) := by
  have m : Set.MapsTo (fun t : K => t • x) (Set.Icc 0 1) thin := by
    intro t ht
    have ht' := Price.one.of_le ht.1 ht.2
    exact High.shadows (by zprice [h, hx, ht'])
  rw [price_matrix_iff]
  intro a b
  obtain ⟨t, ht, e⟩ := mean_valueZ (f' := fun t => difZ f (t • x) x a b) zero_lt_one
    ((hl.comp (LiftsOn.id.smul (.const _)) m).linear (slot a b)) (by
      intro t ht
      have v : HasDifZ (fun u => u • x) t 1 x := by
        simpa using (HasDifZ.id (x := t) (v := 1)).smul (HasDifZ.const x)
      exact (v.comp (hf _ (m (Set.Ioo_subset_Icc_self ht)))).linear (slot a b))
  simp only [slot_apply, one_smul, zero_smul, sub_zero, mul_one] at e
  rw [Matrix.sub_apply, e]
  have k := m (Set.Ioo_subset_Icc_self ht)
  rw [Cal.difZ_eq_sum_D (Cal.nice_zoom.mpr (hf _ k)), add_comm]
  exact (Price.sum (fun i _ => (h.apply i).smul (hd _ k i))).entry a b

variable {f : Center → Shapes} {J : Center → Currents}

lemma sharp_public (sharp : ∀ j, Sharp (p j) (f j) (J j)) :
    Price (0 - 2 * τVal) p :=
  price_pi_iff.mpr (fun j => by zprice [(sharp j).price])

lemma sharp_source (hp : Batch p) (sharp : ∀ j, Sharp (p j) (f j) (J j)) :
    KY hZ (0.45 * hVal - s 330) (payload p) :=
  fun y hy _ hq => ((manifest hp).Y (sharp_public sharp) y hy _ hq).mono (by zprice [])

private lemma sharp_model (hp : Batch p) (h : Price (0 - 2 * τVal) p) :
    ∃ C : KMat 4 4, Price (2 * hVal) C ∧ ∀ d, 0 < d → d ≤ hVal + 0.8 * εVal →
      ∀ x, Price d x → Price (2 * hVal + d) (naked p x - ref x - naive p x - C) := by
  obtain ⟨c, hc, k⟩ := error_model hp h
  simp only [add_zero] at hc k
  have one (x) (hx : x ∈ thin) := residual_one hp (by zprice []) h hx
  refine ⟨c + residual p 0, hc.add ((one 0 thin_zero).bound.mono (by simp)), ?_⟩
  intro d hd hl x hx
  have t : x ∈ thin := High.shadows (by zprice [hx, hd])
  have v := variation (residual_reg hp).1 (fun _ hu => ⟨_, (residual_reg hp).2 _ hu⟩)
    (fun y hy => (one y hy).der) hx hd
  rw [add_zero] at v
  refine cost ((v.add ((k x).mono (by zprice [hl]))).sub
    ((shear_price hx (model_price hp h x)).mono (by zprice []))) ?_
  conv_rhs =>
    enter [1, 1, 1]
    rw [residual, Pi.sub_apply, Pi.sub_apply, pull_ref t, unshear]
  abel

lemma logs (hp : Batch p) (hs : Seam w S H) (sharp : ∀ j, Sharp (p j) (f j) (J j)) :
    FollowsLogs (actual p S H) (mass ∘ f) := by
  obtain ⟨c, hc, u⟩ := sharp_model hp (sharp_public sharp)
  obtain ⟨b, hb, v⟩ := packet_point (wicks hp) sharp
  refine ⟨b + (hZ ^ 2)⁻¹ • c, by zprice [hc, hb], ?_⟩
  intro x hx gap
  have t : x ∈ thin := High.shadows (by zprice [hx])
  have e := ((actual_diff hp hs t).mono (by zprice [hs.width])).add
    (u _ (by zprice []) (by zprice []) x hx)
  have a : Price (-(2 * hVal)) (hZ ^ 2)⁻¹ := by zprice []
  refine cost ((v x gap).add ((a.smul e).mono (by zprice []))) ?_
  simp only [naive, smul_add, smul_sub]
  abel

lemma hol_here {j w Z g} (hg : Hol g (disc w (place j Z))) :
    Hol (here j g) (disc (w - rVal) Z) :=
  hg.comp ((place_hol j).mono (Set.subset_univ _)) (by simpa using place_disc j Z (w - rVal))

lemma faint {g : ProfileM} {C} (hc : Price (2 * hVal) C)
    {w d} (hw : 0 ≤ w) (hd : 3 * hVal + 0.8 * τVal + w ≤ d)
    (hg : ∀ Z, Price 0 Z → Hol g (disc w Z)) (h : ∀ Z, Price 0 Z → Price d (g Z - C)) :
    Imprint g 0 0 := by
  apply Imprint.silent
  · intro _ hz; zprice [hc, h _ hz, hd, hw]
  · intro Z hz
    refine (cost ((h Z hz).sub (h 0 .zero)) (by abel)).mono (by zprice [hd, hw])
  intro Z hz v hv i a
  have k := (hg Z hz).sub (.const C)
  have e := (k.price_difZ_disc (fun Y hy => h Y (by zprice [hz, hy, hw])) mem_disc_self hv)
  have u : HolAt g Z := ⟨_, hg Z hz⟩
  have f := u.hasDifZ v
  rw [(f.sub (.const C)).difZ, sub_zero] at e
  exact ⟨_, (e.entry _ _).mono (by zprice [hd]), f.linear (slot _ _)⟩

lemma note (hp : Batch p) (hs : Seam w S H) (sharp : ∀ j, Sharp (p j) (f j) (J j))
    (j) : Note j (actual p S H) (f j) (J j) (mass ∘ f) 0 := by
  have t (Z) (hz : Price 0 Z) := halo_thin j (mem_halo hz)
  obtain ⟨C, hc, k⟩ := sharp_model hp (sharp_public sharp)
  let d := hVal + 0.8 * εVal
  have n : Imprint (here j (naked p - ref - naive p)) 0 0 := by
    apply faint hc (w := startWidth - rVal) (d := 2 * hVal + d) (by zprice []) (by unfold d; zprice [])
    · intro Z hz
      have r := (ref_patch.hol _ (t Z hz)).mono (disc_anti (by zprice [] : 0 ≤ startWidth))
      exact hol_here ((((naked_patch hp).hol _ (t Z hz)).sub r).sub (naive_hol hp _))
    · intro Z hz
      exact k _ (by zprice []) le_rfl _ (by zprice [place_price j hz])
  have a : Imprint (here j (actual p S H - naked p)) 0 0 := by
    apply faint .zero (w := w - rVal) (d := 9 * w) (by zprice [hs.width]) (by zprice [hs.width])
    · intro Z hz
      exact hol_here (((actual_patch hp hs).hol _ (t Z hz)).sub
        (((naked_patch hp).hol _ (t Z hz)).mono (disc_anti hs.width)))
    · intro Z hz; rw [sub_zero]; exact actual_diff hp hs (t Z hz)
  refine ((a.add n).add (packet_imprint (wicks hp) sharp j)).congr ?_ (by simp) (by simp)
  intro Z _
  simp only [Pi.add_apply, Pi.sub_apply, here, naive]
  abel

/-! ## Chart density formulas and recovery -/

open Cal Filter
open EE.Spot hiding scale
open DeT (redDen gaugeDen symD)

variable [EE.Theory] [GaugeTheory]

def den (g : KFieldM) : KFieldM := density 0 (vol g) g
def red (g b : KFieldM) : KFieldM := redDen 0 (vol g) g b 0

def Silent {A : Type} (g : KV 4 → A) : Prop :=
  ∀ ⦃x y⦄, bot2 x = bot2 y → g x = g y

lemma quiet (g : ProfileM) : Silent (spread g) := fun _ _ e => congrArg g e

lemma bot_add (x y : KV 4) : bot2 (x + y) = bot2 x + bot2 y := ext2 rfl rfl

lemma bot_disc (x : KV 4) (w) : Set.MapsTo bot2 (disc w x) (disc w (bot2 x)) := by
  intro y hy
  rw [mem_disc, high_pi_iff]
  intro i; fin_cases i
  · exact High.apply hy 2
  · exact High.apply hy 3

@[simp] lemma bot_atX (x) : bot2 (atX x) = x := bot2_stack2 ..

lemma Silent.hushD {g : KV 4 → K} (h : Silent g) (i) : Silent (D i g) := by
  intro x y e
  let v : KV 4 := Pi.single i 1
  change difZ g x v = difZ g y v
  have k : HasDifZ g x v = HasDifZ g y v := by
    have a t : g (x + t) = g (y + t) := h (by rw [bot_add, bot_add, e])
    funext b; simp only [HasDifZ, a, h e]
  unfold difZ
  rw [k, h e]

lemma Silent.hushDm {g : KFieldM} (h : Silent g) : Silent (dm g) := by
  intro x y e; ext i a b
  exact Silent.hushD (g := fun t => g t a b) (fun _ _ r => by dsimp only; rw [h r]) i e

lemma Silent.hushDiv {g f : KFieldM} (h : Silent g) (k : Silent f) : Silent (divDen g f) := by
  intro x y e; unfold divDen christ
  rw [h e, h.hushDm e, k e, k.hushDm e]

def flux (J A : KMat 4 4) : KMat 4 4 :=
  |J.det| • (J⁻¹ * A * (J⁻¹)ᵀ)

lemma flux_sub (J A B) : flux J (A - B) = flux J A - flux J B := by
  simp only [flux, mul_sub, sub_mul, smul_sub]

@[simp] lemma flux_zero (J) : flux J 0 = 0 := by simp [flux]

def fetch (u : KV 4 → KV 4) (s : KFieldM) (x) :=
  flux (Jac u x) (s (u x))

lemma divDen_congr_left {g g' : KFieldM} {x} (hn : niceM g x)
    (he : g =ᶠ[hood x] g') (s) : divDen g s x = divDen g' s x := by
  unfold divDen christ
  rw [hood_self he, dm_congr hn he]

lemma den_congr {g g' : KFieldM} {x} (hn : niceM g x) (he : g =ᶠ[hood x] g') :
    den g x = den g' x := by
  unfold den density vol
  rw [hood_self he, dm_congr hn he, ddm_congr hn he]

section Fetch
variable {u : KV 4 → KV 4} {g g' : KFieldM} {x}
  (hu : IsChartAt u x) (hg : IsMetricAt g (u x))
  (eg : g' =ᶠ[hood x] EE.Spot.pull u g)
include hu hg eg

lemma fetch_den : den g' x = fetch u (den g) x :=
  (den_congr (hg.pull hu).nice eg.symm).symm.trans
    (eq_of_push hu.det_ne.isUnit (hu.density_push hg 0 (vol g) _ vol_pull))

lemma fetch_redDen {b b' : KFieldM} {v v' : KFieldV}
    (hb : IsMetricAt b (u x)) (eb : b' =ᶠ[hood x] EE.Spot.pull u b)
    (hv : niceV v (u x)) (ev : v' =ᶠ[hood x] Reduced.pullOne u v) :
    redDen 0 (vol g') g' b' v' x = fetch u (redDen 0 (vol g) g b v) x := by
  have m : vol g' x = vol (EE.Spot.pull u g) x := by unfold vol; rw [hood_self eg]
  exact eq_of_push hu.det_ne.isUnit ((hu.reduced hg eg).redDen_push hb hv eb ev 0 (vol g) _
    (m.trans vol_pull))

lemma fetch_div {s s' : KFieldM} (hs : niceM s (u x)) (es : s' =ᶠ[hood x] fetch u s) :
    Jac u x *ᵥ divDen g' s' x = |(Jac u x).det| • divDen g s (u x) := by
  rw [← divDen_congr_left (hg.pull hu).nice eg.symm]
  have k := nice_pullDen hu hs
  have a := hu.nice.jac.det
  have e := hu.divDen_push hg hs
  rw [jac_self] at e
  rcases lt_or_gt_of_ne hu.det_ne with h|h
  · have w : (fun y => -pullDen u s y) =ᶠ[hood x] s' := by
      filter_upwards [es, a.neg.eventually_pos (neg_pos.mpr h)] with y hy hy'
      rw [hy, pullDen, fetch, flux, abs_of_neg (neg_pos.mp hy'), jac_self, neg_smul]
    rw [← (divDen_linear _).congr k.neg w, (divDen_linear _).neg k, Matrix.mulVec_neg, e,
      abs_of_neg h, neg_smul]
  · have w : pullDen u s =ᶠ[hood x] s' := by
      filter_upwards [es, a.eventually_pos h] with y hy hy'
      rw [hy, pullDen, fetch, flux, abs_of_pos hy', jac_self]
    rw [← (divDen_linear _).congr k w, e, abs_of_pos h]

end Fetch

lemma chart_jac {z} (hz : z ∈ Atlas.domain) : Jac Atlas.chart z = Atlas.chartJac z := by
  ext i j
  have k := (chart_hasDifZ hz (Pi.single j 1)).apply i
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul] at k
  exact k.difZ

lemma chart_valid {z} (hz : z ∈ Atlas.domain) : IsChartAt Atlas.chart z :=
  ⟨niceV_zoom.mpr ⟨_, chart_hol hz⟩, by rw [chart_jac hz]; zprice [chartJac_det_exact hz]⟩

lemma hood_chart {z} (hz : z ∈ Atlas.domain) : ∀ᶠ y in hood z, y ∈ Atlas.domain := by
  rw [hood_zoom]
  filter_upwards [disc_mem_nhdsZ 0] using (fun _ hy => domain_open hz hy)

lemma spread_eq {g} (h : ToricM g) {z} (hz : z ∈ Atlas.domain) :
    spread (pullG g) z = EE.Spot.pull Atlas.chart g z := by
  have e := codecG.back h (chart_maps hz)
  rw [injectG, Set.indicator_of_mem (chart_maps hz), jacAt_chart hz, project_chart hz] at e
  have k : IsUnit (Atlas.chartJac z).det := isUnit_iff_ne_zero.mpr (by zprice [chartJac_det_exact hz])
  rw [EE.Spot.pull, jac_self, chart_jac hz, EE.pull, ← e, mul_assoc, mul_assoc,
    Matrix.nonsing_inv_mul _ k, mul_one, ← mul_assoc, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul _ k, Matrix.transpose_one, one_mul]
  rfl

lemma spread_germ {g} (h : ToricM g) {z} (hz : z ∈ Atlas.domain) :
    spread (pullG g) =ᶠ[hood z] EE.Spot.pull Atlas.chart g :=
  (hood_chart hz).mono (fun _ hy => spread_eq h hy)

lemma spread_ref {z} (hz : z ∈ Atlas.domain) :
    spread ref =ᶠ[hood z] EE.Spot.pull Atlas.chart refG := by
  filter_upwards [hood_chart hz] with y hy
  rw [← spread_eq refG_local.toric hy]
  exact (pull_ref hy).symm

lemma fetch_payload (p) {z} (hz : z ∈ Atlas.domain) :
    spread (cargo p) z = fetch Atlas.chart (payload p) z := by
  change _ = flux _ (injectS (cargo p) _)
  have k : (Atlas.chartJac z).det ≠ 0 := by zprice [chartJac_det_exact hz]
  rw [chart_jac hz, injectS, Set.indicator_of_mem (chart_maps hz),
    jacAt_chart hz, project_chart hz, flux, Matrix.mul_smul, Matrix.smul_mul,
    smul_inv_smul₀ (abs_ne_zero.mpr k), mul_assoc, mul_assoc, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul _ k.isUnit, Matrix.transpose_one, mul_one,
    ← mul_assoc, Matrix.nonsing_inv_mul _ k.isUnit, one_mul]
  rfl

lemma cargo_alone (hp : Batch p) (j x)
    (ha : ∀ k, k ≠ j → ¬ Luma.Ring (pinpoint k x)) :
    cargo p x = source j (p j) x := by
  rw [cargo, Finset.sum_apply]
  exact Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun k _ hn =>
    not_ne_iff.mp (mt (source_ring (hp.packet k)) (ha k hn)))

lemma cargo_inner (hp : Batch p) {j x} (hx : Price 0 (pinpoint j x)) :
    cargo p x = source j (p j) x := by
  refine cargo_alone hp j x (fun k hn h => ?_)
  unfold pinpoint at hx
  have d : Price rVal (loc k - loc j) := cost
    ((show Price rVal (x - loc j) by zprice [hx]).sub (ring_price h)) (by abel)
  zprice [d, loc_exact hn]

lemma core_buffer {Z} (h : Luma.Core Z) : Z ∈ buffer := by
  obtain ⟨_, k, b⟩ := h
  have d : Z ⬝ᵥ Z < 25 := k.lt (Shadows.ofNat 25) (lt_trans b (by norm_num))
  simp only [dotProduct, Fin.sum_univ_two] at d
  have h₀ := mul_self_nonneg (Z 0)
  have h₁ := mul_self_nonneg (Z 1)
  intro i; apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs]
  fin_cases i
  · change Z 0 ^ 2 ≤ _; karith [d, h₁]
  · change Z 1 ^ 2 ≤ _; karith [d, h₀]

lemma zone_dom {j z} (hz : Price 0 (pinpoint j (bot2 z))) : z ∈ Atlas.domain := by
  change bot2 z ∈ thin
  simpa using halo_thin j (mem_halo hz)

private lemma seam_blank (hs : Seam w S H) {j z} (h : Luma.Core (pinpoint j (bot2 z))) :
    S (Atlas.chart z) = 0 ∧ H (Atlas.chart z) = 0 := by
  have hz := zone_dom h.price
  have y := chart_maps hz
  have s := hs.zeroS j _ (core_buffer h)
  have v := hs.zeroH j _ (core_buffer h)
  rw [place_pinpoint] at s v
  constructor
  · rw [← codecS.back (g := S) (fun y _ => hs.sourceS.toric y) y]
    simp [injectS, y, project_chart hz, pullS, s]
  · rw [← codecH.back (g := H) (fun y _ => ⟨hs.sourceH.time y, fun a => hs.sourceH.axial a y⟩) y]
    simp [injectH, y, project_chart hz, pullH, v]

section Result
variable (hp : Batch p) (hs : Seam w S H)
include hp hs

lemma global_red {j z} (hz : Luma.Core (pinpoint j (bot2 z))) :
    red (spread (actual p S H)) (spread ref) z = source j (p j) (bot2 z) := by
  have dom := zone_dom hz.price
  have hy := chart_maps dom
  have sol := solution hp hs
  have germ : 0 =ᶠ[hood z] Reduced.pullOne Atlas.chart H := by
    rw [hood_zoom]
    filter_upwards [disc_mem_nhdsZ rVal] with u hu
    have k := pinpoint_disc j _ _ (bot_disc z _ hu)
    rw [sub_self] at k
    rw [Reduced.pullOne, (seam_blank hs (hz.move k)).2, Matrix.mulVec_zero]; rfl
  refine (fetch_redDen (chart_valid dom) (sol.metric _ (tube_belt hy))
    (spread_germ (sol_local sol).toric dom) (KerrK.metric_bl (tube_outer hy))
    (spread_ref dom) (niceV_zoom.mpr ⟨_, hs.sourceH.hol _⟩) germ).trans ?_
  rw [fetch, sol.solves (tube_belt hy), Pi.add_apply, (seam_blank hs hz).1, add_zero,
    ← cargo_inner hp hz.price]
  exact (fetch_payload p dom).symm

def violation (p : Loadout) (S : KFieldM) (H : KFieldV) : KFieldV :=
  DeT.w (globalSolve p S H) refG - H

private def rawErr (g : KFieldM) (v : KFieldV) :=
  gaugeDen (vol g) g v

private lemma density_chart {x} (hx : x ∈ thin) (clear : S (point x) = 0) :
    den (spread (actual p S H)) (atX x) - cargo p x =
      fetch Atlas.chart (rawErr (globalSolve p S H) (violation p S H)) (atX x) := by
  have d := atX_dom hx
  have y := tube_belt (chart_maps d)
  have sol := solution hp hs
  have e : cargo p x = fetch Atlas.chart (payload p) (atX x) := by
    simpa [spread] using fetch_payload p d
  rw [actual, fetch_den (chart_valid d) (sol.metric _ y) (spread_germ (sol_local sol).toric d), e,
    fetch, fetch, ← flux_sub]
  have k := sol.solves y
  change S (Atlas.chart (atX x)) = 0 at clear
  rw [Pi.add_apply, clear, add_zero] at k
  rw [← k, redDen, den, sub_sub_cancel]
  rfl

omit hs in
private lemma payload_nice (y) : niceM (payload p) y :=
  niceM_zoom.mpr ⟨_, (manifest hp).reg.hol y⟩

private lemma divergence_site {q}
    (h : ∀ j Z, Luma.Ring Z → Price q (leak j (actual p S H) (source j (p j)) Z))
    {y} (hn : divDen (globalSolve p S H) (payload p) y ≠ 0) :
    Price q (divDen (globalSolve p S H) (payload p) y) ∧
    ∀ r, ExactPrice (10 * r) (radius10 hZ y) → r = 0.9 * hVal := by
  have t : y ∈ tube := by
    by_contra k
    refine hn (((divDen_linear _).congr (payload_nice hp y) ?_).trans ((divDen_linear _).zero y))
    rw [hood_zoom]
    filter_upwards [disc_mem_nhdsZ 0] with u hu
    by_contra e
    exact k (tube_open (payload_support hp e).1 (by zprice [hu]))
  obtain ⟨z, dom, rfl⟩ := chart_surj t
  have sol := solution hp hs
  have step s' (e : s' =ᶠ[hood z] spread (cargo p)) :
      Atlas.chartJac z *ᵥ divDen (spread (actual p S H)) s' z = |(Atlas.chartJac z).det| •
        divDen (globalSolve p S H) (payload p) (Atlas.chart z) := by
    rw [← chart_jac dom]
    exact fetch_div (chart_valid dom) (sol.metric _ (tube_belt t))
      (spread_germ (sol_local sol).toric dom) (payload_nice hp _)
      (e.trans ((hood_chart dom).mono (fun _ hu => fetch_payload p hu)))
  have det := chartJac_det_exact dom
  have ring : ∃ j, Luma.Ring (pinpoint j (bot2 z)) := by
    by_contra! k
    have e : (fun _ => 0) =ᶠ[hood z] spread (cargo p) := by
      rw [hood_zoom]
      filter_upwards [disc_mem_nhdsZ startWidth] with u hu
      symm; by_contra g
      obtain ⟨j, hj⟩ := cargo_ne hp g
      exact k j ((Luma.ring_iff (pinpoint_wide j _ (bot_disc z _ hu))).mp hj)
    have g := (step _ e).symm
    rw [(divDen_linear _).zero, Matrix.mulVec_zero] at g
    exact smul_ne_zero (abs_ne_zero.mpr (by zprice [det])) hn g
  obtain ⟨j, hj⟩ := ring
  have e : spread (source j (p j)) =ᶠ[hood z] spread (cargo p) := by
    rw [hood_zoom]
    filter_upwards [disc_mem_nhdsZ startWidth] with u hu
    exact (cargo_inner hp (by zprice [hj.price, pinpoint_wide j _ (bot_disc z _ hu)])).symm
  have a := h j _ hj
  rw [leak, place_pinpoint, (quiet _).hushDiv (quiet _) (y := z) (bot_atX _)] at a
  refine ⟨?_, fun _ r => core_fee t (by rw [project_chart dom]; exact hj) r⟩
  zprice +sign [step _ e, a, det, (chartJac_limited dom).price]

section Prices
omit hp hs

lemma det_close {g b : KMat 4 4} (hb : Price 0 b) (hd : ExactPrice 0 b.det)
    (h : High 0 (g - b)) : ExactPrice 0 g.det := by
  have k := Hol.id.detZ.high_sub_disc (fun _ hx => price_det (by zprice [hb, hx]))
    (show g ∈ disc 0 b from h) mem_disc_self h
  zprice [k, hd]

lemma dm_eq {g : KFieldM} {x} (h : HolAt g x) (i) :
    dm g x i = D i g x := by
  ext a b; exact ((h.hasDifZ _).entryZ a b).difZ

lemma dv_eq {g : KFieldV} {x} (h : HolAt g x) (i) :
    dv g x i = D i g x := by
  funext j; exact h.difZ_apply _ _

lemma price_vol {g : KFieldM} {x} (hd : ExactPrice 0 (g x).det) :
    ExactPrice 0 (vol g x) := exact_rt hd

lemma price_christ {u : KMat 4 4} {q} {d} (hu : Price 0 u) (hd : Price q d) :
    Price q (EE.christ u d) := by
  simp only [price_pi_iff]; intro i j k
  unfold EE.christ
  have a (l) : Price q (u i l * (d j k l + d k j l - d l j k)) := by zprice [hu, hd]
  exact (price_half.mul (Price.sum (fun _ _ => a _))).mono (by simp)

lemma price_gauge {g : KFieldM} {v x q} (hg : Price 0 (g x)) (hd : ExactPrice 0 (g x).det)
    (hdm : Price 0 (dm g x)) (hv : Price q (v x)) (hdv : Price q (dv v x)) :
    Price q (gaugeDen (vol g) g v x) := by
  have u := price_inv hg hd
  have c : Price 0 (christ g x) := price_christ u hdm
  have n (i j) : Price q (nablaCov g v x i j) := by
    unfold nablaCov EE.nablaCov
    exact ((hdv.apply i).apply j).sub (.sum (fun _ _ => by zprice [hv, c]))
  have z : Price q (symD g v x) := price_matrix_iff.mpr (fun i j =>
    (price_half.mul ((n i j).add (n j i))).mono (by simp))
  unfold gaugeDen EE.rev EE.raise
  zprice [z, u, hg, price_half, price_pair u z, price_vol hd]

end Prices

lemma actual_det {x} (hx : x ∈ thin) : ExactPrice 0 (actual p S H x).det :=
  det_close (ref_price hx) (ref_det hx) (by zprice [actual_bound hp hs hx])

private lemma cart_dm {y} (hy : y ∈ tube) : Price 0 (dm (globalSolve p S H) y) := by
  have b := tube_belt hy
  have n := (solution hp (.zero le_rfl)).hol _ b
  have g := (solution hp hs).hol _ b
  have r := refG_local.hol _ hy
  have ns := size hp (.zero le_rfl) (t := floorFee) (by zprice []) (by zprice [coarse hp])
  rw [price_pi_iff]
  intro i
  rw [dm_eq ⟨_, g⟩, D_zoom]
  have a := r.price_difZ_disc (fun _ hu => refG_price (tube_open hy hu)) mem_disc_self (price_unit i)
  have k := (n.sub (r.mono (disc_anti (by zprice [])))).price_difZ_disc
    (fun _ hu => ns.belt _ (tube_belt (tube_open hy (disc_anti (by zprice []) hu))))
    mem_disc_self (price_unit i)
  have e := (g.sub (n.mono (disc_anti hs.width))).price_difZ_disc
    (fun _ hu => diff_belt hp hs (tube_belt (tube_open hy (disc_anti (by zprice [hs.width]) hu))))
    mem_disc_self (price_unit i)
  rw [HolAt.difZ_sub ⟨_, g⟩ ⟨_, n⟩] at e
  rw [HolAt.difZ_sub ⟨_, n⟩ ⟨_, r⟩] at k
  zprice [e, k, a, hs.width]

private lemma chart_bound {x q} (hx : x ∈ thin) (clear : S (point x) = 0)
    (hv : Price q (violation p S H (point x)))
    (hdv : Price q (dv (violation p S H) (point x))) :
    Price q (den (spread (actual p S H)) (atX x) - cargo p x) := by
  have hy := point_tube hx
  have k := (size hp hs (t := floorFee) (by zprice []) (by zprice [coarse hp])).belt _ (tube_belt hy)
  have b := refG_price hy
  have m : Price q (rawErr (globalSolve p S H) (violation p S H) (point x)) :=
    price_gauge (by zprice [k, b]) (det_close b (refG_det hy) (by zprice [k])) (cart_dm hp hs hy) hv hdv
  rw [density_chart hp hs hx clear, fetch, chart_jac (atX_dom hx)]
  change Price q (flux (Mer.jac x) (rawErr _ _ (point x)))
  have d := jac_det hx
  unfold flux
  zprice [m, d, price_inv (jac_price hx) d]

lemma gain {q} (hs' : Set.EqOn (divDen (globalSolve p S H) S) 0 kBelt)
    (h : ∀ j Z, Luma.Ring Z → Price q (leak j (actual p S H) (source j (p j)) Z)) :
    GaugeGain p H (globalSolve p S H) q := by
  have v : KX hZ (q + 0.45 * hVal) (violation p S H) := by
    apply LightTheory.gauge (light hp hs)
    intro y hy r hr
    change Price _ (divDen (globalSolve p S H) (fun x => payload p x + S x) y)
    rw [(divDen_linear _).add (payload_nice hp y) (niceM_zoom.mpr ⟨_, hs.sourceS.hol y⟩), hs' hy,
      Pi.zero_apply, add_zero]
    by_cases e : divDen (globalSolve p S H) (payload p) y = 0
    · rw [e]; exact .zero
    obtain ⟨d, k⟩ := divergence_site hp hs h e
    zprice [d, k _ hr]
  refine ⟨?_, ?_, v.bound⟩
  · intro j Z hz
    have hx := halo_thin j (buffer_halo hz)
    have hy := point_tube hx
    have b := tube_belt hy
    have n : HolAt (violation p S H) (point (place j Z)) :=
      (niceV_zoom.mp (((solution hp hs).metric _ b).reduced.w_nice
        (KerrK.metric_bl (tube_outer hy)))).sub ⟨_, hs.sourceH.hol _⟩
    rw [miss, ← cargo_inner hp (show Price 0 (pinpoint j (place j Z)) by
      rw [pinpoint_place]; exact price_buffer hz)]
    apply chart_bound hp hs hx (hs.zeroS _ _ hz) (v.bound _ b)
    rw [price_pi_iff]
    intro i
    rw [dv_eq n]
    exact (v.der i).bound _ b
  · intro y _
    by_cases e : divDen (globalSolve p S H) (payload p) y = 0
    · rw [e]; exact .zero
    exact (divergence_site hp hs h e).1

lemma exact_disk [CupTheory] {j c b} (hc : Solo S j c b)
    (hw : Set.EqOn (DeT.w (globalSolve p S H) refG) H kBelt)
    (Z) (hz : Z ∈ c.area b) :
    miss j (actual p S H) (source j (p j)) Z = 0 := by
  have hx := halo_thin j (hc.good.area_halo hz)
  have hy := point_tube hx
  have e : (fun _ => 0) =ᶠ[hood (point (place j Z))] violation p S H := by
    rw [hood_zoom]
    filter_upwards [disc_mem_nhdsZ 0] with y hy'
    exact (sub_eq_zero.mpr (hw (tube_belt (tube_open hy hy')))).symm
  rw [miss, ← cargo_alone hp _ _ (hc.apart _ hz)]
  apply zero_of_price
  intro q
  apply chart_bound hp hs hx (hc.clear _ hz)
  · rw [← hood_self e]; exact .zero
  · rw [← dv_congr (niceV_zoom.mpr (.const _)) e, dv_const]; exact .zero

end Result

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Forge
