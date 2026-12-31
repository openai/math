module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.Clasp.Frame
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.CoordinatesForWinding
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Models
public import OAI.Analysis.IncompressibleFlow.AmbientExtension.Ambient.Extend


open OAI.Analysis.Calculus.Gevrey OAI.Analysis.IncompressibleFlow.AmbientExtension
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.VortexWinding.Clasp

open Set Filter
open scoped Real Topology

/-! ## Resizing the bars -/

section

open Ambient

/-- The linear return chart in the cavity. We allow a quarter turn to exchange axes
between successive steps. -/
def returnMap (a u v z : ℝ) (p : R3) := Coil.spin z (vec (a * p 0) (p 1 / u) (p 2 / v))

namespace Resize

variable {p q i : R3} {δ a u v t ε : ℝ} {f g R : R3 → R3}

structure Fits (δ a u v : ℝ) : Prop where
  v_pos : 0 < v
  v_le : v ≤ u
  u_le : u ≤ 0.01
  v_small : v < δ / 4
  a_pos : 0 < a
  a_le : a ≤ v

/-- Bar parameter: the closed cavity. A bar has this *entire*
height at entry and these entire plane coordinates at exit (up to rotation);
other widths are smaller. Thus resizing the affine bar images
doesn't require any further return geometry on the edges. -/
def key : Set R3 := {p | |p 0| ≤ 1 ∧ level p ≤ -1}

def lower : Set R3 := {p | level p < -1}
def upper : Set R3 := {p | level p < -(1 / 2)} ∩ {p | |p 0| < 1}

theorem compact : IsCompact key :=
  isCompact_disk.of_isClosed_subset (isClosed_cylinder (-1)) fun _ hp =>
    ⟨hp.1, hp.2.trans (by norm_num)⟩

theorem open_lower : IsOpen lower := isOpen_lt continuous_level continuous_const
theorem open_upper : IsOpen upper := (isOpen_lt continuous_level continuous_const).inter
  (isOpen_lt (by fun_prop) continuous_const)

theorem lower_disk (h : Patch lower axial f) : MapsTo f disk disk := by
  intro p hp
  by_cases hn : p ∈ lower
  · exact ⟨by rw [h.ax_eq]; exact hp.1, le_trans (le_of_lt (h.maps hn)) (by norm_num)⟩
  · rwa [h.eq hn]

theorem modify {D E} (h : Winds R f) (hD : Patch lower axial D)
    (hE : Patch upper level E) : Winds R (E ∘ f ∘ D) where
  toGood := by
    have hd := hD.good fun _ hp hn =>
      (show ¬ level _ < -1 by rw [level_eq_zero_of_mem_rail hp]; norm_num) hn
    have he := hE.good fun _ hp hn =>
      (show ¬ level _ < -(1 / 2) by rw [level_eq_zero_of_mem_rail hp]; norm_num) hn.1
    exact he.comp (h.toGood.comp hd)
  maps p hp := by
    have hU : upper ⊆ {p : R3 | |p 0| < 1 ∧ level p < 1} :=
      fun _ hp => ⟨hp.2, hp.1.trans (by norm_num)⟩
    exact (hE.mono hU).maps (h.maps _ (lower_disk hD hp))
  eq p hp := by
    have hc := volumeCoordinates_mem_room hp
    have hd : volumeCoordinates p ∉ lower := (abs_le.mp hc.2).1.not_gt
    have he : f (volumeCoordinates p) ∉ upper := fun hn => (h.gap hc).not_gt hn.1
    have hd' : (E ∘ f ∘ D) =ᶠ[𝓝 (volumeCoordinates p)] f :=
      ((hD.fix hd).fun_comp (E ∘ f)).trans ((hE.fix he).comp_tendsto (h.gev _).continuousAt)
    exact (hd'.comp_tendsto continuous_volumeCoordinates.continuousAt).trans (h.eq _ hp)
  continuous := h.continuous
  winds := h.winds

/-- Bar's embedding into the input disk. -/
def entry (i : R3) (u v : ℝ) (p : R3) :=
  vec (p 0) (i 1 / 2 + u * p 1) (i 2 / 2 + v * p 2)

/-- Its embedding into the output disk. -/
def exit (h a z : ℝ) (p : R3) :=
  Coil.spin z (vec (h + a * p 0) (p 1) (p 2))

variable {h z : ℝ}

theorem exit_level : level (exit h a z p) = level p := by rw [exit, level_spin]; rfl

theorem entry_exit (hu : 0 < u) (hv : 0 < v) (a z h) :
    exit h a z p - exit h a z q = returnMap a u v z (entry i u v p - entry i u v q) := by
  rw [exit, exit, returnMap, ← map_sub]
  congr 1
  apply vec_ext <;> simp [entry, mul_sub, sub_div, hu.ne', hv.ne']

theorem abs_mul_bound {a x : ℝ} (ha : 0 < a) (hx : |x| ≤ 1) : |a * x| ≤ a := by
  rw [abs_mul, abs_of_pos ha]
  exact mul_le_of_le_one_right ha.le hx

theorem entry_maps (hi : rho i ≤ 0.97 ^ 2)
    (hu : u ∈ Ioc 0 0.01) (hv : v ∈ Ioc 0 0.01) (hδ : v < δ / 4) :
    MapsTo (entry i u v) key (lower ∩ {p | |p 2 - i 2 / 2| < δ / 4}) := by
  intro p hp
  obtain ⟨h1, h2⟩ := coord_le_of_rho (by norm_num) hi
  obtain ⟨hp1, hp2⟩ := coord_le_of_rho zero_le_one
    ((cavity_bound hp.2).le.trans (by norm_num))
  have hu' := abs_mul_bound hu.1 hp1
  have hv' := abs_mul_bound hv.1 hp2
  have hr : rho (entry i u v p) ≤ 0.495 ^ 2 + 0.495 ^ 2 := by
    apply rho_le_of_coord <;> simp [entry]
    all_goals
      apply (abs_add_le ..).trans
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hu.2, hv.2]
  constructor
  · change π * (rho (entry i u v p) - 1) < -1
    nlinarith only [hr, Real.two_le_pi]
  · simpa [entry] using hv'.trans_lt hδ

theorem exit_maps (hh : |h| < 1 / 2)
    (ha : a ∈ Ioc 0 0.01) (hδ : a < δ / 2) :
    MapsTo (exit h a z) key (upper ∩ {p | |p 0 - h| < δ / 2}) := by
  intro p hp
  have he := abs_mul_bound ha.1 hp.1
  refine ⟨⟨(exit_level.trans_le hp.2).trans_lt (by norm_num), ?_⟩, ?_⟩
  · suffices |h + a * p 0| < 1 by simpa [exit]
    exact (abs_add_le h _).trans_lt (by linarith [ha.2])
  · simpa [exit] using he.trans_lt hδ

theorem slab_affine {K U : Set R3} (z : ℝ) (c : R3) {a b d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hm : MapsTo f K U)
    (e : ∀ p, f p = Coil.spin z (c + axes a b d p)) :
    (∀ p ∈ K, 0 < detD f p) ∧ InjOn f K ∧ MapsTo f K U := by
  let L := (Coil.spin z).toLinearIsometry.toContinuousLinearMap * matDiag ![a, b, d]
  have hl : 0 < L.det := by
    rw [mat_det_mul, Coil.det_spin, det_matDiag]
    simp [Fin.prod_univ_succ]
    positivity
  refine and_assoc.mp ⟨?_, hm⟩
  rw [show f = fun p => Coil.spin z c + L p by funext p; rw [e, map_add, axes_eq]; rfl]
  exact ⟨fun p _ => by rwa [detD, (L.hasFDerivAt.const_add _).fderiv],
    fun _ _ _ _ h => (invertible_det hl.ne').injective (add_left_cancel h)⟩

@[fun_prop] theorem gAt_exit {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a z : X → ℝ} {p : X → R3} {x : X} (ha : GevreyAt a x) (hz : GevreyAt z x) (hp : GevreyAt p x) :
    GevreyAt (fun x => exit h (a x) (z x) (p x)) x := by simp only [exit, Coil.spin_apply]; fun_prop

theorem Fits.entry_patch (k : Fits δ a u v) (hg : Span g δ) (he : ε ∈ Ioc 0 a) :
    ∃ D, Patch lower axial D ∧ ∀ i ∈ hits g, ∀ p ∈ key,
      D ∘ entry i u v =ᶠ[𝓝 p] entry i (ε / 2) (ε / 2) := by
  have sj := slabs (r := axial) (H := fun i t => entry i (mix t u (ε / 2)) (mix t v (ε / 2)))
    hg.finite open_lower (fun p => p 2) (fun i => i 2 / 2) (δ / 2) (by fun_prop)
    (fun _ hi _ hj ne => by
      dsimp
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      gcongr; exact (hg.sep hi hj ne).1)
    (fun _ => compact) (by intro i x; unfold Function.uncurry entry; fun_prop)
  simp only [mix_zero, mix_one, show δ / 2 / 2 = δ / 4 by ring] at sj
  refine sj ?_ (fun _ _ _ _ => rfl)
  intro i hi t ht
  have he' : ε / 2 ∈ Ioc 0 v := ⟨half_pos he.1, (half_le_self he.1.le).trans (he.2.trans k.a_le)⟩
  have hb := k.v_le.trans k.u_le
  have hu : mix t u (ε / 2) ∈ Ioc 0 0.01 :=
    mix_mem (convex_Ioc ..) ht ⟨k.v_pos.trans_le k.v_le, k.u_le⟩ ⟨he'.1, he'.2.trans hb⟩
  have hv : mix t v (ε / 2) ∈ Ioc 0 v := mix_mem (convex_Ioc ..) ht ⟨k.v_pos, le_rfl⟩ he'
  refine slab_affine 0 (vec 0 (i 1 / 2) (i 2 / 2)) one_pos hu.1 hv.1
    (entry_maps (hg.inside _ hi) hu ⟨hv.1, hv.2.trans hb⟩ (hv.2.trans_lt k.v_small)) ?_
  intro; apply vec_ext <;> simp [entry, axes, Coil.spin_zero]

theorem Fits.exit_patch (k : Fits δ a u v) (hg : Span g δ) (he : ε ∈ Ioc 0 a) (z) :
    ∃ E, Patch upper level E ∧ ∀ i ∈ hits g, ∀ p ∈ key,
      E ∘ exit (g i 0) ε 0 =ᶠ[𝓝 p] exit (g i 0) a z := by
  have sj := slabs (r := level) (H := fun i t => exit (g i 0) (mix t ε a) (t * z))
    hg.finite open_upper (fun p => p 0) (fun i => g i 0) δ (by fun_prop)
    (fun _ hi _ hj ne => (hg.sep hi hj ne).2)
    (fun _ => compact) (by intro i x; unfold Function.uncurry; fun_prop)
  simp only [mix_zero, mix_one, zero_mul, one_mul] at sj
  refine sj ?_ (fun _ _ _ _ => exit_level.trans exit_level.symm)
  intro i hi t ht
  have ha : mix t ε a ∈ Ioc 0 a := mix_mem (convex_Ioc ..) ht he ⟨k.a_pos, le_rfl⟩
  have hv := ha.2.trans k.a_le
  refine slab_affine (t * z) (vec (g i 0) 0 0) ha.1 one_pos one_pos
    (exit_maps (hg.bounds _ hi.1).1 ⟨ha.1, (hv.trans k.v_le).trans k.u_le⟩
      (hv.trans_lt (by linarith only [hg.δ_pos, k.v_small]))) ?_
  intro p
  unfold exit
  congr 1
  apply vec_ext <;> simp [axes]

/-- Same room prescription, new return shape. In a return, recover
the parameter by reading old entry height and old exit plane coordinates. -/
theorem Fits.resize (k : Fits δ a u v) (hg : Span g δ) (he : ε ∈ Ioc 0 a)
    (ht : Thin g ε f) (hw : Winds R f) (z) :
    ∃ F, CompleteStep R (returnMap a u v z) F := by
  obtain ⟨D, hD, hd⟩ := k.entry_patch hg he
  obtain ⟨E, hE, he⟩ := k.exit_patch hg he z
  refine ⟨E ∘ f ∘ D, modify hw hD hE, fun p hp hy => ?_⟩
  simp only [Function.comp_apply, hE.fiber] at hy
  have hdp := lower_disk hD hp
  obtain ⟨i, hi, hb⟩ := ht.bar _ hdp hy
  let w (q : R3) := vec (D q 0) (f (D q) 1) (f (D q) 2)
  have hk : w p ∈ key := ⟨hdp.1, hy⟩
  have hc : GevreyAt w p := by
    have h₁ := hD.gev p
    have h₂ := ht.gev (D p)
    unfold w
    fun_prop
  have hf : ∀ᶠ q in 𝓝 p,
      entry i u v (w q) = q ∧ exit (g i 0) a z (w q) = E (f (D q)) := by
    filter_upwards [(hD.gev _).continuousAt.eventually hb,
      hc.continuousAt.eventually (hd _ hi _ hk), hc.continuousAt.eventually (he _ hi _ hk)]
      with q hq hdq heq
    refine ⟨hD.bij.injective (hdq.trans ?_), heq.symm.trans (congrArg E ?_)⟩
    · exact vec_ext rfl hq.2.1.symm hq.2.2.symm
    · simp [exit, w, Coil.spin_zero, ← hq.1]
  obtain ⟨hdp', hep⟩ := hf.self_of_nhds
  filter_upwards [hf] with q hq
  simp only [Function.comp_apply, ← hq.2, ← hep]
  rw [entry_exit (i := i) (k.v_pos.trans_le k.v_le) k.v_pos, hq.1, hdp']

end Resize

theorem Packing.completeStep {m : ℕ} {x y D a u v : ℝ}
    (h : Packing m x y) (hD : Spacing D)
    (k : Resize.Fits (0.05 * (D / turns m)) a u v) (z) :
    ∃ f, CompleteStep (ribbon m x y 1) (returnMap a u v z) f := by
  obtain ⟨g, hg, ht⟩ := h.winds hD
  obtain ⟨ε, ⟨f, hf, hw⟩, he⟩ := (ht.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT k.a_pos))).exists
  exact k.resize hg he hf hw z

end

/-! ## The raw Single step: conclusion

Compose the anisotropic ribbons with the two rates; the quarter turns give
the desired rates in the cavity. -/

variable {D b B : ℝ} {i j m : ℕ}

/-- Scale choices for one primitive. The constants b and B square at composition. -/
structure Scales (D b B : ℝ) : Prop where
  spacing : Spacing D
  b_large : 100000 ≤ b
  B_large : 100 ≤ B
  b_gap : 100000 / b < D
  B_gap : 1 / B < 0.05 * D / 4
  slope (m z) : ‖deriv (offset m) z‖ ≤ B * turns m

namespace Scales

theorem b_pos (h : Scales D b B) : 0 < b := lt_of_lt_of_le (by norm_num) h.b_large
theorem B_pos (h : Scales D b B) : 0 < B := lt_of_lt_of_le (by norm_num) h.B_large

theorem turns_pos (m) : 0 < (turns m : ℝ) := zero_lt_one.trans_le (turns_ge m)

theorem pack (h : Scales D b B) (hi : 1 ≤ (i : ℝ)) (hj : 1 ≤ (j : ℝ))
    (he : i = turns m ∨ j = turns m) : Packing m (1 / (b * i)) (1 / (b * j)) := by
  have h1 (n : ℝ) (hn : 1 ≤ n) : 1 / (b * n) ∈ Ioc 0 0.00001 := by
    have hbn := h.b_large.trans (le_mul_of_one_le_right h.b_pos.le hn)
    exact ⟨one_div_pos.mpr (by linarith), (one_div_le_one_div_of_le (by norm_num) hbn).trans
      (by norm_num)⟩
  refine ⟨(h1 _ hi).1, (h1 _ hj).1, (h1 _ hi).2, (h1 _ hj).2, D, h.spacing, ?_⟩
  refine lt_of_le_of_lt ?_ h.b_gap
  apply le_trans (b := (turns m : ℝ) * (100000 * (1 / (b * turns m))))
  · apply mul_le_mul_of_nonneg_left _ (turns_pos m).le
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rcases he with rfl | rfl
    · exact min_le_left ..
    · exact min_le_right ..
  · apply le_of_eq
    rw [div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _ (turns_pos m).ne']
    ring

theorem resize (h : Scales D b B) (m) :
    Resize.Fits (0.05 * (D / turns m)) (1 / (b ^ 2 * B ^ 2 * turns m)) (1 / B)
      (1 / (B * turns m)) := by
  have hb := h.b_pos
  have hB := h.B_pos
  have hm := turns_pos m
  refine ⟨by positivity, ?_, ?_, ?_, by positivity, ?_⟩
  · exact one_div_le_one_div_of_le hB (le_mul_of_one_le_right hB.le (turns_ge m))
  · exact (one_div_le_one_div_of_le (by norm_num) h.B_large).trans (by norm_num)
  · rw [div_mul_eq_div_div]
    exact (div_lt_div_of_pos_right h.B_gap hm).trans_eq (by ring)
  · apply one_div_le_one_div_of_le (mul_pos hB hm)
    apply mul_le_mul_of_nonneg_right _ hm.le
    have h1 : B ≤ B ^ 2 := by nlinarith [h.B_large]
    exact h1.trans (le_mul_of_one_le_left (by positivity) (by nlinarith [h.b_large]))

def bar (b B : ℝ) (m : ℕ) := returnMap (1 / (b ^ 2 * B ^ 2 * turns m)) (1 / B) (1 / (B * turns m))

theorem step (h : Scales D b B) (hi : 1 ≤ (i : ℝ)) (hj : 1 ≤ (j : ℝ))
    (he : i = turns m ∨ j = turns m) (hm : i * j = turns m) (z) :
    ∃ f, CompleteStep (coil b i j (offset m)) (bar b B m z) f := by
  rw [← funext (ribbon_end hm b)]
  exact (h.pack hi hj he).completeStep h.spacing (h.resize m) z

theorem bar_comp (b B i j) :
    (bar b B i (-1 / 4)) ∘ (bar b B j (1 / 4)) =
    barLin (b ^ 2) (B ^ 2) (turns i) (turns j) := by
  funext p
  apply vec_ext <;>
    simp [bar, returnMap, Coil.spin_apply, barLin, -one_div,
      show 2 * π * (1 / 4) = π / 2 by ring, show 2 * π * (-1 / 4) = -(π / 2) by ring]
  all_goals simp [div_eq_mul_inv, ← inv_pow]; ring

def trim (b : ℝ) (i : ℕ) (x : R2) : R2 := !₂[x 0 / (b * turns i), x 1 / b]

def drift (b : ℝ) (i j : ℕ) (z : ℝ) :=
  trim b i (offset j z) + offset i (turns j * z)

theorem coil_comp (b i j) :
    (coil b (turns i) 1 (offset i)) ∘ (coil b 1 (turns j) (offset j)) =
    coil (b ^ 2) (turns i) (turns j) (drift b i j) := by
  funext p
  apply vec_ext <;> simp [coil, drift, trim, div_eq_mul_inv, ← inv_pow] <;> ring

theorem gev_drift (b i j) : LocallyGevrey (drift b i j) := by
  intro z
  have hi := gev_offset i
  have hj := gev_offset j
  unfold drift trim
  fun_prop

theorem periodic_drift (b i j) : Function.Periodic (drift b i j) 1 := by
  intro z
  rw [drift, mul_add, periodic_offset j z, (periodic_offset i).nat_mul]
  rfl

theorem mark_drift (b i j) : ∀ᶠ z in 𝓝 (0 : ℝ), drift b i j z = 0 := by
  have ht : Tendsto (fun z : ℝ => turns j * z) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using tendsto_id (α := ℝ) (x := 𝓝 0) |>.const_mul (turns j : ℝ)
  filter_upwards [eventually_offset j, ht.eventually (eventually_offset i)] with z hj hi
  rw [drift, hj, hi]
  ext k; fin_cases k <;> simp [trim]

theorem norm_trim (h : Scales D b B) (i) (x : R2) : ‖trim b i x‖ ≤ ‖x‖ := by
  have hb : 1 ≤ b := by linarith [h.b_large]
  have hi := one_le_mul_of_one_le_of_one_le hb (turns_ge i)
  have hs (a : ℝ) {c : ℝ} (hc : 1 ≤ c) : (a / c) ^ 2 ≤ a ^ 2 := by
    rw [div_pow]
    exact div_le_self (sq_nonneg _) (one_le_pow₀ hc)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, trim] using
    add_le_add (hs (x 0) hi) (hs (x 1) hb)

theorem norm_drift (h : Scales D b B) (i j z) : ‖drift b i j z‖ ≤ 0.2 :=
  (norm_add_le ..).trans ((add_le_add ((h.norm_trim ..).trans (norm_offset j z))
    (norm_offset i _)).trans (by norm_num))

private def trimL (b : ℝ) (i : ℕ) : R2 →L[ℝ] R2 :=
  LinearMap.toContinuousLinearMap {
    toFun := trim b i
    map_add' := fun _ _ => by ext j; fin_cases j <;> simp [trim, add_div]
    map_smul' := fun _ _ => by ext j; fin_cases j <;> simp [trim, mul_div_assoc] }

theorem slope_drift (h : Scales D b B) (i j z) :
    ‖deriv (drift b i j) z‖ ≤ B ^ 2 * turns i * turns j := by
  have hd := (((trimL b i).hasFDerivAt.comp_hasDerivAt z
    ((gev_offset j) z).differentiableAt.hasDerivAt).add
    (((gev_offset i) _).differentiableAt.hasDerivAt.scomp z
      ((hasDerivAt_id' z).const_mul (turns j : ℝ))))
  change HasDerivAt (drift b i j) _ _ at hd
  rw [hd.deriv, mul_one]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (turns_pos j).le]
  refine (add_le_add ((h.norm_trim ..).trans (h.slope j z))
    (mul_le_mul_of_nonneg_left (h.slope i _) (turns_pos j).le)).trans ?_
  have hb := h.B_pos
  calc
    _ ≤ B * (turns i) * turns j + (turns j : ℝ) * (B * turns i) := by
      gcongr; exact le_mul_of_one_le_right hb.le (turns_ge i)
    _ = (2 * B) * (turns i) * turns j := by ring
    _ ≤ _ := by gcongr; nlinarith [h.B_large]

theorem raw (h : Scales D b B) (i j : ℕ) :
    ∃ c f, SingleRaw (b ^ 2) (B ^ 2) (turns i) (turns j) c f := by
  obtain ⟨f, hf⟩ := h.step (i := 1) (by norm_num) (turns_ge j) (.inr rfl)
    (one_mul _) (1 / 4)
  obtain ⟨g, hg⟩ := h.step (j := 1) (turns_ge i) (by norm_num) (.inl rfl)
    (mul_one _) (-1 / 4)
  have k := hg.comp hf
  rw [coil_comp, bar_comp] at k
  exact ⟨drift b i j, g ∘ f, by nlinarith [h.b_large], by nlinarith [h.B_large],
    Nat.succ_pos _, Nat.succ_pos _, fun _ _ => k.gev _, k.bij.injective.injOn,
    fun _ _ => k.pos _, k.maps, fun _ _ => k.rail_iff _, k.eq,
    fun p hp hy => (k.bar p hp hy).mono fun q hq => sub_eq_iff_eq_add'.mp hq,
    gev_drift b i j, periodic_drift b i j, fun z => (h.norm_drift i j z).trans (by norm_num),
    mark_drift b i j, h.slope_drift i j⟩

end Scales

public theorem exists_raw : ∃ B ≥ 1, ∀ᶠ b in atTop, ∀ d e : ℕ, Odd d → Odd e →
    ∃ c f, SingleRaw b B d e c f := by
  obtain ⟨D, hD⟩ := exists_spacing
  have hDp := hD.pos
  have hB : ∀ᶠ B in atTop, 1 / B < 0.05 * D / 4 :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually (gt_mem_nhds (by positivity))
  obtain ⟨C, hC⟩ := slope_offset
  obtain ⟨B, ⟨hBg, hB⟩, hc⟩ :=
    ((hB.and (eventually_ge_atTop 100)).and (eventually_ge_atTop C)).exists
  refine ⟨B ^ 2, by nlinarith, ?_⟩
  have hg : ∀ᶠ b in atTop, 100000 / √b < D :=
    (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop).eventually (gt_mem_nhds hDp)
  filter_upwards [hg, eventually_ge_atTop 0,
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop 100000)] with b hbg hb hb'
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  have h : Scales D (√b) B := ⟨hD, hb', hB, hbg, hBg, fun m z =>
    (hC m z).trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩
  obtain ⟨c, f, hf⟩ := h.raw i j
  rw [Real.sq_sqrt hb] at hf
  exact ⟨_, _, hf⟩

end VorticityPreparation.VortexWinding.Clasp

/-!
## Final volume correction of Single

Let D be the full disk, H the solid torus ("room"). The raw embedding has
the right determinant near H and near points mapping into the central cavity.
We may thus postcompose within the room outside the image of H and off
the access rail. This region is connected and has ample room.
-/

open Set Function Filter _root_.MeasureTheory
open scoped Real Topology Pointwise

namespace VorticityPreparation.VortexWinding

open Ambient Clasp
open scoped FastVector

variable {U : Set R3}

/-- Local connectivity around deleted points. -/
private theorem dense_patch {A} (hc : IsPreconnected U) (hs : A ⊆ U)
    (hp : ∀ x ∈ U, ∀ N ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ N ∧ IsConnected (V ∩ A)) :
    IsPreconnected A := by
  have hd : U ⊆ closure A := by
    intro x hx
    rw [mem_closure_iff_nhds]
    intro N hN
    obtain ⟨V, -, hsub, h⟩ := hp x hx N hN
    exact h.nonempty.mono (inter_subset_inter_left _ hsub)
  rw [isPreconnected_closed_iff]
  intro u v hu hv huv hnu hnv
  have hsub : U ⊆ closure (A ∩ u) ∪ closure (A ∩ v) := by
    rwa [← closure_union, ← inter_union_distrib_left, inter_eq_self_of_subset_left huv]
  obtain ⟨x, hx, hxu, hxv⟩ := isPreconnected_closed_iff.mp hc _ _
    isClosed_closure isClosed_closure hsub
    (hnu.mono fun _ h => ⟨hs h.1, subset_closure h⟩)
    (hnv.mono fun _ h => ⟨hs h.1, subset_closure h⟩)
  obtain ⟨V, hV, -, -, hp⟩ := hp x hx _ univ_mem
  have he {t} (h : x ∈ closure (A ∩ t)) : (V ∩ A ∩ t).Nonempty := by
    rw [inter_assoc]
    exact mem_closure_iff_nhds.mp h V hV
  exact (isPreconnected_closed_iff.mp hp _ _ hu hv
    (inter_subset_right.trans huv) (he hxu) (he hxv)).mono fun _ h => ⟨h.1.2, h.2⟩

private theorem delete_rail (ho : IsOpen U) (hc : IsPreconnected U) :
    IsPreconnected (U \ rail) := by
  apply dense_patch hc sdiff_subset
  intro p hp N hN
  let v (x : ℝ × ℝ × ℝ) := vec x.1 x.2.1 x.2.2
  let c (p : R3) := (p 0, p 1, p 2)
  have hv : Continuous v := by unfold v; fun_prop
  have hc' : Continuous c := by unfold c; fun_prop
  have he : v (c p) = p := vec_eta p
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (hv.tendsto (c p) (by rw [he]; exact inter_mem hN (ho.mem_nhds hp)))
  have hs : c ⁻¹' Metric.ball (c p) r ⊆ N ∩ U := fun x hx => vec_eta x ▸ hsub (show c x ∈ _ from hx)
  refine ⟨_, (hc'.tendsto p) (Metric.ball_mem_nhds _ hr), hs.trans inter_subset_left, ?_⟩
  let b i := Metric.ball (p i) r
  rw [← inter_sdiff_assoc, inter_eq_self_of_subset_left (hs.trans inter_subset_right)]
  have hi : c ⁻¹' Metric.ball (c p) r \ rail =
      v '' (b 0 ×ˢ ((b 1 ×ˢ b 2) \ ({1} ×ˢ {0}))) := by
    unfold c
    rw [← ball_prod_same, ← ball_prod_same]
    ext x
    constructor
    · rintro ⟨⟨h₁, h₂⟩, hx⟩
      exact ⟨c x, ⟨h₁, h₂, hx⟩, vec_eta x⟩
    · rintro ⟨x, ⟨h₁, h₂, hx⟩, rfl⟩
      exact ⟨⟨h₁, h₂⟩, hx⟩
  have hb i : IsConnected (b i) := (convex_ball _ _).isConnected (Metric.nonempty_ball.mpr hr)
  have hn i y : (b i \ {y}).Nonempty := by
    by_cases he : p i = y
    · subst y
      exact (show b i \ {p i} ∈ 𝓝[≠] (p i) from
        inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr))
          self_mem_nhdsWithin) |> Filter.nonempty_of_mem
    · exact ⟨_, Metric.mem_ball_self hr, he⟩
  rw [hi]
  obtain ⟨x, hx⟩ := hn 1 1
  refine IsConnected.image ((hb 0).prod ?_) _ hv.continuousOn
  exact ⟨⟨(x, p 2), ⟨hx.1, Metric.mem_ball_self hr⟩, fun h => hx.2 h.1⟩,
    prod_ring (hb 1).2 (hb 2).2 (hn _ _) (hn _ _)⟩

private theorem room_collar {V} (ho : IsOpen V) (hs : room ⊆ V) :
    ∃ a > 1, a ≤ π ∧ MapsTo volumeCoordinates (tube a a) V := by
  have h : ∀ᶠ a in 𝓝 (1 : ℝ), ∀ x ∈ cell 1 1, volumeCoordinates (squeeze a x) ∈ V := by
    apply isCompact_cell.eventually_forall_of_forall_eventually
    intro x hx
    have hm := hs (volumeCoordinates_mem_room (cell_subset_ctube hx))
    have hc : Continuous (uncurry squeeze) := by unfold uncurry squeeze; fun_prop
    exact (continuous_volumeCoordinates.comp hc).continuousAt.eventually (ho.mem_nhds (by simpa))
  have hg : ∀ᶠ a in 𝓝[>] (1 : ℝ), a ∈ Ioc 1 π := Ioc_mem_nhdsGT (by linarith [Real.two_le_pi])
  obtain ⟨a, ⟨ha, ha'⟩, he⟩ := (hg.and (h.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨a, ha, ha', fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := exists_add_period_mem_cell hx
  rw [← volumeCoordinates_add_period x k]
  generalize x + period k = x at hk ⊢
  have hp := one_pos.trans ha
  rw [← show squeeze a (squeeze a⁻¹ x) = x by simp [squeeze, hp.ne']]
  refine he _ ⟨?_, ?_, hk.2.2⟩ <;>
    simp [squeeze, abs_of_pos hp, inv_mul_le_iff₀ hp, hk.1, hk.2.1]

private theorem chamber_conn : IsPreconnected chamber := by
  have hc : Convex ℝ (tube 1 1) := by
    intro x hx y hy a b ha hb hab
    exact ⟨abs_lt.mpr (convex_Ioo _ _ (abs_lt.mp hx.1) (abs_lt.mp hy.1) ha hb hab),
      abs_lt.mpr (convex_Ioo _ _ (abs_lt.mp hx.2) (abs_lt.mp hy.2) ha hb hab)⟩
  rw [show chamber = volumeCoordinates '' tube 1 1 from
    (image_volumeCoordinates_tube one_lt_pi.le).symm]
  exact hc.isPreconnected.image _ continuous_volumeCoordinates.continuousOn

private def workspace (f : R3 → R3) :=
  (chamber \ (f '' room)) \ rail

variable {b B : ℝ} {d e : ℕ} {c : ℝ → R2} {f : R3 → R3}
  (hf : SingleRaw b B d e c f)

include hf

private theorem base_open : IsOpen (chamber \ (f '' room)) :=
  isOpen_chamber.sdiff (isCompact_room.image_of_continuousOn
    (hf.gev.continuousOn.mono room_subset_disk)).isClosed

private theorem work_open : IsOpen (workspace f) :=
  (base_open hf).sdiff isClosed_rail

/-- Remove an embedded torus and then a line from the open chamber. -/
private theorem work_conn : IsPreconnected (workspace f) := by
  have hr : Regular room chamber f := by
    refine ⟨hf.gev.mono room_subset_disk, fun x hx => hf.det_pos x (room_subset_disk hx),
      hf.inj.mono room_subset_disk, fun x hx => ?_⟩
    have h := hf.maps_room x hx
    exact ⟨h.1.trans (by norm_num), h.2.trans (by norm_num)⟩
  obtain ⟨V, hV, hRV, hr⟩ := hr.collar isCompact_room isOpen_chamber
  obtain ⟨a, ha, ha', hs⟩ := room_collar hV hRV
  have hc := volumeCoordinates_chart (a := a) ha'
  have ht : TubeChart a a (f ∘ volumeCoordinates) := by
    refine ⟨hr.gev.comp hc.gev hs, fun x hx => ?_, fun x hx y hy =>
      (hr.inj.eq_iff (hs hx) (hs hy)).trans (hc.eq x hx y hy)⟩
    change 0 < detD _ _
    rw [detD_comp (hr.gev _ (hs hx)) (hc.gev _ hx)]
    exact mul_pos (hr.det _ (hs hx)) (hc.det _ hx)
  apply delete_rail (base_open hf)
  rw [room_eq_image, ← image_comp]
  exact ht.delete zero_le_one zero_le_one ha ha chamber_conn
    (hr.maps.comp hs).image_subset

omit hf

private theorem work_compact : IsCompact (closure (workspace f)) :=
  isCompact_room.of_isClosed_subset isClosed_closure
    (closure_minimal (fun _ hx => ⟨hx.1.1.1.le, hx.1.1.2.le⟩) isCompact_room.isClosed)

/-- Fixed mass sink, lower bound for the volume of the workspace. -/
private def patch : Set R3 :=
  chamber ∩ {x | 1 / 2 < x 0} ∩ {x | x 1 < 0}

private theorem patch_mem {t : ℝ} (ht : t ∈ Ioo (1 / 2) 1) : vec t (-1) 0 ∈ patch := by
  refine ⟨⟨⟨abs_lt.mpr ⟨lt_trans (by norm_num) ht.1, ht.2⟩, ?_⟩, ht.1⟩,
    show (-1 : ℝ) < 0 by norm_num⟩
  norm_num [level]

private theorem patch_pos : 0 < volume.real patch := by
  have ho : IsOpen patch :=
    (isOpen_chamber.inter (isOpen_lt continuous_const
      (by fun_prop : Continuous fun x : R3 => x 0))).inter
      (isOpen_lt (by fun_prop : Continuous fun x : R3 => x 1) continuous_const)
  have hsub : patch ⊆ room := fun _ hx => ⟨hx.1.1.1.le, hx.1.1.2.le⟩
  exact ENNReal.toReal_pos (ho.measure_pos _ ⟨_, patch_mem (t := 3 / 4) (by norm_num)⟩).ne'
    ((measure_mono hsub).trans_lt isCompact_room.measure_lt_top).ne

include hf

private theorem patch_sub : patch ⊆ workspace f := by
  rintro x ⟨⟨hx, hx₀ : 1 / 2 < x 0⟩, hx₁ : x 1 < 0⟩
  refine ⟨⟨hx, ?_⟩, fun h => (hx₁.trans zero_lt_one).ne h.1⟩
  rintro ⟨y, hy, rfl⟩
  exact hx₀.not_gt (abs_lt.mp (hf.maps_room _ hy).1).2

private theorem free_space : (workspace f \ (f '' disk)).Nonempty := by
  obtain ⟨x, hx, hmax⟩ := isCompact_disk.exists_isMaxOn
    ⟨_, interior_subset zero_mem_interior_disk⟩
    ((by fun_prop : Continuous fun x : R3 => x 0).comp_continuousOn hf.gev.continuousOn)
  obtain ⟨t, h₁, h₂⟩ := exists_between (max_lt (abs_lt.mp (hf.maps x hx).1).2
    (by norm_num : (1 : ℝ) / 2 < 1))
  rw [max_lt_iff] at h₁
  refine ⟨_, patch_sub hf (patch_mem ⟨h₁.2, h₂⟩), ?_⟩
  rintro ⟨y, hy, he⟩
  have h : f y 0 ≤ f x 0 := hmax hy
  rw [he] at h
  exact h₁.1.not_ge h

private theorem outside (x) (hx : x ∈ disk) (hn : f x ∉ workspace f) :
    ∀ᶠ z in 𝓝 x, detD f z = 1 / b ^ 2 := by
  by_cases ha : level (f x) ≤ -1
  · exact hf.det_bar hx ha
  apply hf.det_room
  by_contra h
  apply hn
  obtain ⟨hx₁, hx₂⟩ := hf.maps x hx
  refine ⟨⟨⟨hx₁, abs_lt.mpr ⟨not_le.mp ha, hx₂⟩⟩, ?_⟩, ?_⟩
  · rintro ⟨y, hy, he⟩
    exact h (hf.inj (room_subset_disk hy) hx he ▸ hy)
  · intro he
    have hz := level_eq_zero_of_mem_rail ((hf.access x hx).mp he)
    exact h ⟨hx.1, by simp [hz]⟩

private theorem correct
    (hh : volume.real disk * (1 / b ^ 2) < volume.real patch) :
    ∃ g, SingleVol b B d e c g := by
  have hfin : volume (workspace f) < ⊤ :=
    (measure_mono subset_closure).trans_lt work_compact.measure_lt_top
  have hb : 0 < 1 / b ^ 2 := one_div_pos.mpr (sq_pos_of_pos hf.b_pos)
  obtain ⟨D, hD, hj, S, hS, hSU, hs⟩ := correct_local isCompact_disk
    ⟨hf.gev, hf.det_pos, hf.inj, mapsTo_univ ..⟩ (work_open hf)
    work_compact (work_conn hf) (free_space hf) hb
    (hh.trans_le (measureReal_mono (patch_sub hf) hfin.ne)) (outside hf)
  have hp : Patch (workspace f) (fun _ => ()) D :=
    ⟨hD, fun _ hx => (hS.isClosed.isOpen_compl.eventually_mem (mt (@hSU _) hx)).mono
      fun _ he => hs he, fun _ => rfl⟩
  have hc := hp.mono (show workspace f ⊆ chamber from fun _ hx => hx.1.1)
  refine ⟨D ∘ f, { hf with
    gev := hD.gev.gOn.comp hf.gev (mapsTo_univ ..)
    inj := hD.bij.injective.injOn.comp hf.inj (mapsTo_univ ..)
    det_pos := fun x hx => (show (fderiv ℝ (D ∘ f) x).det = _ from
      hj.self_of_nhdsSet x hx).symm ▸ hb
    maps := ?_
    access := ?_
    wind := ?_
    bar := ?_
    det := hj
  }⟩
  · exact fun _ hx => (hc.mono chamber_lies).maps (hf.maps _ hx)
  · intro x hx
    exact ((hp.good (fun _ hr hw => hw.2 hr)).rail_iff _).trans (hf.access x hx)
  · intro p hp_mem
    have hx := volumeCoordinates_mem_room hp_mem
    have hy : f (volumeCoordinates p) ∉ workspace f := fun h => h.1.2 ⟨_, hx, rfl⟩
    exact (((hp.fix hy).comp_tendsto (hf.gev _ (room_subset_disk hx)).continuousAt).comp_tendsto
      continuous_volumeCoordinates.continuousAt).trans (hf.wind p hp_mem)
  · intro x hx hy
    simp only [Function.comp_apply] at hy ⊢
    obtain ⟨hc, he⟩ := hc.cavity hy
    rw [show D (f x) = f x from he.self_of_nhds]
    exact (he.comp_tendsto (hf.gev _ hx).continuousAt).trans (hf.bar _ hx hc)

omit hf

/-! ## Extension to ambient motion

A common recipe for these models. The motion realizes the disk (or
larger body, with its prescribed embedding) and is supported in
the enlarged body. Shrinking ensures the topological conditions. -/

section

public theorem regular_interior {x : R3} {K U f} (h : Regular K U f) (hx : x ∈ interior K) :
    f x ∈ interior U :=
  mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (h.image_mem (interior_subset hx) (mem_interior_iff_mem_nhds.mp hx))
      h.maps.image_subset)

private theorem deform_component {x : R3} {K U f f'} (h : Deform K U f f') (hx : x ∈ interior K) :
    connectedComponentIn (interior U) (f x) = connectedComponentIn (interior U) (f' x) := by
  have hx' := interior_subset hx
  induction h with
  | near he => rw [he.self_of_nhdsSet hx']
  | path H he hr =>
    have hc : ContinuousOn (fun t => H t x) (Icc 0 1) :=
      he.continuousOn.comp (show ContinuousOn (fun t => (t, x)) _ by fun_prop)
        (fun t ht => ⟨ht, hx'⟩)
    apply connectedComponentIn_eq
    refine (isPreconnected_Icc.image _ hc).subset_connectedComponentIn
      ⟨0, by simp, rfl⟩ ?_ ⟨1, by simp, rfl⟩
    rintro _ ⟨t, ht, rfl⟩
    exact regular_interior (hr _ ht) hx
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

private theorem interior_connected {K p} (hs : Shrinks K {p}) (hp : p ∈ interior K) :
    IsPreconnected (interior K) := by
  obtain ⟨d, hd, ht⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp)
  obtain ⟨f, hf, he⟩ := hs _ Metric.isOpen_ball
    (singleton_subset_iff.mpr (Metric.mem_ball_self hd))
  have e : interior K = connectedComponentIn (interior K) p := by
    refine subset_antisymm (fun x hx => ?_) (connectedComponentIn_subset ..)
    have ec := connectedComponentIn_eq ((convex_ball p d).isPreconnected.subset_connectedComponentIn
      (Metric.mem_ball_self hd) ht (hf.maps (interior_subset hx)))
    rw [ec, ← deform_component he hx]
    exact mem_connectedComponentIn hx
  rw [e]; exact isPreconnected_connectedComponentIn

private theorem little_disk {x : R3} (h : ‖x‖ ≤ 0.6) : x ∈ interior disk := by
  have hs i : |x i| ≤ 0.6 := (PiLp.norm_apply_le ..).trans h
  have hs' i : x i ^ 2 ≤ 0.6 ^ 2 := sq_le_sq.mpr ((hs i).trans (le_abs_self _))
  apply mem_interior_disk ((hs _).trans_lt (by norm_num))
  exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le
    (by linarith [hs' 1, hs' 2])) one_pos

end

public theorem make_move {L : ℝ} (hL : 10 ≤ L) (he : L ^ 3 = b ^ 2)
    {K : Set R3} (hK : IsCompact K) (hs : disk ⊆ K) (hn : ∀ x ∈ K, ‖x‖ ≤ 6)
    (hr : ∃ p ∈ interior K, Shrinks K {p})
    (hg : GevreyOn f K) (hi : InjOn f K) (hm : MapsTo f K (interior K))
    (hd : ∀ᶠ x in 𝓝ˢ K, detD f x = 1 / b ^ 2) :
    ∃ M, BodyMove K L f M := by
  have hl : 0 < L := by linarith
  obtain ⟨p, hp, hr⟩ := hr
  have hc : IsPreconnected (interior (L • K)) := by
    rw [interior_smul₀ hl.ne']
    exact (interior_connected hr hp).image _ (by fun_prop)
  have hs' : K ⊆ interior (L • K) := by
    rw [interior_smul₀ hl.ne']
    intro x hx
    refine ⟨_, interior_mono hs (little_disk ?_), smul_inv_smul₀ hl.ne' x⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hl).le, inv_mul_le_iff₀ hl]
    linarith [hn x hx]
  obtain ⟨hc', hdef⟩ := hr.point (interior_subset hp) hK isOpen_interior hc hs'
  have hv : ∀ᶠ x in 𝓝ˢ K, detD (fun x => L • f x) x = 1 := by
    have hg : ∀ᶠ x in 𝓝ˢ K, GevreyAt f x :=
      eventually_nhdsSet_iff_forall.mpr fun _ hx => (hg _ hx).eventually
    filter_upwards [hg, hd] with x hg hd
    rw [jac_smul L hg, hd, ← he, one_div, mul_inv_cancel₀ (pow_ne_zero _ hl.ne')]
  have hf : Regular K (interior (L • K)) (fun x => L • f x) := by
    rw [interior_smul₀ hl.ne']
    refine ⟨fun _ hx => gevreyAt_const.smul (hg _ hx), fun x hx => ?_,
      fun _ hx _ hy h => hi hx hy (smul_right_injective _ hl.ne' h),
      fun _ hx => ⟨_, hm hx, rfl⟩⟩
    exact one_pos.trans_eq (hv.self_of_nhdsSet x hx).symm
  obtain ⟨M, hm, hg, hs, he⟩ :=
    extend_single hK isOpen_interior hc hs' hc' hf hv (hdef _ hf)
  exact ⟨M, hm, hg, hs, he⟩

public theorem BodyMove.supp_ball {K : Set R3} {L R : ℝ} {M : Motion}
    (h : BodyMove K L f M) (hl : 0 < L) (hn : ∀ x ∈ K, ‖x‖ ≤ R) :
    M.SupportedIn (Metric.closedBall 0 (R * L)) := by
  obtain ⟨_, _, hs, m⟩ := h.supp
  refine m.mono fun _ hx => mem_closedBall_zero_iff.mpr ?_
  obtain ⟨p, hp, rfl⟩ := interior_subset (hs hx)
  rw [norm_smul, Real.norm_of_nonneg hl.le, mul_comm]
  exact mul_le_mul_of_nonneg_right (hn p hp) hl.le

public theorem exists_single_vol : ∃ B ≥ 1, ∀ᶠ b in atTop, ∀ d e : ℕ, Odd d → Odd e →
    ∃ c f, SingleVol b B d e c f := by
  obtain ⟨B, hB, h⟩ := Clasp.exists_raw
  have ht : Tendsto (fun b : ℝ => volume.real disk * (1 / b ^ 2)) atTop (𝓝 0) := by
    have hi : Tendsto (fun b : ℝ => (b ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
    simpa [one_div] using hi.const_mul (volume.real disk)
  refine ⟨B, hB, ?_⟩
  filter_upwards [h, ht.eventually (gt_mem_nhds patch_pos)] with b h ht
  intro d e hd he
  obtain ⟨c, f, hf⟩ := h d e hd he
  exact ⟨c, correct hf ht⟩

public theorem SingleVol.exists_move {b B L : ℝ} {d e : ℕ} {c : ℝ → R2} {f : R3 → R3}
    (h : SingleVol b B d e c f) (hL : 10 ≤ L) (he : L ^ 3 = b ^ 2) :
    ∃ M, BodyMove disk L f M :=
  make_move hL he isCompact_disk .rfl
    (fun _ hx => (norm_lt_two_of_mem_disk hx).le.trans (by norm_num))
    ⟨0, zero_mem_interior_disk, shrinks_convex isCompact_disk convex_disk
      (interior_subset zero_mem_interior_disk)⟩
    h.gev h.inj (fun _ hx => mem_interior_disk (h.maps _ hx).1 (h.maps _ hx).2) h.det

/-- Choose arbitrarily large compression with matching volume expansion
(the two rates can furthermore be chosen integral). -/
public theorem exists_scale_pair {P : ℝ → Prop} (h : ∀ᶠ b in atTop, P b) :
    ∃ b L : ℝ, 1 ≤ b ∧ 10 ≤ L ∧ L ^ 3 = b ^ 2 ∧ P b ∧ (∃ n : ℕ, b = n) ∧ (∃ n : ℕ, L = n) := by
  have high (k : ℕ) (hk : k ≠ 0) : Tendsto (fun n : ℕ => (n : ℝ) ^ k) atTop atTop :=
    (tendsto_pow_atTop hk).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hL, hb, h⟩ := (((high 2 (by decide)).eventually (eventually_ge_atTop 10)).and
    ((high 3 (by decide)).eventually ((eventually_ge_atTop 1).and h))).exists
  exact ⟨_, _, hb, hL, pow_right_comm .., h,
    ⟨_, (Nat.cast_pow ..).symm⟩, ⟨_, (Nat.cast_pow ..).symm⟩⟩

end VorticityPreparation.VortexWinding

end

end OAI.MathematicalPhysics.NavierStokes
