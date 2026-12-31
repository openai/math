module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.Bell.Glue
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.CoordinatesForWinding
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.SingleProof

/-!
# The ambient extension
-/

open OAI.Analysis.Calculus.Gevrey OAI.Analysis.IncompressibleFlow.AmbientExtension
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexWinding.Bell

open Set Filter
open scoped Real Topology FastVector

open Clasp

/-! ## Small sectors are star-like -/

section

def center := volumeCoordinates (0 : R3)

@[simp] theorem center_x : center 0 = 0 := rfl
@[simp] theorem level_center : level center = 0 :=
  (level_volumeCoordinates (p := 0) (by simp [Real.pi_pos])).trans rfl

def blend (t : ℝ) (x : R3) := t • x + (1 - t) • center

open scoped NNReal

private theorem blend_error {f : R3 → R3} {A : R3 →L[ℝ] R3} {c : ℝ≥0} {S} {x t}
    (h : ApproximatesLinearOn f A S c) (he : f center = 0) (hc : center ∈ S)
    (hx : x ∈ S) (hb : blend t x ∈ S) (ht : 0 ≤ 1 - t) :
    ‖f (blend t x) - t • f x‖ ≤ (1 - t) * (2 * c * ‖center - x‖) := by
  have e : blend t x - x = (1 - t) • (center - x) := by unfold blend; module
  have h₁ := h _ hb _ hx
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, map_smul] at h₁
  have h₂ := h _ hc _ hx
  rw [he] at h₂
  rw [show f (blend t x) - t • f x =
    (f (blend t x) - f x - (1 - t) • A (center - x)) - (1 - t) • (0 - f x - A (center - x))
    by module]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ ht)).trans ?_
  exact le_of_eq (by ring)

/-- Lift a straight contraction near the center back through the chart.
Uniformly close to a linear contraction in the chart, even relative to
the contraction distance (important as t tends to one). -/
private theorem blend_volumeCoordinates {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (0 : R3), ∀ t ∈ Icc (0 : ℝ) 1, ∃ q : R3,
      volumeCoordinates q = blend t (volumeCoordinates p) ∧ ‖q - t • p‖ ≤ (1 - t) * (ε * ‖p‖) := by
  have h := ratio_volumeCoordinates (x := 0) (by simp [Real.pi_pos])
  obtain ⟨f, hf, hl, hr⟩ := h.gev.exists_inverse (h.invertible one_ne_zero)
  obtain ⟨K, S, hS, hK⟩ :=
    (h.gev.contDiffAt.hasStrictFDerivAt (by simp)).exists_lipschitzOnWith
  let c : ℝ≥0 := ⟨ε / (2 * (K + 1)), by positivity⟩
  have hc : 0 < c := (show 0 < ε / (2 * (K + 1)) by positivity)
  obtain ⟨T, hT, hA⟩ := (hf.contDiffAt.hasStrictFDerivAt (by simp)).approximates_deriv_on_nhds
    (.inr hc)
  obtain ⟨r, hp, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hT hr)
  filter_upwards [hl, hS, h.gev.continuousAt (Metric.ball_mem_nhds _ hp)] with p he hs hx t ht
  change volumeCoordinates p ∈ Metric.ball center r at hx
  have ht' := sub_nonneg.mpr ht.2
  have hb' : blend t (volumeCoordinates p) ∈ Metric.ball center r :=
    convex_ball _ _ hx (Metric.mem_ball_self hp) ht.1 ht' (by ring)
  refine ⟨f (blend t (volumeCoordinates p)), (hb hb').2, ?_⟩
  have h₁ := blend_error hA hl.self_of_nhds (mem_of_mem_nhds hT) (hb hx).1 (hb hb').1 ht'
  rw [he] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ ht')
  have h₂ : ‖center - volumeCoordinates p‖ ≤ (K + 1) * ‖p‖ := by
    have := hK.dist_le_mul _ (mem_of_mem_nhds hS) _ hs
    rw [dist_zero_left, dist_eq_norm] at this
    exact this.trans (by simp [add_mul])
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_
  apply le_of_eq
  change 2 * (ε / _) * _ = _
  field_simp

def pinch (s t : ℝ) (x : R3) := (1 - t) • center + axes s t t x

theorem pinch_x (s t : ℝ) (x) : pinch s t x 0 = s * x 0 := by simp [pinch, axes]

variable {g : Ribbon}

/-- If the ribbon is not tilted, a straight pinch toward the centerline
takes the ribbon into itself: the error estimated above is absorbed in
the room toward each transverse side. -/
theorem flat_star (hn : ∀ p, g.n p = p 2) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      MapsTo (pinch 1 t) (board r '' g.field) (board r '' g.field) := by
  obtain ⟨d, hd, he⟩ := Metric.eventually_nhds_iff.mp (blend_volumeCoordinates (ε := g.ε / 3) (by
    exact div_pos g.pos (by norm_num)))
  filter_upwards [Ioo_mem_nhdsGT (show 0 < d / 3 by positivity)] with r hr t ht
  obtain ⟨hr₁, hr₂⟩ := hr
  rintro _ ⟨p, hp, rfl⟩
  have hz : |p 2| ≤ g.ε := by rw [← hn]; exact hp.2.2
  let v := r • vec 0 (p 1) (p 2)
  have hv : ‖v‖ ≤ r * 3 := by
    rw [show v = r • _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos hr₁]
    apply mul_le_mul_of_nonneg_left _ hr₁.le
    apply (norm_le_sum_coord _).trans
    simp [Fin.sum_univ_three]
    linarith [hp.2.1, hz.trans g.small]
  obtain ⟨q, e, hq⟩ := @he v (by rw [dist_zero_right]; linarith) t ht
  have bd (i) {a} (ha : g.ε ≤ a) (hi : v i = r * p i) (hp' : |p i| ≤ a) :
      |q i / r| ≤ a := by
    rw [abs_div, abs_of_pos hr₁, div_le_iff₀ hr₁]
    refine (norm_le_norm_sub_add (q i) (t * v i)).trans ?_
    calc
      |q i - t * v i| + |t * v i| ≤ (1 - t) * (g.ε / 3 * ‖v‖) + t * (r * a) := by
        refine add_le_add ((PiLp.norm_apply_le _ _).trans hq) ?_
        rw [hi, abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_pos hr₁]
        gcongr; exact ht.1
      _ ≤ (1 - t) * (a / 3 * (r * 3)) + t * (r * a) := by
        have ht' := sub_nonneg.mpr ht.2
        have := g.pos.trans_le ha
        gcongr
      _ = _ := by ring
  have qx : q 0 = 0 := by
    simpa [volumeCoordinates, blend, v] using congrArg (fun z : R3 => z 0) e
  refine ⟨vec (p 0) (q 1 / r) (q 2 / r), ⟨hp.1, bd 1 (g.small.trans (by norm_num)) rfl hp.2.1,
    by rw [hn]; exact bd 2 le_rfl rfl hz⟩, ?_⟩
  unfold board
  rw [show mount r p = atX (2 + p 0) + v by apply vec_ext <;> simp [mount, v],
    show mount r (vec (p 0) _ _) = atX (2 + p 0) + q by
      apply vec_ext <;> simp [mount, qx] <;> field_simp,
    volumeCoordinates_add, volumeCoordinates_add, e]
  apply vec_ext
  · simp [pinch_x, blend, volumeCoordinates, v]
  · simp [pinch, axes, blend]; ring
  · simp [pinch, axes, blend]; ring

end

/-! ## Dumbbell shrink for ambient extension -/

section

open Ambient Function

variable {g : Ribbon} {r s t : ℝ} {x : R3}

theorem pair_star (ht : t ∈ Icc (0 : ℝ) 1) :
    MapsTo (pinch 1 t) (pair disk) (pair disk) := by
  rintro x ⟨σ, h, hx⟩
  let y := atX (x 0) + center
  have hy : y - pole σ ∈ disk :=
    ⟨by simpa [y] using hx.1, by simp [pole, y]⟩
  refine ⟨_, h, ?_⟩
  rw [show pinch 1 t x - pole σ = (1 - t) • (y - pole σ) + t • (x - pole σ) by
    apply vec_ext <;> simp [pinch, axes, y] <;> ring]
  exact convex_disk hy hx (sub_nonneg.mpr ht.2) ht.1 (by ring)

theorem body_x (hx : x ∈ body g r) : x 0 ∈ Icc (-1) 5 := by
  rcases hx with ⟨σ, h, hx⟩ | ⟨p, hp, rfl⟩
  · obtain ⟨h₁, h₂⟩ := abs_le.mp (disk_side h hx).1
    rcases sign_cases h with rfl | rfl <;> constructor <;> linarith
  · rw [board_x]
    constructor <;> linarith [abs_le.mp hp.1]

theorem pinch_size (hx : x ∈ body g r) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    |pinch s t x 0 - 2| ≤ 3 := by
  rw [pinch_x, abs_le]
  obtain ⟨ha, hb⟩ := body_x hx
  constructor <;> nlinarith [hs.1, hs.2]

private theorem rail_body (hr : r ≠ 0) (hn : ∀ p, g.n p = p 2) (u : ℝ) :
    ∀ᶠ x in 𝓝 (atX u + center), |x 0 - 2| ≤ 3 → x ∈ body g r := by
  rcases le_or_gt |u - 2| 1 with h | h
  · have he : atX u + center = board r (vec (u - 2) 0 0) := by
      apply vec_ext <;> simp [center, board, mount, volumeCoordinates]
    rw [he]
    have hs : smallAt r (vec (u - 2) 0 0) := by norm_num [smallAt]
    have hi : board r (vec (u - 2) 0 0) ∈ interior (lit g r univ) :=
      board_interior hr hs (by simpa using h.trans_lt (by norm_num : (1 : ℝ) < 3))
        (by simp [hn, g.pos])
    exact mem_of_superset (mem_interior_iff_mem_nhds.mp hi) fun _ hx _ => lit_body hx
  · have h₁ : ∀ᶠ x in 𝓝 (atX u + center), 1 < |x 0 - 2| :=
      ContinuousAt.eventually_lt continuousAt_const (by fun_prop) (by simpa)
    have h₂ : ∀ᶠ x in 𝓝 (atX u + center), |level x| < 1 :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp)
    filter_upwards [h₁, h₂] with x hx hy hb
    exact Or.inl (pair_room_subset (room_loc ⟨hx.le, hb⟩ hy.le))

private theorem pinch_ok (hr : r ≠ 0) (hn : ∀ p, g.n p = p 2) :
    ∀ᶠ t in 𝓝 0, ∀ s ∈ Icc 0 1, MapsTo (pinch s t) (body g r) (body g r) := by
  have he : ∀ᶠ t in 𝓝 0, ∀ p ∈ Icc 0 1 ×ˢ body g r,
      |pinch p.1 t p.2 0 - 2| ≤ 3 → pinch p.1 t p.2 ∈ body g r := by
    refine (isCompact_Icc.prod (compact_body ..)).eventually_forall_of_forall_eventually ?_
    intro p _
    have hc : ContinuousAt (fun z => pinch z.2.1 z.1 z.2.2) (0, p) := by
      unfold pinch axes
      fun_prop
    have hz := rail_body hr hn (p.1 * p.2 0)
    rw [← show pinch p.1 0 p.2 = atX (p.1 * p.2 0) + center by
      apply vec_ext <;> simp [pinch, axes]] at hz
    exact hc.eventually hz
  exact he.mono fun t ht s hs x hx => ht (s, x) ⟨hs, hx⟩ (pinch_size hx hs t)

theorem pinch_regular {S} (hs : 0 < s) (ht : 0 < t) (h : MapsTo (pinch s t) S S) :
    Regular S S (pinch s t) := by
  have hq (x) : Ratio (pinch s t) x (s * t * t) := (ratio_axes s t t x).add _
  refine ⟨fun x _ => (hq x).gev, ?_, ?_, h⟩
  · intro x _
    rw [← detD, (hq x).eq]; positivity
  · intro x _ y _ e
    have he : axes s t t x = axes s t t y := add_left_cancel e
    simp [axes, vec, hs.ne', ht.ne'] at he
    exact vec_ext he.1 he.2.1 he.2.2

/-- Pinch first transversely, then jointly. In the second phase
the image is guaranteed to stay in the body because the centerline
is interior (up to the axial bounds). -/
theorem shrink_flat (hn : ∀ p, g.n p = p 2) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Shrinks (body g r) {center} := by
  filter_upwards [flat_star hn, self_mem_nhdsWithin] with r hr hr'
  have hpos : 0 < r := hr'
  obtain ⟨d, hd, he⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (mem_nhdsWithin_of_mem_nhds
    ((pinch_ok hpos.ne' hn).and (eventually_lt_nhds zero_lt_one)))
  change 0 < d at hd
  let H (u : ℝ) := pinch u (u * d)
  have hg : LocallyGevrey (uncurry H) := by
    intro p; unfold uncurry H pinch axes; fun_prop
  refine shrinks_path (compact_body ..) H (fun x _ => (hg _).continuousAt)
    ?_ hg.gOn ?_ ?_
  · intro x _
    change H 0 x = center
    apply vec_ext <;> simp [H, pinch, axes]
  · intro u hu
    have hu' := Ioc_subset_Icc_self hu
    have ht := mul_pos hu.1 hd
    exact pinch_regular hu.1 ht
      ((he ⟨ht, mul_le_of_le_one_left hd.le hu.2⟩).1 u hu')
  · rw [show H 1 = pinch 1 d by simp [H],
      show id = pinch 1 1 by funext x; apply vec_ext <;> simp [pinch, axes]]
    apply deform_of_convex (convex_Ioc (0 : ℝ) 1) _ _
      ⟨one_pos, le_rfl⟩ ⟨hd, (he ⟨hd, le_rfl⟩).2.le⟩
    · intro p _; unfold uncurry pinch axes; fun_prop
    · intro u hu
      have hu' := Ioc_subset_Icc_self hu
      exact pinch_regular one_pos hu.1 (fun _ =>
        Or.imp (fun h => pair_star hu' h) (fun h => hr _ hu' h))

end

/-! ## Straightening the twisted dumbbell -/

section

open Ambient Function

def twist (g : Ribbon) (r s : ℝ) (x : R3) :=
  Coil.spin (s * (r * g.θ (level x / r) * (x 0 - 2))) x

variable {g : Ribbon} {r : ℝ} {x : R3}

theorem twist_add (g r s t x) :
    twist g r (s + t) x = twist g r s (twist g r t x) := by
  simp [twist, add_mul, Coil.spin_add]

@[simp] theorem twist_zero (g r) : twist g r 0 = id := by
  funext x; simp [twist, Coil.spin_zero]

theorem twist_left (g r s) : LeftInverse (twist g r (-s)) (twist g r s) :=
  fun _ => by rw [← twist_add]; simp

theorem twist_disk (g r s) : MapsTo (twist g r s) (pair disk) (pair disk) := by
  rintro x ⟨σ, h, hx⟩
  exact ⟨_, h, by simpa [disk, twist, pole] using hx⟩

theorem twist_board {p : R3} (hr : r ≠ 0) (hp : -π < r * p 1) (g s) :
    twist g r s (board r p) =
      board r (vec (p 0) (p 1) (p 2 + s * g.θ (p 1) * p 0)) := by
  rw [twist, board_x, board, level_volumeCoordinates hp, spin_volumeCoordinates]
  unfold board
  congr 1
  apply vec_ext <;> simp [mount, hr]
  ring

theorem twist_joint (g r) : LocallyGevrey (uncurry (twist g r)) := by
  have hg := g.gev
  intro p; unfold uncurry twist; simp only [Coil.spin_apply]
  fun_prop

theorem twist_gev (g r s) : LocallyGevrey (twist g r s) :=
  fun x => (gevreyAt_const.prodMk gevreyAt_id).post (twist_joint g r (s, x))

theorem twist_regular {s K U} (h : MapsTo (twist g r s) K U) :
    Regular K U (twist g r s) := by
  refine ⟨(twist_gev g r s).gOn, ?_, (twist_left g r s).injective.injOn, h⟩
  intro x _
  by_contra! he
  have hc : Continuous (fun t => detD (twist g r t) x) :=
    continuous_iff_continuousAt.mpr fun t =>
      ((gevreyAt_id.prodMk gevreyAt_const).post (gevreyAt_detD (twist_joint g r (t, x)))).continuousAt
  obtain ⟨t, -, ht⟩ := isPreconnected_univ.intermediate_value₂
    (mem_univ s) (mem_univ 0) hc.continuousOn continuousOn_const he (by simp)
  have hd := detD_comp (twist_gev g r (-t) _) (twist_gev g r t x)
  rw [(twist_left g r t).id, ht] at hd
  simp at hd

def Ribbon.flat (g : Ribbon) : Ribbon :=
  { g with
    θ := fun _ => 0
    gev := fun _ => gevreyAt_const
    bound := by simp }

theorem Ribbon.flat_n (g : Ribbon) (p) : g.flat.n p = p 2 := by simp [Ribbon.n, Ribbon.flat]

/-- Conjugate the shrink by the untwisting diffeomorphism. -/
theorem body_shrink (g : Ribbon) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ p ∈ interior (body g r), Shrinks (body g r) {p} := by
  filter_upwards [shrink_flat g.flat_n, smallAt_eventually g.compact,
    smallAt_eventually g.flat.compact, self_mem_nhdsWithin] with r hs h h' hr
  have hr' : r ≠ 0 := (show 0 < r from hr).ne'
  have ha : Regular (body g.flat r) (body g r) (twist g r 1) := by
    apply twist_regular
    rintro x (hx | ⟨p, hp, rfl⟩)
    · exact .inl (twist_disk g r 1 hx)
    · rw [twist_board hr' (h' p hp).radius]
      refine .inr (mem_image_of_mem _ ⟨hp.1, hp.2.1, ?_⟩)
      simpa [Ribbon.n, Ribbon.flat] using hp.2.2
  have hb : Regular (body g r) (body g.flat r) (twist g r (-1)) := by
    apply twist_regular
    rintro x (hx | ⟨p, hp, rfl⟩)
    · exact .inl (twist_disk g r (-1) hx)
    · rw [twist_board hr' (h p hp).radius]
      refine .inr (mem_image_of_mem _ ⟨hp.1, hp.2.1, ?_⟩)
      rw [Ribbon.flat_n]
      simpa [Ribbon.n, Ribbon.flat, sub_eq_add_neg] using hp.2.2
  refine ⟨_, regular_interior ha (interior_mono disk_body
    (show center ∈ interior disk from mem_interior_disk (by simp) (by simp))), ?_⟩
  intro V hV hVp
  obtain ⟨f, hf, he⟩ := hs _ (hV.preimage (twist_gev g r 1).continuous)
    (singleton_subset_iff.mpr (hVp rfl))
  have ha' : Regular ((twist g r 1) ⁻¹' V) V (twist g r 1) :=
    twist_regular (mapsTo_preimage _ _)
  refine ⟨_, ha'.comp (hf.comp hb), ?_⟩
  have ht := (he.pre hb).post ha
  have hi := twist_left g r (-1)
  rw [neg_neg] at hi
  rwa [id_comp, hi.id] at ht

end

/-! ## The ambient motion of a joined pair -/

open Ambient

variable {s : Seed} {g : Ribbon} {F : R3 → R3}

theorem Works.model (h : Works s g F) :
    ∀ᶠ r in 𝓝[>] 0, ∃ M, Model s g F r M := by
  filter_upwards [h.small, h.glue, h.no_collision, body_shrink g] with r k hf hi hsh
  obtain ⟨φ, hφ⟩ := hf
  obtain ⟨M, hm, hg, hs, he⟩ := make_move s.tall s.scale (compact_body ..)
    disk_body (fun _ => k.norm) hsh (fun _ hx => (hφ.ratio h k hx).gev) (hi φ hφ)
    (hφ.mapsBody h k)
    (eventually_nhdsSet_iff_forall.mpr fun _ hx => (hφ.ratio h k hx).near)
  refine ⟨M, k, ?_, h, hm, hg, hs, .of_forall fun x => (smul_inv_smul₀ s.L_pos.ne' _).symm⟩
  have hd {x} (hx : x ∈ body g r) : Flux.next M s.L =ᶠ[𝓝 x] φ :=
    (eventually_nhdsSet_iff_forall.mp he x hx).mono fun y e => by
      rw [Flux.next, e]
      exact inv_smul_smul₀ s.L_pos.ne' _
  refine ⟨fun hs hx => (hd (.inl ⟨_, hs, hx⟩)).trans (hφ.onDisk hs hx), ?_⟩
  intro p hp
  exact ((hd (.inr ⟨_, hp, rfl⟩)).comp_tendsto
    (continuous_board r).continuousAt).trans (hφ.gap hp)

end VorticityPreparation.VortexWinding.Bell

end

end OAI.MathematicalPhysics.NavierStokes
