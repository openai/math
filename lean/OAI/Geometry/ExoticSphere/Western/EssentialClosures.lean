import OAI.Geometry.ExoticSphere.PageFibration.WindingNumber
import OAI.Geometry.ExoticSphere.Western.ColoredReturns

/-!
Lifting angular coordinates over a hypothetical bounding disk rules out inessential components of a
closed return system.
-/

/-! Returns alternating across the node cannot form disk circles. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.Checkerboard
open Manifold.Gluing Set Function Filter
open Skein.FramedFamily Manifold.PlanarIsotopy Pages.PlanarCurves Skein.FramedCurve
  Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts PageFibration
open scoped _root_.Topology

def ReturnsSeparateHoles : Prop :=
  ∀ (r : ℝ), 1 < r → ∀ f, ProperArc ComplexPlane (openDisk r) f →
    SeparatesPoles r (f '' seg) → ∃ g : ℝ → ℂ, ContinuousOn g seg ∧
      (∀ t ∈ seg, ‖g t‖ = r) ∧ f 1 = g 0 ∧ g 1 = f 0 ∧
      ∃ a b, Winding 1 (concat f g) a ∧ Winding (-1) (concat f g) b ∧ |a-b| = 1

private def poleRadius (t : ℝ) (z : ℂ) :=
  1 - t * min 1 (max 0 (‖z‖-1))

private def phaseRatio (t : ℝ) (z : ℂ) : Circle :=
  directionFrom (poleRadius t z) z / directionFrom (-poleRadius t z) z

variable {z x : ℂ} {b : Bool}

private lemma poleRadius_avoids {t} (ht : t ∈ seg) (hz : z ∈ twicePuncturedDisk) :
    z ≠ poleRadius t z ∧ z ≠ -(poleRadius t z : ℂ) := by
  by_cases e : ‖z‖ ≤ 1
  · rw [poleRadius, max_eq_left (by linarith : ‖z‖-1 ≤ 0)]
    simp only [min_eq_right zero_le_one, mul_zero, sub_zero, Complex.ofReal_one]
    exact ⟨hz.2.2, hz.2.1⟩
  have bounds : 0 ≤ poleRadius t z ∧ poleRadius t z ≤ 1 := by
    refine ⟨sub_nonneg.mpr ?_, sub_le_self _ (mul_nonneg ht.1 (by positivity))⟩
    exact (mul_le_of_le_one_left (by positivity) ht.2).trans (min_le_left _ _)
  have ne : ‖(poleRadius t z : ℂ)‖ ≤ 1 := by simpa [abs_of_nonneg bounds.1] using bounds.2
  constructor
  · intro h; exact e (le_trans (congrArg norm h).le ne)
  · intro h; exact e (le_trans ((congrArg norm h).trans (norm_neg _)).le ne)

private lemma phaseRatio_plain (hz : 2 ≤ ‖z‖) : phaseRatio 1 z = 1 := by
  have : 1 ≤ max 0 (‖z‖-1) := le_max_of_le_right (by linarith)
  simp [phaseRatio, poleRadius, min_eq_left this]

private lemma phaseRatio_continuousOn :
    ContinuousOn (uncurry phaseRatio) (seg ×ˢ twicePuncturedDisk) := by
  have k : Continuous (fun p : ℝ × ℂ => (poleRadius p.1 p.2 : ℂ)) := by
    unfold poleRadius; fun_prop
  exact (unitDirection_continuous (s := seg ×ˢ twicePuncturedDisk)
      ((continuous_snd.sub k).continuousOn)
    (fun _ h => sub_ne_zero.mpr (poleRadius_avoids h.1 h.2).1)).div'
    (unitDirection_continuous (s := seg ×ˢ twicePuncturedDisk) ((continuous_snd.sub k.neg).continuousOn)
      (fun _ h => sub_ne_zero.mpr (poleRadius_avoids h.1 h.2).2))

private lemma phaseRatio_one_continuousOn : ContinuousOn (phaseRatio 1) twicePuncturedDisk :=
  phaseRatio_continuousOn.comp (f := fun z => (1, z)) (continuousOn_const.prodMk continuousOn_id)
    (fun _ h => ⟨seg_one, h⟩)

private lemma extends_phaseRatio (M : PageCharts) :
    ∃ G, ContinuousOn G (puncturedPlane 3) ∧ ∀ b z, z ∈ twicePuncturedDisk → G (M.map b z) =
      phaseRatio 1 z := by
  have ex (x : ℂ) : ∃ v, ∀ b z, z ∈ twicePuncturedDisk → M.map b z = x → v = phaseRatio 1 z := by
    by_cases h : x ∈ puncturedPlane 3
    · obtain ⟨b, z, hz, rfl⟩ := M.cover h
      refine ⟨phaseRatio 1 z, fun c w hw eq => ?_⟩
      by_cases e : c = b
      · subst c
        rw [M.inj b hw hz eq]
      rw [phaseRatio_plain (le_trans (by norm_num) (M.overlap_large (Ne.symm e) hz hw eq.symm).le),
        phaseRatio_plain (le_trans (by norm_num) (M.overlap_large e hw hz eq).le)]
    exact ⟨1, fun b z hz eq => (h (eq ▸ M.sub b hz)).elim⟩
  choose G h using ex
  refine ⟨G, ?_, fun b z hz => h _ _ _ hz rfl⟩
  intro x hx
  obtain ⟨b, z, hz, rfl⟩ := M.cover hx
  apply ContinuousAt.continuousWithinAt
  have here : Skein.FramedFamily.LocalDiffeoAt ComplexPlane ComplexPlane (M.map b) z :=
    (M.oriented _ hz).regular
  rw [ContinuousAt, ← here.map, tendsto_map'_iff, h _ _ _ hz rfl]
  apply (phaseRatio_one_continuousOn.continuousAt (twicePuncturedDisk_open.mem_nhds
        hz)).tendsto.congr'
  filter_upwards [twicePuncturedDisk_open.mem_nhds hz] with y hy
  exact (h _ _ _ hy rfl).symm

private lemma phaseRatio_wind {F} {r s} (maps : MapsTo F seg twicePuncturedDisk)
    (wr : Winding 1 F r) (ws : Winding (-1) F s) (u : F 0 = F 1) :
    AngleChange (phaseRatio 1 ∘ F) (r-s) := by
  let h t := phaseRatio t ∘ F
  change AngleChange (h 1) _
  apply AngleChange.homotopy
  · apply (wr.angleChange.div ws.angleChange).congr
    intro x _
    simp [h, phaseRatio, poleRadius]
  · have e : uncurry h = uncurry phaseRatio ∘ (fun z => (z.1, F z.2)) := by
      funext z
      simp only [uncurry, h, comp_apply]
    rw [e]
    exact phaseRatio_continuousOn.comp
      (continuousOn_fst.prodMk (wr.continuous.comp continuousOn_snd (fun _ h => h.2)))
      (fun _ k => ⟨k.1, maps k.2⟩)
  · intro t _
    simp [h, u]

private lemma unit_sweep (post : ReturnsSeparateHoles) (b) {f}
    (hf : ProperArc ComplexPlane (openDisk (endpointRadius b)) f)
    (sub : MapsTo f seg twicePuncturedDisk) (arc : SeparatesPoles (endpointRadius b) (f '' seg)) :
    ∃ v, AngleChange (phaseRatio 1 ∘ f) v ∧ |v| = 1 := by
  obtain ⟨g, _, rim, e, u, r, s, wr, ws, mag⟩ := post _ (endpointRadius_gt b) f hf arc
  have wide := radiusAtHeight_bounds b (core_subset_belt (edge_core b))
  change endpointRadius b ∈ _ at wide
  have maps : MapsTo (concat f g) seg twicePuncturedDisk := by
    rw [mapsTo_iff_image_subset, concat_image e]
    apply union_subset sub.image_subset
    rintro _ ⟨t, ht, rfl⟩
    apply mem_twicePuncturedDisk_of <;> rw [rim _ ht]
    · exact endpointRadius_gt b
    · exact wide.2
  have w := phaseRatio_wind maps wr ws (by rw [concat_zero, concat_one, u])
  have cap : AngleChange (phaseRatio 1 ∘ g) 0 :=
    by
      apply (angleChange_const 1).congr
      intro t ht
      rw [comp_apply, phaseRatio_plain (by rw [rim _ ht]; linarith [wide.1])]
  obtain ⟨v, q⟩ := has_angleChange (phaseRatio_one_continuousOn.comp hf.embeddedArc.ct sub)
  have z := q.concat cap (by simp only [comp_apply, e])
  rw [← concat_post, add_zero] at z
  exact ⟨v, q, (z.unique w) ▸ mag⟩

/-! ## Disk heights -/

variable {c : Set ℂ} {M : PageCharts}

private lemma lift_disk (h : SmoothJordanCurve c) {F : ℂ → Circle}
    (ct : ContinuousOn F (closedRegion c)) :
    ∃ a : ℂ → ℝ, ContinuousOn a (closedRegion c) ∧ ∀ x ∈ closedRegion c, spin (a x) = F x := by
  obtain ⟨u, p⟩ := h.straightensCurve
  let r (z : ℂ) := (max 1 ‖z‖)⁻¹ • z
  have cr : Continuous r := by
    exact ((continuous_const.max continuous_norm).inv₀ (by intros; positivity)).smul continuous_id
  have g := u.symm.continuous.comp (cr.comp u.continuous)
  have mem (x : ℂ) : u.symm (r (u x)) ∈ closedRegion c := by
    rw [p.closedRegion_eq, mem_preimage, u.apply_symm_apply, mem_closedBall_zero_iff]
    dsimp only [r]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
    exact le_max_right _ _
  obtain ⟨a, ca, e⟩ := PageFibration.spin_lift (ct.comp_continuous g mem)
  refine ⟨a, ca.continuousOn, ?_⟩
  intro x hx
  have eq := congrFun e x
  rw [p.closedRegion_eq, mem_preimage, mem_closedBall_zero_iff] at hx
  simpa only [comp_apply, r, max_eq_left hx, inv_one, one_smul, u.symm_apply_apply] using eq.symm

private def parityCos (a : ℝ) := Real.cos (a * Real.pi)

private lemma parityCos_unit {a : ℝ} (h : spin a = 1) : |parityCos a| = 1 := by
  obtain ⟨n, rfl⟩ := spin_eq_one.mp h
  rw [parityCos, Real.cos_int_mul_pi, abs_zpow]
  simp

private lemma parityCos_toggle {a q : ℝ} (h : |q-a| = 1) : parityCos q = -parityCos a := by
  unfold parityCos
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with e|e
  · rw [show q = a+1 by linarith, add_mul, one_mul, Real.cos_add_pi]
  · rw [show q = a-1 by linarith, sub_mul, one_mul, Real.cos_sub_pi]

/-- Consequences of a disk. -/
private structure AngleLifts (M : PageCharts) (c : Set ℂ) (a u : ℂ → ℝ) : Prop where
  continuous_angle : ContinuousOn a c
  continuous_twist : ContinuousOn u c
  outer_phase (b : Bool) (z : ℂ) : z ∈ twicePuncturedDisk → M.map b z ∈ c → spin (a (M.map b z)) = phaseRatio 1 z
  inner_phase (x : ℂ) : x ∈ c → M.height x ∈ core → spin (a x) = 1
  inner_twist (x : ℂ) : x ∈ c → M.height x ∈ core →
    spin (u x) = spin ((M.height x + 1)/2 * parityCos (a x))
  outer_twist (x : ℂ) (b : Bool) : x ∈ c → 1 ≤ edge b * M.height x → spin (u x) = 1

private lemma angleLifts_of_disk (h : SmoothJordanCurve c) (disk : closedRegion c ⊆
      puncturedPlane 3) (M : PageCharts) :
    ∃ a u, AngleLifts M c a u := by
  classical
  have ch : ContinuousOn M.height (closedRegion c) :=
    fun _ x => (M.height_continuous (disk x)).continuousWithinAt
  obtain ⟨G, g, k⟩ := extends_phaseRatio M
  obtain ⟨a, ca, A⟩ := lift_disk h (g.mono disk)
  have rim (x : ℂ) (hx : x ∈ closedRegion c) (m : M.height x ∈ core) :
      spin (a x) = 1 := by
    obtain ⟨θ, e⟩ := M.centralAnnulus_reach (disk hx) (core_subset_belt m)
    rw [A _ hx]
    calc
      G x = G (M.centralAnnulus (θ, M.height x)) := congrArg _ e.symm
      _ = 1 := by
        rw [centralAnnulus, k _ _ (annulusCoords_twicePuncturedDisk _ _ (core_subset_belt m))]
        exact phaseRatio_plain (by rw [annulusCoords_norm _ _ (core_subset_belt m)]; linarith [(radiusAtHeight_bounds false (core_subset_belt m)).1])
  let waveMap x := spin ((M.height x + 1)/2 * parityCos (a x))
  have tip (x : ℂ) (hx : x ∈ closedRegion c) (e : M.height x = -1 ∨ M.height x = 1) :
      waveMap x = 1 := by
    dsimp only [waveMap]
    rcases e with e|e
    · rw [e, neg_add_cancel, zero_div, zero_mul, Checkerboard.spin_zero]
    have mag := parityCos_unit (rim x hx (by rw [e]; norm_num [core]))
    rw [e]
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp mag with w|w
    · rw [w]; norm_num; exact spin_one
    · rw [w]; norm_num; rw [Manifold.PlanarIsotopy.spin_neg, spin_one, inv_one]
  let S := M.height ⁻¹' core
  have ct : ContinuousOn (S.piecewise waveMap (fun _ => 1)) (closedRegion c) := by
    apply ContinuousOn.piecewise
    · rintro x ⟨hx, f⟩
      apply tip x hx
      have ht := M.height_continuous (disk hx)
      have rim : M.height x ∈ frontier core := by
        have map (U) (v : x ∈ closure (M.height ⁻¹' U)) : M.height x ∈ closure U := by
          rw [mem_closure_iff_frequently] at v ⊢
          exact fun hu => v (ht hu)
        rw [frontier_eq_closure_inter_closure] at f ⊢
        exact ⟨map _ f.1, map _ f.2⟩
      simpa [core, frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)] using rim
    · have cm : ContinuousOn waveMap (closedRegion c) :=
        spin_continuous.comp_continuousOn
          (((ch.add continuousOn_const).div_const _).mul
            (Real.continuous_cos.comp_continuousOn (ca.mul continuousOn_const)))
      exact cm.mono inter_subset_left
    · exact continuousOn_const
  obtain ⟨u, cu, U⟩ := lift_disk h ct
  have slope x (hx : x ∈ c) (m : M.height x ∈ core) :
      spin (u x) = waveMap x :=
    (U x (h.subset_closedRegion hx)).trans (piecewise_eq_of_mem _ _ _ (show x ∈ S from m))
  refine ⟨a, u, ca.mono h.subset_closedRegion, cu.mono h.subset_closedRegion, ?_,
    fun x hx => rim x (h.subset_closedRegion hx), slope, ?_⟩
  · intro b z hm hx
    rw [A _ (h.subset_closedRegion hx), k _ _ hm]
  · intro x b hx side
    by_cases m : M.height x ∈ core
    · exact (slope x hx m).trans (tip _ (h.subset_closedRegion hx)
        (by rw [edge_eq side m]; cases b <;> simp [edge]))
    rw [U x (h.subset_closedRegion hx), piecewise_eq_of_notMem _ _ _ (show x ∉ S from m)]

private lemma angular_const {s : Set ℝ} (h : IsPreconnected s) {f : ℝ → ℝ}
    (ct : ContinuousOn f s) (q : ∀ t ∈ s, spin (f t) = 1) {x y} (hx : x ∈ s) (hy : y ∈ s) :
    f x = f y := by
  have : PreconnectedSpace s := Subtype.preconnectedSpace h
  exact spin_const ct.domRestrict (fun t => q t t.property) ⟨x, hx⟩ ⟨y, hy⟩

private lemma mapsTo_component {γ : Set ℂ} (ring : c ∈ components γ)
    {s : Set ℝ} (con : IsPreconnected s) {f} (ct : ContinuousOn f s)
    (sub : MapsTo f s γ) {t} (ht : t ∈ s) (hx : f t ∈ c) :
    MapsTo f s c := by
  obtain ⟨x, -, rfl⟩ := ring
  rw [connectedComponentIn_eq hx, mapsTo_iff_image_subset]
  exact (con.image _ ct).subset_connectedComponentIn
    (mem_image_of_mem _ ht) sub.image_subset

private lemma ring_subset {γ : Set ℂ} (ring : c ∈ components γ) : c ⊆ γ := by
  obtain ⟨_, _, rfl⟩ := ring
  exact connectedComponentIn_subset _ _

variable {D : Bool → Set ℂ} {C : ℝ → Set Circle} {a u : ℂ → ℝ}

private lemma max_node (d : ReturnSystem D) (fit : MatchesEnds D C) (w : HasSmoothLifts C)
    (ring : c ∈ components (joinReturns M D C)) (p : AngleLifts M c a u)
    {x} (hx : x ∈ c) (maximal : IsMaxOn u c x) (m : M.height x ∈ core) :
    parityCos (a x) = M.height x ∧ |M.height x| = 1 := by
  have xpl := ring_subset ring hx
  obtain ⟨θ, e⟩ := M.centralAnnulus_reach (d.sub _ _ xpl) (core_subset_belt m)
  let s := M.height x
  have θC : θ ∈ C s := (d.node_iff fit M m _).mp (by rwa [e])
  obtain ⟨f, ct, k, all⟩ := w.exists_continuous_strand M θC
  have here := k.trans e
  have alt (t) (ht : t ∈ core) : M.height (f t) = t := by
    obtain ⟨y, -, eq⟩ := all t ht
    rw [eq, M.centralAnnulus_height _ (core_subset_belt ht)]
  have path : MapsTo f core c := by
    apply mapsTo_component ring isPreconnected_Icc ct _ (show s ∈ core from m)
    · rwa [here]
    intro t ht
    obtain ⟨y, r, eq⟩ := all t ht
    rw [eq]
    exact node_into ht r
  have waveEq (t) (ht : t ∈ core) : a (f t) = a x := by
    rw [← here]
    exact angular_const isPreconnected_Icc (p.continuous_angle.comp ct path)
      (fun t ht => p.inner_phase _ (path ht) (by rwa [alt t ht])) ht m
  have slopeEq (t) (ht : t ∈ core) :
      u (f t) - (t+1)/2 * parityCos (a x) =
      u x - (s+1)/2 * parityCos (a x) := by
    have cty : ContinuousOn (fun t => u (f t) - (t+1)/2 * parityCos (a x)) core :=
      (p.continuous_twist.comp ct path).sub (((continuousOn_id.add continuousOn_const).div_const _).mul
        continuousOn_const)
    rw [show u x = u (f s) by rw [here]]
    apply angular_const isPreconnected_Icc cty _ ht m
    intro v hv
    rw [Manifold.PlanarIsotopy.spin_sub, p.inner_twist _ (path hv) (by rwa [alt v hv]),
      alt v hv, waveEq _ hv, div_self']
  have mag := parityCos_unit (p.inner_phase x hx m)
  have eq : parityCos (a x) = s := by
    have lo : -1 ≤ s := m.1
    have hi : s ≤ 1 := m.2
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp mag with plus|minus
    · have h1 : 1 ∈ core := edge_core true
      have b := slopeEq 1 h1
      rw [plus] at b ⊢
      linarith [show u (f 1) ≤ u x from maximal (path h1)]
    · have h0 : -1 ∈ core := edge_core false
      have b := slopeEq (-1) h0
      rw [minus] at b ⊢
      linarith [show u (f (-1)) ≤ u x from maximal (path h0)]
  exact ⟨eq,(show |s| = 1 by rwa [← eq])⟩

private lemma maximum_in_sideCurves (d : ReturnSystem D) (fit : MatchesEnds D C)
    (w : HasSmoothLifts C)
    (ring : c ∈ components (joinReturns M D C)) (p : AngleLifts M c a u)
    {x} (hx : x ∈ c) (maximal : IsMaxOn u c x) :
    x ∈ sideCurves M D := by
  rcases ring_subset ring hx with g | ⟨s,hs,θ,h,rfl⟩
  · exact g
  have mag : |s| = 1 := by
    have e := M.centralAnnulus_height θ (core_subset_belt hs)
    simpa only [e] using (max_node d fit w ring p hx maximal (by rwa [e])).2
  obtain ⟨b, rfl⟩ : ∃ b, s = edge b := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp mag with a|a
    · exact ⟨true, a⟩
    · exact ⟨false, a⟩
  rw [fit.at_edge] at h
  exact mem_iUnion.mpr ⟨b, _, h, M.map_annulusCoords b θ (core_subset_belt hs)⟩

private lemma no_disk_of_return (post : ReturnsSeparateHoles) (d : ReturnSystem D)
    (fit : MatchesEnds D C) (w : HasSmoothLifts C)
    (ring : c ∈ components (joinReturns M D C)) (p : AngleLifts M c a u)
    (cmp : IsCompact c) (ne : c.Nonempty) : False := by
  obtain ⟨x, hx, maximal⟩ := cmp.exists_isMaxOn ne p.continuous_twist
  obtain ⟨b, z, hz, rfl⟩ := mem_iUnion.mp (maximum_in_sideCurves d fit w ring p hx maximal)
  have ret := (d.returns b).separatesPoles_arc _ ⟨z, hz, rfl⟩
  obtain ⟨f, hf, set⟩ := ret.toDiskArc.properArc
  have dmap : MapsTo f seg (D b) := by
    rw [mapsTo_iff_image_subset, set]
    exact connectedComponentIn_subset _ _
  obtain ⟨s, hs, here⟩ := (show z ∈ f '' seg by rw [set]; exact mem_connectedComponentIn hz)
  have sub : MapsTo f seg twicePuncturedDisk := fun _ t => d.subset_twicePuncturedDisk b (dmap t)
  let g t := M.map b (f t)
  have ct : ContinuousOn g seg := fun _ t =>
    (show Skein.FramedFamily.LocalDiffeoAt ComplexPlane ComplexPlane (M.map b) _ from (M.oriented b (sub t)).regular).continuous.comp_continuousWithinAt
      (hf.embeddedArc.ct _ t)
  have eq : g s = M.map b z := congrArg _ here
  have maps : MapsTo g seg c :=
    mapsTo_component ring isPreconnected_Icc ct
      (fun _ t => .inl (mem_iUnion.mpr ⟨b, _, dmap t, rfl⟩)) hs (eq ▸ hx)
  have seam (t) (ht : t ∈ seg) (dry : f t ∉ openDisk (endpointRadius b)) :
      parityCos (a (g t)) = edge b := by
    have end_ := (d.returns b).toRadialCurve.ends_boundaryCircle ⟨dmap ht, dry⟩
    have e : M.height (g t) = edge b :=
      endpointRadius_height M _ (sub ht) (mem_boundaryCircle.mp end_)
    have ueq : u (g t) = u (g s) :=
      angular_const isPreconnected_Icc (p.continuous_twist.comp ct maps)
        (fun t ht => p.outer_twist (g t) b (maps ht) (d.sideCurves_side M (dmap ht))) ht hs
    have maxT : IsMaxOn u c (g t) := by
      intro y hy
      rw [ueq, eq]
      exact maximal hy
    exact (max_node d fit w ring p (maps ht) maxT (by rw [e]; apply edge_core)).1.trans e
  obtain ⟨v, sweep, mag⟩ := unit_sweep post b hf sub (by rwa [set])
  have measured : AngleChange (phaseRatio 1 ∘ f) (a (g 1) - a (g 0)) :=
    ⟨_, p.continuous_angle.comp ct maps, fun t ht => (p.outer_phase b _ (sub ht) (maps ht)).symm, rfl⟩
  rw [sweep.unique measured] at mag
  have toggle := parityCos_toggle mag
  rw [seam 0 seg_zero hf.left, seam 1 seg_one hf.right] at toggle
  cases b <;> norm_num [edge] at toggle

private lemma smoothJordanCurve_of_component {γ : Set ℂ} (plate : Multicurve 3 γ)
    (ring : c ∈ components γ) :
    SmoothJordanCurve c := by
  let : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)
  obtain ⟨ι, _, f, pieces, rfl⟩ := loops plate.compact plate.mid
  obtain ⟨x, hx, rfl⟩ := ring
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  rw [← pieces.component hi]
  rw [show f i '' _ = range (f i) from image_univ]
  exact smoothJordanCurve_of_chunk (pieces.embeddedArc i)

/-- No disk components after changing the matching. -/
lemma ReturnSystem.clean (d : ReturnSystem D) (post : ReturnsSeparateHoles) (fit : MatchesEnds D C)
    (w : HasSmoothLifts C) (M : PageCharts) :
    EssentialMulticurve 3 (joinReturns M D C) := by
  have plate := d.plate fit w M
  refine ⟨plate, ?_⟩
  intro c ring
  have hoop := smoothJordanCurve_of_component plate ring
  have sub := (ring_subset ring).trans plate.sub
  refine ⟨hoop, sub, ?_⟩
  by_contra none
  have disk : closedRegion c ⊆ puncturedPlane 3 := by
    intro x hx
    by_cases h : x ∈ c
    · exact sub h
    · exact fun k => none ⟨x, ⟨hx, h⟩, k⟩
  obtain ⟨a, u, p⟩ := angleLifts_of_disk hoop disk M
  exact no_disk_of_return post d fit w ring p hoop.compact hoop.connected.nonempty

end Western.Checkerboard

end

end OAI.Geometry.ExoticSphere
