import OAI.Geometry.ExoticSphere.CollarSlots.ProfilePlacements

/-!
Interpolation between placements moves selected supports across a thin slab.
-/

/-! A smooth interpolation between any two `Reparametrization` placements. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CollarSlots

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open Incidence
open Decomposition Skein.FramedFamily SlotAction
open scoped ContDiff

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p}

variable {c d : Color}

namespace Admissible

open Real (smoothTransition)

def blendFn (f g : ℝ → ℝ) (t w : ℝ) :=
  (1 - smoothTransition t) * f w + smoothTransition t * g w

lemma blend_same {f g} {w} (h : f w = g w) (t) :
    blendFn f g t w = f w := by unfold blendFn; rw [← h]; ring

lemma compatibleHeight {m : TorusMatrix} {f g} (hf : CompatibleHeight m f)
    (hg : CompatibleHeight m g) (t : ℝ) :
    CompatibleHeight m (blendFn f g t) where
  smooth := (contDiff_const.mul hf.smooth).add (contDiff_const.mul hg.smooth)
  det_mul_deriv_pos w := by
    unfold blendFn
    have k := hf.smooth.differentiable (by decide) w
    have l := hg.smooth.differentiable (by decide) w
    rw [deriv_fun_add (k.const_mul _) (l.const_mul _),
      deriv_const_mul _ k, deriv_const_mul _ l, mul_add, mul_left_comm (m.det : ℝ),
      mul_left_comm (m.det : ℝ)]

    exact (convex_Ioi (0 : ℝ) (x := (m.det : ℝ)*deriv f w) (y := (m.det : ℝ)*deriv g w))
      (hf.det_mul_deriv_pos w) (hg.det_mul_deriv_pos w)
      (sub_nonneg.mpr (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
      (sub_add_cancel ..)

lemma blend_fixed_near_end {f g : ℝ → ℝ} {y} (hf : f =ᶠ[𝓝 y] id) (hg : g =ᶠ[𝓝 y] id) (t) :
    blendFn f g t =ᶠ[𝓝 y] id :=
  EventuallyEq.trans ((hf.trans hg.symm).mono fun _ h => blend_same h t) hf

lemma blend {s r' : Slot} {m : TorusMatrix} {f g}
    (hf : Admissible c d s r' m f) (hg : Admissible c d s r' m g) (t) :
    Admissible c d s r' m (blendFn f g t) where
  src := hf.src
  dest := hf.dest
  fixed_outside_slot := hf.fixed_outside_slot
  compatible := compatibleHeight hf.compatible hg.compatible _
  maps _ h := convex_Ioo _ _ (hf.maps h) (hg.maps h)
      (sub_nonneg.mpr (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
      (sub_add_cancel ..)
  left h := ⟨(hf.left h).1, blend_fixed_near_end (hf.left h).2 (hg.left h).2 _⟩
  right h := ⟨(hf.right h).1, blend_fixed_near_end (hf.right h).2 (hg.right h).2 _⟩

end Admissible

namespace Reparametrization
open Admissible
variable (q q' : Reparametrization c d)

def blend (t : ℝ) : Reparametrization c d where
  heightMap s := blendFn (q.heightMap s) (q'.heightMap s) t
  admissible s h := (q.admissible s h).blend (q'.admissible s h) _

lemma eq_of_fn (h : q.heightMap = q'.heightMap) : q = q' := by
  cases q; cases q'; congr

lemma blend_zero : q.blend q' 0 = q := by
  apply eq_of_fn
  funext
  simp [Reparametrization.blend, blendFn]

lemma blend_one : q.blend q' 1 = q' := by
  apply eq_of_fn
  funext
  simp [Reparametrization.blend, blendFn]

def plain (c : Color) : Reparametrization c c where
  heightMap _ := id
  admissible _ h := Admissible.refl h

end Reparametrization

namespace SlotAtlas

variable (W : SlotAtlas O)

lemma stretch_plain : (W.stretch (.plain c)).f = id := by
  funext x
  apply W.pointLabel_inj
  rw [pointLabel_stretch, id]
  cases W.pointLabel c x <;> rfl

variable (q q' : Reparametrization c d)

/-- Two layouts fix a common neighborhood of each core, so interpolating all profiles fixes that
neighborhood as well. -/
lemma stretch_blend_core {x i y} (h : W.pointLabel c x = .core i y) :
    ∀ᶠ x' in 𝓝 x, ∀ t, (W.stretch q).f x' = (W.stretch (q.blend q' t)).f x' := by
  filter_upwards [W.near_reparametrize q h, W.near_reparametrize q' h] with x' hx hx' t
  have same : (W.stretch q).f x' = (W.stretch q').f x' :=
    (W.embed d).inj (hx.symm.trans hx')
  apply W.pointLabel_inj
  have e := congrArg (W.pointLabel d) same
  erw [pointLabel_stretch, pointLabel_stretch] at e ⊢
  revert e
  cases W.pointLabel c x' with
  | core _ _ => intro; rfl
  | tube s z w =>
    intro e
    injection e with _ _ g
    exact congrArg (PointLabel.tube s z) (Admissible.blend_same g t).symm

private abbrev ambientCylinder := AnnularWords.models.torus.toOpenManifold.prod R

private lemma ambientCylinder_blend (q q' : Reparametrization c d) {s} (hs : s ∈ SlotAction.slots c)
    (t : ℝ) (z : ambientCylinder.X) :
    SmoothAt (R.prod ambientCylinder) ambientCylinder
      (fun y => (y.2.1, (q.blend q' y.1).heightMap s y.2.2)) (t, z) := by
  have a : ContDiff ℝ ∞ (fun y : ℝ × ℝ => (q.blend q' y.1).heightMap s y.2) :=
    let c := Real.smoothTransition.contDiff.comp (contDiff_fst (𝕜 := ℝ) (n:=∞) (F := ℝ))
    (((contDiff_const.sub c).mul ((q.admissible s hs).compatible.smooth.comp contDiff_snd)).add
      (c.mul ((q'.admissible s hs).compatible.smooth.comp contDiff_snd)))
  have f : SmoothAt (R.prod R) R (fun y => (q.blend q' y.1).heightMap s y.2) (t, z.2) :=
    smoothAt_of_global (a.contMDiff.comp (ContMDiff.prodMk_space contMDiff_fst contMDiff_snd)) _
  exact smoothAt_snd.fst.pair (f.comp (A := R.prod ambientCylinder) (B := R.prod R) (x := (t, z))
      (f := fun y => (y.1, y.2.2)) (smoothAt_fst.pair smoothAt_snd.snd))

private lemma peel {m n k : ℕ} {P : OpenManifold m} {Q : OpenManifold n} {Z : OpenManifold k}
    {f : P.X → Q.X} {x} (hf : LocalDiffeoAt P Q f x) {g : Q.X → Z.X}
    (h : SmoothAt P Z (g ∘ f) x) : SmoothAt Q Z g (f x) := by
  apply (SmoothAt.comp (f := hf.inv) (g := g ∘ f) (by rw [hf.at_inv]; exact h)
    hf.localDiffeoAt_inv.smoothAt).congr
  exact hf.right.fun_comp _

lemma smooth_blend (t : ℝ) (x) :
    SmoothAt (R.prod (chamberSpace O c).toOpenManifold) (chamberSpace O d).toOpenManifold
      (fun y => (W.stretch (q.blend q' y.1)).f y.2) (t, x) := by
  cases e : W.pointLabel c x with
  | core i y =>
    apply ((LocalDiffeoAt.smoothAt ((W.stretch q).preservesOrientation.pointwise x).regular).comp
        smoothAt_snd).congr
    filter_upwards [continuous_snd.continuousAt.eventually (W.stretch_blend_core q q' e)]
      with y hy using hy _
  | tube s z w =>
    have h := W.pointLabel_valid c x
    rw [e] at h
    obtain ⟨hs, hw⟩ := h
    rw [← W.recall_tube e hs]
    apply peel (localDiffeoAt_id.prod (W.tube_pos hw z).regular)
    have g := (q.blend q' t).admissible s hs
    apply ((LocalDiffeoAt.smoothAt (W.tube_pos (hs := g.dest) (g.maps hw) z).regular).comp
      (ambientCylinder_blend q q' hs t (z, w))).congr

    filter_upwards [continuous_snd.snd.continuousAt (show openSlot c s ∈
          𝓝 w from isOpen_Ioo.mem_nhds hw)]
      with ⟨t, z, w⟩ h
    exact (W.tube_reparametrize (hs := hs) _ h z).symm

end SlotAtlas
end CollarSlots

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CollarSlots.SlotAtlas

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open Incidence
open Decomposition Skein.FramedFamily SlotAction
open scoped ContDiff

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p}

variable (W : SlotAtlas O) (b : Bool)

abbrev UnionRegion (O : WestComplement p) (b : Bool) := chamber O (.ambient b)

abbrev UnionInterior (O : WestComplement p) (b : Bool) := (UnionRegion O b).inside.X

def patch : Set (UnionInterior O b) := ⋃ i, range (W.vertexIn b i).f

abbrev joins (b : Bool) := {s | hi s ∈ live b}

lemma right_join {s} (hs : s ∈ joins b) : right (.ambient b) s = collarLength :=
  (right_root (c := .ambient b) (s := s) trivial).mpr hs

lemma right_open {s} (hs : s ∉ joins b) : right (.ambient b) s = 1 := by
  cases b
  · have : hi s = 3 := not_not.mp hs
    simp [right, this]
  exact (hs trivial).elim

def joint (s : Slot) (z : Angles) : UnionInterior O b :=
  (W.slotEmb b s).f (z, 0)

lemma pointLabel_joint (s z) : W.pointLabel (.ambient b) (W.joint b s z) = .tube s z 0 :=
  W.pointLabel_slot b s z 0

lemma continuous_joint (s) : Continuous (W.joint b s) :=
  (W.slotEmb b s).embedding.continuous.comp (continuous_id.prodMk continuous_const)

lemma joint_inj : Injective (uncurry (fun s : joins b => W.joint b s)) := by
  rintro ⟨s, z⟩ ⟨t, y⟩ h
  have h' := (W.pointLabel_joint b s z).symm.trans
    ((congrArg (W.pointLabel (.ambient b)) h).trans (W.pointLabel_joint b t y))
  injection h' with hs hz
  exact Prod.ext (Subtype.ext hs) hz

lemma joint_off (s z) : W.joint b s z ∉ W.patch b := by
  intro h
  obtain ⟨i, h⟩ := mem_iUnion.mp h
  exact Set.disjoint_left.mp (W.vertex_slot_disjoint b i s) h ⟨_, rfl⟩

lemma patch_core {x i y} (h : W.pointLabel (.ambient b) x = .core i y) :
    x ∈ W.patch b := by
  obtain ⟨hi', deep⟩ := h ▸ W.pointLabel_valid (.ambient b) x
  exact mem_iUnion.mpr ⟨⟨i, hi'⟩, W.vertex_range.mpr (h.symm ▸ ⟨rfl, deep⟩)⟩

lemma patch_tube {x s z w} (h : W.pointLabel (.ambient b) x = .tube s z w) :
    x ∈ W.patch b ↔ w < -1 ∨ 1 < w := by
  constructor
  · intro hx
    obtain ⟨i, hx⟩ := mem_iUnion.mp hx
    rcases Valid.beyond_endpoint (h ▸ W.vertex_range.mp hx) with h|h
    · exact Or.inl h.2
    · exact Or.inr h.2
  obtain ⟨_, l, r⟩ := h ▸ W.pointLabel_valid (.ambient b) x

  rintro (k|k)
  · refine mem_iUnion.mpr ⟨⟨_, low_live s b⟩, W.vertex_range.mpr ?_⟩
    rw [h]
    exact ⟨Or.inl rfl, by simpa [left] using l, by simpa [right] using k⟩
  · have j : s ∈ joins b := by
      by_contra e
      rw [right_open b e] at r
      exact (not_lt_of_ge k.le) r
    rw [right_join b j] at r
    refine mem_iUnion.mpr ⟨⟨_, j⟩, W.vertex_range.mpr ?_⟩
    rw [h]
    exact ⟨Or.inr
        rfl, by simpa [left, (lo_lt s).ne] using k, by simpa [right, (lo_lt s).ne] using r⟩

def gap (s : Slot) (a : ℝ) (k : Set (UnionInterior O b)) : Prop :=
  ∀ x ∈ k, ∀ z w, W.pointLabel (.ambient b) x = .tube s z w → a < |w|

lemma gap_patch (s : Slot) : W.gap b s 1 (W.patch b) :=
  fun _ hx _ _ h => lt_abs.mpr (((W.patch_tube b h).mp hx).symm.imp id (fun t => by linarith))

lemma enlarge_gap (s : Slot) {a : ℝ} (ha : 0 ≤ a) (ha' : a < collarLength)
    {k} (c : IsCompact k) (g : W.gap b s a k) {maxD : ℝ} (m : a < maxD) :
    ∃ a', a < a' ∧ a' < maxD ∧ W.gap b s a' k := by
  have := r.Y.hausdorff

  let U := (Prod.snd ⁻¹' full) ∩
    (W.map s ⁻¹' ((W.embed (.ambient b)).f '' k)ᶜ)
  have op : IsOpen U :=
    (W.cont_map s).isOpen_inter_preimage (isOpen_Ioo.preimage continuous_snd)
      (c.image (W.embed (.ambient b)).embedding.continuous).isClosed.isOpen_compl
  have sub : univ ×ˢ (Icc (-a) a) ⊆ U := by
    rintro ⟨z, w⟩ hw
    have l : |w| ≤ a := abs_le.mpr hw.2
    have h : w ∈ full := abs_lt.mp (l.trans_lt ha')
    refine ⟨h, ?_⟩
    rintro ⟨x, hx, e⟩
    exact (not_lt_of_ge l) (g x hx z w ((congrArg W.label e).trans (W.name_map s z w h)))
  obtain ⟨u, v, _, ov, su, sv, inc⟩ := generalized_tube_lemma isCompact_univ isCompact_Icc op sub
  have nei : {w | w ∈ v ∧ -w ∈ v} ∈ 𝓝 a := by
    exact inter_mem (ov.mem_nhds (sv ⟨by linarith, le_rfl⟩))
      (continuous_neg.continuousAt (ov.mem_nhds (sv ⟨le_rfl, by linarith⟩)))
  obtain ⟨l, r, ⟨l', r'⟩, mid⟩ := mem_nhds_iff_exists_Ioo_subset.mp nei
  obtain ⟨a', t, t'⟩ := exists_between (lt_min m r')
  obtain ⟨t₁, t₂⟩ := lt_min_iff.mp t'

  refine ⟨a', t, t₁, fun x hx z w h => ?_⟩
  by_contra! small
  have hw : w ∈ v := by
    obtain ⟨i, j⟩ := mid ⟨l'.trans (g x hx z w h), small.trans_lt t₂⟩
    rcases abs_choice w with e|e
    · rwa [e] at i
    rwa [e, neg_neg] at j
  exact (inc (show (z, w) ∈ u ×ˢ v from ⟨su trivial, hw⟩)).2 ⟨x, hx, W.via_map h⟩

lemma patch_margin {k} (c : IsCompact k) (sub : k ⊆ W.patch b) (s : Slot) :
    ∃ d, 1 < d ∧ d < collarLength ∧ W.gap b s d k :=
  W.enlarge_gap b s zero_le_one (by norm_num [collarLength]) c
    (fun x hx => W.gap_patch b s x (sub hx)) (by norm_num [collarLength])

lemma gap_joint (s : Slot) {k} (c : IsCompact k) (h : ∀ z, W.joint b s z ∉ k) :
    ∃ a, 0 < a ∧ a < 1 ∧ W.gap b s a k :=
  W.enlarge_gap b s le_rfl (by norm_num [collarLength]) c (by
    intro x hx z w e
    refine abs_pos.mpr ?_
    rintro rfl
    exact h z ((W.pointLabel_inj _ (e.trans (W.pointLabel_joint ..).symm)) ▸ hx)) zero_lt_one

lemma focus (p : Manifold.Collars.IncreasingDiffeo) {d y z : ℝ}
    (dy : -d < y) (zd : z < d) (yz : y ≤ z)
    (a : -d < p y) (b : p z < d) :
    ∃ q : Manifold.Collars.IncreasingDiffeo, EqOn q p (Icc y z) ∧ ∀ w, d ≤ |w| → q w = w := by
  obtain ⟨f, l, r⟩ := Manifold.Collars.IncreasingDiffeo.refl.splice' p dy a
  obtain ⟨q, L, R⟩ := f.splice' .refl zd (by rw [r _ yz]; exact b)
  refine ⟨q, fun w h => (L w h.2).trans (r w h.1), fun w h => ?_⟩
  rcases le_abs.mp h with h|h
  · exact R w h
  rw [L w (by linarith), l w (by linarith)]; rfl

private lemma profile_admissible {s : Slot} (q : Manifold.Collars.IncreasingDiffeo) {d : ℝ}
    (d' : d < collarLength) (fix : ∀ w, d ≤ |w| → q w = w)
    (hi : q (right (.ambient b) s) ≤ right (.ambient b) s) :
    Admissible (.ambient b) (.ambient b) s s 1 q where
  src := trivial
  dest := trivial
  fixed_outside_slot _ := ⟨rfl, rfl⟩
  compatible := CompatibleHeight.profile det_unit q
  maps := by
    rintro w ⟨l, r⟩
    have h := q.strict l
    rw [fix _ ((le_abs.mpr) (Or.inr (by simpa [left] using d'.le)))] at h
    exact ⟨h, (q.strict r).trans_le hi⟩
  left h := ⟨h, (eventually_lt_nhds (neg_lt_neg d')).mono fun w hw =>
    fix w (le_abs.mpr (Or.inr (by linarith)))⟩

  right h := ⟨h, (eventually_gt_nhds d').mono fun w hw =>
    fix w (le_abs.mpr (Or.inl hw.le))⟩

private lemma profile_slot (s : Slot) {k} (c : IsCompact k)
    (h : s ∈ joins b → ∀ z, W.joint b s z ∉ k)
    {d : ℝ} (hd : 1 < d) (d' : d < collarLength) :
    ∃ q : Manifold.Collars.IncreasingDiffeo,
      Admissible (.ambient b) (.ambient b) s s 1 q ∧
      (∀ w, d ≤ |w| → q w = w) ∧
      ∀ x ∈ k, ∀ z w, W.pointLabel (.ambient b) x = .tube s z w → q w < -1 ∨ 1 < q w := by
  by_cases hj : s ∈ joins b
  · obtain ⟨a, i, m, g⟩ := W.gap_joint b s c (h hj)
    obtain ⟨p, l, r⟩ :=
      Manifold.Collars.IncreasingDiffeo.through (by linarith : -a < a) (by norm_num : (-1 : ℝ) < 1)
    obtain ⟨q,e,f⟩ := focus p (neg_lt_neg (m.trans hd)) (m.trans hd)
      (by linarith) (by rw [l]; linarith) (by rwa [r])
    refine ⟨q, profile_admissible b q d' f ?_, f, ?_⟩
    · rw [right_join b hj]
      exact (f _ (le_abs.mpr (Or.inl d'.le))).le
    intro x hx z w k
    rcases lt_abs.mp (g x hx z w k) with h|h
    · exact Or.inr ((e ⟨by linarith, le_rfl⟩).trans r ▸ q.strict h)
    · exact Or.inl ((e ⟨le_rfl, by linarith⟩).trans l ▸ q.strict (by linarith))

  have hmove : Manifold.Collars.IncreasingDiffeo.translate (-2) 1 = -1 := by norm_num [Manifold.Collars.IncreasingDiffeo.translate]
  obtain ⟨q,e,f⟩ := focus (Manifold.Collars.IncreasingDiffeo.translate (-2)) (by linarith) hd le_rfl
    (by rw [hmove]; linarith) (by rw [hmove]; linarith)
  have l := (e ⟨le_rfl, le_rfl⟩).trans hmove
  refine ⟨q, profile_admissible b q d' f ?_, f, ?_⟩
  · rw [right_open b hj, l]; norm_num
  intro x _ z w k
  obtain ⟨_, _, r⟩ := k ▸ W.pointLabel_valid (.ambient b) x
  rw [right_open b hj] at r
  exact Or.inl (l ▸ q.strict r)

lemma evacuate {k l} (c : IsCompact k)
    (h : ∀ s ∈ joins b, ∀ z, W.joint b s z ∉ k)
    (c' : IsCompact l) (hl : l ⊆ W.patch b) :
    ∃ q : Reparametrization (.ambient b) (.ambient b),
      MapsTo (W.stretch q).f k (W.patch b) ∧
      ∀ x ∈ l, (W.stretch q).f =ᶠ[𝓝 x] id := by
  choose d hd d' g using W.patch_margin b c' hl
  choose f fits fix ok using fun s => W.profile_slot b s c (h s) (hd s) (d' s)
  let q : Reparametrization (.ambient b) (.ambient b) := ⟨fun s => (f s).fn, fun s _ => fits s⟩
  refine ⟨q, ?_, ?_⟩
  · intro x hx
    have e := W.pointLabel_stretch q x
    cases he : W.pointLabel (.ambient b) x with
    | core i y =>
      rw [he] at e
      exact W.patch_core b e

    | tube s z w =>
      rw [he] at e
      exact (W.patch_tube b e).mpr (ok s x hx z w he)
  intro x hx
  have near : ∀ᶠ x' in 𝓝 x,
      ∀ s, ¬∃ z w, w ∈ Icc (-(d s)) (d s) ∧ W.pointLabel (.ambient b) x' = .tube s z w := by
    rw [eventually_all]
    intro s
    have sub : Icc (-(d s)) (d s) ⊆ full :=
      fun w hw => abs_lt.mp ((abs_le.mpr hw).trans_lt (d' s))
    apply (W.closed_lake (.ambient b) s isCompact_Icc sub).isOpen_compl.mem_nhds
    rintro ⟨z, w, hw, e⟩
    exact (not_lt_of_ge (abs_le.mpr hw)) (g s x hx z w e)
  filter_upwards [near] with x' hx'
  apply W.pointLabel_inj
  rw [pointLabel_stretch, id_eq]
  cases e : W.pointLabel (.ambient b) x' with
  | core _ _ => rfl
  | tube s z w =>
    exact congrArg (PointLabel.tube s z) (fix s w (le_of_not_ge
      (fun h => hx' s ⟨z, w, abs_le.mp h, e⟩)))

end CollarSlots.SlotAtlas

end

end OAI.Geometry.ExoticSphere
