import OAI.Geometry.ExoticSphere.CollarSlots.SlotAtlas
import OAI.Geometry.Manifold.Collars.IncreasingDiffeomorphisms

/-!
A placement between collars is specified by compatible interval maps in the slot coordinates.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace CollarSlots

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open Incidence
open Decomposition SlotAction

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p}

open scoped ContDiff

structure CompatibleHeight (t : TorusMatrix) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  det_mul_deriv_pos (x) : 0 < t.det * deriv f x

lemma det_sign (t : TorusMatrix) : t.det = 1 ∨ t.det = -1 := by
  have : t.det * t.det = 1 := t.det_sq
  have h : (t.det-1) * (t.det+1) = 0 := by nlinarith
  exact (mul_eq_zero.mp h).imp (by omega) (by omega)

lemma det_unit : (1 : TorusMatrix).det = 1 := rfl

lemma det_mul (t u : TorusMatrix) : (t*u).det = t.det * u.det := by
  simp only [TorusMatrix.det, TorusMatrix.mul_a, TorusMatrix.mul_b, TorusMatrix.mul_c,
      TorusMatrix.mul_d]
  ring

namespace CompatibleHeight
variable {t u : TorusMatrix} {f g : ℝ → ℝ}

lemma profile (ht : t.det = 1) (q : Manifold.Collars.IncreasingDiffeo) : CompatibleHeight t q :=
  ⟨q.smooth, fun x => by simpa only [ht, Int.cast_one, one_mul] using q.speed x⟩

lemma refl : CompatibleHeight 1 id :=
  profile det_unit .refl

lemma turn (t : TorusMatrix) : CompatibleHeight t (fun x => t.det * x) :=
  ⟨by fun_prop, fun _ => by rcases det_sign t with h|h <;> simp [h]⟩

lemma comp (hu : CompatibleHeight u g) (ht : CompatibleHeight t f) :
    CompatibleHeight (u*t) (g ∘ f) := by
  refine ⟨hu.smooth.comp ht.smooth, fun x => ?_⟩
  rw [deriv_comp x (hu.smooth.differentiable (by decide) _)
    (ht.smooth.differentiable (by decide) _),det_mul,Int.cast_mul,mul_mul_mul_comm]
  exact mul_pos (hu.det_mul_deriv_pos _) (ht.det_mul_deriv_pos _)

lemma deriv_pos (h : CompatibleHeight t f) (ht : t.det = 1) (x : ℝ) : 0 < deriv f x := by
  simpa [ht] using h.det_mul_deriv_pos x

lemma deriv_neg (h : CompatibleHeight t f) (ht : t.det = -1) (x : ℝ) : deriv f x < 0 := by
  simpa [ht] using h.det_mul_deriv_pos x

lemma mono (h : CompatibleHeight t f) (ht : t.det = 1) : StrictMono f :=
  strictMono_of_deriv_pos (h.deriv_pos ht)

lemma anti (h : CompatibleHeight t f) (ht : t.det = -1) : StrictAnti f :=
  strictAnti_of_deriv_neg (h.deriv_neg ht)

lemma inj (h : CompatibleHeight t f) : Injective f := by
  rcases det_sign t with e|e
  · exact (h.mono e).injective
  · exact (h.anti e).injective

lemma reg (h : CompatibleHeight t f) : realLine.LocalDiffeo realLine f := by
  rcases det_sign t with e|e
  · exact (Manifold.Orientation.positive_real h.smooth (h.deriv_pos e)).regular
  · exact (Manifold.Orientation.negative_real h.smooth (h.deriv_neg e)).regular

lemma prod_positive (h : CompatibleHeight t f) :
    Manifold.Orientation.PreservesOrientation cylinderOrientation cylinderOrientation
      (Prod.map t.act f) := by
  unfold cylinderOrientation
  rw [AnnularWords.Models.torus_dir']
  rcases det_sign t with e|e
  · exact (Manifold.Orientation.positive_turn (show 0 < t.det by omega)).neg.prod
      (Manifold.Orientation.positive_real h.smooth (h.deriv_pos e))
  · have := (Manifold.Orientation.negative_turn (show t.det < 0 by omega)).negL.prod
      (Manifold.Orientation.negative_real h.smooth (h.deriv_neg e))
    rw [Manifold.Orientation.rightFirst_neg_right,
        ← Manifold.Orientation.rightFirst_neg_left] at this
    exact this

end CompatibleHeight

variable {c d d' : Color} {s r' u : Slot} {t t' : TorusMatrix} {f g : ℝ → ℝ}

structure Admissible (c d : Color) (s r' : Slot) (t : TorusMatrix) (f : ℝ → ℝ) : Prop where
  src : s ∈ SlotAction.slots c
  dest : r' ∈ SlotAction.slots d
  compatible : CompatibleHeight t f
  maps : MapsTo f (openSlot c s) (openSlot d r')
  fixed_outside_slot : c ≠ .band → s = r' ∧ t = 1
  left : lo s ∈ vertices c → lo r' ∈ vertices d ∧ f =ᶠ[𝓝 (-collarLength)] id
  right : hi s ∈ vertices c → hi r' ∈ vertices d ∧ f =ᶠ[𝓝 collarLength] id

lemma Admissible.refl (hs : s ∈ SlotAction.slots c) : Admissible c c s s 1 id where
  src := hs
  dest := hs
  compatible := .refl
  maps := mapsTo_id _
  fixed_outside_slot _ := ⟨rfl, rfl⟩
  left h := ⟨h, .rfl⟩
  right h := ⟨h, .rfl⟩

lemma Admissible.torusCylinder (hr : r' ∈ SlotAction.slots d) (run : CompatibleHeight t f)
    (maps : MapsTo f Band (openSlot d r')) : Admissible .band d 0 r' t f where
  src := rfl
  dest := hr
  compatible := run
  maps := maps
  fixed_outside_slot h := (h rfl).elim
  left h := (show False from h).elim
  right h := (show False from h).elim

lemma Admissible.nonP (h : Admissible c d s r' t f) (hc : c ≠ .band) : d ≠ .band := by
  rcases (slots_iff hc).mp h.src with hl | hr
  · exact vertices_nonP (h.left hl).1
  · exact vertices_nonP (h.right hr).1

lemma Admissible.comp (hg : Admissible d d' r' u t' g) (hf : Admissible c d s r' t f) :
    Admissible c d' s u (t'*t) (g ∘ f) where
  src := hf.src
  dest := hg.dest
  compatible := hg.compatible.comp hf.compatible
  maps := hg.maps.comp hf.maps
  fixed_outside_slot h := by
    obtain ⟨rfl, rfl⟩ := hf.fixed_outside_slot h
    obtain ⟨rfl, rfl⟩ := hg.fixed_outside_slot (hf.nonP h)
    exact ⟨rfl, rfl⟩
  left h := by
    obtain ⟨h, hf⟩ := hf.left h
    obtain ⟨h, hg⟩ := hg.left h
    exact ⟨h, (hf.fun_comp g).trans hg⟩
  right h := by
    obtain ⟨h, hf⟩ := hf.right h
    obtain ⟨h, hg⟩ := hg.right h
    exact ⟨h, (hf.fun_comp g).trans hg⟩

namespace SlotAtlas
variable (W : SlotAtlas O)

structure RealizesSlot (c d : Color) (s r' : Slot) (t : TorusMatrix) (f : ℝ → ℝ)
    (e : Manifold.Collars.OrientedEmbedding (chamberSpace O c) (chamberSpace O d)) : Prop where
  admissible : Admissible c d s r' t f
  core {x i y} : W.pointLabel c x = .core i y → W.pointLabel d (e.f x) = .core i y
  tube {x z w} : W.pointLabel c x = .tube s z w →
    W.pointLabel d (e.f x) = .tube r' (t.act z) (f w)

lemma realizesSlot_refl (hs : s ∈ SlotAction.slots c) :
    W.RealizesSlot c c s s 1 id (.refl _) where
  admissible := .refl hs
  core h := h
  tube h := by rw [TorusMatrix.one_act]; exact h

lemma RealizesSlot.comp {W : SlotAtlas O} {e e'}
    (hg : W.RealizesSlot d d' r' u t' g e')
    (hf : W.RealizesSlot c d s r' t f e) :
    W.RealizesSlot c d' s u (t'*t) (g ∘ f) (e.comp e') where
  admissible := hg.admissible.comp hf.admissible
  core h := hg.core (hf.core h)
  tube h := by rw [TorusMatrix.mul_act]; exact hg.tube (hf.tube h)

def reparametrizeTube (h : Admissible .band d 0 r' t f) :
    Manifold.Collars.OrientedEmbedding torusCylinder.inside (chamberSpace O d) where
  f := W.tube d r' h.dest ∘ Prod.map t.act f ∘ Prod.map id Subtype.val
  preservesOrientation := Manifold.Orientation.positive_of fun (z, w) =>
    ((cylinderInclusion_positive.pointwise _).comp (h.compatible.prod_positive.pointwise _)).comp
      (W.tube_pos (h.maps w.prop) _)
  inj := by
    rintro ⟨z, w⟩ ⟨z', w'⟩ e
    have := congrArg (W.pointLabel d) e
    change W.pointLabel _ (W.tube _ _ _ (t.act z, f w)) =
      W.pointLabel _ (W.tube _ _ _ (t.act z', f w')) at this
    rw [W.pointLabel_tube (h.maps w.prop), W.pointLabel_tube (h.maps w'.prop)] at this
    injection this with _ hz hw
    exact Prod.ext (t.diffeomorph.injective hz) (Subtype.ext (h.compatible.inj hw))

lemma realizesSlot_torusCylinder (h : Admissible .band d 0 r' t f)
    {e : Manifold.Collars.OrientedEmbedding torusCylinder.inside (chamberSpace O d)}
    (tube : ∀ (z : Angles) (w : Band),
      W.pointLabel d (e.f (z, w)) = .tube r' (t.act z) (f w)) :
    W.RealizesSlot .band d 0 r' t f e where
  admissible := h
  core := by
    rintro ⟨z, w⟩ i y h
    cases (W.torusCylinder_name z w).symm.trans h
  tube := by
    rintro ⟨z, w⟩ z' w' h
    cases (W.torusCylinder_name z w).symm.trans h
    exact tube _ _

lemma reparametrizeTube_realizesSlot (h : Admissible .band d 0 r' t f) :
    W.RealizesSlot .band d 0 r' t f (W.reparametrizeTube h) :=
  W.realizesSlot_torusCylinder h fun _ w =>
    W.pointLabel_tube (hs := h.dest) (w := f w) (h.maps w.prop) _

end SlotAtlas

structure Reparametrization (c d : Color) where
  heightMap : Slot → ℝ → ℝ
  admissible (s : Slot) (h : s ∈ SlotAction.slots c) : Admissible c d s s 1 (heightMap s)

namespace Reparametrization

variable (p)

def mapLabel (q : Reparametrization c d) : PointLabel p → PointLabel p
  | .core i x => .core i x
  | .tube s z w => .tube s z (q.heightMap s w)

variable {p}

lemma owns_sub (q : Reparametrization c d) : vertices c ⊆ vertices d := by
  intro i hi
  obtain ⟨s, hs|hs⟩ := touches_some i
  · subst i
    exact ((q.admissible s ((slots_iff (vertices_nonP hi)).mpr (.inl hi))).left hi).1
  · subst i
    exact ((q.admissible s ((slots_iff (vertices_nonP hi)).mpr (.inr hi))).right hi).1

lemma valid (q : Reparametrization c d) {a : PointLabel p} (h : Valid c a) :
    Valid d (q.mapLabel p a) := by
  cases a
  · exact ⟨q.owns_sub h.1, h.2⟩
  · exact ⟨(q.admissible _ h.1).dest, (q.admissible _ h.1).maps h.2⟩

lemma inj (q : Reparametrization c d) {a b : PointLabel p}
    (h : Valid c a) (e : q.mapLabel p a = q.mapLabel p b) : a = b := by
  cases a <;> cases b
  · exact e
  · cases e
  · cases e
  rename_i s z w s' z' w'
  injection e with hs hz hw
  subst s' z'
  exact congrArg (PointLabel.tube s z) ((q.admissible s h.1).compatible.inj hw)

def moved (q : Reparametrization c d) (s : Slot) : Set ℝ :=
  {w | s ∈ SlotAction.slots c ∧ w ∈ openSlot c s ∧ q.heightMap s w ≠ w}

lemma closed_moved (q : Reparametrization c d) (s) :
    closure (q.moved s) ⊆ Icc (left c s) (right c s) :=
  closure_minimal (fun _ h => Ioo_subset_Icc_self h.2.1) isClosed_Icc

lemma compact_moved (q : Reparametrization c d) (s) : IsCompact (closure (q.moved s)) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (q.closed_moved s)

lemma closed_moved_full (q : Reparametrization c d) (s) :
    closure (q.moved s) ⊆ full := by
  intro w hw
  obtain ⟨l, r⟩ := q.closed_moved s hw
  obtain ⟨l', _, r'⟩ := depths c s
  rw [mem_closure_iff_frequently] at hw
  have hs := hw.exists.choose_spec.1
  constructor
  · by_contra! e
    have ew : w = -collarLength := le_antisymm e (l'.trans l)
    have el : left c s = -collarLength := le_antisymm (l.trans e) l'
    subst w
    obtain ⟨x, hx, he⟩ := (hw.and_eventually
      ((q.admissible s hs).left ((left_root _ _).mp el)).2).exists
    exact hx.2.2 he
  · by_contra! e
    have ew : w = collarLength := le_antisymm (r.trans r') e
    have er : right c s = collarLength := le_antisymm r' (e.trans r)
    subst w
    obtain ⟨x, hx, he⟩ := (hw.and_eventually
      ((q.admissible s hs).right ((right_root hs).mp er)).2).exists
    exact hx.2.2 he

end Reparametrization

namespace SlotAtlas
variable (W : SlotAtlas O)

def reparametrize (q : Reparametrization c d) (x : (chamberSpace O c).X) : (chamberSpace O d).X :=
  W.pointOfLabel d _ (q.valid (W.pointLabel_valid c x))

lemma pointLabel_reparametrize (q : Reparametrization c d) (x) :
    W.pointLabel d (W.reparametrize q x) = q.mapLabel p (W.pointLabel c x) :=
  W.pointLabel_read d _ (q.valid (W.pointLabel_valid c x))

lemma near_reparametrize (q : Reparametrization c d) {x i y} (h : W.pointLabel c x = .core i y) :
    (W.embed c).f =ᶠ[𝓝 x] (W.embed d).f ∘ W.reparametrize q := by
  filter_upwards [W.near_core h _ q.compact_moved q.closed_moved_full] with x' hx'
  apply W.name_inj
  change W.pointLabel c x' = W.pointLabel d (W.reparametrize q x')
  rw [pointLabel_reparametrize]
  have hv := W.pointLabel_valid c x'
  cases he : W.pointLabel c x' with
  | core _ _ => rfl
  | tube s z w =>
    rw [he] at hv
    have ef : q.heightMap s w = w := by
      by_contra e
      exact hx' he (subset_closure ⟨hv.1, hv.2, e⟩)
    exact congrArg (PointLabel.tube s z) ef.symm

lemma tube_reparametrize (q : Reparametrization c d) {hs : s ∈ SlotAction.slots c} {w}
    (hw : w ∈ openSlot c s) (z) :
    W.reparametrize q (W.tube c s hs (z, w)) =
    W.tube d s (q.admissible s hs).dest (z, q.heightMap s w) := by
  apply W.pointLabel_inj
  rw [pointLabel_reparametrize, W.pointLabel_tube hw, W.pointLabel_tube
      ((q.admissible s hs).maps hw)]
  rfl

lemma pos_reparametrize (q : Reparametrization c d) :
    Manifold.Orientation.PreservesOrientation (chamberSpace O c).orientation (chamberSpace O d).orientation
      (W.reparametrize q) := by
  refine Manifold.Orientation.positive_of fun x => ?_
  cases he : W.pointLabel c x with
  | core i y =>
    apply ((W.embed d).preservesOrientation.pointwise _).of_comp_left (W.embed d).inj
    exact ((W.embed c).preservesOrientation.pointwise x).germ (W.near_reparametrize q he)
  | tube s z w =>
    have hv := W.pointLabel_valid c x
    rw [he] at hv
    obtain ⟨hs, hw⟩ := hv
    rw [← W.recall_tube he hs]
    apply (W.tube_pos hw z).of_comp_right
    have p := q.admissible s hs
    apply ((p.compatible.prod_positive.pointwise (z, w)).comp
      (W.tube_pos (hs := p.dest) (p.maps hw) _)).germ
    filter_upwards [continuous_snd.continuousAt (isOpen_Ioo.mem_nhds hw)]
      with ⟨z, w⟩ hw
    dsimp only [comp_apply, Prod.map_apply]
    rw [TorusMatrix.one_act]
    exact (W.tube_reparametrize q hw z).symm

def stretch (q : Reparametrization c d) :
    Manifold.Collars.OrientedEmbedding (chamberSpace O c) (chamberSpace O d) where
  f := W.reparametrize q
  preservesOrientation := W.pos_reparametrize q
  inj := by
    intro x y e
    have := congrArg (W.pointLabel d) e
    rw [pointLabel_reparametrize, pointLabel_reparametrize] at this
    exact W.pointLabel_inj c (q.inj (W.pointLabel_valid ..) this)

lemma pointLabel_stretch (q : Reparametrization c d) (x) :
    W.pointLabel d ((W.stretch q).f x) = q.mapLabel p (W.pointLabel c x) :=
  W.pointLabel_reparametrize ..

lemma stretch_realizesSlot (q : Reparametrization c d) (hs : s ∈ SlotAction.slots c) :
    W.RealizesSlot c d s s 1 (q.heightMap s) (W.stretch q) where
  admissible := q.admissible s hs
  core h := by rw [pointLabel_stretch,h]; rfl
  tube h := by rw [pointLabel_stretch,h,TorusMatrix.one_act]; rfl

lemma range_stretch (q : Reparametrization c d) (y) :
    y ∈ range (W.stretch q).f ↔
      ∃ a, Valid c a ∧ W.pointLabel d y = q.mapLabel p a := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, W.pointLabel_valid c x, W.pointLabel_stretch ..⟩
  · rintro ⟨a, ha, e⟩
    refine ⟨W.pointOfLabel c a ha, W.pointLabel_inj d ?_⟩
    rw [pointLabel_stretch, pointLabel_read, e]

end SlotAtlas
end CollarSlots

end

end OAI.Geometry.ExoticSphere
