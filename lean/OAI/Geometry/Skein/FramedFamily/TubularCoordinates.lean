import OAI.Geometry.Manifold.CylinderOrientations
import OAI.Geometry.Skein.FramedFamily.OrientedIsomorphisms
import OAI.Geometry.Skein.FramedFamily.TransverseVelocity

/-!
Smooth transverse vector fields thicken embedded curves to tubes with local coordinate inverses.
-/

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology

open Skein TangleCategory

variable {k l : ℕ} {A : OpenManifold k} {B : OpenManifold l} {x : A.X}
variable {f : A.X → B.X} {s t : Set A.X} {g : A.X × ℝ → B.X}

/-- Thicken f by one dimension at x (no immersiveness required). -/
structure SmoothThickening (A : OpenManifold k) (B : OpenManifold l) (f : A.X → B.X)
    (g : A.X × ℝ → B.X) (x : A.X) : Prop where
  smoothAt : SmoothAt (A.prod R) B g (x, 0)
  center : (fun y => g (y, 0)) =ᶠ[𝓝 x] f

lemma SmoothThickening.val (h : SmoothThickening A B f g x) : g (x, 0) = f x :=
  h.center.eq_of_nhds

lemma SmoothThickening.core (h : SmoothThickening A B f g x) : SmoothAt A B f x :=
  h.smoothAt.slice_left.congr h.center

lemma SmoothThickening.near (h : SmoothThickening A B f g x) :
    ∀ᶠ y in 𝓝 x, SmoothThickening A B f g y :=
  (((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h.smoothAt.near).and
    h.center.eventually_nhds).mono fun _ e => ⟨e.1, e.2⟩

lemma SmoothThickening.velocityAlong (h : SmoothThickening A B f g x) :
    VelocityAlong A B f (speed B g) s x :=
  h.smoothAt.velocityAlong.congr (h.center.filter_mono nhdsWithin_le_nhds) .rfl

namespace EuclideanRetraction

variable {K : Set B.X} (v : EuclideanRetraction B K)

/-- Lift vectors to surrounding vector space. -/
lemma velocityAlong_liftDeriv {u} (h : VelocityAlong A B f u s x) (hx : x ∈ s) :
    SmoothGermWithin A (TangleCategory.Euclidean v.rank) (fun y => v.liftDeriv (f y) (u y)) s x :=
  (h.post hx (v.smooth_lift _)).vec

lemma velocityAlong_retractDeriv (h : SmoothGermWithin A B f s x) (hx : x ∈ s) (hK : f x ∈ K)
    {u} (hu : SmoothGermWithin A (TangleCategory.Euclidean v.rank) u s x) :
    VelocityAlong A B f (fun y => v.retractDeriv (f y) (u y)) s x :=
  let c := (v.smooth_lift (f x)).compOn h hx
  ((velocityAlong_vec c hu).post hx (v.smooth_drop _ hK)).congr
    ((v.round _ hK).comp_tendsto (h.continuous hx)) .rfl

lemma dropping {r : A.X × ℝ → Skein.Euclidean v.rank}
    (hfx : SmoothAt A B f x) (hK : f x ∈ K)
    (h : SmoothThickening A (TangleCategory.Euclidean v.rank) (v.lift ∘ f) r x) :
    SmoothThickening A B f (v.drop ∘ r) x ∧
      speed B (v.drop ∘ r) x = v.retractDeriv (f x) (speed (TangleCategory.Euclidean v.rank) r
          x) := by
  have d : SmoothAt (TangleCategory.Euclidean v.rank) B v.drop (r (x, 0)) := by
    rw [h.val]; exact v.smooth_drop _ hK
  refine ⟨⟨h.smoothAt.comp_smoothMap d, (h.center.fun_comp _).trans
    ((v.round _ hK).comp_tendsto hfx.continuous)⟩, (h.smoothAt.speed_comp d).trans ?_⟩
  rw [h.val]
  rfl

end EuclideanRetraction

variable [T2Space A.X] [SecondCountableTopology A.X]
variable [T2Space B.X] [SecondCountableTopology B.X]

lemma velocityAlong_convex (hs : IsCompact s) (hf : ∀ x ∈ s, SmoothGermWithin A B f s x)
    (C : A.X → Set (ModelSpace B))
    (hC : ∀ x ∈ s, Convex ℝ (C x))
    (loc : ∀ x ∈ s, ∃ u, VelocityAlong A B f u s x ∧ ∀ᶠ y in 𝓝[s] x, u y ∈ C y) :
    ∃ u, ∀ x ∈ s, VelocityAlong A B f u s x ∧ u x ∈ C x := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x,_⟩
  · exact ⟨0, fun _ h => h.elim⟩
  have : Nonempty B.X := ⟨f x⟩
  obtain ⟨v⟩ := EuclideanRetraction.exists_euclideanRetraction (M := B)
    (hs.image_of_continuousOn fun x hx => (hf x hx).continuous hx)
  refine (convex_constraints A (TangleCategory.Euclidean v.rank).atlas.dim hs.isClosed
    (fun y => v.retractDeriv (f y) ⁻¹' C y)
    (fun y hy => (hC y hy).linear_preimage _) ?_).elim
    (fun w hw => ⟨_, fun y hy => ⟨v.velocityAlong_retractDeriv (hf y hy) hy (mem_image_of_mem f hy)
      (hw.1 y).smoothGermWithin, hw.2 y hy⟩⟩)
  intro y hy
  obtain ⟨u, h, d⟩ := loc y hy
  exact ⟨_, v.velocityAlong_liftDeriv h hy, (d.and self_mem_nhdsWithin).mono fun z e =>
    show v.retractDeriv (f z) (v.liftDeriv (f z) (u z)) ∈ C z from
      (v.left (mem_image_of_mem f e.2) _).symm ▸ e.1⟩

lemma smoothThickening_convex (hs : IsCompact s) (hf : ∀ x ∈ s, SmoothAt A B f x)
    (C : A.X → Set (ModelSpace B))
    (hC : ∀ x ∈ s, Convex ℝ (C x))
    (loc : ∀ x ∈ s, ∃ u, VelocityAlong A B f u s x ∧ ∀ᶠ y in 𝓝[s] x, u y ∈ C y)
    (ht : IsClosed t) (sub : t ⊆ s) (hg : ∀ x ∈ t, SmoothThickening A B f g x)
    (speed_ok : ∀ x ∈ t, ∀ᶠ y in 𝓝[s] x, speed B g y ∈ C y) :
    ∃ r, (∀ x ∈ s, SmoothThickening A B f r x ∧ speed B r x ∈ C x) ∧
      ∀ x ∈ t, g =ᶠ[𝓝 (x, 0)] r := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x,_⟩
  · exact ⟨g, fun _ h => h.elim, fun _ _ => .rfl⟩
  have : Nonempty B.X := ⟨f x⟩
  obtain ⟨v⟩ := EuclideanRetraction.exists_euclideanRetraction (M := B)
    (hs.image_of_continuousOn fun x hx => (hf x hx).continuous.continuousWithinAt)
  obtain ⟨u, hu⟩ := velocityAlong_convex hs (fun x hx => (hf x hx).smoothGermWithin) C hC loc
  obtain ⟨w, hw, ew⟩ := extend_vec A (TangleCategory.Euclidean v.rank).atlas.dim hs.isClosed
    (fun x hx => v.velocityAlong_liftDeriv (hu x hx).1 hx)
  let a (z : A.X × ℝ) : Skein.Euclidean v.rank :=
    v.lift (f z.1) + z.2 • (show Skein.Euclidean v.rank from w z.1)
  let o := interior {y | SmoothThickening A B f g y ∧ (y ∈ s → speed B g y ∈ C y)}
  obtain ⟨b, hb, ib, b0, b1⟩ := bump A (isOpen_interior (s := _)).isClosed_compl ht
    (show Disjoint (oᶜ) t from disjoint_left.mpr fun _ n h =>
      n (mem_interior_iff_mem_nhds.mpr ((hg _ h).near.and
        (eventually_nhdsWithin_iff.mp (speed_ok _ h)))))
  let r (z : A.X × ℝ) := (1 - b z.1) • a z + b z.1 • v.lift (g z)
  refine ⟨v.drop ∘ r, ?_, ?_⟩
  case refine_2 =>
    intro x hx
    have h := hg x hx
    have ct := h.smoothAt.continuous.tendsto
    rw [h.val] at ct
    filter_upwards [(continuous_fst.continuousAt (x := (x, (0 : ℝ)))).eventually
      (b1.filter_mono (nhds_le_nhdsSet hx)),
      ct.eventually (v.round _ (mem_image_of_mem f (sub hx)))] with z (hz : b z.1 = 1) e
    change _ = v.drop (r z)
    simpa [r, hz] using e.symm
  intro x hx
  change A.X → Skein.Euclidean v.rank at w
  have pa : SmoothThickening A (TangleCategory.Euclidean v.rank) (v.lift ∘ f) a x :=
    ⟨smoothAt_line ((hf x hx).comp_smoothMap (v.smooth_lift _)) (hw x) _,
      Eventually.of_forall fun _ => by simp [a]⟩
  have da := speed_line (v.lift ∘ f) w (x := x) (TangleCategory.Euclidean v.rank).atlas.dim
  have ina : v.retractDeriv (f x) (speed (TangleCategory.Euclidean v.rank) a x) ∈ C x := by
    erw [da, ew hx, v.left (mem_image_of_mem f hx)]
    exact (hu x hx).2
  suffices h : SmoothThickening A (TangleCategory.Euclidean v.rank) (v.lift ∘ f) r x ∧
      v.retractDeriv (f x) (speed (TangleCategory.Euclidean v.rank) r x) ∈ C x by
    obtain ⟨k, e⟩ := v.dropping (hf x hx) (mem_image_of_mem f hx) h.1
    exact ⟨k, e.symm ▸ h.2⟩
  by_cases n : x ∉ o
  · have e : a =ᶠ[𝓝 (x, 0)] r := by
      filter_upwards [continuous_fst.continuousAt.eventually
        (b0.filter_mono (nhds_le_nhdsSet n))] with z (hz : b z.1 = 0)
      simp [r, hz]
    exact ⟨⟨pa.smoothAt.congr e,
      (e.symm.comp_tendsto (tendsto_id.prodMk_nhds tendsto_const_nhds)).trans pa.center⟩,
      speed_congr (B := TangleCategory.Euclidean v.rank) e ▸ ina⟩
  obtain ⟨pg, ing⟩ := interior_subset (not_not.mp n)
  have l := v.smooth_lift (g (x, 0))
  have sl := pg.smoothAt.comp_smoothMap l
  have sb := smoothAt_fst.comp_smoothMap (A := A.prod R) (x := (x, 0)) (hb x)
  have sa := ((smoothAt_const (B := R) (1 : ℝ)).sub sb).smul pa.smoothAt
  have sg := sb.smul sl
  refine ⟨⟨sa.add sg, ?_⟩, ?_⟩
  · filter_upwards [pa.center, pg.center] with y h k
    change _ = v.lift (f y) at h ⊢
    dsimp only [r]; erw [h, k, ← add_smul, sub_add_cancel, one_smul]
  have e := (sa.speed_add sg).trans (congrArg₂ (· + ·)
    (speed_scale pa.smoothAt (fun y => 1 - b y))
    (speed_scale sl b))
  erw [pg.smoothAt.speed_comp l, pg.val] at e
  change speed (TangleCategory.Euclidean v.rank) r x = (1 - b x) •
    (show Skein.Euclidean v.rank from speed (TangleCategory.Euclidean v.rank) a x) +
    b x • v.liftDeriv (f x) (speed B g x) at e
  erw [e, map_add, map_smul, map_smul, v.left (mem_image_of_mem f hx)]
  exact hC _ hx ina (ing hx) (sub_nonneg.mpr (ib x).2) (ib x).1 (sub_add_cancel _ _)

lemma smoothThickening_prescribe (hs : IsCompact s) (hf : ∀ x ∈ s, SmoothAt A B f x)
    {u} (hu : ∀ x ∈ s, VelocityAlong A B f u s x)
    (ht : IsClosed t) (sub : t ⊆ s) (hg : ∀ x ∈ t, SmoothThickening A B f g x)
    (speed_ok : ∀ x ∈ t, speed B g =ᶠ[𝓝[s] x] u) :
    ∃ r, (∀ x ∈ s, SmoothThickening A B f r x ∧ speed B r x = u x) ∧
      ∀ x ∈ t, g =ᶠ[𝓝 (x, 0)] r :=
  smoothThickening_convex hs hf (fun x => {u x}) (fun _ _ => convex_singleton _)
    (fun x hx => ⟨u, hu x hx, Eventually.of_forall fun _ => rfl⟩) ht sub hg speed_ok

omit [T2Space A.X] [SecondCountableTopology A.X] in
lemma smoothThickening_point (h : SmoothAt A B f x) (u : ModelSpace B) :
    ∃ r, SmoothThickening A B f r x ∧ speed B r x = u := by
  have : Nonempty B.X := ⟨f x⟩
  obtain ⟨v⟩ :=
    EuclideanRetraction.exists_euclideanRetraction (M := B) (isCompact_singleton (x := f x))
  let p := v.lift ∘ f
  let w : A.X → Skein.Euclidean v.rank := fun _ => v.liftDeriv (f x) u
  let r (z : A.X × ℝ) := p z.1 + z.2 • w z.1
  have k : SmoothThickening A (TangleCategory.Euclidean v.rank) p r x :=
    ⟨smoothAt_line (h.comp_smoothMap (v.smooth_lift _)) (smoothAt_const _) _, Eventually.of_forall fun _ => by simp [r]⟩
  obtain ⟨a, d⟩ := v.dropping h rfl k
  exact ⟨_, a, d.trans ((congrArg (v.retractDeriv (f x)) (speed_line p w
          (TangleCategory.Euclidean v.rank).atlas.dim)).trans
    (v.left rfl _))⟩

end

end OAI.Geometry.Skein.FramedFamily

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology

open Manifold.TangentOrientation Manifold.Cutting Module
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def augment (L : E →L[ℝ] F) (v : F) : E × ℝ →L[ℝ] F :=
  L.comp (.fst ..) + (ContinuousLinearMap.snd ℝ E ℝ).smulRight v

variable {L : E →L[ℝ] F} {v : F}

lemma augment_apply (L : E →L[ℝ] F) (v : F) (x : E) (t : ℝ) :
    augment L v (x, t) = L x + t • v := rfl

lemma augment_injective :
    Injective (augment L v) ↔ Injective L ∧ v ∉ range L := by
  constructor
  · intro h
    refine ⟨fun x y e => ?_, ?_⟩
    · exact congrArg Prod.fst (h (a₁ := (x, 0)) (a₂ := (y, 0))
          (by rw [augment_apply, augment_apply, e]))
    rintro ⟨x, rfl⟩
    exact zero_ne_one' ℝ (congrArg Prod.snd (h (a₁ := (x, 0)) (a₂ := (0, 1))
      (by rw [augment_apply,augment_apply,map_zero,zero_smul,one_smul,add_zero,zero_add])))
  rintro ⟨h, k⟩
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨x, t⟩ e
  rw [augment_apply] at e
  by_cases n : t = 0
  · subst t
    rw [zero_smul, add_zero, ← L.map_zero] at e
    rw [h e]; rfl
  exact (k ⟨t⁻¹ • -x, by rw [map_smul,_root_.map_neg,neg_eq_of_add_eq_zero_right e,
    inv_smul_smul₀ n]⟩).elim

variable [FiniteDimensional ℝ E] {n : ℕ} {o : ModelOrientation (E × ℝ) n} {p : ModelOrientation F n}

lemma orientedIso_augment_convex (dim : finrank ℝ (E × ℝ) = n) :
    Convex ℝ {v | OrientedIso o p (augment L v)} := by
  intro v (h : OrientedIso _ _ _) w (k : OrientedIso _ _ _) a b ha hb e
  have d := h.blend dim k (.snd ..) (w - v) (by
    rintro ⟨x, t⟩
    change L x + t • w = L x + t • v + t • (w - v)
    rw [smul_sub]; abel) a b ha hb e
  have g : augment L (a • v + b • w) = a • augment L v + b • augment L w := by
    apply ContinuousLinearMap.ext
    rintro ⟨x, t⟩
    change L x + t • (a • v + b • w) = a • (L x + t • v) + b • (L x + t • w)
    rw [smul_add, smul_add, smul_add, smul_comm t a, smul_comm t b,
      add_add_add_comm (a • L x), ← add_smul, e, one_smul]
  change OrientedIso _ _ _
  exact g ▸ d

lemma OrientedIso.augment_shift (dim : finrank ℝ (E × ℝ) = n)
    (h : OrientedIso o p (augment L v)) (x : E) (t : ℝ) :
    (OrientedIso o p (augment L (L x + t • v)) ↔ 0 < t) ∧
    (OrientedIso o (-p) (augment L (L x + t • v)) ↔ t < 0) := by
  have d := h.pivot (M := augment L (L x + t • v)) dim (.snd ..) (x, t-1) (by
    rintro ⟨y, a⟩
    change L y + a • (L x + t • v) = L y + a • v + a • (L x + (t - 1) • v)
    rw [sub_smul, one_smul, ← add_sub_assoc, smul_sub]
    abel)
  simpa using d

lemma exists_orientedIso_augment [FiniteDimensional ℝ F]
    (dim : finrank ℝ (E × ℝ) = n) (df : finrank ℝ F = n)
    (inj : Injective L) : ∃ v, OrientedIso o p (augment L v) := by
  have ns : ¬ Surjective L := by
    intro s
    have h := LinearMap.finrank_le_finrank_of_surjective (f := L.toLinearMap) s
    rw [finrank_prod, finrank_self] at dim
    omega
  obtain ⟨v, hv⟩ := not_forall.mp ns
  have ai := augment_injective.mpr ⟨inj, hv⟩
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (augment L v).toLinearMap) (dim.trans df.symm)).mp ai
  rcases OrientedIso.cases dim o p ⟨ai,sur⟩ with h|h
  · exact ⟨_, h⟩
  have k := ((h.augment_shift dim 0 (-1)).2.mpr (by norm_num)).neg
  rw [neg_neg o, neg_neg p] at k
  exact ⟨_, k⟩

end

end OAI.Geometry.Skein.FramedFamily

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology

open Manifold.TangentOrientation Manifold.Cutting

variable {k m n : ℕ} {P : OpenManifold k} {A : OpenManifold m}

lemma SmoothThickening.d_eq {B : OpenManifold n} {f : A.X → B.X} {g : A.X × ℝ → B.X} {x}
    (h : SmoothThickening A B f g x) :
    derivAt (A.prod R) B g (x, 0) = augment (derivAt A B f x) (speed B g x) := by
  refine ContinuousLinearMap.ext ?_
  rintro ⟨v, t⟩
  change ℝ at t
  change _ = derivAt A B f x v + t • speed B g x
  rw [← d_congr h.center, h.smoothAt.d_slice_left, h.smoothAt.speed_eq, ← map_smul, ← map_add]
  congr 1
  exact Prod.ext (show v = v + t • (0 : ModelSpace A) by simp)
    (show t = 0 + t • (1 : ℝ) by simp)

lemma SmoothThickening.immersionAt_iff {B : OpenManifold n} {f : A.X → B.X} {g : A.X × ℝ → B.X} {x}
    (h : SmoothThickening A B f g x) :
    ImmersionAt (A.prod R) B g (x, 0) ↔ ImmersionAt A B f x ∧ speed B g x ∉
      range (derivAt A B f x) := by
  have e := h.d_eq
  exact ⟨fun i =>
      let ⟨j, n⟩ := augment_injective.mp (e ▸ i.inj)
      ⟨⟨h.core, j⟩, n⟩,
    fun ⟨i, n⟩ => ⟨h.smoothAt, e ▸ augment_injective.mpr ⟨i.inj, n⟩⟩⟩

variable {B : OpenManifold (m+1)}

lemma SmoothThickening.positive_iff {f : A.X → B.X} {g : A.X × ℝ → B.X} {x}
    (h : SmoothThickening A B f g x) {o : Orientation.Field (A.prod R)} {v : Orientation.Field B} :
    Manifold.Orientation.PreservesOrientationAt o v g (x, 0) ↔
      OrientedIso (o.field (x, 0)) (v.field (f x)) (augment (derivAt A B f x) (speed B g x)) := by
  erw [h.smoothAt.positive_iff, h.d_eq, h.val]

lemma SmoothAt.near_positive {C : OpenManifold m} {o : Orientation.Field A}
    {v : Orientation.Field C}
    {g : P.X × A.X → C.X} {p : P.X} {x : A.X}
    (h : SmoothAt (P.prod A) C g (p, x))
    (k : Manifold.Orientation.PreservesOrientationAt o v (fun y => g (p, y)) x) :
    ∀ᶠ z in 𝓝 (p, x), Manifold.Orientation.PreservesOrientationAt o v
      (fun y => g (z.1, y)) z.2 := by
  have t := Manifold.Orientation.stable_positiveAt (P := P.prod A) o v (fun z y => g (z.1, y))
    Prod.snd (p := (p, x))
    ((smoothAt_fst.fst.pair smoothAt_snd).comp_smoothMap h).atPoint smoothAt_snd.atPoint k.regular
  exact (t.and (localDiffeoAt_slice_near h k.regular)).mono fun _ a => (a.1 a.2).mpr k

section
variable {C : OpenManifold n} {f : P.X × A.X → C.X} {g : (P.X × A.X) × ℝ → C.X}

lemma SmoothThickening.rotate_smoothAt {z} (h : SmoothThickening (P.prod A) C f g z) :
    SmoothAt (P.prod (A.prod R)) C (fun w => g ((w.1, w.2.1), w.2.2)) (z.1, (z.2, 0)) :=
  ((smoothAt_fst.pair smoothAt_snd.fst).pair smoothAt_snd.snd).comp_smoothMap h.smoothAt

lemma SmoothThickening.slice {z} (h : SmoothThickening (P.prod A) C f g z) :
    SmoothThickening A C (fun x => f (z.1, x)) (fun w => g ((z.1, w.1), w.2)) z.2 :=
  ⟨h.rotate_smoothAt.slice, h.center.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id)⟩

end

/-- Positive codimension-one tube, in family. -/
structure RibbonFamily (P : OpenManifold k) (o : Orientation.Field (A.prod R))
    (v : Orientation.Field B)
    (f : P.X × A.X → B.X) (g : (P.X × A.X) × ℝ → B.X) (z : P.X × A.X) : Prop where
  smoothThickening : SmoothThickening (P.prod A) B f g z
  positive : Manifold.Orientation.PreservesOrientationAt o v (fun w => g ((z.1, w.1), w.2)) (z.2, 0)

variable {o : Orientation.Field (A.prod R)} {v : Orientation.Field B}

lemma RibbonFamily.near {f g} {z : P.X × A.X} (h : RibbonFamily P o v f g z) :
    ∀ᶠ y in 𝓝 z, RibbonFamily P o v f g y :=
  let t : Tendsto (fun y : P.X × A.X => (y.1, (y.2, (0 : ℝ)))) (𝓝 z) (𝓝 (z.1, (z.2, 0))) :=
    continuous_fst.continuousAt.tendsto.prodMk_nhds
      (continuous_snd.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds)
  (h.smoothThickening.near.and (t.eventually (h.smoothThickening.rotate_smoothAt.near_positive
          h.positive))).mono
    fun _ k => ⟨k.1, k.2⟩

variable [T2Space A.X] [SecondCountableTopology A.X]
variable [T2Space B.X] [SecondCountableTopology B.X]

variable (P) (o v) in

theorem ribbonFamilies [T2Space P.X] [SecondCountableTopology P.X]
    {s t : Set (P.X × A.X)} (hs : IsCompact s)
    {f} (hf : ∀ z ∈ s, SmoothAt (P.prod A) B f z)
    (imm : ∀ z ∈ s, ImmersionAt A B (fun x => f (z.1, x)) z.2)
    (ht : IsClosed t) (sub : t ⊆ s)
    {g} (hg : ∀ z ∈ t, RibbonFamily P o v f g z) :
    ∃ r, (∀ z ∈ s, RibbonFamily P o v f r z) ∧ ∀ z ∈ t, g =ᶠ[𝓝 (z, 0)] r := by
  let C (z : P.X × A.X) := {w | OrientedIso (o.field (z.2,0)) (v.field (f z))
    (augment (derivAt A B (fun x => f (z.1, x)) z.2) w)}
  have crit {g} {z} (h : SmoothThickening (P.prod A) B f g z) :
      RibbonFamily P o v f g z ↔ speed B g z ∈ C z :=
    ⟨fun k => h.slice.positive_iff.mp k.positive, fun k => ⟨h, h.slice.positive_iff.mpr k⟩⟩
  have near {g z} (h : RibbonFamily P o v f g z) :
      ∀ᶠ y in 𝓝[s] z, speed B g y ∈ C y :=
    (h.near.filter_mono nhdsWithin_le_nhds).mono fun _ k => (crit k.smoothThickening).mp k
  have : T2Space (P.prod A).X := inferInstanceAs (T2Space (P.X × A.X))
  have : SecondCountableTopology (P.prod A).X :=
    inferInstanceAs (SecondCountableTopology (P.X × A.X))
  refine (smoothThickening_convex (A := P.prod A) hs hf C
    (fun _ _ => orientedIso_augment_convex (A.prod R).atlas.dim) ?_ ht sub
    (fun z hz => (hg z hz).smoothThickening)
    (fun z hz => near (hg z hz))).imp (fun r h =>
      ⟨fun z hz => (crit (h.1 z hz).1).mpr (h.1 z hz).2, h.2⟩)
  intro z hz
  obtain ⟨w, hw⟩ : (C z).Nonempty :=
    exists_orientedIso_augment (A.prod R).atlas.dim B.atlas.dim (imm z hz).inj
  obtain ⟨d, p, e⟩ := smoothThickening_point (hf z hz) w
  exact ⟨_, p.velocityAlong, near ((crit p).mpr (e.symm ▸ hw))⟩

/-- Positive codimension-one tube, as a germ about x. -/
structure OrientedRibbon (o : Orientation.Field (A.prod R)) (v : Orientation.Field B)
    (f : A.X → B.X) (g : A.X × ℝ → B.X) (x : A.X) : Prop where
  positive : Manifold.Orientation.PreservesOrientationAt o v g (x, 0)
  center : (fun y => g (y, 0)) =ᶠ[𝓝 x] f

variable {f : A.X → B.X} {g : A.X × ℝ → B.X}

omit [T2Space A.X] [SecondCountableTopology A.X] [T2Space B.X] [SecondCountableTopology B.X] in
lemma OrientedRibbon.smoothThickening {x} (h : OrientedRibbon o v f g x) :
    SmoothThickening A B f g x :=
  ⟨LocalDiffeoAt.smoothAt h.positive.regular, h.center⟩

variable (o v) in
theorem orientedRibbon_rel {s t : Set A.X} (hs : IsCompact s) (hf : ∀ x ∈ s, ImmersionAt A B f x)
    (ht : IsClosed t) (sub : t ⊆ s)
    (hg : ∀ x ∈ t, OrientedRibbon o v f g x) :
    ∃ r, (∀ x ∈ s, OrientedRibbon o v f r x) ∧ ∀ x ∈ t, g =ᶠ[𝓝 (x, 0)] r := by
  have : T2Space R.X := inferInstanceAs (T2Space ℝ)
  have : SecondCountableTopology R.X := inferInstanceAs (SecondCountableTopology ℝ)
  refine (ribbonFamilies R o v (f := f ∘ Prod.snd) (g := fun z => g (z.1.2, z.2))
    ((isCompact_singleton (x := (0 : ℝ))).prod hs)
    (fun _ h => smoothAt_snd.comp_smoothMap (hf _ h.2).smoothAt)
    (fun _ h => hf _ h.2)
    (isClosed_singleton.prod ht) (prod_mono Subset.rfl sub)
    ?_).elim ?_
  · intro z hz
    have k := hg _ hz.2
    exact ⟨⟨(smoothAt_fst.snd.pair smoothAt_snd).comp_smoothMap k.smoothThickening.smoothAt,
      k.center.comp_tendsto continuous_snd.continuousAt⟩,
      k.positive⟩
  · rintro r ⟨h, e⟩
    refine ⟨fun z => r (((0 : ℝ), z.1), z.2), fun x hx => ?_, fun x hx => ?_⟩
    · have k := h ((0 : ℝ), x) ⟨rfl, hx⟩
      exact ⟨k.positive, k.smoothThickening.slice.center⟩
    · exact (e ((0 : ℝ), x) ⟨rfl, hx⟩).comp_tendsto
        ((tendsto_const_nhds.prodMk_nhds continuous_fst.continuousAt).prodMk_nhds
          (continuous_snd.continuousAt (x := (x, (0 : ℝ)))))

variable (o v) in
theorem orientedRibbon {s : Set A.X} (hs : IsCompact s) (hf : ∀ x ∈ s, ImmersionAt A B f x) :
    ∃ r, ∀ x ∈ s, OrientedRibbon o v f r x :=
  (orientedRibbon_rel o v (g := f ∘ Prod.fst) hs hf isClosed_empty (empty_subset _)
    (fun _ h => h.elim)).imp fun _ => And.left

end

end OAI.Geometry.Skein.FramedFamily

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology

open Manifold.TangentOrientation Manifold.Cutting Skein TangleCategory
variable {k m : ℕ} {P : OpenManifold k} {A : OpenManifold m} {B : OpenManifold (m+2)}

/-- Coordinate plane in frame order, first z then -y. -/
def zip2 : (ℝ × ℝ) ≃L[ℝ] Skein.Euclidean 2 :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun p => WithLp.toLp 2 ![p.1, p.2]
    invFun := fun q => (q 0, q 1)
    left_inv := fun _ => rfl
    right_inv := fun _ => by ext i; fin_cases i <;> rfl
    map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
    map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl
  }

lemma zip2_zero : zip2 (0, 0) = 0 := map_zero _

lemma zip2_fst (x y) : zip2 (x, y) 0 = x := rfl

lemma zip2_snd (x y) : zip2 (x, y) 1 = y := rfl

lemma zip2_eta (p : Skein.Euclidean 2) : zip2 (p 0, p 1) = p := zip2.apply_symm_apply p

def firstUnit : Skein.Euclidean 2 := zip2 (1, 0)

lemma smoothAt_zip (z) : SmoothAt (R.prod R) (TangleCategory.Euclidean 2) zip2 z :=
  (smoothAt_fst.prodVec smoothAt_snd).post zip2 zip2.contDiff _

lemma smoothAt_unzip (z) : SmoothAt (TangleCategory.Euclidean 2) (R.prod R) zip2.symm z :=
  (smoothAt_id.post (fun x => (zip2.symm x).1) zip2.symm.contDiff.fst _).pair
    (smoothAt_id.post (fun x => (zip2.symm x).2) zip2.symm.contDiff.snd _)

def combineNormalAxes (A : OpenManifold m) :
    Diffeo ((A.prod R).prod R) (A.prod (TangleCategory.Euclidean 2)) where
  toFun z := (z.1.1, zip2 (z.1.2, z.2))
  invFun z := ((z.1, (zip2.symm z.2).1), (zip2.symm z.2).2)
  left_inv := fun _ => rfl
  right_inv _ := Prod.ext rfl (zip2.apply_symm_apply _)
  contMDiff_toFun _ :=
    (smoothAt_fst.fst.pair ((smoothAt_fst.snd.pair smoothAt_snd).comp_smoothMap (smoothAt_zip _))).atPoint
  contMDiff_invFun z :=
    let d := smoothAt_snd.comp_smoothMap (x := z) (smoothAt_unzip z.2)
    ((smoothAt_fst.pair d.fst).pair d.snd).atPoint

lemma combineNormalAxes_zero (A : OpenManifold m) (x : A.X) :
    combineNormalAxes A ((x, 0), 0) = (x, 0) :=
  Prod.ext rfl zip2_zero

abbrev combineNormalAxesOrientation (o : Orientation.Field (A.prod (TangleCategory.Euclidean 2))) :
    Orientation.Field ((A.prod R).prod R) :=
  Manifold.Orientation.pullOrientation (localDiffeoAt_diffeo (combineNormalAxes A)) o

lemma combineNormalAxes_positive (o : Orientation.Field (A.prod (TangleCategory.Euclidean 2))) :
    Manifold.Orientation.PreservesOrientation (combineNormalAxesOrientation o) o
      (combineNormalAxes A) :=
  Manifold.Orientation.positive_pullOrientation _ _

variable {X : Type} {n} {C : OpenManifold n}

def firstAxisRestriction {Y : Type} (g : X × Skein.Euclidean 2 → Y) (z : X × ℝ) : Y :=
  g (z.1, zip2 (z.2, 0))

def normalVelocity (C : OpenManifold n) (g : X × Skein.Euclidean 2 → C.X) (x : X) : ModelSpace C :=
  speed C (firstAxisRestriction g) x

lemma SmoothAt.firstAxisRestriction {g : A.X × Skein.Euclidean 2 → C.X} {x}
    (h : SmoothAt (A.prod (TangleCategory.Euclidean 2)) C g (x, 0)) :
    SmoothAt (A.prod R) C (firstAxisRestriction g) (x, 0) := by
  rw [← zip2_zero] at h
  exact (smoothAt_fst.pair ((smoothAt_snd.pair (smoothAt_const 0)).comp_smoothMap
        (smoothAt_zip _))).comp_smoothMap h

lemma SmoothAt.normalVelocity_eq {g : A.X × Skein.Euclidean 2 → C.X} {x}
    (h : SmoothAt (A.prod (TangleCategory.Euclidean 2)) C g (x, 0)) :
    normalVelocity C g x = derivAt (A.prod (TangleCategory.Euclidean 2)) C g (x, 0)
      (0, firstUnit) := by
  let L := zip2.toContinuousLinearMap.comp (.inl ℝ ℝ ℝ)
  have u : SmoothAt R (TangleCategory.Euclidean 2) L 0 := smoothAt_id.post _ L.contDiff _
  have v : derivAt R (TangleCategory.Euclidean 2) L 0 = L := (d_self ..).trans L.hasFDerivAt.fderiv
  have a : SmoothAt (TangleCategory.Euclidean 2) C (fun z => g (x, z)) (L 0) := map_zero L ▸ h.slice
  unfold normalVelocity speed
  change derivAt R C ((fun z => g (x, z)) ∘ L) 0 _ = _
  rw [a.d_comp u, v, ContinuousLinearMap.comp_apply, map_zero, h.d_slice]
  rfl

/-- Tube chart g thickening f as a germ. -/
structure Tube (o : Orientation.Field (A.prod (TangleCategory.Euclidean 2)))
    (v : Orientation.Field B)
    (f : A.X → B.X) (g : A.X × Skein.Euclidean 2 → B.X) (x : A.X) : Prop where
  positive : Manifold.Orientation.PreservesOrientationAt o v g (x, 0)
  center : (fun y => g (y, 0)) =ᶠ[𝓝 x] f

variable {o : Orientation.Field (A.prod (TangleCategory.Euclidean 2))} {v : Orientation.Field B}

namespace Tube
variable {f g} {x : A.X}

lemma val (h : Tube o v f g x) : g (x, 0) = f x := h.center.eq_of_nhds

lemma localDiffeoAt (h : Tube o v f g x) :
    LocalDiffeoAt (A.prod (TangleCategory.Euclidean 2)) B g (x, 0) :=
  h.positive.regular

lemma smoothAt (h : Tube o v f g x) : SmoothAt (A.prod (TangleCategory.Euclidean 2)) B g (x, 0) :=
  h.localDiffeoAt.smoothAt

lemma near (h : Tube o v f g x) :
    ∀ᶠ y in 𝓝 x, Tube o v f g y :=
  ((((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h.positive.eventually).and
    h.center.eventually_nhds)).mono fun _ h => ⟨h.1, h.2⟩

lemma congr (h : Tube o v f g x) {g'} (e : g =ᶠ[𝓝 (x, 0)] g') :
    Tube o v f g' x :=
  ⟨h.positive.germ e, (e.symm.comp_tendsto (tendsto_id.prodMk_nhds tendsto_const_nhds)).trans
      h.center⟩

lemma smoothThickening (h : Tube o v f g x) : SmoothThickening A B f (firstAxisRestriction g) x :=
  ⟨h.smoothAt.firstAxisRestriction, by dsimp only [firstAxisRestriction]; rw [zip2_zero]; exact h.center⟩

lemma velocityAlong (h : Tube o v f g x) {s} : VelocityAlong A B f (normalVelocity B g) s x :=
  h.smoothThickening.velocityAlong

lemma orientedRibbon (h : Tube o v f g x) :
    OrientedRibbon (combineNormalAxesOrientation o) v (firstAxisRestriction g)
      (g ∘ combineNormalAxes A) (x, 0) :=
  ⟨((combineNormalAxes_positive _).pointwise _).comp ((combineNormalAxes_zero ..) ▸ h.positive),
      .rfl⟩

lemma firstAxisRestriction_immersionAt (h : Tube o v f g x) :
    ImmersionAt (A.prod R) B (firstAxisRestriction g) (x, 0) :=
  (h.orientedRibbon.smoothThickening.immersionAt_iff.mp
      (LocalDiffeoAt.immersionAt h.orientedRibbon.positive.regular)).1

lemma out (h : Tube o v f g x) : normalVelocity B g x ∉ range (derivAt A B f x) :=
  (h.smoothThickening.immersionAt_iff.mp h.firstAxisRestriction_immersionAt).2

lemma immersionAt (h : Tube o v f g x) : ImmersionAt A B f x :=
  (h.smoothThickening.immersionAt_iff.mp h.firstAxisRestriction_immersionAt).1

end Tube

lemma orientedRibbon_tube {f : A.X → B.X} {a} {r} {x}
    (h : OrientedRibbon (combineNormalAxesOrientation o) v a r (x, 0))
    (p : SmoothThickening A B f a x) :
    Tube o v f (r ∘ (combineNormalAxes A).symm) x ∧ normalVelocity B
      (r ∘ (combineNormalAxes A).symm) x = speed B a x := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (((combineNormalAxes_positive o).inverse ((combineNormalAxes A).symm_apply_apply)
          (combineNormalAxes A).surjective).pointwise _).comp h.positive
  · exact (h.center.comp_tendsto (tendsto_id.prodMk_nhds tendsto_const_nhds)).trans p.center
  · exact speed_congr h.center

end

end OAI.Geometry.Skein.FramedFamily

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology

open Manifold.TangentOrientation Manifold.Cutting Skein TangleCategory

variable {k m : ℕ} (P : OpenManifold k) {A : OpenManifold m} {B : OpenManifold (m+2)}
variable (o : Orientation.Field (A.prod (TangleCategory.Euclidean 2))) (v : Orientation.Field B)
variable [T2Space A.X] [SecondCountableTopology A.X]
variable [T2Space B.X] [SecondCountableTopology B.X]

/-- Single tube version. -/
theorem tube_rel
    {s t : Set A.X} (hs : IsCompact s)
    {f} (hf : ∀ x ∈ s, ImmersionAt A B f x)
    {u} (hu : ∀ x ∈ s, VelocityAlong A B f u s x)
    (out : ∀ x ∈ s, u x ∉ range (derivAt A B f x))
    (ht : IsClosed t) (sub : t ⊆ s)
    {g} (hg : ∀ x ∈ t, Tube o v f g x)
    (ok : ∀ x ∈ t, normalVelocity B g =ᶠ[𝓝[s] x] u) :
    ∃ r, (∀ x ∈ s, Tube o v f r x ∧ normalVelocity B r x = u x) ∧
      ∀ x ∈ t, g =ᶠ[𝓝 (x, 0)] r := by
  have : T2Space (A.prod R).X := inferInstanceAs (T2Space (A.X × ℝ))
  have : SecondCountableTopology (A.prod R).X :=
    inferInstanceAs (SecondCountableTopology (A.X × ℝ))
  obtain ⟨a, h, e⟩ := smoothThickening_prescribe hs (fun x hx => (hf x hx).smoothAt) hu ht sub
    (fun x hx => (hg x hx).smoothThickening) ok
  refine (orientedRibbon_rel (combineNormalAxesOrientation o) v
      (hs.prod (isCompact_singleton (x := (0 : ℝ))))
    (f := a) ?_ (ht.prod isClosed_singleton) (prod_mono sub Subset.rfl)
    (g := g ∘ combineNormalAxes A) ?_).elim ?_
  · rintro ⟨x, y⟩ ⟨hx, rfl : y = 0⟩
    exact (h x hx).1.immersionAt_iff.mpr ⟨hf x hx, (h x hx).2.symm ▸ out x hx⟩
  · rintro ⟨x, y⟩ ⟨hx, rfl : y = 0⟩
    exact ⟨(hg x hx).orientedRibbon.positive, e x hx⟩
  · rintro l ⟨hl, el⟩
    refine ⟨l ∘ (combineNormalAxes A).symm, fun x hx => ?_, fun x hx => ?_⟩
    · have k := orientedRibbon_tube (hl (x, 0) ⟨hx, rfl⟩) (h x hx).1
      exact ⟨k.1, k.2.trans (h x hx).2⟩
    · filter_upwards [((localDiffeoAt_diffeo (combineNormalAxes A).symm
              (x, 0)).continuous).eventually
        (el (x, 0) ⟨hx, rfl⟩)] with y ey
      exact (congrArg g ((combineNormalAxes A).apply_symm_apply y).symm).trans ey

theorem tube
    {s : Set A.X} (hs : IsCompact s)
    {f} (hf : ∀ x ∈ s, ImmersionAt A B f x)
    {u} (hu : ∀ x ∈ s, VelocityAlong A B f u s x)
    (out : ∀ x ∈ s, u x ∉ range (derivAt A B f x)) :
    ∃ r, ∀ x ∈ s, Tube o v f r x ∧ normalVelocity B r x = u x :=
  (tube_rel o v hs hf hu out isClosed_empty (empty_subset _)
    (g := f ∘ Prod.fst) (fun _ h => h.elim) (fun _ h => h.elim)).imp fun _ => And.left

end

end OAI.Geometry.Skein.FramedFamily

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology

open Skein TangleCategory

variable {m n : ℕ} {A : OpenManifold m} {B : OpenManifold n} {f : A.X → B.X} {x : A.X}

lemma ImmersionAt.sweepEquation (h : ImmersionAt A B f x) :
    ∃ g, SmoothAt B (TangleCategory.Euclidean (n-m)) g (f x) ∧
      Surjective (derivAt B (TangleCategory.Euclidean (n-m)) g (f x)) ∧
      g ∘ f =ᶠ[𝓝 x] 0 := by
  obtain ⟨r, hr, e⟩ := h.ret
  have r0 : r (f x) = x := e.eq_of_nhds
  have sur : Surjective (derivAt B A r (f x)) :=
    fun v => ⟨derivAt A B f x v, DFunLike.congr_fun
      ((hr.d_comp h.smoothAt).symm.trans ((d_congr e).trans d_id)) v⟩
  obtain ⟨a, i⟩ := hr.split sur
  have sa : SmoothAt B (TangleCategory.Euclidean (n-m)) a (f x) := i.smoothAt.fst
  have k : SmoothAt A (TangleCategory.Euclidean (n-m)) (a ∘ f) (r (f x)) :=
    r0.symm ▸ sa.comp h.smoothAt
  refine ⟨_, sa.sub (k.comp hr), ?_, ?_⟩
  · intro t
    obtain ⟨v, hv⟩ := i.bij.2 (t, 0)
    rw [sa.d_pair hr] at hv
    have a0 : derivAt B (TangleCategory.Euclidean (n-m)) a (f x) v = t := congrArg Prod.fst hv
    have z : derivAt B A r (f x) v = 0 := congrArg Prod.snd hv
    exact ⟨v,by erw [sa.d_sub (k.comp hr),k.d_comp hr,
      sub_apply, ContinuousLinearMap.comp_apply, z, map_zero, sub_zero, a0]⟩
  exact e.mono fun y hy => sub_eq_zero.mpr (congrArg (a ∘ f) hy.symm)

variable [T2Space A.X] [SecondCountableTopology A.X]
variable [T2Space B.X] [SecondCountableTopology B.X]

/-- Transverse vectors over compact exist when codim > dim, with arbitrary prescribed transverse
field over a closed part. -/
theorem across_vectors
    (mn : m < n - m)
    {s t : Set A.X} (hs : IsCompact s)
    (hf : ∀ x ∈ s, ImmersionAt A B f x)
    (ht : IsClosed t) (sub : t ⊆ s)
    {v} (hv : ∀ x ∈ t, VelocityAlong A B f v t x)
    (out : ∀ x ∈ t, v x ∉ range (derivAt A B f x)) :
    ∃ u, EqOn u v t ∧ ∀ x ∈ s, VelocityAlong A B f u univ x ∧
      u x ∉ range (derivAt A B f x) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x,_⟩
  · exact ⟨v, eqOn_refl _ _, fun _ h => h.elim⟩
  have : Nonempty B.X := ⟨f x⟩
  obtain ⟨r⟩ := EuclideanRetraction.exists_euclideanRetraction (M := B)
    (hs.image_of_continuousOn (fun x hx => (hf x hx).continuous.continuousWithinAt))
  let E := Skein.Euclidean r.rank
  obtain ⟨w, hw, ew⟩ := extend_vec A (TangleCategory.Euclidean r.rank).atlas.dim ht
    (fun x hx => r.velocityAlong_liftDeriv (hv x hx) hx)
  change A.X → E at w
  obtain ⟨b, hb, _, b0, _⟩ := exists_smooth_separator A ht isClosed_empty (disjoint_empty _)

  let P := TangleCategory.Euclidean r.rank
  let U (z : E × A.X) := w z.2 + b z.2 • z.1
  let u (z : E × A.X) := r.retractDeriv (f z.2) (U z)
  have su z : SmoothAt (P.prod A) P U z :=
    (smoothAt_snd.comp_smoothMap (hw _)).add ((smoothAt_snd.comp_smoothMap (hb _)).smul smoothAt_fst)
  have eq p : EqOn (fun y => u (p, y)) v t := by
    intro y hy
    dsimp only [u, U]
    rw [(b0 y).mp hy, zero_smul, add_zero, ew hy]
    exact r.left (mem_image_of_mem f (sub hy)) _
  suffices h : ∀ᶠ p in haarAE E, ∀ y ∈ s, u (p, y) ∉ range (derivAt A B f y) by
    obtain ⟨p, hp⟩ := h.exists
    exact ⟨_, eq p, fun y hy => ⟨r.velocityAlong_retractDeriv (hf y hy).smoothAt.smoothGermWithin
          (mem_univ _)
      (mem_image_of_mem f hy) (su (p, y)).slice.smoothGermWithin, hp y hy⟩⟩
  apply haarAE_avoid P.atlas.dim A
  intro p y hy
  push Not at hy
  have bn : b y ≠ 0 := by
    rw [Ne, ← b0]
    intro h
    exact out y h (eq p h ▸ hy.2)
  obtain ⟨g, hg, sur, e⟩ := (hf y hy.1).sweepEquation
  let N := TangleCategory.Euclidean (n-m)
  let a (z : E × A.X) := derivAt B N g (f z.2) (u z)
  have al : VelocityAlong (P.prod A) B (f ∘ Prod.snd) u univ (p, y) :=
    r.velocityAlong_retractDeriv (A := P.prod A) (smoothAt_snd.comp_smoothMap (hf y hy.1).smoothAt).smoothGermWithin (mem_univ (p, y))
      (mem_image_of_mem f hy.1) (su _).smoothGermWithin
  have sa : SmoothAt (P.prod A) N a (p, y) := (al.post trivial hg).vec.smoothAt univ_mem
  refine ⟨_, mn, N, a, sa, ?_, ?_⟩
  · let L := (derivAt B N g (f y)).comp (r.retractDeriv (f y))
    have da : derivAt P N (fun q => a (q, y)) p =
        L.comp (b y • (ContinuousLinearMap.id ℝ E)) := by
      refine (d_self ..).trans (HasFDerivAt.fderiv ?_)
      exact L.hasFDerivAt.comp p
        (((hasFDerivAt_id (𝕜 := ℝ) p).const_smul (b y)).const_add (w y))
    intro t
    obtain ⟨q, hq⟩ := sur t
    let i : E := (b y)⁻¹ • r.liftDeriv (f y) q
    refine ⟨(i, 0), (sa.d_slice_left _).symm.trans ?_⟩
    rw [da]
    change derivAt B N g (f y) (r.retractDeriv (f y) (b y • i)) = t
    erw [show b y • i = _ from smul_inv_smul₀ bn _, r.left (mem_image_of_mem f hy.1)]
    exact hq
  · have k : ∀ᶠ z : E × A.X in 𝓝 (p, y), u z ∈ range (derivAt A B f z.2) → a z = 0 := by
      refine (continuous_snd.continuousAt.eventually
        (((hf y hy.1).smoothAt.near.and ((hf y hy.1).continuous.eventually hg.near)).and e.eventually_nhds)).mono ?_
      rintro z ⟨⟨h, g⟩, e⟩ ⟨q, hq⟩
      unfold a
      rw [← hq]
      exact DFunLike.congr_fun ((g.d_comp h).symm.trans ((d_congr e).trans (d_const _))) q
    exact k.mono fun z e n => (e (not_not.mp (fun d => n (fun _ => d)))).trans
      (k.self_of_nhds hy.2).symm

end

end OAI.Geometry.Skein.FramedFamily

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology

open Manifold.TangentOrientation Manifold.Cutting Skein TangleCategory

variable {A : OpenManifold 1} {B : OpenManifold 3}
variable (o : Orientation.Field (A.prod (TangleCategory.Euclidean 2))) (v : Orientation.Field B)
variable [T2Space A.X] [SecondCountableTopology A.X]
variable [T2Space B.X] [SecondCountableTopology B.X]

/-- Extend tubes relative to closed, without prescribing arrow. -/
theorem tube_extend
    {s t : Set A.X} (hs : IsCompact s)
    {f} (hf : ∀ x ∈ s, ImmersionAt A B f x)
    (ht : IsClosed t) (sub : t ⊆ s)
    {g} (hg : ∀ x ∈ t, Tube o v f g x) :
    ∃ r, (∀ x ∈ s, Tube o v f r x) ∧
      ∀ x ∈ t, g =ᶠ[𝓝 (x, 0)] r := by
  have := locallyCompact A
  obtain ⟨i, ni, ci, si⟩ := exists_mem_nhdsSet_isClosed_subset
    (s := {x | Tube o v f g x}) (mem_nhdsSet_iff_forall.mpr (fun x hx => (hg x hx).near)) ht
  obtain ⟨u, e, h⟩ := across_vectors (A := A) (B := B) (by decide) hs hf
    (ci.inter hs.isClosed) inter_subset_right
    (fun x hx => (si hx.1).velocityAlong)
    (fun x hx => Tube.out (si hx.1))
  exact (tube_rel o v hs hf (fun x hx => (h x hx).1.mono univ_mem)
    (fun x hx => (h x hx).2) ht sub hg
    (fun x hx => eventually_nhdsWithin_iff.mpr
      (eventually_of_mem ((nhds_le_nhdsSet hx) ni) fun _ hi k => (e ⟨hi, k⟩).symm))).imp
      fun _ p => ⟨fun x hx => (p.1 x hx).1, p.2⟩

theorem tube_exists
    {s : Set A.X} (hs : IsCompact s)
    {f} (hf : ∀ x ∈ s, ImmersionAt A B f x) :
    ∃ r, ∀ x ∈ s, Tube o v f r x :=
  (tube_extend o v hs hf isClosed_empty (empty_subset _)
    (g := f ∘ Prod.fst) (fun _ h => h.elim)).imp fun _ => And.left

end

end OAI.Geometry.Skein.FramedFamily
