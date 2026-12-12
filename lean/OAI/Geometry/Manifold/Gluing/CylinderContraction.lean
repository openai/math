import OAI.Geometry.Manifold.Gluing.CollarRescaling

/-!
An isotopy contracts an inserted cylinder into a thin bicollar. Boundary isotopies extend over the
collar and fix points beyond a prescribed height.
-/

namespace OAI.Geometry.Manifold.Gluing.IsotopyExtension

open Set Function _root_.Manifold _root_.Topology TopologicalSpace Filter IsotopyCutoff
open scoped ContDiff Filter
noncomputable section
variable {n : ℕ}

/-- Motion of boundary. -/
structure IsotopyToId (R : OpenManifold n) where
 family : ℝ → R.atlas.Diffeo R.atlas
 end_id (x) : family 1 x = x
 smooth : (realLine.prod R.atlas).SmoothMap R.atlas (fun x => family x.1 x.2)
 smooth_symm : (realLine.prod R.atlas).SmoothMap R.atlas (fun x => (family x.1).symm x.2)

variable {R : OpenManifold n}
namespace IsotopyToId
variable (K : IsotopyToId R)

def rev : IsotopyToId R where
 family t := (K.family t).symm
 end_id x := (K.family 1).injective ((Diffeomorph.apply_symm_apply ..).trans (K.end_id x).symm)
 smooth := K.smooth_symm
 smooth_symm := K.smooth

variable (r : OpenUnit)

def shear (x : R.X × Half) : R.X × Half := (K.family (cutoff r x.2.val) x.1, x.2)

lemma shear_inverse (x : R.X × Half) : K.rev.shear r (K.shear r x) = x :=
  Prod.ext (Diffeomorph.symm_apply_apply ..) rfl

lemma shear_sup (x : R.X × Half) (h : height r ≤ x.2) : K.shear r x = x :=
  Prod.ext ((congrArg (fun t => K.family t x.1) (cutoff_one r (show r.val/2 ≤ x.2.val by have p : r.val ≤ x.2.val := h; linarith [r.prop.1]))).trans (K.end_id _)) rfl

lemma shear_germ : ∀ᶠ t : Half in 𝓝 0, ∀ x, K.shear r (x, t) = (K.family 0 x, t) := by
 filter_upwards [continuous_subtype_val.continuousAt (x := (0 : Half))
     ((isOpen_Iio (a := r.val/4)).mem_nhds
   (show (0:ℝ) < r.val/4 from div_pos r.prop.1 (by norm_num)))] with t h x
 exact Prod.ext (congrArg (fun y => K.family y x) (cutoff_zero r (show t.val < r.val/4 from h).le))
   rfl

lemma shear_cont : Continuous (K.shear r) :=
 (K.smooth.continuous.comp (((cutoff_smooth r).continuous.comp
   (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst)).prodMk continuous_snd

def innerShear (x : R.X × OpenUnit) : R.X × OpenUnit := (K.family (cutoff r x.2.val) x.1, x.2)

lemma smooth_innerShear :
    (R.atlas.prod unitIntervalAtlas).SmoothMap (R.atlas.prod unitIntervalAtlas)
      (K.innerShear r) := by
 let W : unitIntervalAtlas.SmoothMap realLine (fun x : OpenUnit => cutoff r x.1) := smooth_cutoff r
 exact (K.smooth.comp ((W.comp contMDiff_snd).prodMk contMDiff_fst)).prodMk contMDiff_snd
where
 smooth_cutoff (r) : unitIntervalAtlas.SmoothMap realLine (fun x : OpenUnit => cutoff r x.1) :=
   ((cutoff_smooth r).contMDiff).comp (localDiffeo_val 0 1).contMDiff

def innerShearDiffeo :
    (R.atlas.prod unitIntervalAtlas).Diffeo (R.atlas.prod unitIntervalAtlas) where
 toFun := K.innerShear r
 invFun := K.rev.innerShear r
 contMDiff_toFun := K.smooth_innerShear r
 contMDiff_invFun := K.rev.smooth_innerShear r
 left_inv _x := Prod.ext (Diffeomorph.symm_apply_apply ..) rfl
 right_inv _x := Prod.ext (Diffeomorph.apply_symm_apply ..) rfl

variable {M : Type} [TopologicalSpace M] (P : CollaredManifold M R)

open scoped Classical in
def extend (x : M) : M :=
  if h : x ∈ range P.collar.map then P.collar.map (K.shear r h.choose) else x

lemma extend_collar (x : R.X × Half) :
    K.extend r P (P.collar.map x) = P.collar.map (K.shear r x) := by
 rw [extend, dite_eq_left (mem_range_self _), P.collar.emb.injective (mem_range_self _).choose_spec]

lemma extend_off {x : M} (h : x ∉ range P.collar.map) : K.extend r P x = x := by
  rw [extend, dite_eq_right h]

lemma extend_off_support {x : M} (h : x ∉ P.collar.truncation (height r)) : K.extend r P x = x := by
 by_cases k : x ∈ range P.collar.map
 · obtain ⟨⟨x, s⟩, rfl⟩ := k
   rw [extend_collar, K.shear_sup r (x, s) (lt_of_not_ge
         (mt (P.collar.mem_truncation_iff ..).2 h)).le]
 exact K.extend_off r P k

lemma extend_inv (x) : K.rev.extend r P (K.extend r P x) = x := by
 by_cases k : x ∈ range P.collar.map
 · obtain ⟨x, rfl⟩ := k
   rw [extend_collar, extend_collar, K.shear_inverse]
 rw [extend_off K r P k, extend_off K.rev r P k]

variable [CompactSpace R.X] [T2Space M]

lemma extend_germ {x : M} (h : x ∉ P.collar.truncation (height r)) : K.extend r P =ᶠ[𝓝 x] id := by
 filter_upwards [(P.collar.isCompact_truncation _).isClosed.isOpen_compl.mem_nhds h] with x l
 exact K.extend_off_support r P l

lemma continuous_extend : Continuous (K.extend r P) := by
 apply continuous_iff_continuousAt.mpr
 intro x; by_cases k : x ∈ range P.collar.map
 · obtain ⟨x, rfl⟩ := k
   apply (P.collar.emb.continuousAt_iff ..).mp
   rw [show K.extend r P ∘ P.collar.map = P.collar.map ∘ K.shear r from funext
       (K.extend_collar r P)]
   exact (P.collar.emb.continuous.comp (K.shear_cont r)).continuousAt
 exact ContinuousAt.congr_of_eventuallyEq continuousAt_id (K.extend_germ r P
     (fun ⟨x, _, e⟩ => k ⟨x, e⟩))

def homeomorph : M ≃ₜ M where
 toFun := K.extend r P
 invFun := K.rev.extend r P
 left_inv := K.extend_inv r P
 right_inv x := K.rev.extend_inv r P x
 continuous_toFun := K.continuous_extend r P
 continuous_invFun := K.rev.continuous_extend r P

lemma homeomorph_collar (t z) :
    K.homeomorph r P (P.collar.map (t, z)) = P.collar.map (K.family (cutoff r z.val) t, z) :=
  K.extend_collar r P _

lemma homeomorph_germ : ∀ᶠ t : Half in 𝓝 0, ∀ x,
 K.homeomorph r P (P.collar.map (x, t)) = P.collar.map (K.family 0 x, t) := by
 filter_upwards [K.shear_germ r] with t h x; exact (K.extend_collar r P _).trans (congrArg P.collar.map (h x))

lemma mem_boundary_iff (x) :
    K.homeomorph r P x ∈ range P.collar.boundary ↔ x ∈ range P.collar.boundary := by
 constructor
 · rintro ⟨y, h⟩; obtain ⟨y, rfl⟩ := (K.family 0).surjective y
   exact ⟨_, (K.homeomorph r P).injective (((K.homeomorph_germ r P).self_of_nhds y).trans h)⟩
 rintro ⟨x, rfl⟩; exact ⟨_, ((K.homeomorph_germ r P).self_of_nhds x).symm⟩

private def innerMap :=
  P.inner.pull (K.homeomorph r P ∘ P.inner.f) fun x => (P.mem_inner_iff _).2
    ((K.mem_boundary_iff r P _).not.2 (P.inner_not_boundary x))

lemma map_innerMap (x) : P.inner.f (K.innerMap r P x) = K.homeomorph r P (P.inner.f x) :=
  P.inner.map_pull ..

lemma innerMap_local : P.inner.domain.atlas.LocalDiffeo P.inner.domain.atlas (K.innerMap r P) := by
 intro x; by_cases k : P.inner.f x ∈ range P.collar.map
 · obtain ⟨⟨u, t⟩, e⟩ := k
   have n : t ≠ 0 := by intro y; subst t; exact P.inner_not_boundary x ⟨_,e⟩
   obtain ⟨t, rfl⟩ := Band.exists_toHalf n
   obtain rfl : x = P.innerCollar (u, t) :=
     P.inner.open_emb.injective (e.symm.trans (P.map_innerCollar (u, t)).symm)
   refine SmoothStructure.LocalDiffeoAt.cancel_right (P.innerCollar_local (u, t)) ?_
   rw [show K.innerMap r P ∘ P.innerCollar = P.innerCollar ∘ K.innerShearDiffeo r by
     funext x; apply P.inner.open_emb.injective
     change P.inner.f (K.innerMap r P (P.innerCollar x)) = P.inner.f (P.innerCollar _)
     rw [map_innerMap, P.map_innerCollar, P.map_innerCollar]; exact homeomorph_collar K r P ..]
   exact SmoothStructure.LocalDiffeo.comp (K.innerShearDiffeo r).isLocalDiffeomorph P.collar_local _
 refine SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq (P.inner.domain.atlas.id_local x) ?_
 filter_upwards [P.inner.open_emb.continuous.continuousAt (x := x)
     (K.extend_germ r P (x := P.inner.f x)
   (fun ⟨t, _, e⟩ => k ⟨_, e⟩))] with z h
 exact P.inner.open_emb.injective ((show K.extend r P (P.inner.f z) = _ from h).symm.trans
     (K.map_innerMap r P z).symm)

lemma preservesGerm : P.PreservesCollarGerm P (K.family 0) (K.homeomorph r P) := by
 refine ⟨K.homeomorph_germ r P, IsLocalDiffeomorph.diffeomorphOfBijective (K.innerMap_local r P)
     (show Bijective (K.innerMap r P) from ?_), K.map_innerMap r P⟩
 constructor
 · intro x y h; exact P.inner.open_emb.injective ((K.homeomorph r P).injective (by rw [← map_innerMap, ← map_innerMap, h]))
 intro x; obtain ⟨z, g⟩ := (K.homeomorph r P).surjective (P.inner.f x)
 obtain ⟨w, H⟩ := (P.mem_inner_iff _).2 ((K.mem_boundary_iff r P _).not.1 (g ▸ P.inner_not_boundary x)); refine ⟨w, P.inner.open_emb.injective ?_⟩
 rw [K.map_innerMap, H, g]

end IsotopyToId
end

end OAI.Geometry.Manifold.Gluing.IsotopyExtension

/-! Measure also on welded boundary. Coordinate regular on a single `Wide` interval (-3,1), so
reparametrization compactly supported along this arc can move an actual height strip
including both tips across a bicollar, from full-cuff radial to one side. This targets
stretching the C-cusp. -/

namespace OAI.Geometry.Manifold.Gluing.CylinderContraction

open Function Set _root_.Topology TopologicalSpace Filter _root_.Manifold
open Sum (inl inr)
open scoped ContDiff
noncomputable section
variable {n : ℕ} {S : OpenManifold n} {W Z : Type} [TopologicalSpace W]
 [TopologicalSpace Z] {P : CollaredManifold W (Cylinder.boundary S)}
variable (G : CollarGluing (Cylinder.manifold S).collar P.collar Z) {D : SmoothStructure Z (n+1)}
  (H : G.Smooth D)

abbrev Interval := Ioo (-3 : ℝ) 1

abbrev intervalAtlas := Gluing.intervalAtlas (-3) 1

def central (t : ClosedBand) : Interval := ⟨-1 - t, by linarith [t.2.2], by linarith [t.2.1]⟩

@[simp] lemma central_l (t : Half) : (central (ClosedBand.left t)).1 = -t.val := by
  change -1-(t.val-1) = _; ring

@[simp] lemma central_r (t : Half) : (central (ClosedBand.right t)).1 = t.val-2 := by
  change -1-_ = _; rw [ClosedBand.right_apply]; ring

lemma central_inj : Injective central :=
  fun _ _ h => Subtype.ext (neg_inj.mp (add_right_injective (_) (show _+_ =
          _+_ from (congrArg Subtype.val h))))

lemma central_range (t : Interval) : t ∈ range central ↔ -2 ≤ t.val ∧ t.val ≤ 0 := by
  constructor
  · rintro ⟨w, rfl⟩; change -2 ≤ -1-(w : ℝ) ∧ -1-(w : ℝ) ≤ 0
    constructor <;> linarith only [w.2.1, w.2.2]
  rintro ⟨h, k⟩; refine ⟨(⟨-1-(t : ℝ), ?_⟩ : ClosedBand), Subtype.ext ?_⟩
  · constructor <;> linarith
  change -1-(-1-t.val) = t.val; ring

def west (t : Band) : Interval := ⟨t, lt_trans (by norm_num) t.2.1, t.2.2⟩

def east (t : Band) : Interval := ⟨- (t : ℝ)-2, by linarith [t.2.2], by linarith [t.2.1]⟩

lemma west_inj : Injective west :=
  fun _ _ h => Subtype.ext (congrArg (Subtype.val : Interval → ℝ) h)

lemma east_inj : Injective east := by
  intro x y h; apply Subtype.ext; have h' : - x.val-2 = - y.val-2 := congrArg Subtype.val h; linarith

lemma west_range (t : Interval) : t ∈ range west ↔ -1 < t.val := by
  constructor
  · rintro ⟨v, rfl⟩; exact v.2.1
  intro h; exact ⟨⟨t, h, t.2.2⟩, rfl⟩

lemma east_range (t : Interval) : t ∈ range east ↔ t.val < -1 := by
  constructor
  · rintro ⟨v, rfl⟩; change -v.val-2 < _; linarith [v.2.1]
  intro h
  refine ⟨⟨-t.val-2, ?_⟩, Subtype.ext ?_⟩
  · constructor <;> linarith [t.2.1]
  change -(-t.val-2)-2 = t.val; ring

def westHalf : Half → Interval := west ∘ Band.pos

def eastHalf : Half → Interval := east ∘ Band.pos

@[simp] lemma eastHalf_val (u : Half) : (eastHalf u).val = -u.val-2 := rfl

lemma west_neg (u : Half) : west (Band.neg u) = central (ClosedBand.left u) :=
  Subtype.ext (by change -u.val = (central _).val; rw [central_l])

lemma east_neg (u : Half) : east (Band.neg u) = central (ClosedBand.right u) :=
  Subtype.ext (by change - -u.val - 2 = _; rw [central_r, neg_neg])

lemma half_cover (t : Interval) : t ∈ range westHalf ∨ t ∈ range eastHalf ∨ t ∈ range central := by
  by_cases h : t ∈ range central; exact Or.inr (Or.inr h)
  rw [central_range,not_and_or] at h; rcases h with h|h
  · obtain ⟨u, rfl⟩ := (east_range t).2 (by linarith [show t.val < -2 from lt_of_not_ge h])
    have N : 0 ≤ u.val := by linarith [show ¬ ( -2 : ℝ) ≤ -u.val-2 from h]
    exact Or.inr (Or.inl ⟨⟨u, N, u.2.2⟩, rfl⟩)
  refine Or.inl ⟨⟨t, le_of_lt (lt_of_not_ge h), t.2.2⟩, rfl⟩

lemma westHalf_overlap (t : Half) (w) (h : westHalf t = central w) :
    t = 0 ∧ w = ClosedBand.left 0 := by
  have H := (central_range _).1 (show westHalf t ∈ range central from ⟨_, h.symm⟩)
  have k : t = 0 := Subtype.ext (show t.val = 0 from le_antisymm H.2 t.property.1)
  subst t; refine ⟨rfl, central_inj ?_⟩; exact h.symm.trans (Subtype.ext (by rw [central_l]; change (0 : ℝ) = -0; exact neg_zero.symm))

lemma eastHalf_overlap (t : Half) (w) (h : eastHalf t = central w) :
    t = 0 ∧ w = ClosedBand.right 0 := by
  have H := (central_range (eastHalf t)).1 ⟨w, h.symm⟩
  have k : t = 0 := Subtype.ext (show t.val = 0 from le_antisymm (by rw [eastHalf_val] at H; linarith only [H.1]) t.property.1)
  subst t; exact ⟨rfl, central_inj (h.symm.trans (Subtype.ext (by rw [eastHalf_val, central_r]; simp)))⟩

def tube (s : S.X × Interval) : Z := by
  classical
  exact if h : s.2 ∈ range central then G.i (s.1, h.choose) else if K : s.2 ∈
    range westHalf then G.j (P.collar.map (inl s.1, K.choose)) else G.j
    (P.collar.map (inr s.1, (((half_cover s.2).resolve_left K).resolve_right h).choose))

lemma tube_central (x t) : tube G (x, central t) = G.i (x, t) := by
  rw [tube, dite_eq_left (mem_range_self t), central_inj (mem_range_self _).choose_spec]

lemma tube_westHalf (x t) : tube G (x, westHalf t) = G.j (P.collar.map (inl x, t)) := by
  classical
  rw [tube]; split
  · rename_i h
    obtain ⟨a, b⟩ := westHalf_overlap t h.choose h.choose_spec.symm
    calc
      G.i (x, h.choose) = G.i (x, ClosedBand.left 0) := congrArg G.i (Prod.ext rfl b)
      _ = G.j (P.collar.map (inl x, 0)) := G.pushout.commutes (inl x)
      _ = G.j (P.collar.map (inl x, t)) := congrArg G.j (congrArg P.collar.map (Prod.ext rfl a.symm))
  rename_i h
  rw [dite_eq_left (mem_range_self t)]
  refine congrArg G.j (congrArg P.collar.map (Prod.ext rfl (show (mem_range_self t : westHalf t ∈
          range westHalf).choose = t from (west_inj.comp Band.closed_pos.injective)
          (mem_range_self (f := westHalf) t).choose_spec)))

lemma tube_eastHalf (x t) : tube G (x, eastHalf t) = G.j (P.collar.map (inr x, t)) := by
  classical
  have k : eastHalf t ∉ range westHalf := by
    rintro ⟨y, e⟩
    have K : y.val = -t.val-2 := congrArg Subtype.val e; linarith [y.2.1, t.2.1]
  rw [tube]; split
  · rename_i h; obtain ⟨a, b⟩ := eastHalf_overlap t h.choose h.choose_spec.symm
    calc
      G.i (x, h.choose) = G.i (x, ClosedBand.right 0) := congrArg G.i (Prod.ext rfl b)
      _ = G.j (P.collar.map (inr x, 0)) := G.pushout.commutes (inr x)
      _ = G.j (P.collar.map (inr x, t)) := congrArg G.j (congrArg P.collar.map (Prod.ext rfl a.symm))
  rename_i h

  exact congrArg G.j (congrArg P.collar.map (Prod.ext rfl ((east_inj.comp Band.closed_pos.injective)
          (((half_cover _).resolve_left k).resolve_right h).choose_spec)))

lemma tube_east (x t) : tube G (x, east t) = G.tube (inr x, t) := by
  rcases Band.pos_or_neg t with ⟨v,rfl⟩|⟨v,rfl⟩
  exact (tube_eastHalf G x v).trans (G.tube_pos (inr x) v).symm
  erw [east_neg, G.tube_neg, tube_central]; rfl

lemma tube_west (x t) : tube G (x, west t) = G.tube (inl x, t) := by
  rcases Band.pos_or_neg t with ⟨v,rfl⟩|⟨v,rfl⟩
  exact (tube_westHalf G x v).trans (G.tube_pos (inl x) v).symm
  erw [west_neg, G.tube_neg, tube_central]; rfl

def middleBand (x : Band) := central (ClosedBand.into x)

lemma band_cover (x : Interval) : x ∈ range west ∨ x ∈ range east ∨ x ∈ range middleBand := by
  rcases lt_trichotomy x.val (-1:ℝ) with h|h|h
  · exact Or.inr (Or.inl ((east_range x).2 h))
  · exact Or.inr (Or.inr ⟨0, Subtype.ext (show -1-0 = x.val from by rw [h]; ring)⟩)
  exact Or.inl ((west_range x).2 h)

lemma west_local : bandAtlas.LocalDiffeo CylinderContraction.intervalAtlas west :=
  localDiffeo_interval _ _ (localDiffeo_val (-1) 1)

lemma east_local : bandAtlas.LocalDiffeo CylinderContraction.intervalAtlas east := by
  apply localDiffeo_interval _ _
  rw [show (fun x => (east x).1) = (fun x : ℝ => -1*x + -2) ∘ Subtype.val from funext fun x => (show -x.val-2 = _ from by rw [comp_apply]; ring)]
  exact SmoothStructure.LocalDiffeo.comp (localDiffeo_val (-1) 1) (localDiffeo_affine _ _
      (by norm_num))

lemma middleBand_local : bandAtlas.LocalDiffeo CylinderContraction.intervalAtlas middleBand := by
  apply localDiffeo_interval _ _
  rw [show (fun x => (middleBand x).1) = (fun x : ℝ => -1*x + -1) ∘ Subtype.val from funext fun x => (show -1-x.val = _ from by rw [comp_apply]; ring)]
  exact SmoothStructure.LocalDiffeo.comp (localDiffeo_val (-1) 1) (localDiffeo_affine _ _
      (by norm_num))

include H in
lemma tube_local : (S.atlas.prod CylinderContraction.intervalAtlas).LocalDiffeo D (tube G) := by
  rintro ⟨x, t⟩
  rcases band_cover t with ⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩
  · apply SmoothStructure.LocalDiffeoAt.cancel_right (SmoothStructure.LocalDiffeoAt.prod
        (S.atlas.id_local x) (west_local u))
    rw [show tube G ∘ Prod.map id west = G.tube ∘ Prod.map (Sum.inl) id from funext
        fun x => tube_west ..]
    exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod
        (SmoothStructure.localDiffeo_inl S.atlas S.atlas) bandAtlas.id_local) H.tube_local _
  · apply SmoothStructure.LocalDiffeoAt.cancel_right (SmoothStructure.LocalDiffeoAt.prod
        (S.atlas.id_local x) (east_local u))
    rw [show tube G ∘ Prod.map id east = G.tube ∘ Prod.map (Sum.inr) id from funext
        fun x => tube_east ..]
    exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod
        (SmoothStructure.localDiffeo_inr S.atlas S.atlas) bandAtlas.id_local) H.tube_local _
  apply SmoothStructure.LocalDiffeoAt.cancel_right (SmoothStructure.LocalDiffeoAt.prod
      (S.atlas.id_local x) (middleBand_local u))
  rw [show tube G ∘ Prod.map id middleBand = G.i ∘ (Cylinder.manifold S).inner.f from funext
      fun x => tube_central ..]
  exact H.red _

private lemma tube_overlap_west {a b : S.X} {u : Half} {v : ClosedBand}
    (h : tube G (a, westHalf u) = G.i (b, v)) :
    a = b ∧ u = 0 ∧ v = ClosedBand.left 0 := by
  rw [tube_westHalf] at h; rcases (G.pushout.eq_iff ..).1 h.symm with ⟨x|x,s,t⟩ <;>
   rcases Prod.mk.inj (P.collar.emb.injective t) with ⟨i, rfl⟩
  · obtain rfl := Sum.inl_injective i; exact ⟨congrArg Prod.fst s, rfl, (congrArg Prod.snd s).symm⟩
  cases i

private lemma tube_overlap_east {a b : S.X} {u : Half} {v : ClosedBand}
    (h : tube G (a, eastHalf u) = G.i (b, v)) :
    a = b ∧ u = 0 ∧ v = ClosedBand.right 0 := by
  rw [tube_eastHalf] at h; rcases (G.pushout.eq_iff ..).1 h.symm with ⟨x|x,s,t⟩ <;>
   rcases Prod.mk.inj (P.collar.emb.injective t) with ⟨i, rfl⟩
  cases i
  obtain rfl := Sum.inr_injective i; exact ⟨congrArg Prod.fst s, rfl, (congrArg Prod.snd s).symm⟩

@[simp] lemma westHalf_zero : westHalf 0 = central (ClosedBand.left 0) := by
  simpa [westHalf] using west_neg 0

@[simp] lemma eastHalf_zero : eastHalf 0 = central (ClosedBand.right 0) := by
  simpa [eastHalf] using east_neg 0

private lemma tube_sides_ne {a b : S.X} {u v : Half} :
    tube G (a, westHalf u) ≠ tube G (b, eastHalf v) := by
  rw [tube_westHalf, tube_eastHalf]; exact fun h => Sum.inl_ne_inr (congrArg Prod.fst (P.collar.emb.injective (G.pushout.closed_right.injective h)))

lemma tube_injective : Injective (tube G) := by
  rintro ⟨a, u⟩ ⟨b, v⟩ h
  rcases half_cover u with (⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩) <;>
    rcases half_cover v with (⟨v,rfl⟩|⟨v,rfl⟩|⟨v,rfl⟩)
  · rw [tube_westHalf, tube_westHalf] at h
    rcases Prod.mk.inj (P.collar.emb.injective (G.pushout.closed_right.injective h)) with ⟨k, rfl⟩
    exact Prod.ext (Sum.inl_injective k) rfl
  · exact (tube_sides_ne G h).elim
  · rw [tube_central] at h; rcases tube_overlap_west G h with ⟨rfl, rfl, rfl⟩; exact Prod.ext rfl westHalf_zero
  · exact (tube_sides_ne G h.symm).elim
  · rw [tube_eastHalf, tube_eastHalf] at h
    rcases Prod.mk.inj (P.collar.emb.injective (G.pushout.closed_right.injective h)) with ⟨k, rfl⟩
    exact Prod.ext (Sum.inr_injective k) rfl
  · rw [tube_central] at h; rcases tube_overlap_east G h with ⟨rfl, rfl, rfl⟩; exact Prod.ext rfl eastHalf_zero
  · rw [tube_central] at h; rcases tube_overlap_west G h.symm with ⟨rfl, rfl, rfl⟩; exact Prod.ext rfl westHalf_zero.symm
  · rw [tube_central] at h; rcases tube_overlap_east G h.symm with ⟨rfl, rfl, rfl⟩; exact Prod.ext rfl eastHalf_zero.symm
  rw [tube_central, tube_central] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (G.pushout.closed_left.injective h); rfl

include H in
lemma isOpenEmbedding_tube : IsOpenEmbedding (tube G) :=
  SmoothStructure.LocalDiffeo.isOpenEmbedding (tube_local G H) (tube_injective G)

end

end OAI.Geometry.Manifold.Gluing.CylinderContraction

namespace OAI.Geometry.Manifold.Gluing.CylinderContraction

open Function Set Metric _root_.Topology TopologicalSpace Filter _root_.Manifold
open scoped ContDiff
noncomputable section
open Surface Surface.ChartExtension Surface.ChartExtension.IsIncreasingDiffeomorph CollarShift

def identity (t : ℝ) := t

lemma regular_identity : IsIncreasingDiffeomorph identity := by
  rw [show identity = fun t : ℝ => 1*t+0 by funext t; simp [identity]]
  exact IsIncreasingDiffeomorph.affine zero_lt_one

def affineContraction (t : ℝ) := CollarShift.width * t + CollarShift.width

lemma regular_affine : IsIncreasingDiffeomorph affineContraction :=
  IsIncreasingDiffeomorph.affine CollarShift.width_pos

abbrev leftOuter : ℝ := - 11 / 4

abbrev leftInner : ℝ := - 9 / 4

abbrev rightInner : ℝ := 1 / 4

abbrev rightOuter : ℝ := 3 / 4

def leftBlend : ℝ → ℝ := blend leftOuter leftInner identity affineContraction

lemma regular_leftBlend : IsIncreasingDiffeomorph leftBlend :=
  IsIncreasingDiffeomorph.of_blend regular_identity regular_affine
    (by norm_num [leftOuter, leftInner]) fun t h => by
  change t ≤ (1/(8 : ℝ))*t + 1/8; dsimp only [leftInner, leftOuter] at *; linarith only [h.2]

def contract : ℝ → ℝ := blend rightInner rightOuter leftBlend identity

lemma regular_contract : IsIncreasingDiffeomorph contract :=
  IsIncreasingDiffeomorph.of_blend regular_leftBlend regular_identity
    (by norm_num [rightInner, rightOuter]) fun t h => by
  rw [show leftBlend t = affineContraction t from IsIncreasingDiffeomorph.blend_right (by norm_num [leftOuter, leftInner]) (by dsimp only [leftInner, rightInner] at *; linarith only [h.1])]
  change 1/8*t+1/8 ≤ t; dsimp only [rightInner] at *; linarith only [h.1]

lemma affine {t : ℝ} (p : leftInner ≤ t) (q : t ≤ rightInner) : contract t = affineContraction t :=
  (blend_left (f := leftBlend) (g := identity) (by norm_num [rightInner, rightOuter] : rightInner < rightOuter)
      q).trans (blend_right (by norm_num [leftOuter, leftInner]) p)

lemma contract_right {t : ℝ} (p : t ≤ leftOuter) : contract t = t := by
  have h : contract t = leftBlend t :=
    blend_left (by norm_num [rightInner, rightOuter])
      (by linarith [show leftOuter ≤ rightInner by norm_num [leftOuter, rightInner]])
  exact h.trans (blend_left (by norm_num [leftOuter, leftInner]) p)

lemma contract_left {t : ℝ} (p : rightOuter ≤ t) : contract t = t :=
  blend_right (by norm_num [rightInner, rightOuter]) p

-- The isotopy on all real coordinates.

def cutoff (t : ℝ) := Real.smoothTransition t

def expand (t x : ℝ) := CylinderContraction.cutoff t*x + (1-CylinderContraction.cutoff t)*contract x

lemma smooth_expand : ContDiff ℝ ∞ (Function.uncurry expand) := by
  have h := regular_contract.smooth; have k : ContDiff ℝ ∞ cutoff := Real.smoothTransition.contDiff
  unfold expand Function.uncurry; fun_prop

lemma deriv_expand_pos (t x : ℝ) : 0 < deriv (expand t) x := by
  have h := (regular_contract.smooth.differentiable (by simp) x).hasDerivAt
  have k : HasDerivAt (expand t) (CylinderContraction.cutoff t+(1-CylinderContraction.cutoff t)*deriv contract x) x := by simpa using! (((hasDerivAt_id x).const_mul (CylinderContraction.cutoff t)).add (h.const_mul (1-CylinderContraction.cutoff t)))
  rw [k.deriv]; have V : 0 ≤ CylinderContraction.cutoff t := Real.smoothTransition.nonneg t
  have W : CylinderContraction.cutoff t ≤ 1 := Real.smoothTransition.le_one t
  have P := regular_contract.deriv_pos x
  rcases V.eq_or_lt with H|H
  · rw [← H]; simpa
  nlinarith

lemma expand_right (t x : ℝ) (h : x ≤ leftOuter) : expand t x = x := by
  unfold expand; rw [contract_right h]; ring

lemma expand_left (t x : ℝ) (h : rightOuter ≤ x) : expand t x = x := by
  unfold expand; rw [contract_left h]; ring

lemma regular_expand (t : ℝ) : IsIncreasingDiffeomorph (expand t) := by
  have h : ContDiff ℝ ∞ (expand t) := smooth_expand.comp (contDiff_const.prodMk contDiff_id)
  exact ⟨h, deriv_expand_pos t, h.continuous.surjective (tendsto_id.congr'
        ((eventually_ge_atTop rightOuter).mono fun x hx => (expand_left t x hx).symm))
    (tendsto_id.congr' ((eventually_le_atBot leftOuter).mono fun x hx => (expand_right t x hx).symm))⟩

/-- Simultaneous spacetime diffeomorphism. -/
def flow (x : ℝ × ℝ) := (x.1, expand x.1 x.2)

lemma flow_sm : ContDiff ℝ ∞ flow := contDiff_fst.prodMk smooth_expand

lemma fderiv_flow_injective (x : ℝ × ℝ) : Function.Injective (fderiv ℝ flow x) := by
  apply (LinearMap.ker_eq_bot (f := (fderiv ℝ flow x).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨t, y⟩ K
  have L : HasFDerivAt flow (fderiv ℝ flow x) x := (flow_sm.differentiable (by simp) x).hasFDerivAt
  have J : (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ flow x) = ContinuousLinearMap.fst ℝ ℝ ℝ :=
    ((hasFDerivAt_fst (p := flow x) (𝕜 := ℝ)).comp x L).unique (hasFDerivAt_fst ..)
  change fderiv ℝ flow x (t, y) = 0 at K
  have U : t = 0 := by
    have h := congrArg (fun f : ℝ × ℝ →L[ℝ] ℝ => f (t, y)) J.symm
    exact h.trans (congrArg Prod.fst K)
  have F : HasDerivAt (fun y : ℝ => (x.1, y)) ((0, 1) : ℝ×ℝ) x.2 :=
    (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
  have v : (fderiv ℝ flow x (0, 1)).snd = deriv (expand x.1) x.2 :=
    ((((hasFDerivAt_snd (p := flow x) (𝕜 := ℝ)).comp x L).comp_hasDerivAt x.2 F).deriv).symm
  apply Prod.ext U
  change y = 0
  have E : (0,y) = y • ((0,1):ℝ×ℝ) := by simp only [Prod.smul_mk, smul_eq_mul]; simp
  subst t; rw [E, map_smul] at K
  have kpos := deriv_expand_pos x.1 x.2
  have d : y * deriv (expand x.1) x.2 = 0 := by
    rw [← v]; exact congrArg Prod.snd K
  exact (eq_zero_or_eq_zero_of_mul_eq_zero d).resolve_right kpos.ne'

def flowDerivative (x : ℝ × ℝ) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.ofBijective (fderiv ℝ flow x)
    (LinearMap.ker_eq_bot.mpr (fderiv_flow_injective _)) (LinearMap.range_eq_top.mpr
        ((LinearMap.injective_iff_surjective (f := (fderiv ℝ flow x).toLinearMap)).mp
          (fderiv_flow_injective _)))

lemma hasFDerivAt_flow (x : ℝ × ℝ) : HasFDerivAt flow (flowDerivative x).toContinuousLinearMap x :=
  (flow_sm.differentiable (by simp) x).hasFDerivAt

lemma flow_bijective : Bijective flow := by
  constructor
  · rintro ⟨x, u⟩ ⟨z, w⟩ h; obtain rfl := (congrArg Prod.fst h : x = z)
    exact Prod.ext rfl ((regular_expand x).strictMono.injective (congrArg Prod.snd h))
  rintro ⟨x, u⟩
  obtain ⟨v, H⟩ := (regular_expand x).surjective u
  exact ⟨(x, v), Prod.ext rfl H⟩

lemma isOpenMap_flow : IsOpenMap flow := by
  apply IsOpenMap.of_nhds_le; intro x
  let W :=
    flow_sm.contDiffAt (x := x) |>.toOpenPartialHomeomorph flow (hasFDerivAt_flow x) (by simp)
  have X : x ∈ W.source := ContDiffAt.mem_toOpenPartialHomeomorph_source ..
  exact Eq.ge (W.map_nhds_eq X)

def flowHomeomorph : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  Equiv.toHomeomorphOfContinuousOpen (Equiv.ofBijective _ flow_bijective) flow_sm.continuous
    isOpenMap_flow

lemma smooth_flow_symm : ContDiff ℝ ∞ flowHomeomorph.symm :=
  (Homeomorph.contDiff_symm _ hasFDerivAt_flow flow_sm)

private lemma smoothMap_flow {f : ℝ × ℝ → ℝ × ℝ} (H : ContDiff ℝ ∞ f) :
    (realLine.prod realLine).SmoothMap (realLine.prod realLine) f := by
  let I := modelWithCornersSelf ℝ (ℝ × ℝ)
  have L : ContMDiff (realLine.prod realLine).I I ∞ (id (α := ℝ×ℝ)) :=
    (contMDiff_prod_module_iff _).mpr ⟨contMDiff_fst, contMDiff_snd⟩
  have V := (contMDiff_prod_module_iff (I := I) (n:=∞) (id (α := ℝ × ℝ))).mp contMDiff_id
  have U : ContMDiff I (realLine.prod realLine).I ∞ (id (α := ℝ × ℝ)) := ContMDiff.prodMk V.1 V.2
  exact U.comp (H.contMDiff.comp L)

lemma local_flow : (realLine.prod realLine).LocalDiffeo (realLine.prod realLine) flow := by
  let F : (realLine.prod realLine).Diffeo (realLine.prod realLine) :=
    { toEquiv := Equiv.ofBijective flow flow_bijective
      contMDiff_toFun := smoothMap_flow flow_sm
      contMDiff_invFun := smoothMap_flow smooth_flow_symm }
  exact F.isLocalDiffeomorph
-- Exact `CylinderContraction.intervalAtlas` (includes other support).
abbrev supportInterval : Set ↥Interval := Subtype.val ⁻¹' Icc leftOuter rightOuter

lemma isCompact_supportInterval : IsCompact supportInterval := by
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  rw [show (Subtype.val : Interval → ℝ) '' supportInterval = Icc leftOuter rightOuter by
    ext x; constructor
    · rintro ⟨t, e, rfl⟩; exact e
    intro h; exact ⟨⟨x,(by norm_num [leftOuter] : (-3:ℝ)<leftOuter).trans_le h.1, h.2.trans_lt (by norm_num [rightOuter])⟩,h,rfl⟩]
  exact isCompact_Icc

def reparam (d : ℝ) (x : Interval) : Interval :=
  ⟨expand d x, by
    refine ⟨lt_of_eq_of_lt (expand_right d (-3) (by norm_num [leftOuter])).symm ?_,
        lt_of_lt_of_eq ?_ (expand_left d 1 (by norm_num [rightOuter]))⟩
    · exact (regular_expand d).strictMono x.property.1
    exact (regular_expand d).strictMono x.property.2⟩

lemma reparam_bijective (d : ℝ) : Bijective (reparam d) := by
  constructor
  · exact fun x y h => Subtype.ext ((regular_expand d).strictMono.injective
        (congrArg Subtype.val h))
  intro x; obtain ⟨z, h⟩ := (regular_expand d).surjective x
  refine ⟨⟨z, ?_⟩, Subtype.ext h⟩
  have E : -3 < expand d z ∧ expand d z < 1 := h.symm ▸ x.2
  rw [← expand_left d 1 (by norm_num [rightOuter]), ← expand_right d (-3)
      (by norm_num [leftOuter])] at E
  exact ⟨(regular_expand d).strictMono.lt_iff_lt.mp E.1, (regular_expand d).strictMono.lt_iff_lt.mp
      E.2⟩

lemma reparam_off (d : ℝ) (x : Interval) (h : x ∉ supportInterval) : reparam d x = x := by
  apply Subtype.ext
  change expand d x.val = x.val
  change ¬ (_ ∧ _) at h
  rcases not_and_or.mp h with h|h
  · exact expand_right d x.val (le_of_lt (lt_of_not_ge h))
  exact expand_left _ _ (le_of_lt (lt_of_not_ge h))

lemma reparam_local (d : ℝ) :
    CylinderContraction.intervalAtlas.LocalDiffeo CylinderContraction.intervalAtlas (reparam d) :=
  localDiffeo_interval CylinderContraction.intervalAtlas _ (SmoothStructure.LocalDiffeo.comp
      (localDiffeo_val (-3) 1) (regular_expand d).diffeomorph.isLocalDiffeomorph)

lemma joint_reparam_local :
    (realLine.prod CylinderContraction.intervalAtlas).LocalDiffeo
      (realLine.prod CylinderContraction.intervalAtlas) (fun x => (x.1, reparam x.1 x.2)) :=
      fun x =>
  SmoothStructure.cancel_left (SmoothStructure.LocalDiffeo.prod realLine.id_local
      (localDiffeo_val (-3) 1) _) (injective_id.prodMap Subtype.val_injective)
    (SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod realLine.id_local
          (localDiffeo_val (-3) 1)) local_flow x)

end

end OAI.Geometry.Manifold.Gluing.CylinderContraction

namespace OAI.Geometry.Manifold.Gluing.CylinderContraction

open Function Set Metric _root_.Topology TopologicalSpace Filter _root_.Manifold IsotopyExtension
open Sum (inl inr)
open scoped ContDiff
noncomputable section
variable {n : ℕ} {S : OpenManifold n} {W Z : Type} [TopologicalSpace W]
 [TopologicalSpace Z] {P : CollaredManifold W (Cylinder.boundary S)}
variable (G : CollarGluing (Cylinder.manifold S).collar P.collar Z) {D : SmoothStructure Z (n+1)}
  (H : G.Smooth D)

def extend (x : ℝ) (z : Z) : Z := by
 classical
 exact if h : z ∈ range (tube G) then tube G (h.choose.1, reparam x h.choose.2) else z

lemma extend_on_tube (x u t) : extend G x (tube G (u, t)) = tube G (u, reparam x t) := by
  rw [extend, dite_eq_left (mem_range_self _), tube_injective G (mem_range_self _).choose_spec]

lemma extend_off_tube {z} (h : z ∉ range (tube G)) (x : ℝ) : extend G x z = z := by
  rw [extend, dite_eq_right h]

lemma mem_tube_iff (x z) : extend G x z ∈ range (tube G) ↔ z ∈ range (tube G) := by
  by_cases h : z ∈ range (tube G)
  · obtain ⟨w, rfl⟩ := h; exact iff_of_true ⟨_, (extend_on_tube G x w.1 w.2).symm⟩ (mem_range_self w)
  rw [extend_off_tube G h]

lemma extend_bijective (x : ℝ) : Bijective (extend G x) := by
  constructor
  · intro a b k; by_cases h : a ∈ range (tube G) <;> by_cases Hb : b ∈ range (tube G)
    · obtain ⟨⟨u, t⟩, rfl⟩ := h; obtain ⟨⟨a, w⟩, rfl⟩ := Hb
      rw [extend_on_tube, extend_on_tube] at k; obtain ⟨rfl, I⟩ := Prod.mk.inj (tube_injective G k)
      exact congrArg (fun t => tube G (_, t)) ((reparam_bijective x).1 I)
    · exact (Hb (((mem_tube_iff G ..).1 (k ▸ ((mem_tube_iff G ..).2 h))))).elim
    · exact (h (((mem_tube_iff G ..).1 (k.symm ▸ ((mem_tube_iff G ..).2 Hb))))).elim
    rwa [extend_off_tube G h, extend_off_tube G Hb] at k
  intro z; by_cases h : z ∈ range (tube G)
  · obtain ⟨⟨u, t⟩, rfl⟩ := h; obtain ⟨t, rfl⟩ := (reparam_bijective x).2 t; exact ⟨_, extend_on_tube ..⟩
  exact ⟨z, extend_off_tube G h x⟩

variable [T2Space Z] [CompactSpace S.X]

def supportRegion := tube G '' (univ ×ˢ supportInterval)

include H in
omit [T2Space Z] in
lemma isCompact_supportRegion : IsCompact (supportRegion G) :=
  (isCompact_univ.prod CylinderContraction.isCompact_supportInterval).image
    (isOpenEmbedding_tube G H).continuous

omit [T2Space Z] [CompactSpace S.X] in
lemma extend_off_support {x} (h : x ∉ supportRegion G) (t : ℝ) : extend G t x = x := by
  by_cases a : x ∈ range (tube G)
  · obtain ⟨⟨u, v⟩, rfl⟩ := a; rw [extend_on_tube, reparam_off t v ?_]; exact fun e => h (mem_image_of_mem (tube G) (show _ from ⟨mem_univ u, e⟩))
  exact extend_off_tube G a t

include H
lemma extend_local (x : ℝ) : D.LocalDiffeo D (extend G x) := by
  intro z; by_cases h : z ∈ range (tube G)
  · obtain ⟨w, rfl⟩ := h; apply SmoothStructure.LocalDiffeoAt.cancel_right (tube_local G H w)
    rw [show extend G x ∘ tube G = tube G ∘ Prod.map id (reparam x) from funext
        fun w => extend_on_tube ..]
    exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod S.atlas.id_local
        (reparam_local x)) (tube_local G H) _
  refine SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq (D.id_local z) ?_
  filter_upwards [(isCompact_supportRegion G H).isClosed.isOpen_compl.mem_nhds
      (fun ⟨v, w, e⟩ => h ⟨v, e⟩ : z ∈ (supportRegion G)ᶜ)] with w h
  exact (extend_off_support G h x).symm

def ambientDiffeo (x : ℝ) : D.Diffeo D :=
  IsLocalDiffeomorph.diffeomorphOfBijective (extend_local G H x) (extend_bijective G x)

-- Smooth time-dependent isotopy.

private def tubeFlow (v : ℝ × (S.X × Interval)) : ℝ × S.X × Interval :=
  (v.1, v.2.1, reparam v.1 v.2.2)

omit [T2Space Z] [CompactSpace S.X] H in
private lemma tubeFlow_local (S : OpenManifold n) :
    (realLine.prod (S.atlas.prod CylinderContraction.intervalAtlas)).LocalDiffeo
      (realLine.prod (S.atlas.prod CylinderContraction.intervalAtlas)) tubeFlow := by
  let A := SmoothStructure.swapLast S.atlas realLine CylinderContraction.intervalAtlas
  let E := SmoothStructure.prodComm realLine S.atlas
  let μ := SmoothStructure.prodAssoc realLine S.atlas CylinderContraction.intervalAtlas
  let δ := SmoothStructure.prodAssoc S.atlas realLine CylinderContraction.intervalAtlas
  let ξ :
      ((realLine.prod S.atlas).prod CylinderContraction.intervalAtlas).Diffeo
        ((S.atlas.prod realLine).prod CylinderContraction.intervalAtlas) :=
    Diffeomorph.prodCongr E (Diffeomorph.refl CylinderContraction.intervalAtlas.I _ ∞)
  let σ := (μ.symm.trans ξ).trans δ
  exact SmoothStructure.LocalDiffeo.comp σ.isLocalDiffeomorph (SmoothStructure.LocalDiffeo.comp
    (SmoothStructure.LocalDiffeo.prod S.atlas.id_local joint_reparam_local)
    σ.symm.isLocalDiffeomorph)

lemma ambientFlow_local :
    (realLine.prod D).LocalDiffeo (realLine.prod D) (fun v => (v.1,
          ambientDiffeo G H v.1 v.2)) := by
  rintro ⟨t, z⟩; by_cases h : z ∈ range (tube G)
  · obtain ⟨w, rfl⟩ := h
    apply SmoothStructure.LocalDiffeoAt.cancel_right (SmoothStructure.LocalDiffeo.prod
        realLine.id_local (tube_local G H) (t, w))
    rw [show _ ∘ Prod.map (id : ℝ → ℝ) (tube G) = Prod.map id (tube G) ∘ tubeFlow from funext ?_]
    · exact SmoothStructure.LocalDiffeo.comp (tubeFlow_local S)
        (SmoothStructure.LocalDiffeo.prod realLine.id_local (tube_local G H)) _
    intro v; exact Prod.ext rfl (extend_on_tube ..)
  refine SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq ((realLine.prod D).id_local _) ?_
  filter_upwards [continuous_snd.continuousAt (x := (t, z))
      ((isCompact_supportRegion G H).isClosed.isOpen_compl.mem_nhds
    (fun ⟨v, w, e⟩ => h ⟨v, e⟩ : z ∈ (supportRegion G)ᶜ))] with v h
  exact Prod.ext rfl (extend_off_support G h _).symm

def ambientFlow : (realLine.prod D).Diffeo (realLine.prod D) :=
  IsLocalDiffeomorph.diffeomorphOfBijective (ambientFlow_local G H) (by
    constructor
    · rintro ⟨x, t⟩ ⟨y, u⟩ h
      obtain rfl := (congrArg Prod.fst h : x = y)
      exact Prod.ext rfl ((ambientDiffeo G H x).injective (congrArg Prod.snd h))
    rintro ⟨x, t⟩; obtain ⟨t, h⟩ := (ambientDiffeo G H x).surjective t; exact ⟨(x, t), Prod.ext rfl h⟩)

lemma ambientFlow_symm (x y) : (ambientFlow G H).symm (x, y) = (x, (ambientDiffeo G H x).symm y) :=
  (ambientFlow G H).injective ((Diffeomorph.apply_symm_apply ..).trans
      (Prod.ext rfl (Diffeomorph.apply_symm_apply (ambientDiffeo G H x) y).symm))

lemma ambientDiffeo_one (x) : ambientDiffeo G H 1 x = x := by
  by_cases h : x ∈ range (tube G)
  · obtain ⟨⟨u, s⟩, rfl⟩ := h
    refine (extend_on_tube G 1 u s).trans (congrArg (tube G) (Prod.ext rfl (show reparam 1 s =
            s from Subtype.ext ?_)))
    change expand 1 s.val = _; unfold expand; rw [show cutoff 1 = 1 from Real.smoothTransition.one_of_one_le le_rfl]; ring
  exact extend_off_tube G h 1
include G H
def isotopy : IsotopyToId (OpenManifold.mk Z D) where
 family := ambientDiffeo G H
 end_id := ambientDiffeo_one G H
 smooth := ContMDiff.comp contMDiff_snd (ambientFlow G H).contMDiff
 smooth_symm := by
   rw [show (fun x : ℝ×Z => (ambientDiffeo G H x.1).symm x.2) = Prod.snd ∘
       (ambientFlow G H).symm from funext fun x => congrArg Prod.snd
       (ambientFlow_symm G H x.1 x.2).symm]
   exact ContMDiff.comp contMDiff_snd (ambientFlow G H).symm.contMDiff

private def contracted (x : ClosedBand) := west (CollarShift.rescale (ClosedBand.neg x))

omit G H [TopologicalSpace W] [TopologicalSpace Z] [T2Space Z] [CompactSpace S.X] in
lemma reparam_central (x : ClosedBand) : reparam 0 (central x) = contracted x := by
  have U := (central_range _).1 (mem_range_self x)
  apply Subtype.ext
  change expand 0 (central x).val = CollarShift.width * (-x.val)
  rw [expand, CylinderContraction.affine (show leftInner ≤ _ from le_trans
        (by norm_num [leftInner]) U.1) (U.2.trans (by norm_num [rightInner])), show cutoff 0 =
      0 from Real.smoothTransition.zero_of_nonpos (le_refl _)]
  dsimp only [central, CollarShift.width, affineContraction]; ring

theorem ambientDiffeo_zero (x : S.X) (t : ClosedBand) :
    ambientDiffeo G H 0 (G.i (x, t)) = G.tube (inl x, CollarShift.rescale (ClosedBand.neg t)) := by
  rw [← tube_central]; exact (extend_on_tube G 0 x (central t)).trans ((congrArg (fun v => tube G (x, v)) (reparam_central t)).trans (tube_west ..))

end

end OAI.Geometry.Manifold.Gluing.CylinderContraction
