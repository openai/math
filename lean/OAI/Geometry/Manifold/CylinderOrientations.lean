import OAI.Geometry.Manifold.Cutting.GlueOrientations
import OAI.Geometry.Manifold.ProductOrientations

/-!
Orienting a cylinder by its time direction first determines the signs on its two boundary faces.
-/

namespace OAI.Geometry.Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing TangentOrientation Cutting
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

open Module

abbrev Orientation.realLine : OpenManifold 1 := ⟨ℝ, Gluing.realLine⟩

def Orientation.realBasis : Basis (Fin 1) ℝ ℝ := Basis.singleton (Fin 1) ℝ

def Orientation.realOrientation : Orientation.Field realLine :=
  AtlasOrientation.ofLocal Orientation.realLine.atlas.dim
    (fun _ => Orientation.realBasis.orientation)
    (by
      intro x
      refine ⟨x, mem_extChartAt_source _, Eventually.of_forall fun y h => ?_⟩
      rw [AtlasOrientation.map_toChart_self]
      have e : toChart h = .refl ℝ ℝ := by
        apply DFunLike.ext
        intro v
        exact DFunLike.congr_fun ((toChart_eq_mfderiv h).trans mfderiv_id) v
      rw [e]
      exact map_id Orientation.realBasis.orientation)

def Orientation.bandOrientation : Orientation.Field openBand :=
  AtlasOrientation.ofLocal openBand.atlas.dim (fun _ => Orientation.realBasis.orientation)
    (by
      intro x
      refine ⟨x, mem_extChartAt_source _, Eventually.of_forall fun y h => ?_⟩
      rw [AtlasOrientation.map_toChart_self, Orientation.band_invariant]
      exact map_id Orientation.realBasis.orientation)

def Orientation.openIntervalOrientation : Orientation.Field openUnitInterval :=
  AtlasOrientation.ofLocal openUnitInterval.atlas.dim (fun _ => Orientation.realBasis.orientation)
    (by
      intro x
      refine ⟨x, mem_extChartAt_source _, Eventually.of_forall fun y h => ?_⟩
      rw [AtlasOrientation.map_toChart_self, Orientation.pos_invariant]
      exact map_id Orientation.realBasis.orientation)

variable {n : ℕ} {A : OpenManifold n}

lemma Orientation.RightFirst.mul_real {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (e : finrank ℝ E = n) (u : ModelOrientation E n) :
    Orientation.RightFirst.mul e (finrank_self ℝ) u Orientation.realBasis.orientation =
      -(Orientation.extend e u) := by
  induction u using Orientation.RightFirst.cases e with
  | neg u ih => rw [Orientation.RightFirst.neg_mul, ih, Orientation.extend_neg]
  | basis b =>
    rw [Orientation.extend_at_basis]
    change _ = -(Orientation.RightFirst.frame b (Orientation.realBasis.unitsSMul
          (fun _ => -1))).orientation
    have h :
        (Orientation.realBasis.unitsSMul (fun _ => -1)).orientation =
          -Orientation.realBasis.orientation := by
      rw [Basis.orientation_unitsSMul]
      simp
    rw [← Orientation.RightFirst.mul_frame _ _ e (finrank_self ℝ), h,
        Orientation.RightFirst.mul_neg]
    exact (neg_neg (Orientation.RightFirst.mul e (finrank_self ℝ) b.orientation
          Orientation.realBasis.orientation)).symm

def Orientation.copyOrientation (u : Orientation.Field A) (f : A.X → ModelOrientation A.atlas.E n)
    (h : ∀ x, u.field x = f x) : Orientation.Field A where
  finrank_eq := u.finrank_eq
  field := f
  locally_constant := by rw [← funext h]; exact u.locally_constant

lemma Orientation.copyOrientation_eq (u : Orientation.Field A) (f) (h) :
    Orientation.copyOrientation u f h = u :=
  AtlasOrientation.ext (funext h).symm

/-- Time-first orientation, increasing time coordinate positive. -/
def Orientation.withOpenInterval (u : Orientation.Field A) :
    Orientation.Field (A.prod openUnitInterval) :=
  Orientation.copyOrientation (Orientation.rightFirst u Orientation.openIntervalOrientation)
    (fun x => -(Orientation.extend A.atlas.dim (u.field x.1)))
    (fun x => Orientation.RightFirst.mul_real A.atlas.dim (u.field x.1))

lemma Orientation.withOpenInterval_eq (u : Orientation.Field A) :
    Orientation.withOpenInterval u = Orientation.rightFirst u openIntervalOrientation :=
  Orientation.copyOrientation_eq ..

lemma Orientation.withOpenInterval_neg (u : Orientation.Field A) :
    Orientation.withOpenInterval u.neg = (Orientation.withOpenInterval u).neg := by
  rw [Orientation.withOpenInterval_eq, Orientation.withOpenInterval_eq,
      Orientation.rightFirst_neg_left]

/-- Time-first orientation, increasing time coordinate positive. -/
def Orientation.withBand (u : Orientation.Field A) : Orientation.Field (A.prod openBand) :=
  Orientation.copyOrientation (Orientation.rightFirst u Orientation.bandOrientation)
    (fun x => -(Orientation.extend A.atlas.dim (u.field x.1)))
    (fun x => Orientation.RightFirst.mul_real A.atlas.dim (u.field x.1))

lemma Orientation.withBand_eq (u : Orientation.Field A) :
    Orientation.withBand u = Orientation.rightFirst u bandOrientation :=
  Orientation.copyOrientation_eq ..

/-- Time-first orientation, increasing time coordinate positive. -/
def Orientation.withReal (u : Orientation.Field A) :
    Orientation.Field (A.prod Orientation.realLine) :=
  Orientation.copyOrientation (Orientation.rightFirst u Orientation.realOrientation)
    (fun x => -(Orientation.extend A.atlas.dim (u.field x.1)))
    (fun x => Orientation.RightFirst.mul_real A.atlas.dim (u.field x.1))

lemma Orientation.withReal_eq (u : Orientation.Field A) :
    Orientation.withReal u = Orientation.rightFirst u realOrientation :=
  Orientation.copyOrientation_eq ..

lemma Orientation.positive_pos_val :
    Orientation.PreservesOrientation Orientation.openIntervalOrientation Orientation.realOrientation
      (fun x : OpenUnit => x.val) := by
  refine ⟨localDiffeo_val 0 1, fun x => ?_⟩
  have e : AtlasOrientation.derivativeEquiv (localDiffeo_val 0 1 x) = .refl ℝ ℝ :=
    DFunLike.ext _ _ fun y => DFunLike.congr_fun (Orientation.mfderiv_pos x) y
  rw [AtlasOrientation.PreservesAt, e]; exact map_id Orientation.realBasis.orientation

lemma Orientation.positive_band_val :
    Orientation.PreservesOrientation Orientation.bandOrientation Orientation.realOrientation
      (fun x : Band => x.val) := by
  refine ⟨localDiffeo_val (-1) 1, fun x => ?_⟩
  have e : AtlasOrientation.derivativeEquiv (localDiffeo_val (-1) 1 x) = .refl ℝ ℝ :=
    DFunLike.ext _ _ fun y => DFunLike.congr_fun (Orientation.mfderiv_band x) y
  rw [AtlasOrientation.PreservesAt, e]; exact map_id Orientation.realBasis.orientation

lemma Orientation.localDiffeoAtReal_of_deriv {f : ℝ → ℝ} {x}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (h : deriv f x ≠ 0) :
    Gluing.realLine.LocalDiffeoAt Gluing.realLine f x := by
  refine SmoothStructure.localDiffeoAt_of_mfderiv (hf.mono fun _ hy => hy.contMDiffAt) ?_
  let e := Units.mk0 (deriv f x) h
  refine ⟨e • ContinuousLinearEquiv.refl ℝ ℝ, ?_⟩
  change _ = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x
  rw [mfderiv_eq_fderiv]
  ext
  change deriv f x * 1 = deriv f x
  rw [mul_one]

lemma Orientation.emitsReal_iff {f : ℝ → ℝ} {x}
    (r : Gluing.realLine.LocalDiffeoAt Gluing.realLine f x) :
    Orientation.realOrientation.PreservesAt Orientation.realOrientation r ↔ 0 < deriv f x := by
  let L : ℝ ≃L[ℝ] ℝ := AtlasOrientation.derivativeEquiv r
  change map L 1 Orientation.realBasis.orientation = Orientation.realBasis.orientation ↔ _
  have g : L.toLinearEquiv.toLinearMap = deriv f x • LinearMap.id := by
    ext
    exact (DFunLike.congr_fun mfderiv_eq_fderiv (1 : ℝ)).trans
      (show deriv f x = deriv f x * 1 by simp)
  rw [Orientation.RightFirst.shift_basis, Basis.orientation_comp_linearEquiv_eq_iff_det_pos,
      g, LinearMap.det_smul]
  simp

lemma Orientation.positiveAt_real {f : ℝ → ℝ} {x}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (h : 0 < deriv f x) :
    Orientation.PreservesOrientationAt Orientation.realOrientation Orientation.realOrientation f
      x :=
  ⟨Orientation.localDiffeoAtReal_of_deriv hf h.ne', (Orientation.emitsReal_iff _).mpr h⟩

lemma Orientation.positive_real {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (h : ∀ x, 0 < deriv f x) :
    Orientation.PreservesOrientation Orientation.realOrientation Orientation.realOrientation f :=
  Orientation.positive_of fun x =>
    Orientation.positiveAt_real (Eventually.of_forall fun _ => hf.contDiffAt) (h x)

lemma Orientation.negativeAt_real {f : ℝ → ℝ} {x}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (h : deriv f x < 0) :
    Orientation.PreservesOrientationAt Orientation.realOrientation Orientation.realOrientation.neg f
      x := by
  have r := Orientation.localDiffeoAtReal_of_deriv hf h.ne
  refine ⟨r, ?_⟩
  have k :
      map (AtlasOrientation.derivativeEquiv r) 1 Orientation.realBasis.orientation ≠
        Orientation.realBasis.orientation :=
    mt (Orientation.emitsReal_iff r).mp h.not_gt
  exact (Basis.orientation_ne_iff_eq_neg Orientation.realBasis _).mp k

lemma Orientation.negative_real {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (h : ∀ x, deriv f x < 0) :
    Orientation.PreservesOrientation Orientation.realOrientation Orientation.realOrientation.neg
      f :=
  Orientation.positive_of fun x =>
    Orientation.negativeAt_real (Eventually.of_forall fun _ => hf.contDiffAt) (h x)

lemma Orientation.positive_innerCollar (M : RegionOver A)
    (w : Orientation.Field M.manifold.inner.domain) :
    Orientation.PreservesOrientation (Orientation.withOpenInterval (Orientation.boundary M w)).neg w
      M.manifold.innerCollar := by
  refine ⟨M.manifold.innerCollar_local, ?_⟩
  rw [AtlasOrientation.preserves_iff_eq_pullback]
  apply AtlasOrientation.ext; funext ⟨x, t⟩
  exact (neg_neg (Orientation.extend A.atlas.dim ((Orientation.boundary M w).field x))).trans
    (Orientation.boundary_eq M w x t)

lemma Orientation.positive_run {X : OpenManifold (n+1)} {L R : RegionOver A}
    (s : ClosedCut L R X)
    {w : Orientation.Field X} {l : Orientation.Field L.manifold.inner.domain}
    (hl : Orientation.PreservesOrientation l w (s.gluing.i ∘ L.manifold.inner.f)) :
    Orientation.PreservesOrientation (Orientation.withBand (Orientation.boundary L l)) w
      s.gluing.tube := by
  refine ⟨s.smooth.tube_local, ?_⟩
  have he : l = Orientation.fromLeft s w := hl.eq_pullOrientation
  rw [he, AtlasOrientation.preserves_iff_eq_pullback]
  apply AtlasOrientation.ext; funext ⟨x, t⟩
  let v : OpenUnit := ⟨1/2, by constructor <;> norm_num⟩
  exact (Orientation.left_basis s w x v).trans (Orientation.vertical_band A
      (Orientation.onTube s w) x _ t)

namespace Collars.OrientedCut
variable {L R : OrientedBody A} {M : OrientedManifold (n+1)} (s : OrientedCut M L R)

include s
lemma rims :
    Orientation.boundary R.toRegionOver R.orientation =
      (Orientation.boundary L.toRegionOver L.orientation).neg := by
  let c : ClosedCut L.toRegionOver R.toRegionOver M.toOpenManifold :=
    ⟨s.toCollarGluing, s.smoothCut⟩
  have hl := s.left.preservesOrientation
  rw [s.viaLeft] at hl
  have hr := s.right.preservesOrientation
  rw [s.viaRight] at hr
  change Orientation.PreservesOrientation L.orientation _ _ at hl
  change Orientation.PreservesOrientation R.orientation _ _ at hr
  rw [hr.eq_pullOrientation, hl.eq_pullOrientation]
  exact Orientation.opposite c M.orientation

lemma pos_run :
    Orientation.PreservesOrientation (Orientation.withBand
        (Orientation.boundary L.toRegionOver L.orientation)) M.orientation s.tube :=
  Orientation.positive_run (L := L.toRegionOver) (R := R.toRegionOver) ⟨s.toCollarGluing,
      s.smoothCut⟩
    (by rw [← show _ = s.i ∘ _ from s.viaLeft]; exact s.left.preservesOrientation)

end Collars.OrientedCut

lemma Orientation.positiveAt_boundary {A' : OpenManifold n} (M : RegionOver A) (N : RegionOver A')
    {u : Orientation.Field M.manifold.inner.domain} {v : Orientation.Field N.manifold.inner.domain}
    {f : A.X → A'.X} {g : M.manifold.inner.domain.X → N.manifold.inner.domain.X}
    {x : A.X} {t : OpenUnit} (rf : A.atlas.LocalDiffeoAt A'.atlas f x)
    (hg : Orientation.PreservesOrientationAt u v g (M.manifold.innerCollar (x, t)))
    (h : g ∘ M.manifold.innerCollar =ᶠ[𝓝 (x, t)] N.manifold.innerCollar ∘ Prod.map f id) :
    Orientation.PreservesOrientationAt (Orientation.boundary M u) (Orientation.boundary N v) f
      x := by
  have a := (((Orientation.positive_innerCollar M u).pointwise _).comp hg).germ h
  have b :=
    ((Orientation.positive_innerCollar N v).pointwise _).of_comp_left_regular
      (A := A.prod openUnitInterval)
    (B := A'.prod openUnitInterval) (x := (x, t)) (f := Prod.map f id)
    (rf.prod (unitIntervalAtlas.id_local t)) a
  have b' := b.neg
  rw [AtlasOrientation.neg_neg, AtlasOrientation.neg_neg, Orientation.withOpenInterval_eq,
      Orientation.withOpenInterval_eq] at b'
  exact b'.of_prod_left ((Orientation.PreservesOrientation.identity
        Orientation.openIntervalOrientation).pointwise t) rf

end

end OAI.Geometry.Manifold

namespace OAI.Geometry.Manifold.Orientation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing TangentOrientation Cutting
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

variable {m n k : ℕ} {A A' : OpenManifold m} {B B' : OpenManifold n} {C : OpenManifold k}

/-- Read `withSign p w` as "w with sign positive if p, negative otherwise". -/
def withSign (p : Prop) [Decidable p] (w : Orientation.Field A) : Orientation.Field A :=
  if p then w else w.neg

variable (p q : Prop) [Decidable p] [Decidable q]

lemma withSign_yes (hp : p) (w : Orientation.Field A) : withSign p w = w := ite_eq_left hp

lemma withSign_no (hp : ¬p) (w : Orientation.Field A) : withSign p w = w.neg := ite_eq_right hp

lemma withSign_neg (w : Orientation.Field A) : withSign p w.neg = (withSign p w).neg := by
  unfold withSign; split_ifs <;> rfl

lemma withSign_withSign (w : Orientation.Field A) :
    withSign p (withSign q w) = withSign (p ↔ q) w := by
  unfold withSign
  split_ifs <;> try rfl
  all_goals first | exact AtlasOrientation.neg_neg w | exfalso; tauto

lemma withSign_withSign_self (w : Orientation.Field A) : withSign p (withSign p w) = w := by
  rw [withSign_withSign, withSign_yes _ Iff.rfl]

lemma castOrientation_withSign (e : m = n) (w : Orientation.Field A) :
    castOrientation e (withSign p w) = withSign p (castOrientation e w) := by
  subst n; rfl

lemma withSign_congr (h : p ↔ q) (w : Orientation.Field A) : withSign p w = withSign q w := by
  unfold withSign
  split_ifs <;> first | rfl | tauto

variable {u : Orientation.Field A} {u' : Orientation.Field A'} {v : Orientation.Field B}
  {v' : Orientation.Field B'}
  {f : A.X → A'.X} {g : B.X → B'.X} {x : A.X} {y : B.X}

lemma PreservesOrientationAt.signed (hf : PreservesOrientationAt u u' f x) :
    PreservesOrientationAt (withSign p u) (withSign p u') f x := by
  unfold withSign; split_ifs
  · exact hf
  exact hf.neg

lemma PreservesOrientation.signed (hf : PreservesOrientation u u' f) :
    PreservesOrientation (withSign p u) (withSign p u') f :=
  positive_of fun z => (hf.pointwise z).signed p

lemma PreservesOrientation.withSignL (hf : PreservesOrientation u (withSign p u') f) :
    PreservesOrientation (withSign p u) u' f := by
  simpa only [withSign_withSign_self] using hf.signed p

lemma rightFirst_withSign_left (u : Orientation.Field A) (v : Orientation.Field B) :
    rightFirst (withSign p u) v = withSign p (rightFirst u v) := by
  unfold withSign; split_ifs
  · rfl
  exact rightFirst_neg_left ..

lemma rightFirst_withSign_right (u : Orientation.Field A) (v : Orientation.Field B) :
    rightFirst u (withSign p v) = withSign p (rightFirst u v) := by
  unfold withSign; split_ifs
  · rfl
  exact rightFirst_neg_right ..

/-- Product orientation in listed order. -/
def leftFirst (u : Orientation.Field A) (v : Orientation.Field B) : Orientation.Field (A.prod B) :=
  withSign (Even (m*n)) (rightFirst u v)

lemma leftFirst_neg_left (u : Orientation.Field A) (v : Orientation.Field B) :
    leftFirst u.neg v = (leftFirst u v).neg := by
  unfold leftFirst; rw [rightFirst_neg_left, withSign_neg]

lemma leftFirst_neg_right (u : Orientation.Field A) (v : Orientation.Field B) :
    leftFirst u v.neg = (leftFirst u v).neg := by
  unfold leftFirst; rw [rightFirst_neg_right, withSign_neg]

lemma PreservesOrientationAt.leftProd (hf : PreservesOrientationAt u u' f x)
    (hg : PreservesOrientationAt v v' g y) :
    PreservesOrientationAt (leftFirst u v) (leftFirst u' v') (Prod.map f g) (x, y) :=
  (hf.prod hg).signed _

lemma PreservesOrientation.leftProd (hf : PreservesOrientation u u' f)
    (hg : PreservesOrientation v v' g) :
    PreservesOrientation (leftFirst u v) (leftFirst u' v') (Prod.map f g) :=
  (hf.prod hg).signed _

lemma positive_swap_head_tail (u : Orientation.Field A) (v : Orientation.Field B) :
    PreservesOrientation (leftFirst u v)
      (castOrientation (Nat.add_comm n m) (rightFirst v u)) Prod.swap :=
  PreservesOrientation.withSignL _ (positive_swap ..)

lemma positive_swap_tail_head (u : Orientation.Field A) (v : Orientation.Field B) :
    PreservesOrientation (rightFirst u v)
      (castOrientation (Nat.add_comm n m) (leftFirst v u)) Prod.swap := by
  unfold leftFirst; rw [castOrientation_withSign, Nat.mul_comm n]
  exact positive_swap ..

lemma positive_swap_head (u : Orientation.Field A) (v : Orientation.Field B) :
    PreservesOrientation (leftFirst u v)
      (withSign (Even (m*n)) (castOrientation (Nat.add_comm n m) (leftFirst v u))) Prod.swap :=
  (positive_swap_tail_head ..).signed _

lemma positive_assoc_head (u : Orientation.Field A) (v : Orientation.Field B)
    (w : Orientation.Field C) :
    PreservesOrientation (leftFirst (leftFirst u v) w)
      (castOrientation (Nat.add_assoc m n k).symm (leftFirst u (leftFirst v w)))
      (Equiv.prodAssoc A.X B.X C.X) := by
  have h : ((Even ((m+n)*k) ↔ Even (m*n)) ↔
      (Even (m*(n+k)) ↔ Even (n*k))) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.even_add, Nat.even_add]; tauto
  unfold leftFirst
  rw [rightFirst_withSign_left, withSign_withSign, rightFirst_withSign_right, withSign_withSign,
    castOrientation_withSign, withSign_congr _ _ h]
  exact (positive_assoc ..).signed _

lemma positive_assoc_mixed (u : Orientation.Field A) (v : Orientation.Field B)
    (w : Orientation.Field C) :
    PreservesOrientation (rightFirst (leftFirst u v) w)
      (withSign (Even (m*k)) (castOrientation (Nat.add_assoc m n k).symm
        (leftFirst u (rightFirst v w))))
      (Equiv.prodAssoc A.X B.X C.X) := by
  have h : (Even (m*n) ↔ (Even (m*k) ↔ Even (m*(n+k)))) := by
    rw [Nat.mul_add, Nat.even_add]; tauto
  unfold leftFirst
  rw [rightFirst_withSign_left, castOrientation_withSign, withSign_withSign, withSign_congr _ _ h]
  exact (positive_assoc ..).signed _

namespace LeftFirst
open Module

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (b : Basis (Fin m) ℝ E) (c : Basis (Fin n) ℝ F)

def frame : Basis (Fin (m+n)) ℝ (E × F) :=
  (b.prod c).reindex finSumFinEquiv

lemma frame_left (i : Fin m) :
    frame b c (finSumFinEquiv (.inl i)) = (b i, 0) := by
  simp [frame]

lemma frame_right (j : Fin n) :
    frame b c (finSumFinEquiv (.inr j)) = (0, c j) := by
  simp [frame]

lemma frame_tail :
    (frame b c).map (LinearEquiv.prodComm ..) =
      (RightFirst.frame c b).reindex (finCongr (Nat.add_comm n m)) := by
  apply DFunLike.ext; intro i
  obtain ⟨i, rfl⟩ := (finCongr (Nat.add_comm n m)).surjective i
  rw [Basis.reindex_apply, Basis.map_apply, Equiv.symm_apply_apply]
  obtain ⟨i, rfl⟩ := RightFirst.index.surjective i
  unfold RightFirst.index
  simp only [Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
  cases i with
  | inl j =>
    rw [Equiv.sumComm_apply, Sum.swap_inl, frame_right]
    exact (RightFirst.frame_left ..).symm
  | inr j =>
    rw [Equiv.sumComm_apply, Sum.swap_inr, frame_left]
    exact (RightFirst.frame_right ..).symm

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma frame_tail_sign :
    (frame b c).orientation =
      if Even (m*n) then (RightFirst.frame b c).orientation else -(RightFirst.frame b
          c).orientation := by
  apply (map (.prodComm ℝ E F) _).injective
  have swap := RightFirst.frame_swap_orientation b c
  dsimp only at swap
  split_ifs with h
  · rw [RightFirst.shift_basis, RightFirst.shift_basis]
    rw [← frame_tail, ite_eq_left h] at swap
    exact swap.symm
  rw [TangentOrientation.map_neg, RightFirst.shift_basis, RightFirst.shift_basis]
  rw [← frame_tail, ite_eq_right h] at swap
  exact (neg_eq_iff_eq_neg (a := ((frame b c).map (LinearEquiv.prodComm ℝ E F)).orientation)).mp
    swap.symm

end LeftFirst

lemma leftFirst_basis {b : Module.Basis (Fin m) ℝ A.atlas.E}
    {c : Module.Basis (Fin n) ℝ B.atlas.E}
    (hu : u.field x = b.orientation) (hv : v.field y = c.orientation) :
    (leftFirst u v).field (x, y) = (LeftFirst.frame b c).orientation := by
  unfold leftFirst withSign
  rw [LeftFirst.frame_tail_sign]
  split_ifs
  · rw [rightFirst_val, hu, hv, RightFirst.mul_frame]
  change -((rightFirst u v).field _) = _
  rw [rightFirst_val, hu, hv, RightFirst.mul_frame]

lemma PreservesOrientationAt.everywhere (hf : PreservesOrientationAt u u' f x)
    (r : A.atlas.LocalDiffeo A'.atlas f)
    (h : PreconnectedSpace A.X) : PreservesOrientation u u' f :=
  letI := h
  ⟨r, AtlasOrientation.PreservesAt.preserves hf.preserves⟩

lemma positive_either (u : Orientation.Field A) (u' : Orientation.Field A')
    (r : A.atlas.LocalDiffeo A'.atlas f) (h : PreconnectedSpace A.X) :
    PreservesOrientation u u' f ∨ PreservesOrientation u u'.neg f := by
  let := h
  obtain k|k := AtlasOrientation.preserves_or_reverses r u u'
  · exact .inl ⟨r, k⟩
  exact .inr ⟨r, k⟩

end

/-! ## Descent of orientations -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing TangentOrientation Cutting
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

variable {n : ℕ} {A B M : OpenManifold n}
  {u : Orientation.Field A} {v : Orientation.Field B}
  {f : A.X → M.X} {g : B.X → M.X}

/-- Agreement test at an overlap f x = g y. Can also be checked by symmetry and a positive
transition in either direction. -/
def OrientationsAgree (u : Orientation.Field A) (v : Orientation.Field B)
    (rf : A.atlas.LocalDiffeo M.atlas f)
    (rg : B.atlas.LocalDiffeo M.atlas g) (x : A.X) (y : B.X) : Prop :=
  map (AtlasOrientation.derivativeEquiv (rf x)) n (u.field x) =
    map (AtlasOrientation.derivativeEquiv (rg y)) n (v.field y)

variable {rf : A.atlas.LocalDiffeo M.atlas f} {rg : B.atlas.LocalDiffeo M.atlas g}
  {x : A.X} {y : B.X}

lemma PreservesOrientationAt.orientationsAgree {t : A.X → B.X}
    (ht : PreservesOrientationAt u v t x) (hy : t x = y) (h : g ∘ t =ᶠ[𝓝 x] f) :
    OrientationsAgree u v rf rg x y := by
  subst y
  have d := ht.regular.comp (rg (t x))
  have e : AtlasOrientation.derivativeEquiv d = AtlasOrientation.derivativeEquiv (rf x) := by
    apply DFunLike.ext; intro z
    exact DFunLike.congr_fun (h.mfderiv_eq (I := A.atlas.I) (I' := M.atlas.I)) z
  rw [OrientationsAgree, ← e, AtlasOrientation.derivativeEquiv_comp ht.regular (rg (t x)),
      ← map_trans, ht.preserves]

open TangentOrientation.AtlasOrientation in
private lemma push_stays (u : Orientation.Field A) (rf : A.atlas.LocalDiffeo M.atlas f)
    (point : M.X → ModelOrientation M.atlas.E n)
    (val : ∀ x, point (f x) = map (AtlasOrientation.derivativeEquiv (rf x)) n (u.field x)) (x) :
    ∀ᶠ y in 𝓝 (f x), ∀ h : y ∈ chartDomain M.atlas.I (f x),
      map (toChart h) n (point y) = point (f x) := by
  have d := eventually_map_eq A.atlas.dim x (derivativeInCharts A.atlas.I M.atlas.I f x)
    (derivativeEquiv (rf x))
    ((derivativeInCharts_eq (mem_extChartAt_source x) (mem_extChartAt_source (f x)) (rf x)).trans
      (congrArg ContinuousLinearEquiv.toContinuousLinearMap (equivInCharts_self (rf x)).symm))
    ((rf x).contMDiffAt.mfderiv_const (m := 0) (by decide)).continuousAt

  rw [← rf.isOpenMap.map_nhds_eq (rf x).contMDiffAt.continuousAt, eventually_map]
  filter_upwards [d, u.eventually_eq_in_chart x, extChartAt_source_mem_nhds (I := A.atlas.I) x]
    with z hz k i h
  rw [val, val, hz _ (derivativeInCharts_eq i h (rf z)).symm, equivInCharts, ← map_trans,
      ← map_trans,
    ← k i, map_symm, Equiv.symm_apply_apply]

lemma orientation_descends {ι : Type*} {A : ι → OpenManifold n} {f : (i : ι) → (A i).X → M.X}
    (u : (i : ι) → Orientation.Field (A i))
    (r : ∀ i, (A i).atlas.LocalDiffeo M.atlas (f i))
    (cover : ∀ z, ∃ i x, f i x = z)
    (agree : ∀ i j x y, f i x = f j y → OrientationsAgree (u i) (u j) (r i) (r j) x y) :
    ∃ w, ∀ i, PreservesOrientation (u i) w (f i) := by
  choose idx back eq using fun z => cover z
  let face z :=
    map (AtlasOrientation.derivativeEquiv (r (idx z) (back z))) n ((u (idx z)).field (back z))
  have val (i) (x) :
      face (f i x) = map (AtlasOrientation.derivativeEquiv (r i x)) n ((u i).field x) :=
    agree _ _ _ _ (eq _)
  refine ⟨AtlasOrientation.ofLocal M.atlas.dim face ?_, fun i => ⟨r i, fun x => (val i x).symm⟩⟩
  intro z
  obtain ⟨i, x, rfl⟩ := cover z
  refine ⟨_, mem_extChartAt_source _, ?_⟩
  simpa only [AtlasOrientation.map_toChart_self] using push_stays (u i) (r i) face (val i) x

lemma orientation_descends_single (u : Orientation.Field A) (rf : A.atlas.LocalDiffeo M.atlas f)
    (sf : Surjective f)
    (agree : ∀ x y, f x = f y → OrientationsAgree u u rf rf x y) :
    ∃ w, PreservesOrientation u w f := by
  obtain ⟨w, h⟩ := orientation_descends (fun _ : Unit => u) (fun _ => rf)
    (fun z => ⟨(), sf z⟩) (fun _ _ => agree)
  exact ⟨w, h ()⟩

end

end OAI.Geometry.Manifold.Orientation
