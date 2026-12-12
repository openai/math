import OAI.Geometry.Skein.CollaredTangles

/-!
Smooth interpolation of affine placements moves labeled points along prescribed lines.
-/

namespace OAI.Geometry.Skein.CouponArray.Diagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
open scoped Classical
open TangleCategory

open SpatialAlgebra PhasedTangle Cylinder Skein

variable {k : ℕ} {P : OpenManifold k} {s : Set P.X} {p : P.X}

abbrev UnitSeg := ↥(Set.Icc (0 : ℝ) 1)

namespace AffineInterpolation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def val (x y : E) (t : UnitSeg) := (1-t.val) • x + t.val • y

lemma zero (x y : E) : val x y 0 = x := by simp [val]

lemma one (x y : E) : val x y 1 = y := by simp [val]

lemma fixed (x : E) (t : UnitSeg) : val x x t = x := by
  rw [val, ← add_smul, sub_add_cancel, one_smul]

lemma mono {x y x' y' : ℝ} (l : x ≤ x') (r : y ≤ y') (t : UnitSeg) :
    val x y t ≤ val x' y' t :=
  add_le_add (mul_le_mul_of_nonneg_left l (sub_nonneg.mpr t.prop.2))
    (mul_le_mul_of_nonneg_left r t.prop.1)

lemma min_le (x y : ℝ) (t : UnitSeg) : min x y ≤ val x y t :=
  (fixed _ t).symm.trans_le (mono (min_le_left ..) (min_le_right ..) _)

lemma norm (x y : E) (t : UnitSeg) : ‖val x y t‖ ≤ val ‖x‖ ‖y‖ t := by
  rw [val]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.prop.2),
    Real.norm_of_nonneg t.prop.1]
  exact le_rfl

lemma add (x y x' y' : E) (t : UnitSeg) :
    val (x+x') (y+y') t = val x y t + val x' y' t := by
  unfold val; rw [smul_add, smul_add, add_add_add_comm]

variable (a b : LittleDisk E)

def interpolatedDisk (t : UnitSeg) : LittleDisk E where
  c := val a.c b.c t
  r := val a.r b.r t
  pos := (lt_min a.pos b.pos).trans_le (min_le ..)
  bound := (add_le_add (norm _ _ _) le_rfl).trans
    ((add ..).symm.trans_le ((mono a.bound b.bound t).trans_eq (fixed ..)))

lemma interpolatedDisk_zero : interpolatedDisk a b 0 = a := LittleDisk.ext (Homothety.ext (zero ..) (zero ..))

lemma interpolatedDisk_one : interpolatedDisk a b 1 = b := LittleDisk.ext (Homothety.ext (one ..) (one ..))

lemma smoothWithinAt [FiniteDimensional ℝ E] {n} {e : Module.finrank ℝ E = n}
    {x y : P.X → E} {t : P.X → UnitSeg}
    (hx : SmoothGermWithin P (.self E e) x s p)
    (hy : SmoothGermWithin P (.self E e) y s p)
    (ht : SmoothGermWithin P R (fun q => (t q).val) s p) :
    SmoothGermWithin P (.self E e) (fun q => val (E := E) (x q) (y q) (t q)) s p :=
  (((smoothAt_const _).smoothGermWithin.sub ht).smul hx).add (ht.smul hy)

lemma isSmoothFamily [FiniteDimensional ℝ E] {a b : P.X → LittleDisk E} {t : P.X → UnitSeg}
    (ha : Homothety.SmoothFamilyAt P (fun q => (a q).toHomothety) s p)
    (hb : Homothety.SmoothFamilyAt P (fun q => (b q).toHomothety) s p)
    (ht : SmoothGermWithin P R (fun q => (t q).val) s p) :
    Homothety.SmoothFamilyAt P (fun q => (interpolatedDisk (a q) (b q) (t q)).toHomothety) s p :=
  ⟨smoothWithinAt ha.c hb.c ht, smoothWithinAt ha.r hb.r ht⟩

private lemma pos (x : ℝ) : 0 < x*x + (1-x)*(1-x) := by
  nlinarith [sq_nonneg (2*x - 1)]

def smoothParameter (x : ℝ) : UnitSeg :=
  ⟨x*x * (x*x + (1-x)*(1-x))⁻¹,
   mul_nonneg (mul_self_nonneg x) (inv_nonneg.mpr (pos x).le),
   (by rw [← div_eq_mul_inv,div_le_one (pos x)]; exact le_add_of_nonneg_right (mul_self_nonneg _))⟩

lemma smoothParameter_zero : smoothParameter 0 = 0 := Subtype.ext (by simp [smoothParameter])

lemma smoothParameter_one : smoothParameter 1 = 1 := Subtype.ext (by simp [smoothParameter])

lemma smoothAt_smoothParameter (x : ℝ) : SmoothAt R R (fun x => (smoothParameter x).val) x := by
  have i : SmoothAt R R id x := smoothAt_id
  have j : SmoothAt R R (fun x : ℝ => 1-x) x := (smoothAt_const _).sub i
  exact (i.mul i).mul (((i.mul i).add (j.mul j)).inv (pos x).ne')

lemma smoothParameterIsSmoothFamily [FiniteDimensional ℝ E] {t : P.X → ℝ}
    (hp : p ∈ s) (ht : SmoothGermWithin P R t s p) :
    Homothety.SmoothFamilyAt P (fun q => (interpolatedDisk a b (smoothParameter (t q))).toHomothety) s p :=
  isSmoothFamily (a := fun _ => a) (b := fun _ => b) (t := smoothParameter ∘ t)
    (Homothety.smoothFamilyAt_const _) (Homothety.smoothFamilyAt_const _)
      ((smoothAt_smoothParameter _).compOn ht hp)

end AffineInterpolation

private lemma descend_map {k l : ℕ} {A : OpenManifold k} {B : OpenManifold l}
    {e : A.X → B.X} (he : Injective e) (he' : ∀ x, LocalDiffeoAt A B e x)
    {f : P.X → A.X} (hp : p ∈ s) (h : SmoothGermWithin P B (e ∘ f) s p) :
    SmoothGermWithin P A f s p :=
  let g := he' (f p)
  (g.localDiffeoAt_inv.smoothAt.compOn (f := e ∘ f) h hp).congr
    (((h.continuous hp).tendsto.eventually g.right).mono fun _ h => he h)

private lemma descend_isLocalDiffeomorph {k l : ℕ} {A : OpenManifold k} {B : OpenManifold l}
    {e : A.X → B.X} (he : Injective e) (he' : ∀ x, LocalDiffeoAt A B e x)
    {f : A.X → A.X} (x : A.X) (h : LocalDiffeoAt A B (e ∘ f) x) :
    LocalDiffeoAt A A f x :=
  let g := he' (f x)
  (g.localDiffeoAt_inv.comp (f := e ∘ f) h).congr
    ((h.continuous.tendsto.eventually g.right).mono fun _ h => he h)

open Manifold.Cutting in
private lemma rise_pos {n} {A : OpenManifold n} (u : Orientation.Field A) (f : ℝ → A.X → A.X)
    (h : ∀ z : ℝ × A.X, SmoothAt (R.prod A) A (uncurry f) z)
    (r : ∀ t x, LocalDiffeoAt A A (f t) x)
    (e : f 0 = id) :
    Manifold.Orientation.PreservesOrientation u u (f 1) := by
  have k : IsPreconnected (univ : Set R.X) :=
    (isPreconnected_univ : IsPreconnected (univ : Set ℝ))
  exact Manifold.Orientation.PreservesOrientation.along (P := R) f k (fun _ _ _ => (h _).atPoint)
    (fun _ _ => r _) (p := (0 : ℝ)) trivial trivial (e.symm ▸ Manifold.Orientation.PreservesOrientation.identity _)

namespace DiskPlace

variable (d : LittleDisk Diagram.Plane)

def f (z : surface.X) : surface.X :=
  ⟨d.f (diskVal z),
    (in_disk _).mpr (d.fits_openBall ((d.openBall_f _).mpr ((in_disk _).mp z.prop)))⟩

lemma inj : Injective (f d) :=
  fun _ _ h => Subtype.ext (d.inj (congrArg diskVal h))

lemma isLocalDiffeomorph (x) : LocalDiffeoAt surface surface (f d) x :=
  descend_isLocalDiffeomorph Subtype.val_injective isLocalDiffeomorph_diskVal _
    ((isLocalDiffeomorph_Y d.toHomothety _).comp (isLocalDiffeomorph_diskVal x))

lemma smoothWithinAt {d : P.X → LittleDisk Diagram.Plane} {z : P.X → surface.X}
    (hp : p ∈ s)
    (m : Homothety.SmoothFamilyAt P (fun q => (d q).toHomothety) s p)
    (hz : SmoothGermWithin P surface z s p) :
    SmoothGermWithin P surface (fun q => f (d q) (z q)) s p :=
  descend_map Subtype.val_injective isLocalDiffeomorph_diskVal hp
    (m.f ((isLocalDiffeomorph_diskVal _).smoothAt.compOn hz hp))

open AffineInterpolation

lemma pos :
    Manifold.Orientation.PreservesOrientation Manifold.Collars.planeDisk.orientation
      Manifold.Collars.planeDisk.orientation (f d) := by
  let g t := interpolatedDisk 1 d (smoothParameter t)
  rw [show d = g 1 by simp only [g, smoothParameter_one, interpolatedDisk_one]]
  refine rise_pos _ (fun t => f (g t)) (fun z =>
    SmoothGermWithin.smoothAt (s := univ) (DiskPlace.smoothWithinAt (P := R.prod surface) (s := univ) (p := z) (d := g ∘ Prod.fst) trivial
      (smoothParameterIsSmoothFamily 1 d (P := R.prod surface) (t := Prod.fst) (p := z) (s := univ) trivial smoothAt_fst.smoothGermWithin)
      smoothAt_snd.smoothGermWithin) univ_mem) (fun _ => isLocalDiffeomorph _) ?_
  change f (interpolatedDisk 1 d (smoothParameter 0)) = id
  rw [smoothParameter_zero, interpolatedDisk_zero]
  exact funext fun _ => Subtype.ext (LittleDisk.one_f (E := Diagram.Plane) _)

def place : Manifold.Collars.OrientedEmbedding Manifold.Collars.planeDisk Manifold.Collars.planeDisk :=
  ⟨f d, DiskPlace.pos d, inj d⟩

end DiskPlace

namespace BoxPlacement

variable (a b : Diagram.BoxPlacement)

lemma core_f (x : BoxCoordinates) : a.productScale.f x ∈ a.core ↔ x ∈ boxInterior := by
  rw [mem_core, ProductScale.inv_cancel]

private lemma exists_f (z : OpenCylinder.X) :
    ∃ y, openCylinderVal y = a.productScale.f (openCylinderVal z) :=
  openCylinder_range.symm.subset (a.core_boxInterior ((a.core_f _).mpr (openCylinder_in z)))

def f (z : OpenCylinder.X) : OpenCylinder.X := (a.exists_f z).choose

lemma openCylinder_f (z : OpenCylinder.X) :
    openCylinderVal (a.f z) = a.productScale.f (openCylinderVal z) := (a.exists_f z).choose_spec

lemma inj : Injective a.f :=
  fun x y e => openCylinder_inj ((LeftInverse.injective a.productScale.inv_cancel)
    ((a.openCylinder_f x).symm.trans ((congrArg openCylinderVal e).trans (a.openCylinder_f y))))

lemma image (z : OpenCylinder.X) :
    z ∈ range a.f ↔ openCylinderVal z ∈ a.core := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [openCylinder_f, core_f]
    exact openCylinder_in x
  · intro h
    obtain ⟨x, e⟩ := openCylinder_range.symm.subset ((a.mem_core _).mp h)
    exact ⟨x, openCylinder_inj (by rw [openCylinder_f, e, ProductScale.f_inv])⟩

lemma isLocalDiffeomorph (x) : LocalDiffeoAt OpenCylinder OpenCylinder a.f x :=
  descend_isLocalDiffeomorph openCylinder_inj openCylinder_isLocalDiffeomorph x
    (by rw [show openCylinderVal ∘ a.f = _ from
          (show openCylinderVal ∘ a.f = a.productScale.f ∘ openCylinderVal from funext a.openCylinder_f)]
        exact (a.productScale.isLocalDiffeomorph _).comp (openCylinder_isLocalDiffeomorph x))

lemma one_f : (1 : Diagram.BoxPlacement).f = id :=
  funext fun _ => openCylinder_inj ((openCylinder_f ..).trans (ProductScale.one_f _))

lemma mul_f : (a*b).f = a.f ∘ b.f :=
  funext fun _ => openCylinder_inj
    (by rw [comp_apply, openCylinder_f, openCylinder_f, openCylinder_f, productScale_mul, ProductScale.mul_f])

lemma smoothWithinAt {a : P.X → Diagram.BoxPlacement} {z : P.X → OpenCylinder.X}
    (hp : p ∈ s) (m : ProductScale.IsSmoothFamily P (fun q => (a q).productScale) s p)
    (hz : SmoothGermWithin P OpenCylinder z s p) :
    SmoothGermWithin P OpenCylinder (fun q => (a q).f (z q)) s p :=
  descend_map openCylinder_inj openCylinder_isLocalDiffeomorph hp
    ((m.apply (x := openCylinderVal ∘ z) ((openCylinder_isLocalDiffeomorph _).smoothAt.compOn hz
            hp)).congr
      (Eventually.of_forall fun _ => (openCylinder_f ..).symm))

lemma smoothAt_joint {a : P.X → Diagram.BoxPlacement}
    (hp : p ∈ s) (m : ProductScale.IsSmoothFamily P (fun q => (a q).productScale) s p)
    (x : OpenCylinder.X) :
    SmoothGermWithin (P.prod OpenCylinder) OpenCylinder (fun z => (a z.1).f z.2) (Prod.fst ⁻¹' s)
      (p, x) :=
  BoxPlacement.smoothWithinAt (P := P.prod OpenCylinder) (s := Prod.fst ⁻¹' s) (p := (p, x))
    (a := a ∘ Prod.fst) hp
    (m.comp (Q := P.prod OpenCylinder) (j := Prod.fst) (t := Prod.fst ⁻¹' s)
      (q := (p, x)) smoothAt_fst.smoothGermWithin hp self_mem_nhdsWithin) smoothAt_snd.smoothGermWithin

open AffineInterpolation

lemma pos :
    Manifold.Orientation.PreservesOrientation diskCylinder.inside.orientation
      diskCylinder.inside.orientation a.f := by
  let g t : BoxPlacement := ⟨interpolatedDisk 1 a.disk (smoothParameter t), interpolatedDisk 1 a.strip (smoothParameter t)⟩
  have g0 : g 0 = 1 := by simp only [g,smoothParameter_zero,interpolatedDisk_zero]; rfl
  have g1 : g 1 = a := by simp only [g,smoothParameter_one,interpolatedDisk_one]
  rw [← g1]
  refine rise_pos (A := OpenCylinder) _ (fun t => (g t).f) ?_ (fun _ => isLocalDiffeomorph _)
    (by rw [g0, one_f])

  rintro ⟨t, x⟩
  have m : ProductScale.IsSmoothFamily R (fun t => (g t).productScale) univ t :=
    ⟨smoothParameterIsSmoothFamily 1 a.disk (P := R) (t := id) (s := univ) trivial smoothAt_id.smoothGermWithin,
     smoothParameterIsSmoothFamily 1 a.strip (P := R) (t := id) (s := univ) trivial smoothAt_id.smoothGermWithin⟩
  exact (smoothAt_joint (P := R) (s := univ) (p := t) (a := g) trivial m x).smoothAt univ_mem

def place : CouponArray.BoxPlacement :=
  ⟨a.f, a.pos, a.inj⟩

lemma lines : HasFactors a.place a.disk a.strip :=
  fun z => ⟨congrArg Prod.fst (a.openCylinder_f z), congrArg Prod.snd (a.openCylinder_f z)⟩

lemma back_place {v w : WireFrame}
    (h : ∀ x ∈ a.core, w x = a.productScale.push v x) :
    pullFrame OpenCylinder (B := OpenCylinder) a.f (w ∘ openCylinderVal) = v ∘ openCylinderVal := by
  have k (z) : (w ∘ openCylinderVal) (a.f z) = (a.productScale.push v ∘ openCylinderVal) (a.f z) :=
    h _ ((a.image _).mp ⟨_, rfl⟩)
  funext z
  refine Eq.trans ((a.isLocalDiffeomorph z).cancel.mpr (k z)) ?_
  rw [← back_openCylinder, ← back_openCylinder, (a.isLocalDiffeomorph z).smoothAt.pullFrame_comp
      (openCylinder_isLocalDiffeomorph _).smoothAt]
  rw [show openCylinderVal ∘ a.f = a.productScale.f ∘ openCylinderVal from funext a.openCylinder_f,
    ← (openCylinder_isLocalDiffeomorph z).smoothAt.pullFrame_comp (a.productScale.isLocalDiffeomorph _).smoothAt]
  have e : pullFrame smoothBox (B := smoothBox) a.productScale.f (a.productScale.push v) = v := by

    have e : (a.productScale⁻¹).push (a.productScale.push v) = v := by
      rw [← ProductScale.push_mul, inv_mul_cancel, ProductScale.push_one]
    change pullFrame smoothBox (B := smoothBox) (a.productScale⁻¹)⁻¹.f _ = _ at e
    rwa [inv_inv] at e
  rw [e]

end BoxPlacement

end

end OAI.Geometry.Skein.CouponArray.Diagram
