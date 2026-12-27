module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.ProbeField
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.AnnPos
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Soft.AnnSoft

/-!
# Patches and their sides
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Common IsLocalRing
open scoped LocalIntAlgebra PowerSeries

variable {q : Nat.Primes}

namespace AnnPos

variable (t : Thickness q)

instance : Responsive q (AnnPos t) := Soft.ann_responsive t
instance : HenselianLocalRing (AnnPos t) := Responsive.henselian q

variable {R : Type} [CommRing R] [IsLocalRing R] [Algebra (ballCp q) R]
  [HasDiskEval q R]
  (x y : maximalIdeal R) (h : x.val * y.val = algebraMap _ R t.val)

include h in
private lemma lift_eval :
    x.val * x.val =
      (DiskPos.eval (q := q) (x+y)).toRingHom DiskPos.X * x.val -
        (DiskPos.eval (x+y)).toRingHom t.scalar := by
  simp [DiskPos.eval_X, Thickness.scalar]
  rw [← h]; ring

include h

/-- Evaluate at annulus coordinates. -/
@[no_expose]
def eval : AnnPos t →ₐ[ballCp q] R where
  toRingHom := lift (DiskPos.eval (x+y)).toRingHom x.val (lift_eval t x y h)
  commutes' a := by
    rw [const]
    exact (lift_disk ..).trans ((DiskPos.eval (x+y)).commutes a)

lemma eval_disk (a : DiskPos q) :
    eval t x y h (algebraMap _ _ a) = DiskPos.eval (x+y) a := lift_disk ..

@[simp] lemma eval_X : eval t x y h (X t) = x.val := lift_X ..

@[simp] lemma eval_Y : eval t x y h (Y t) = y.val := by
  rw [Y,map_sub,eval_disk,DiskPos.eval_X,eval_X]
  exact add_sub_cancel_left ..

instance [IsLocalHom (algebraMap (ballCp q) R)] :
    IsLocalHom (eval t x y h) where
  map_nonunit z hz := by
    obtain ⟨a,b,rfl⟩ := z.exists_pair
    rw [← center_ne,center_pair,DiskPos.center_ne]
    rw [pair,map_add,map_mul,eval_disk,eval_disk,eval_X] at hz
    rcases isUnit_or_isUnit_of_isUnit_add hz with g|g
    · exact IsLocalHom.map_nonunit _ g
    · exact (x.property (isUnit_of_mul_isUnit_right g)).elim

end AnnPos

/-- Shape of patch: disk or annulus. -/
inductive Shape (q : Nat.Primes)
| disk
| ann (t : Thickness q)

namespace Shape

/-- The positive ring. -/
@[reducible] def R : Shape q → Type
| .disk => DiskPos q
| .ann t => AnnPos t

@[reducible] instance : ∀ s : Shape q, CommRing s.R
| .disk => inferInstanceAs (CommRing (DiskPos q))
| .ann t => inferInstanceAs (CommRing (AnnPos t))

@[reducible] instance : ∀ s : Shape q, Algebra (ballCp q) s.R
| .disk => inferInstanceAs (Algebra _ (DiskPos q))
| .ann t => inferInstanceAs (Algebra _ (AnnPos t))

variable (s : Shape q)

instance : IsLocalRing s.R := by cases s <;> infer_instance
instance : IsDomain s.R := by cases s <;> infer_instance
instance : Responsive q s.R := by cases s <;> infer_instance
instance : IsLocalHom (algebraMap (ballCp q) s.R) := by cases s <;> infer_instance

instance : HenselianLocalRing s.R := Responsive.henselian q

/-- Distinguished coordinate. -/
def X : (s : Shape q) → s.R
| .disk => DiskPos.X
| .ann t => AnnPos.X t

/-- Center reduction. -/
def center : (s : Shape q) → s.R →+* kq q
| .disk => DiskPos.center
| .ann t => AnnPos.center t

lemma center_zero {x : s.R} : s.center x = 0 ↔ x ∈ maximalIdeal _ := by
  cases s with
  | disk => exact DiskPos.center_zero
  | ann t => exact AnnPos.center_zero t

lemma center_ne {x : s.R} : s.center x ≠ 0 ↔ IsUnit x := by
  rw [Ne, center_zero,notMem_maximalIdeal]

@[simp] lemma center_X : s.center s.X = 0 := by
  cases s <;> simp [center,X]

lemma X_mem : s.X ∈ maximalIdeal _ := (s.center_zero).mp s.center_X

lemma center_const (a : ballCp q) : s.center (algebraMap _ _ a) = redHom _ a := by
  cases s with
  | disk => exact DiskPos.center_algebraMap _
  | ann t => exact AnnPos.center_const ..

lemma center_surjective : Function.Surjective s.center := fun x =>
  let ⟨a,h⟩ := redHom_surjective (Cp q) x
  ⟨_,(s.center_const a).trans h⟩

lemma center_eval (x : maximalIdeal s.R) (f : DiskPos q) :
    s.center (DiskPos.eval x f) = DiskPos.center f :=
  DiskPos.residue_eval _ (.id _) s.center_const x (s.center_zero.mpr x.property) f

instance : IsLocalHom s.center where
  map_nonunit _ h := s.center_ne.mp h.ne_zero

/-- Sides of a patch (for annuli, false = X side, true = Y side). -/
abbrev Side : Shape q → Type
| .disk => Unit
| .ann _ => Bool

@[reducible] instance : ∀ s : Shape q, Fintype s.Side
| .disk => inferInstanceAs (Fintype Unit)
| .ann _ => inferInstanceAs (Fintype Bool)

instance : Nonempty s.Side := by cases s <;> infer_instance

/-- Reduction on a side. -/
def side : (s : Shape q) → s.Side → s.R →+* (kq q)⟦X⟧
| .disk => fun _ => DiskPos.side
| .ann t => AnnPos.side t

lemma center_side (i) (x) : PowerSeries.constantCoeff (s.side i x) = s.center x := by
  cases s with
  | disk => rfl
  | ann t => exact AnnPos.center_side t i x

lemma side_const (i) (a : ballCp q) :
    s.side i (algebraMap _ _ a) = PowerSeries.C (redHom _ a) := by
  cases s with
  | disk => exact DiskPos.side_algebraMap a
  | ann t => exact AnnPos.side_const ..

instance (i) : IsLocalHom (s.side i) where
  map_nonunit _ h := s.center_ne.mp (by rw [← center_side s i]; exact (h.map _).ne_zero)

/-- Parameter criterion. -/
structure Parameter (x : s.R) : Prop where
  center : s.center x = 0
  side : ∀ i, s.side i x ≠ 0

/-- Order of reduction on one side (0 if reduction vanishes). -/
def ord (x : s.R) (i : s.Side) : ℕ := (s.side i x).order.toNat

/-- Total degree of a parameter. -/
def total (x : s.R) : ℕ := ∑ i : s.Side, s.ord x i

lemma total_disk (x : DiskPos q) :
    (disk (q := q)).total x = disk.ord x () := Fintype.sum_unique _

lemma total_ann {t : Thickness q} (x : AnnPos t) :
    (ann t).total x = (ann t).ord x false + (ann t).ord x true :=
  (Fintype.sum_bool _).trans (add_comm ..)

lemma ord_pos {x : s.R} {i} :
    0 < s.ord x i ↔ s.center x = 0 ∧ s.side i x ≠ 0 := by
  rw [ord, Nat.pos_iff_ne_zero, Ne, ENat.toNat_eq_zero,not_or,PowerSeries.order_eq_top,
    ← ne_eq,PowerSeries.order_ne_zero_iff_constCoeff_eq_zero,center_side]

lemma parameter_iff {x : s.R} :
    s.Parameter x ↔ ∀ i, 0 < s.ord x i := by
  simp only [ord_pos]
  exact ⟨fun h i => ⟨h.center,h.side i⟩, fun h =>
    ⟨(h (Classical.ofNonempty)).1,fun i => (h i).2⟩⟩

/-- An evaluation on the patch. -/
structure Point where
  eval : s.R →ₐ[ballCp q] LocalInt (ProbeField q)
  isLocal : IsLocalHom eval

attribute [instance] Point.isLocal

variable {s}

lemma Parameter.mem {x : s.R} (h : s.Parameter x) : x ∈ maximalIdeal _ :=
  s.center_zero.mp h.center

lemma Parameter.positive {x : s.R} (h : s.Parameter x) (i) :
    0 < s.ord x i := s.parameter_iff.mp h i

namespace Point

/-- Evaluation, viewed as field-valued. -/
def readout (P : s.Point) : s.R →+* ProbeField q :=
  (algebraMap _ _).comp P.eval.toRingHom

def x (P : s.Point) : ProbeField q := P.readout s.X

lemma readout_eval (P : s.Point) (f : s.R) : P.readout f = (P.eval f).val := rfl

lemma readout_const (P : s.Point) (a : ballCp q) :
    P.readout (algebraMap _ _ a) = algebraMap (Cp q) _ a.val := by
  rw [readout_eval,P.eval.commutes]; rfl

lemma red (P : s.Point) (f : s.R) :
    Red (P.readout f) (algebraMap (kq q) _ (s.center f)) := by
  obtain ⟨a,ha⟩ := redHom_surjective (Cp q) (s.center f)
  let b := algebraMap (ballCp q) s.R a
  have h : s.center (b-f) = 0 := by rw [map_sub,center_const,ha,sub_self]
  rw [← ha]
  apply ((red_int a).map_alg (ProbeField q)).congr
  rw [← P.readout_const, ← map_sub, readout_eval]
  exact normArg ⟨_, fun hu => s.center_zero.mp h (IsLocalHom.map_nonunit _ hu)⟩

lemma small (P : s.Point) (f : s.R) (h : f ∈ maximalIdeal _) : ‖P.readout f‖ < 1 :=
  (P.red f).lt.mpr (by rw [s.center_zero.mpr h,map_zero])

lemma x_small (P : s.Point) : ‖P.x‖ < 1 := P.small _ s.X_mem

lemma eq_eval {P Q : s.Point} (h : P.eval = Q.eval) : P = Q := by cases P; cases Q; congr

def onDisk (x : ProbeField q) (hx : ‖x‖ < 1) : (disk (q := q)).Point where
  eval := DiskPos.eval (smallArg x hx)
  isLocal := inferInstance

lemma onDisk_eval (x : ProbeField q) (hx) :
    (onDisk x hx).eval = DiskPos.eval (smallArg x hx) := rfl

@[simp] lemma onDisk_x (x : ProbeField q) (hx) : (onDisk x hx).x = x :=
  congrArg Subtype.val (DiskPos.eval_X (q := q) (smallArg x hx))

lemma onDisk_readout (x : ProbeField q) (hx) (f : DiskPos q) :
    (onDisk x hx).readout f = Disk.eval (q := q) x hx (algebraMap _ _ f) :=
  (Disk.eval_pos ..).symm

lemma disk_eta (P : (disk (q := q)).Point) : onDisk P.x P.x_small = P :=
  eq_eval (DiskPos.eq_eval P.eval _ (Subtype.ext rfl)).symm

variable {t : Thickness q}

def y (P : (ann t).Point) := P.readout (AnnPos.Y t)

lemma y_small (P : (ann t).Point) : ‖P.y‖ < 1 := P.small _ (AnnPos.Y_mem t)

lemma xy (P : (ann t).Point) : P.x * P.y = algebraMap _ _ t.c := by
  unfold x y
  rw [← map_mul]
  change P.readout (AnnPos.X t * AnnPos.Y t) = _
  rw [AnnPos.X_mul_Y,P.readout_const]
  rfl

lemma ann_x_ne (P : (ann t).Point) : P.x ≠ 0 :=
  left_ne_zero_of_mul (P.xy.trans_ne ((map_ne_zero _).mpr t.ne))

lemma eval_disk (P : (ann t).Point)
    (z : maximalIdeal (LocalInt (ProbeField q))) (hz : P.x + P.y = z.val.val)
    (a : DiskPos q) :
    P.eval (algebraMap _ _ a) = DiskPos.eval z a := by
  refine DFunLike.congr_fun (DiskPos.eq_eval (P.eval.comp
    (IsScalarTower.toAlgHom _ _ (AnnPos t))) z ?_) a
  change P.eval (algebraMap _ _ DiskPos.X) = z
  rw [← AnnPos.X_add_Y,map_add]
  exact Subtype.ext hz

@[ext]
lemma ext (P Q : s.Point) (h : P.x = Q.x) : P = Q := by
  cases s with
  | disk =>
    rw [← disk_eta P,← disk_eta Q]; congr 1
  | ann t =>
    have h' : P.y = Q.y := mul_left_cancel₀ P.ann_x_ne (by rw [P.xy,h,Q.xy])
    apply eq_eval
    refine AlgHom.coe_ringHom_injective (AnnPos.hom_ext ?_ (Subtype.ext h))
    intro a
    let z := smallArg _ (NA.add_lt P.x_small P.y_small)
    exact (P.eval_disk z rfl a).trans (Q.eval_disk z (by rw [← h, ← h']; rfl) a).symm

section

variable (t) (x y : ProbeField q) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (h : x*y = algebraMap _ _ t.c)

include h

def onAnn : (ann t).Point where
  eval := AnnPos.eval t (smallArg x hx) (smallArg y hy) (Subtype.ext h)
  isLocal := inferInstance

lemma onAnn_eval :
    (onAnn t x y hx hy h).eval =
      AnnPos.eval t (smallArg x hx) (smallArg y hy) (Subtype.ext h) := rfl

@[simp] lemma onAnn_x : (onAnn t x y hx hy h).x = x :=
  congrArg Subtype.val (AnnPos.eval_X t (smallArg x hx) (smallArg y hy) (Subtype.ext h))

@[simp] lemma onAnn_y : (onAnn t x y hx hy h).y = y :=
  congrArg Subtype.val (AnnPos.eval_Y t (smallArg x hx) (smallArg y hy) (Subtype.ext h))

end

end Point
end Shape
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
