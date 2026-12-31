module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyRotation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShape

/-!
# The sphere and cylinder over the zoom field

Use the subtype of unit vectors, giving it ambient arcs/prices and with
raw type the actual sphere. Every raw value represents; this compactness
in the wide sense underlies clean transfers from real geometry and analysis.
Normalization on the zoom sphere is well-defined away from zero, even at
points of arbitrarily high (finite) price.

Definitions for the quaternionic, stereo, wall and polar conventions.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
noncomputable section

open Ultra ZoomCalc

variable [Zoom] {n : ℕ}

abbrev KSph (n : ℕ) := {x : Fin (n+1) → K // x ⬝ᵥ x = 1}
abbrev KS2 := KSph 2
abbrev KS3 := KSph 3
abbrev KESU := K × KS3

lemma ZoomCalc.Reads.kdot {a b : Fin n → K} {x y : Hy (V n)}
    (hx : Reads a x) (hy : Reads b y) : Reads (a ⬝ᵥ b) (x ⬝ᵥ y) :=
  Reads.sum (g := fun i => x i * y i) fun i _ => (hx i).mul (hy i)

/-! ### Radius -/

def krad (a : Fin n → K) : K := K.of (rad (rep a))

section
variable {a : Fin n → K} {x : Hy (V n)}

private lemma radius_aux (hx : Reads a x) :
    Reads (K.of (rad x)) (rad x) ∧ 0 ≤ K.of (rad x) ∧ K.of (rad x) ^ 2 = a ⬝ᵥ a := by
  have hd := hx.kdot hx
  have hm : Moderate (rad x) := by
    refine (hd.moderate.add (.const 1)).of_bound (.of_le (.of_forall (rad_nonneg _))
      (.of_forall ?_))
    intro _
    nlinarith only [rad_sq x, sq_nonneg (rad x - 1/2)]
  exact ⟨hm.reads, hm.reads.nonneg (.of_forall (rad_nonneg _)),
    (hm.reads.pow 2).eq hd (.of_forall (rad_sq x))⟩

lemma krad_nonneg (a : Fin n → K) : 0 ≤ krad a :=
  (radius_aux (.rep a)).2.1

lemma krad_sq (a : Fin n → K) : krad a ^ 2 = a ⬝ᵥ a :=
  (radius_aux (.rep a)).2.2

lemma ZoomCalc.Reads.krad (hx : Reads a x) : Reads (krad a) (rad x) :=
  let h := radius_aux hx
  ((sq_eq_sq₀ h.2.1 (krad_nonneg a)).mp (h.2.2.trans (krad_sq a).symm)) ▸ h.1

end

namespace KSph

lemma krad_val (a : KSph n) : krad a.1 = 1 :=
  (sq_eq_sq₀ (krad_nonneg _) zero_le_one).mp (by rw [krad_sq, a.2, one_pow])

/-! ### Every raw point represents, and conversely -/

private lemma rawModerate (x : Hy (sph n)) (i : Fin (n+1)) : Moderate (x.1 i) :=
  Budget.Bound.of_abs_le (.of_forall (by rw [abs_one]; exact sph.abs_le_one x i))

def of (x : Hy (sph n)) : KSph n :=
  ⟨fun i => K.of (x.1 i), by
    have h : Reads (fun i => K.of (x.1 i)) x.1 := fun i => (rawModerate x i).reads
    exact (h.kdot h).eq .one (.of_forall x.2)⟩

lemma reads_val_of (x : Hy (sph n)) : Reads (of x).1 x.1 :=
  fun i => (rawModerate x i).reads

variable {a : Fin (n+1) → K} {x : Hy (V (n+1))}

lemma krad_smul_of (hx : Reads a x) :
    krad a • (of (sph.toSph x)).1 = a :=
  (hx.krad.smul (reads_val_of (sph.toSph x))).eq hx
    (.of_forall (sph.rad_smul_incl_toSph x))

/-- Normalize (arbitrary at zero). -/
def toSph (a : Fin (n+1) → K) : KSph n :=
  of (sph.toSph (rep a))

lemma krad_smul_toSph (a : Fin (n+1) → K) : krad a • (toSph a).1 = a :=
  krad_smul_of (.rep a)

lemma toSph_val_self (q : KSph n) : toSph q.1 = q := by
  have h := krad_smul_toSph q.1
  rw [krad_val, one_smul] at h
  exact Subtype.ext h

instance : Reps (KSph n) (sph n) where
  Reads q x := Reads q.1 x.1
  exists_reads q := by
    refine ⟨sph.toSph (rep q.1), ?_⟩
    nth_rw 1 [← toSph_val_self q]
    exact reads_val_of _
  unique h g := Subtype.ext (h.uniq g)
  congr h g := h.congr (g.mono (congrArg Subtype.val))

lemma reads_of (x : Hy (sph n)) : Reads (of x) x := reads_val_of x

lemma reads_iff {q : KSph n} {x : Hy (sph n)} :
    Reads q x ↔ Reads q.1 x.1 := Iff.rfl

lemma krad_ne (ha : a ≠ 0) : krad a ≠ 0 := by
  intro h
  have he := krad_smul_toSph a
  rw [h, zero_smul] at he
  exact ha he.symm

lemma val_toSph (ha : a ≠ 0) : (toSph a).1 = (krad a)⁻¹ • a :=
  (inv_smul_eq_iff₀ (krad_ne ha)).mpr (krad_smul_toSph _).symm |>.symm

instance : Prices (KSph n) where
  price p q := Price p q.1
  mono := Price.mono
  close := Price.close

lemma price_iff {q : KSph n} {p : ℝ} : Price p q ↔ Price p q.1 := Iff.rfl

instance : Arcs (KSph n) where
  arc f := Arc (fun t => (f t).1)
  congr h g := h.congr (fun _ ht => congrArg Subtype.val (g ht))
  const _ := .const _

lemma arc_iff {f : K → KSph n} : Arc f ↔ Arc (fun t => (f t).1) := Iff.rfl

end KSph

lemma ZoomCalc.Reads.ksph_val {q : KSph n} {x : Hy (sph n)}
    (h : Reads q x) : Reads q.1 x.1 := h

lemma ZoomCalc.Arc.ksph_val {f : K → KSph n} (h : Arc f) :
    Arc (fun t => (f t).1) := h

lemma ZoomCalc.Reads.toSph {a : Fin (n+1) → K} {x : Hy (V (n+1))}
    (hx : Reads a x) (ha : a ≠ 0) : Reads (KSph.toSph a) (sph.toSph x) := by
  have he : KSph.toSph a = KSph.of (sph.toSph x) := by
    apply Subtype.ext
    rw [KSph.val_toSph ha, inv_smul_eq_iff₀ (KSph.krad_ne ha)]
    exact (KSph.krad_smul_of hx).symm
  rw [he]
  exact KSph.reads_of _

namespace KSph

lemma abs_le_one (q : KSph n) (i : Fin (n+1)) : |q.1 i| ≤ 1 :=
  ((Reads.rep q).ksph_val.apply i).abs.le .one (.of_forall (sph.abs_le_one (rep q) i))

lemma price_zero (q : KSph n) : Price 0 q :=
  fun i => Price.one.of_abs_le (by rw [abs_one]; exact abs_le_one _ i)

instance : PriceFinite (KSph n) where
  exists_price q := ⟨0, price_zero q⟩

/-! ### Stereo -/

def factor (x : Fin n → K) : K := 2 / (1 + x ⬝ᵥ x)

def sign (b : Bool) : K := if b then 1 else -1

def denom (b : Bool) (q : KSph n) : K := 1 + sign b * q.1 (Fin.last n)

def stereo (b : Bool) (q : KSph n) (i : Fin n) : K :=
  (denom b q)⁻¹ * q.1 i.castSucc

lemma one_add_dot_pos (x : Fin n → K) : 0 < 1 + x ⬝ᵥ x :=
  add_pos_of_pos_of_nonneg one_pos (by rw [← krad_sq]; exact sq_nonneg _)

lemma factor_pos (x : Fin n → K) : 0 < factor x :=
  div_pos zero_lt_two (one_add_dot_pos x)

def unstereo (b : Bool) (x : Fin n → K) : KSph n :=
  of ((sph.stereo b).symm (rep x))

end KSph

namespace ZoomCalc.Reads

lemma factor {x : Fin n → K} {y : Hy (V n)} (h : Reads x y) :
    Reads (KSph.factor x) (sph.factor y) :=
  (ofNat 2).div (.add .one (h.kdot h)) (KSph.one_add_dot_pos _).ne'

lemma ksign (b : Bool) : Reads (KSph.sign b) (sph.sign b) := by
  cases b
  · exact Reads.one.neg
  · exact Reads.one

lemma kdenom {q : KSph n} {x : Hy (sph n)} (h : Reads q x) (b : Bool) :
    Reads (KSph.denom b q) (sph.denom b x.1) :=
  .add .one ((ksign b).mul (h.ksph_val.apply _))

lemma stereo {q : KSph n} {x : Hy (sph n)} (h : Reads q x) (b : Bool)
    (hd : KSph.denom b q ≠ 0) : Reads (KSph.stereo b q) (sph.stereo b x) :=
  fun i => ((h.kdenom b).inv hd).mul (h.ksph_val.apply i.castSucc)

private lemma param {x : Fin n → K} {y : Hy (V n)} (h : Reads x y) (b : Bool) :
    Reads (Fin.snoc (α := fun _ : Fin (n+1) => K) (KSph.factor x • x)
      (KSph.sign b * (KSph.factor x - 1))) (sph.param b y) := by
  intro i
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    exact ((ksign b).mul (h.factor.sub .one)).congr
      (.of_forall (sph.param_last ..).symm)
  | cast i =>
    rw [Fin.snoc_castSucc]
    exact (h.factor.mul (h.apply i)).congr (.of_forall (sph.param_castSucc ..).symm)

end ZoomCalc.Reads

lemma KSph.unstereo_val (b : Bool) (x : Fin n → K) :
    (unstereo b x).1 =
    Fin.snoc (factor x • x) (sign b * (factor x - 1)) :=
  (reads_val_of _).uniq ((Reads.rep x).param b)

lemma ZoomCalc.Reads.unstereo {x : Fin n → K} {y : Hy (V n)} (h : Reads x y) (b : Bool) :
    Reads (KSph.unstereo b x) ((sph.stereo b).symm y) := by
  rw [KSph.reads_iff, KSph.unstereo_val]
  exact h.param b

lemma KSph.denom_unstereo (b : Bool) (x : Fin n → K) :
    denom b (unstereo b x) = factor x :=
  (((Reads.rep x).unstereo b).kdenom b).eq (Reads.rep x).factor
    (.of_forall (sph.denom_param b (rep x)))

lemma KSph.stereo_unstereo (b : Bool) (x : Fin n → K) : stereo b (unstereo b x) = x :=
  (((Reads.rep x).unstereo b).stereo b (by rw [denom_unstereo]; exact (factor_pos x).ne')).eq
    (.rep x) (.of_forall (sph.proj_param b (rep x)))

lemma KSph.unstereo_stereo (b : Bool) (q : KSph n) (hd : denom b q ≠ 0) :
    unstereo b (stereo b q) = q := by
  apply (((Reads.rep q).stereo b hd).unstereo b).eq (.rep q)
  exact (((Reads.rep q).kdenom b).abs.ev_pos (abs_pos.mpr hd)).mono fun he =>
    (sph.stereo b).left_inv (abs_pos.mp he)

/-! ### Quaternion arithmetic -/

def kmulQ (p q : Fin 4 → K) : Fin 4 → K :=
  packQ (reQ p • imQ q + reQ q • imQ p + cross3 (imQ p) (imQ q))
        (reQ p * reQ q - imQ p ⬝ᵥ imQ q)

def kconjQ (p : Fin 4 → K) : Fin 4 → K := packQ (-imQ p) (reQ p)
def koneQ : Fin 4 → K := packQ 0 1

namespace ZoomCalc.Reads

variable {a b c d : K} {x y z t : Hy ℝ}
  {u v : Fin 3 → K} {w e : Hy (V 3)}
  {p q : Fin 4 → K} {r s : Hy (V 4)}

lemma arr3 (ha : Reads a x) (hb : Reads b y) (hc : Reads c z) :
    Reads (arr3 a b c) (arr3 x y z) := by
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

lemma arr4 (ha : Reads a x) (hb : Reads b y) (hc : Reads c z) (hd : Reads d t) :
    Reads (arr4 a b c d) (arr4 x y z t) := by
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

lemma cross3 (hu : Reads u w) (hv : Reads v e) :
    Reads (cross3 u v) (cross3 w e) :=
  .arr3 (((hu 1).mul (hv 2)).sub ((hu 2).mul (hv 1)))
    (((hu 2).mul (hv 0)).sub ((hu 0).mul (hv 2)))
    (((hu 0).mul (hv 1)).sub ((hu 1).mul (hv 0)))

lemma imQ (hp : Reads p r) : Reads (imQ p) (imQ r) := fun i => hp i.castSucc

lemma reQ (hp : Reads p r) : Reads (reQ p) (reQ r) := hp 3

lemma packQ (hu : Reads u w) (ha : Reads a x) : Reads (packQ u a) (packQ w x) :=
  .arr4 (hu 0) (hu 1) (hu 2) ha

lemma vecT (ha : Reads a x) (hu : Reads u w) : Reads (vecT a u) (vecT x w) :=
  .arr4 ha (hu 0) (hu 1) (hu 2)

lemma space (hp : Reads p r) : Reads (space p) (space r) := fun i => hp i.succ

lemma mulQ (hp : Reads p r) (hq : Reads q s) : Reads (kmulQ p q) (mulQ r s) :=
  .packQ (((hp.reQ.smul hq.imQ).add (hq.reQ.smul hp.imQ)).add (hp.imQ.cross3 hq.imQ))
    ((hp.reQ.mul hq.reQ).sub (hp.imQ.kdot hq.imQ))

lemma conjQ (hp : Reads p r) : Reads (kconjQ p) (conjQ r) :=
  .packQ hp.imQ.neg hp.reQ

lemma oneQ : Reads koneQ oneQ := .packQ .zero .one

end ZoomCalc.Reads

lemma dot_kmulQ (p q : Fin 4 → K) :
    kmulQ p q ⬝ᵥ kmulQ p q = (p ⬝ᵥ p) * (q ⬝ᵥ q) := by
  have hp := Reads.rep p
  have hq := Reads.rep q
  have h := hp.mulQ hq
  exact (h.kdot h).eq ((hp.kdot hp).mul (hq.kdot hq)) (.of_forall (dot_mulQ ..))

lemma kmulQ_assoc (p q r : Fin 4 → K) :
    kmulQ (kmulQ p q) r = kmulQ p (kmulQ q r) := by
  have hp := Reads.rep p
  have hq := Reads.rep q
  have hr := Reads.rep r
  exact ((hp.mulQ hq).mulQ hr).eq (hp.mulQ (hq.mulQ hr)) (.of_forall (mulQ_assoc ..))

lemma kone_mulQ (p : Fin 4 → K) : kmulQ koneQ p = p :=
  (Reads.oneQ.mulQ (.rep p)).eq (.rep p) (.of_forall (one_mulQ ..))

lemma kmulQ_one (p : Fin 4 → K) : kmulQ p koneQ = p :=
  ((Reads.rep p).mulQ .oneQ).eq (.rep p) (.of_forall (mulQ_one ..))

lemma kconj_mulQ (p : Fin 4 → K) : kmulQ (kconjQ p) p = packQ 0 (p ⬝ᵥ p) :=
  ((Reads.rep p).conjQ.mulQ (.rep p)).eq (.packQ .zero ((Reads.rep p).kdot (.rep p)))
    (.of_forall (conj_mulQ ..))

lemma dot_kconjQ (p q : Fin 4 → K) : kconjQ p ⬝ᵥ kconjQ q = p ⬝ᵥ q :=
  ((Reads.rep p).conjQ.kdot (Reads.rep q).conjQ).eq ((Reads.rep p).kdot (.rep q))
    (.of_forall (dot_conjQ ..))

scoped instance ksphNeg : Neg (KSph n) :=
  ⟨fun q => ⟨-q.1, by rw [neg_dotProduct, dotProduct_neg, neg_neg]; exact q.2⟩⟩

scoped instance ks3Group : Group KS3 where
  mul p q := ⟨kmulQ p.1 q.1, by rw [dot_kmulQ, p.2, q.2, one_mul]⟩
  one := ⟨koneQ, by simp [koneQ, dot_packQ]⟩
  inv p := ⟨kconjQ p.1, by rw [dot_kconjQ, p.2]⟩
  mul_assoc p q r := Subtype.ext (kmulQ_assoc p.1 q.1 r.1)
  one_mul q := Subtype.ext (kone_mulQ q.1)
  mul_one q := Subtype.ext (kmulQ_one q.1)
  inv_mul_cancel q := Subtype.ext <| (kconj_mulQ q.1).trans (congrArg (packQ 0) q.2)

lemma ZoomCalc.Reads.ksph_neg {q : KSph n} {x : Hy (sph n)}
    (h : Reads q x) : Reads (-q) (-x) := h.ksph_val.neg

instance : RepsMul KS3 S3 := ⟨fun h g => h.ksph_val.mulQ g.ksph_val⟩
instance : RepsOne KS3 S3 := ⟨Reads.oneQ⟩

lemma ZoomCalc.Reads.ks3_inv {q : KS3} {x : Hy S3}
    (h : Reads q x) : Reads q⁻¹ x⁻¹ := h.ksph_val.conjQ

namespace KS3

lemma val_mul (p q : KS3) : (p * q).1 = kmulQ p.1 q.1 := rfl
lemma val_one : (1 : KS3).1 = koneQ := rfl
lemma val_inv (p : KS3) : p⁻¹.1 = kconjQ p.1 := rfl

def z (q : KS3) := reQ q.1
def xyz (q : KS3) := imQ q.1

def equator (u : KS2) : KS3 := ⟨packQ u.1 0, by rw [dot_packQ, u.2, zero_mul, add_zero]⟩

def mirror (q : KS3) : KS3 := -q⁻¹

def basisAt (q : KS3) (v : Fin 3 → K) : Fin 4 → K := kmulQ (packQ v 0) q.1

def adj (a : KS3) (p : Fin 4 → K) : Fin 4 → K := kmulQ (kmulQ a.1 p) a⁻¹.1

def rotate (a : KS3) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => imQ (adj a (packQ (Pi.single j 1) 0)) i

end KS3

namespace ZoomCalc.Reads

variable {a : KS3} {x : Hy S3}

lemma ks3_z (h : Reads a x) : Reads (KS3.z a) (S3.z x) := h.ksph_val.reQ
lemma xyz (h : Reads a x) : Reads (KS3.xyz a) (S3.xyz x) := h.ksph_val.imQ
lemma equator {u : KS2} {y : Hy S2} (h : Reads u y) :
    Reads (KS3.equator u) (S3.equator y) := h.ksph_val.packQ .zero
lemma ks3_mirror (h : Reads a x) : Reads (KS3.mirror a) (S3.mirror x) :=
  h.ks3_inv.ksph_neg
lemma basisAt {v : Fin 3 → K} {w : Hy (V 3)} (h : Reads a x) (hv : Reads v w) :
    Reads (KS3.basisAt a v) (S3.basisAt x w) :=
  (hv.packQ .zero).mulQ h.ksph_val

lemma adj {p : Fin 4 → K} {q : Hy (V 4)} (h : Reads a x) (hp : Reads p q) :
    Reads (KS3.adj a p) (S3.adj x q) :=
  (h.ksph_val.mulQ hp).mulQ h.ks3_inv.ksph_val

lemma rotate_entry (h : Reads a x) (i j : Fin 3) :
    Reads (KS3.rotate a i j) (S3.rotate x i j) := by
  have he : Reads (Pi.single j 1 : Fin 3 → K) (Pi.single j 1) := by
    intro k
    by_cases hk : k = j
    · subst k; simp only [Pi.single_eq_same]; exact .one
    · simp only [Pi.single_eq_of_ne hk]; exact .zero
  exact (h.adj (he.packQ .zero)).imQ.apply i

end ZoomCalc.Reads

open scoped Matrix

lemma ZoomCalc.Reads.rotate_mulVec {a : KS3} {x : Hy S3} {u : Fin 3 → K} {v : Hy (V 3)}
    (h : Reads a x) (hu : Reads u v) :
    Reads (KS3.rotate a *ᵥ u) (S3.rotate x *ᵥ v) :=
  fun i => (show Reads (KS3.rotate a i) (S3.rotate x i) from h.rotate_entry i).kdot hu

lemma KS3.rotate_dot (a : KS3) (u v : Fin 3 → K) :
    (rotate a *ᵥ u) ⬝ᵥ (rotate a *ᵥ v) = u ⬝ᵥ v :=
  let ha := Reads.rep a
  ((ha.rotate_mulVec (.rep u)).kdot (ha.rotate_mulVec (.rep v))).eq
    ((Reads.rep u).kdot (.rep v)) (.of_forall (S3.rotate_dot ..))

def KS2.rotate (q : KS3) (x : KS2) : KS2 :=
  ⟨KS3.rotate q *ᵥ x.1, by rw [KS3.rotate_dot, x.2]⟩

lemma ZoomCalc.Reads.ks2_rotate {a : KS3} {x : Hy S3} {u : KS2} {y : Hy S2}
    (h : Reads a x) (hu : Reads u y) :
    Reads (KS2.rotate a u) (S2.rotate x y) :=
  h.rotate_mulVec hu.ksph_val

/-! ### Cylinder and wall -/

namespace KESU

def z (p : KESU) := KS3.z p.2

def phys : Set KESU := {p | 0 < z p}
def half : Set KESU := {p | 0 ≤ z p}

def mirror (p : KESU) : KESU := (p.1, KS3.mirror p.2)
def opposite (p : KESU) : KESU := (p.1, -p.2)
def inversion (p : KESU) : KESU := (p.1, p.2⁻¹)
def shift (s : K) (p : KESU) : KESU := (p.1 + s, p.2)

def spatialBlock (M : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of (vecT (vecT 1 0) (fun i => vecT 0 (M i)))

def eta : Matrix (Fin 4) (Fin 4) K := Matrix.diagonal (vecT (-1) (fun _ => 1))

def mirrorRot (p : KESU) : Matrix (Fin 4) (Fin 4) K :=
  spatialBlock (-(KS3.rotate p.2⁻¹))

def stereo (p : KESU) : Fin 4 → K :=
  vecT p.1 (KSph.stereo true p.2)

def unstereo (v : Fin 4 → K) : KESU :=
  (v 0, KSph.unstereo true (space v))

lemma stereo_unstereo (v : Fin 4 → K) : stereo (unstereo v) = v := by
  simp only [stereo, unstereo, KSph.stereo_unstereo, vecT_space]

lemma unstereo_stereo (p : KESU) (h : 1 + z p ≠ 0) : unstereo (stereo p) = p := by
  rw [stereo, unstereo, vecT_zero, space_vecT, KSph.unstereo_stereo]
  change 1 + 1 * z p ≠ 0; rwa [one_mul]

end KESU

abbrev KCyl := K × KS2

def kDisk : Set (Fin 3 → K) := {x | x ⬝ᵥ x ≤ 1}
def kTube : Set (Fin 4 → K) := space ⁻¹' kDisk
def kZ (p : Fin 4 → K) : K := KSph.factor (space p) - 1
def kBg (p : Fin 4 → K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.diagonal fun i => if i = 0 then -1 else KSph.factor (space p) ^ 2
def kCylMap (q : KCyl) : Fin 4 → K := vecT q.1 q.2.1

lemma KESU.z_unstereo (v : Fin 4 → K) : z (unstereo v) = kZ v := by
  have h := KSph.denom_unstereo true (space v)
  change 1 + 1 * z (unstereo v) = _ at h
  rw [kZ, ← h, one_mul, add_sub_cancel_left]

lemma kTube_iff (v : Fin 4 → K) : v ∈ kTube ↔ 0 ≤ kZ v := by
  change space v ⬝ᵥ space v ≤ 1 ↔ _
  rw [kZ, sub_nonneg, KSph.factor, le_div_iff₀ (KSph.one_add_dot_pos _),
    one_mul, ← one_add_one_eq_two, add_le_add_iff_left]

namespace ZoomCalc.Reads

variable {p : KESU} {x : Hy ESU}

lemma kesu_z (h : Reads p x) : Reads (KESU.z p) (ESU.z x) := h.snd.ks3_z
lemma kesu_mirror (h : Reads p x) : Reads (KESU.mirror p) (ESU.mirror x) :=
  h.fst.pair h.snd.ks3_mirror
lemma kesu_opposite (h : Reads p x) : Reads (KESU.opposite p) (ESU.opposite x) :=
  h.fst.pair h.snd.ksph_neg
lemma kesu_inversion (h : Reads p x) : Reads (KESU.inversion p) (ESU.inversion x) :=
  h.fst.pair h.snd.ks3_inv
lemma kesu_shift {s : K} {t : Hy ℝ} (hs : Reads s t) (h : Reads p x) :
    Reads (KESU.shift s p) (ESU.shift t x) :=
  (h.fst.add hs).pair h.snd

lemma kesu_stereo (h : Reads p x) (hd : 1 + KESU.z p ≠ 0) :
    Reads (KESU.stereo p) (ESU.stereo x) := by
  have hd' : KSph.denom true p.2 ≠ 0 := by
    change 1 + 1 * KESU.z p ≠ 0; rwa [one_mul]
  exact (h.fst.vecT (h.snd.stereo true hd')).congr (.of_forall (ESU.stereo_apply x).symm)

lemma kesu_unstereo {v : Fin 4 → K} {w : Hy (V 4)} (h : Reads v w) :
    Reads (KESU.unstereo v) (ESU.stereo.symm w) :=
  ((h 0).pair (h.space.unstereo true)).congr (.of_forall (ESU.stereo_symm w).symm)

end ZoomCalc.Reads

/-! ### Trigonometric charts

The definitions use representatives. The maps respect readings (for log,
away from the opposite pole); this will be proved with their smoothness
properties.
-/

def KS2.longitude (φ z : K) : KS2 :=
  KSph.of (S2.longitude (rep φ) (rep z))

namespace KS3

def az (φ : K) : KS3 := KSph.of (S3.az (rep φ))
def chi (q : KS3) : K := K.of (S3.chi (rep q))
def polar (r : K) (u : KS2) : KS3 := KSph.of (S3.polar (rep r) (rep u))

def exp (v : Fin 3 → K) : KS3 := KSph.of (S3.exp (rep v))

def log (q : KS3) : Fin 3 → K := fun i => K.of (S3.log (rep q) i)

end KS3

namespace KESU

def chi (p : KESU) : K := KS3.chi p.2
def exp (v : Fin 4 → K) : KESU := (v 0, KS3.exp (space v))
def log (p : KESU) : Fin 4 → K := vecT p.1 (KS3.log p.2)

end KESU

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
