module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Gauss
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Label
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.GoodFil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Ideal

/-!
# Path vouchers

These are the geometric witnesses needed for a stamped sequence.
We only require Galois compatibility over the Gaussian field.
Use VoucherAccess to open the corresponding predicate `Vouch`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.P4.Coeff

open Common TruncPath
open scoped Analytic _root_.Matrix
/-- A path-label source. One integral Galois label, also with data for
archimedean tests. -/
structure Parcel (B : Coeff) where
  X : Sch ℚ
  [curve : X.IsAffineCurve]
  d : ℕ
  a : X.pts ℚ
  b : X.pts ℚ
  arc : RatArc X a b
  label : Label d (cx X a) (cx X b) B.ι
  gal (ℓ : Nat.Primes) (g : GalAbs ℚ) (hg : g ∈ gaussSub) (x) :
    label.read ℚ_[ℓ] (galQ X d a b ℓ g x) =
      B.actQ ℓ g *ᵥ label.read ℚ_[ℓ] x
  F : Flag d (cx X a)
  good : GoodFil (X.bc incQ) d (cx X a) F

attribute [instance] Parcel.curve

def Parcel.value {B : Coeff} (v : Parcel B) (x : RatArc v.X v.a v.b) :=
  v.label.z (cls ℤ v.d x)

variable {A B C : Coeff}

lemma star_castInt_mulVec {m n : Type*} [Fintype n] (f : Matrix m n ℤ) (x : n → ℂ) :
    star (f.castInt ℂ *ᵥ x) = f.castInt ℂ *ᵥ star x := by
  ext; simp [Matrix.mulVec, dotProduct]

lemma archStar_inv (A : Coeff) :
    Function.Involutive (fun x => star (A.conj.castInt ℂ *ᵥ x)) := by
  intro x
  simp only [star_castInt_mulVec, star_star, Matrix.mulVec_mulVec, ← Matrix.castInt_mul]
  simp

/-- Semilinear involution on complexified Betti vectors. -/
def archStar (A : Coeff) : (A.ι → ℂ) ≃ₗ⋆[ℂ] (A.ι → ℂ) where
  toFun x := star (A.conj.castInt ℂ *ᵥ x)
  invFun x := star (A.conj.castInt ℂ *ᵥ x)
  map_add' _ _ := by rw [Matrix.mulVec_add, star_add]
  map_smul' _ _ := by simp [Matrix.mulVec_smul]
  left_inv := archStar_inv A
  right_inv := archStar_inv A

lemma archStar_apply (A : Coeff) (x) :
    A.archStar x = star (A.conj.castInt ℂ *ᵥ x) := rfl

@[simp] lemma archStar_archStar (A : Coeff) (x) :
    A.archStar (A.archStar x) = x := archStar_inv A x

@[simp] lemma archStar_symm (A : Coeff) : A.archStar.symm = A.archStar := by ext; rfl

lemma Hom.archStar (i : A ⟶ B) (x) :
    B.archStar (i.matrix.castInt ℂ *ᵥ x) = i.matrix.castInt ℂ *ᵥ A.archStar x := by
  rw [archStar_apply, Matrix.mulVec_mulVec, ← Matrix.castInt_mul, i.conj,
    Matrix.castInt_mul, ← Matrix.mulVec_mulVec, star_castInt_mulVec, archStar_apply]

/-- The test leak of a parcel lies in V. -/
def Parcel.Into (w : Parcel A) (V : Submodule ℂ (A.ι → ℂ)) : Prop :=
  ∀ ⦃x⦄, x ∈ w.F (cx w.X w.b) → w.label.read ℂ x ∈ V

lemma Parcel.Into.mono {w : Parcel A} {V V' : Submodule ℂ (A.ι → ℂ)}
    (h : w.Into V) (e : V ≤ V') : w.Into V' := fun _ hx => e (h hx)

/-- Every integral vector comes by arc with test leak in V. -/
def Customs (A : Coeff) (V : Submodule ℂ (A.ι → ℂ)) : Prop :=
  ∀ x : A.ι → ℤ, ∃ w : Parcel A, w.value w.arc = x ∧ w.Into V

lemma Customs.mono {V V' : Submodule ℂ (A.ι → ℂ)}
    (h : A.Customs V) (e : V ≤ V') : A.Customs V' := by
  intro x
  obtain ⟨w,hw,vw⟩ := h x
  exact ⟨w,hw,vw.mono e⟩

/-- Our analogue of Fil-zero, defined by path tests. -/
def archFil (A : Coeff) : Submodule ℂ (A.ι → ℂ) :=
  sInf { V | A.Customs V }

lemma Customs.archFil_le {V : Submodule ℂ (A.ι → ℂ)} (h : A.Customs V) :
    A.archFil ≤ V := sInf_le h

/-- Voucher for a stamped extension of C by A.
One path parcel lifting augmentation in each quotient column;
specified real subspace bounding the test leak, pulling back
within Fil-zero. -/
structure Coupon (i : A ⟶ B) (p : B ⟶ C) where
  F : Submodule ℂ (B.ι → ℂ)
  real {x} : x ∈ F → B.archStar x ∈ F
  strict {x} : i.matrix.castInt ℂ *ᵥ x ∈ F → x ∈ A.archFil
  parcel (j : C.ι) : Parcel B
  lift (j : C.ι) (x) : p.matrix *ᵥ (parcel j).label.z x = Pi.single j (aug x)
  into (j) : (parcel j).Into F

variable {i : A ⟶ B} {p : B ⟶ C}

lemma gauss_archStar (A : Coeff) (x) :
    A.gauss.archStar x = -A.archStar x := by
  simp [archStar_apply, gauss_conj, Matrix.neg_mulVec]

lemma gauss_actQ_mem (A : Coeff) (ℓ) (g : GalAbs ℚ) (hg : g ∈ gaussSub) :
    A.gauss.actQ ℓ g = A.actQ ℓ g := by
  rw [actQ_apply, gauss_act_mem _ _ hg, actQ_apply]

def Parcel.gauss (w : Parcel A) : Parcel A.gauss := { w with
  gal := by
    intro ℓ g hg x
    rw [gauss_actQ_mem _ _ _ hg]
    exact w.gal ℓ g hg x }

def Parcel.ungauss (w : Parcel A.gauss) : Parcel A := { w with
  gal := by
    intro ℓ g hg x
    rw [← gauss_actQ_mem _ _ _ hg]
    exact w.gal ℓ g hg x }

lemma gauss_customs (A : Coeff) (V) : A.gauss.Customs V ↔ A.Customs V := by
  constructor
  · intro h x; obtain ⟨w,a,b⟩ := h x; exact ⟨w.ungauss,a,b⟩
  · intro h x; obtain ⟨w,a,b⟩ := h x; exact ⟨w.gauss,a,b⟩

lemma gauss_archFil (A : Coeff) : A.gauss.archFil = A.archFil := by
  simp only [archFil, gauss_customs]
  rfl

def Coupon.gauss (c : Coupon i p) : Coupon i.gauss p.gauss where
  F := c.F
  real hx := by rw [gauss_archStar]; exact c.F.neg_mem (c.real hx)
  strict hx := by rw [gauss_archFil]; exact c.strict hx
  parcel j := (c.parcel j).gauss
  lift := c.lift
  into := c.into

lemma Coupon.lift_read (c : Coupon i p) (j) (R : Type*) [CommRing R] (x) :
    p.matrix.castInt R *ᵥ (c.parcel j).label.read R x = Pi.single j (aug x) := by
  induction x using P.inductionOn with
  | cls a =>
    rw [aug_cls, funext ((c.parcel j).label.read_cls R a)]
    ext k
    change (p.matrix.map (Int.castRingHom R) *ᵥ ((Int.castRingHom R) ∘ _)) k = _
    rw [← (Int.castRingHom R).map_mulVec, c.lift, aug_cls]
    simp [Pi.single_apply]
  | zero => simp
  | add x y hx hy =>
    rw [map_add,map_add,Matrix.mulVec_add,hx,hy,Pi.single_add]
  | smul c x hx =>
    rw [map_smul,map_smul,Matrix.mulVec_smul,hx,Pi.single_smul]

lemma Parcel.aug_one (w : Parcel A) : ∃ x ∈ w.F (cx w.X w.b), aug x = 1 := by
  have hy : 1 ∈ (w.F.view w.arc ⊓ length 0) ⊔ length (0+1) := by
    rw [← w.good.graded _ w.arc 0]
    exact Submodule.mem_sup_left ⟨w.good.unit,trivial⟩
  obtain ⟨x,⟨hx,-⟩,z,hz,e⟩ := Submodule.mem_sup.mp hy
  refine ⟨append w.arc x,hx,?_⟩
  rw [mem_length_one] at hz
  have h := congrArg aug e
  rw [map_add,hz,add_zero] at h
  change aug x = aug (cls ..) at h
  change aug (comp x (cls _ _ w.arc)) = _
  rw [aug_comp,h,aug_cls,aug_cls,one_mul]

lemma Coupon.surjective (c : Coupon i p) (y : C.ι → ℂ) :
    ∃ x ∈ c.F, p.matrix.castInt ℂ *ᵥ x = y := by
  choose z hz h using fun j => (c.parcel j).aug_one
  refine ⟨∑ j, y j • (c.parcel j).label.read ℂ (z j),
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (c.into j (hz j)), ?_⟩
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, c.lift_read, h]
  ext j
  simp [Finset.sum_apply,Pi.single_apply]

end BSD.P4.Coeff

end OAI.NumberTheory.BirchSwinnertonDyer
