module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Backed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Integral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Voucher
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.RationalImpl

/-!
# Integral path-backed extensions

A backed symbol can be cleared by a single positive integer. This
is not just integrality of each continuous cocycle separately:
the backing on paths controls all primes. Then the resulting
integral extension is itself supported by paths in the sense of
primary parcels, and is equipped with a holomorphic test.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Matrix Matrix
namespace BSD.P4.Symbol
open Common TruncPath
open scoped Analytic
variable {V : Coeff} {s : Symbol V}

/-- A backed symbol with integral backing. -/
structure Whole (s : Symbol V) extends Backing s where
  backed : s.Backed
  label : Label d (cx X a) (cx X b) V.ι
  label_rat : label.read ℚ = t

section Clearing


lemma clear_pi {ι : Type*} [Fintype ι] (f : ι → ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = n * f i := by
  let d (i) := (f i).den
  refine ⟨∏ i, d i, Finset.prod_pos (fun i _ => Rat.den_pos _), fun i => ?_⟩
  obtain ⟨k,e⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  refine ⟨k * (f i).num, ?_⟩
  rw [e, mul_comm (d i), Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc,
    Rat.den_mul_eq_num]

lemma Backed.clear (hs : s.Backed) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (Whole ((n : ℚ) • s)) := by
  obtain ⟨W⟩ := hs.backing
  let B := Module.Free.chooseBasis ℤ (RatP W.X ℤ W.d W.a W.b)
  obtain ⟨n,hn,h⟩ := clear_pi (fun p : _ × V.ι => W.t (extend ℚ (B p.1)) p.2)
  choose z hz using h
  let L : Label W.d (cx W.X W.a) (cx W.X W.b) V.ι := ⟨B.constr ℤ (fun i j => z (i,j))⟩
  refine ⟨n,hn, ⟨W.smul _, hs.smul _, L, ?_⟩⟩
  change L.read ℚ = (n : ℚ) • W.t
  refine (coordsBasis B ℚ).ext fun i => funext fun j => ?_
  rw [coordsBasis_apply, Label.read_extend_int]
  change ((B.constr ℤ (fun i j => z (i,j)) (B i) j : ℤ) : ℚ) = _
  rw [Module.Basis.constr_basis]
  exact hz (i,j)

end Clearing

namespace Whole
variable (W : Whole s)

lemma label_prolong (K : Type*) [Field K] [CharZero K] :
    W.label.read K = prolong K W.t := by
  refine (prolong_unique _ _ _ fun x i => ?_).symm
  rw [Label.read_extend, W.label_rat]; rfl

lemma edge (ℓ : Nat.Primes) (g : GalAbs ℚ) (x) :
    W.label.read ℚ_[ℓ] (galQ W.X W.d W.a W.b ℓ g x) =
      V.actQ ℓ g *ᵥ W.label.read ℚ_[ℓ] x + aug x • s.z ℓ g := by
  rw [W.label_prolong]
  exact W.gal ..

include W in
lemma integral : s.Integral where
  continuous := W.backed.continuous
  cocycle := W.backed.cocycle
  z_conj := W.backed.z_conj
  norm_le ℓ g i := by
    obtain ⟨p⟩ : Nonempty (RatArc W.X W.a W.b) := rat_arc
    let x := cls ℤ_[ℓ] W.d p
    let y := RatIntegral.move W.X W.d W.a W.b ℓ baseEmb (emb g) x
    let L := W.label.read ℤ_[ℓ]
    let c := algebraMap ℤ_[ℓ] ℚ_[ℓ]
    have h := W.edge ℓ g (extend ℚ_[ℓ] x)
    rw [RatIntegral.gal_ext, aug_extend, aug_cls, map_one, one_smul] at h
    have e (w) : W.label.read ℚ_[ℓ] (extend ℚ_[ℓ] w) = c ∘ L w :=
      funext fun j => Label.read_extend ..
    rw [e,e] at h

    have eq : c (L y i - (V.act ℓ g *ᵥ L x) i) = s.z ℓ g i := by
      rw [map_sub, c.map_mulVec, sub_eq_iff_eq_add, add_comm]
      exact congrFun h i
    rw [← eq]
    exact (L y i - (V.act ℓ g *ᵥ L x) i).2

/-- Extension label. -/
def stampLabel : Label W.d (cx W.X W.a) (cx W.X W.b) W.integral.E.ι :=
  ⟨LinearMap.pi (Sum.elim (fun i => (LinearMap.proj i).comp W.label.z) (fun _ => aug))⟩

lemma stampLabel_read (R : Type*) [CommRing R] (x) :
    W.stampLabel.read R x = Sum.elim (W.label.read R x) (fun _ => aug x) := by
  funext i
  cases i <;> induction x using P.inductionOn <;> simp_all [Label.read_cls]
  · rfl
  · rename_i p; change ((aug (cls ℤ W.d p) : ℤ) : R) = 1; rw [aug_cls, Int.cast_one]

/-- The parcel, with exact path labels and Galois compatibility. -/
def parcel : Coeff.Parcel W.integral.E where
  X := W.X
  a := W.a
  b := W.b
  d := W.d
  arc := rat_arc.some
  F := W.F
  good := W.good
  label := W.stampLabel
  gal ℓ g _ x := by rw [stampLabel_read, stampLabel_read, W.edge, galQ_aug, Integral.actQ_vec]

lemma parcel_label (R : Type*) [CommRing R] (x) :
    W.parcel.label.read R x = Sum.elim (W.label.read R x) (fun _ => aug x) :=
  W.stampLabel_read _ _

/-- Archimedean filtration condition. -/
lemma parcel_fil (x) (hx : x ∈ W.F (cx W.X W.b)) :
    W.parcel.label.read ℂ x = aug x •
      (W.integral.lift ℂ - W.integral.i.matrix.castInt ℂ *ᵥ s.arch) := by
  rw [parcel_label, Integral.i_vec, label_prolong, eq_neg_of_add_eq_zero_left (W.fil x hx)]
  funext i; cases i <;> simp [Integral.lift]
  rfl


/-- The coupon line. -/
def north := W.integral.lift ℂ - W.integral.i.matrix.castInt ℂ *ᵥ s.arch

lemma archStar_north : W.integral.E.archStar W.north = W.north := by
  have e : V.archStar s.arch = s.arch := by
    rw [Coeff.archStar_apply, W.backed.arch_real, star_star]
  rw [north, map_sub, W.integral.i.archStar, e]
  congr 1
  rw [Coeff.archStar_apply,
    show W.integral.E.conj = fromBlocks V.conj 0 0 1 by rfl, castInt_fromBlocks,
    Integral.lift, fromBlocks_mulVec]
  funext j
  cases j <;> simp

def voucher : Coeff.Coupon W.integral.i W.integral.p where
  F := ℂ ∙ W.north
  real hx := by
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smulₛₗ, W.archStar_north]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  strict {x} hx := by
    obtain ⟨c,h⟩ := Submodule.mem_span_singleton.mp hx
    simp only [north, Integral.lift, Integral.i_vec] at h
    have ec : c = 0 := by simpa using congrFun h (.inr ())
    rw [ec,zero_smul] at h
    rw [show x = 0 by exact funext fun i => (congrFun h (.inl i)).symm]
    exact Submodule.zero_mem _
  parcel _ := W.parcel
  lift j x := by
    rw [Integral.p_vec]
    ext k; cases j; cases k; rw [Pi.single_eq_same]; rfl
  into _ _ hx := by
    rw [W.parcel_fil _ hx]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩


lemma north_mem : W.north ∈ W.voucher.F :=
  Submodule.mem_span_singleton_self _

end BSD.P4.Symbol.Whole

end OAI.NumberTheory.BirchSwinnertonDyer
