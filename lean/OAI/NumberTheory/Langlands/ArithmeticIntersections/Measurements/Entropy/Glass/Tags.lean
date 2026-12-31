module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Glass.Cup
public import OAI.ArithmeticGeometry.Langlands.AinfOrder.BranchDefs
public import OAI.ArithmeticGeometry.Langlands.LetterDefs
import OAI.ArithmeticGeometry.Langlands.TwoGeneratorIdeals

/-!
# The tag filtration

We test membership modulo powers of branch equations in the coefficient extension,
cut to arbitrary depth by a bracket. This avoids separatedness questions. Here the
necessary comparison to cell tests is just the universal property of tensor products.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Glass

open ArithmeticGeometry.Langlands

open NumberField
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
  {W : Type*} [CommRing W] [Algebra (AinfC p) W]

local notation "B" => AinfOrder p K
local notation "R" => AinfC p
local notation "O" => 𝓞 K
local notation "C" => Cup W O

variable (W) in
def blend : B →+* C :=
  AinfOrder.lift ((sap O).comp (algebraMap _ W)) (oil W)

@[simp] lemma blend_left (r : R) :
    blend W (algebraMap R B r) = sap O (algebraMap _ W r) := by simp [blend]
@[simp] lemma blend_right (k : O) :
    blend W (algebraMap O B k) = oil W k := by simp [blend]

/-- Tag ideal. -/
def varnish (σ : K →+* Cp p) (n : ℕ) : Ideal C :=
  ⨅ r, (boxSlice p (AinfOrder.branch p σ 0 ^ n) r).map (blend W)

section extension
variable (I : Ideal (AinfOrder p K))

local notation "Q" => B ⧸ I
local notation "T" => (Q) ⊗[R] W

open Algebra.TensorProduct (includeLeft includeRight)

private def face : C →+* T :=
  Cup.lift includeRight.toRingHom ((includeLeft : Q →ₐ[R] T).toRingHom.comp
    ((Ideal.Quotient.mk I).comp (algebraMap O B)))

private lemma face_sap (w : W) :
    face I (sap O w) = includeRight w := by
  rw [face,Cup.lift_sap]; rfl

private lemma face_blend (a : B) :
    face I (blend W a) = (includeLeft : Q →ₐ[R] T) (Ideal.Quotient.mk I a) := by
  suffices (face I).comp (blend W) =
      (includeLeft : Q →ₐ[R] T).toRingHom.comp (Ideal.Quotient.mk I) from
    DFunLike.congr_fun this a
  apply AinfOrder.hom_ext
  · intro r
    rw [RingHom.comp_apply,blend_left,face_sap,RingHom.comp_apply]
    exact (includeRight.commutes r).trans ((includeLeft : Q →ₐ[R] T).commutes r).symm
  · intro x
    rw [RingHom.comp_apply,blend_right,face,Cup.lift_oil]; rfl

private lemma face_pair (w : W) (x : O) :
    face I (sap O w * oil W x) = Ideal.Quotient.mk I (algebraMap O B x) ⊗ₜ[R] w := by
  rw [map_mul,face_sap,← blend_right (p := p),face_blend]
  change (1 ⊗ₜ[R] w) * (_ ⊗ₜ[R] 1) = _
  simp

private lemma criterion (z : C) : z ∈ I.map (blend W) ↔ face I z = 0 := by
  constructor
  · suffices I.map (blend W) ≤ RingHom.ker (face I) from fun hz => this hz
    refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
    change face I (blend W x) = 0
    rw [face_blend,Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]
  · intro hz
    let D := C ⧸ I.map (blend W)
    let f : C →+* D := Ideal.Quotient.mk _
    let : Algebra R D := ((f.comp (sap O)).comp (algebraMap R W)).toAlgebra
    let a : W →ₐ[R] D := { f.comp (sap O) with commutes' := fun _ => rfl }
    have ker : I ≤ RingHom.ker (f.comp (blend W)) :=
      fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
    let b : Q →ₐ[R] D :=
      { Ideal.Quotient.lift I (f.comp (blend W)) ker with
        commutes' := fun r => show f (blend W (algebraMap R B r)) = _ by
          rw [blend_left]; rfl }
    let g := Algebra.TensorProduct.lift b a fun _ _ => mul_comm ..
    have eq (x : C) : f x = g (face I x) := by
      induction x using Cup.induction with
      | pair w x =>
        rw [face_pair,map_mul]
        change _ = f (blend W (algebraMap O B x)) * f (sap O w)
        rw [blend_right,mul_comm]
      | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
    exact Ideal.Quotient.eq_zero_iff_mem.mp (show f z = 0 by rw [eq,hz,map_zero])


private lemma push_mem (g : W →ₗ[R] W) {z : C} (hz : z ∈ I.map (blend W)) :
    Cup.push O g.toAddMonoidHom z ∈ I.map (blend W) := by
  have eq (x : C) :
      face I (Cup.push O g.toAddMonoidHom x) = TensorProduct.map LinearMap.id g (face I x) := by
    induction x using Cup.induction with
    | pair => rw [Cup.push_pair,face_pair,face_pair]; rfl
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  rw [criterion,eq, (criterion ..).mp hz,map_zero]

lemma sum_mem {X : Type} [Fintype X] (a : X → O) (w : X → W) :
    (∑ i, sap O (w i) * oil W (a i)) ∈ I.map (blend W) ↔
      (∑ i, Ideal.Quotient.mk I (algebraMap O B (a i)) ⊗ₜ[R] w i) = 0 := by
  simp only [criterion,map_sum,face_pair]
end extension

namespace varnish
variable {σ : K →+* Cp p} {m n : ℕ}

lemma mem (x : C) : x ∈ varnish σ n ↔
    ∀ r, x ∈ (boxSlice p (AinfOrder.branch p σ 0 ^ n) r).map (blend W) :=
  Ideal.mem_iInf

lemma push (g : W →ₗ[R] W) {x : C} (hx : x ∈ varnish σ n) :
    Cup.push O g.toAddMonoidHom x ∈ varnish σ n := by
  rw [mem] at *
  exact fun r => push_mem _ g (hx r)

local notation "β" => blend W (AinfOrder.branch p σ 0)
local notation "sl" => fun r => blend W (boxScale p B r)


lemma pair (x : C) : x ∈ varnish σ n ↔ ∀ r, x ∈ boxPair (β ^ n) (sl r) := by
  simp only [mem,boxSlice,boxPair,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,map_pow]

lemma init (x : C) : x ∈ varnish σ 0 := by simp [pair,boxPair_one_left]

lemma mono (h : m ≤ n) {x : C} (hx : x ∈ varnish σ n) : x ∈ varnish σ m := by
  rw [pair] at *
  exact fun r => boxPair_mono (pow_dvd_pow _ h) (dvd_refl _) (hx r)

lemma mul {x y : C} (hx : x ∈ varnish σ m) (hy : y ∈ varnish σ n) :
    x*y ∈ varnish σ (m+n) := by
  rw [pair] at *
  intro r
  obtain ⟨a,b,rfl⟩ := mem_boxPair.mp (hx r)
  obtain ⟨c,d,rfl⟩ := mem_boxPair.mp (hy r)
  exact mem_boxPair.mpr ⟨a*c, a*β^m*d + b*(c*β^n + d * sl r), by ring⟩

end varnish

end Glass

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
