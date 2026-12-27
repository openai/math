module

public import Mathlib.Algebra.Field.MinimalAxioms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Reads
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology

/-!
# The field Mer

Use meromorphic-normal functions as canonical representatives.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF

open Filter Topology UpperHalfPlane
open scoped LaurentSeries

@[expose] public section

structure Mer where
  toFun : ℍ → ℂ
  nf' (z : ℍ) : MeromorphicNFAt (toFun ∘ ofComplex) (z : ℂ)

instance : CoeFun Mer (fun _ ↦ ℍ → ℂ) := ⟨Mer.toFun⟩

namespace Mer

lemma nf (f : Mer) (z : ℍ) : MeromorphicNFAt (f ∘ ofComplex) (z : ℂ) := f.nf' z
lemma meromorphic (f : Mer) (z : ℍ) : MeromorphicAt (f ∘ ofComplex) (z : ℂ) :=
  (f.nf z).meromorphicAt

@[ext] lemma ext {f g : Mer} (h : ∀ z, f z = g z) : f = g := by
  cases f; cases g; congr; exact funext h

variable {f g : Mer}

lemma eq_of_germ (z : ℍ)
    (h : f ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] g ∘ ofComplex) : f = g := by
  let d := f ∘ ofComplex - g ∘ ofComplex
  have dm : MeromorphicOn d upperHalfPlaneSet :=
    fun y hy ↦ (f.meromorphic ⟨y,hy⟩).sub (g.meromorphic ⟨y,hy⟩)
  have o : meromorphicOrderAt d (z:ℂ) = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (h.mono fun _ ↦ sub_eq_zero.mpr)
  ext w
  have ow : meromorphicOrderAt d (w:ℂ) = ⊤ := by
    by_contra hn
    exact dm.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_halfSpace_im_gt 0).isPreconnected w.im_pos z.im_pos hn o
  simpa using (((nf f w).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (nf g w)).mp
    ((meromorphicOrderAt_eq_top_iff.mp ow).mono fun _ ↦ sub_eq_zero.mp)).eq_of_nhds

end Mer
end

namespace Mer

private opaque normal (f : ℍ → ℂ) (h : ∀ z : ℍ, MeromorphicAt (f ∘ ofComplex) (z:ℂ)) :
    {g : Mer // ∀ z : ℍ, g ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] f ∘ ofComplex} := by
  have m : MeromorphicOn (f ∘ ofComplex) upperHalfPlaneSet := fun x hx ↦ h ⟨x,hx⟩
  let F := toMeromorphicNFOn (f ∘ ofComplex) upperHalfPlaneSet
  let g := fun z : ℍ ↦ F z

  have e (z : ℍ) : g ∘ ofComplex =ᶠ[𝓝 (z:ℂ)] F :=
    (eventuallyEq_coe_comp_ofComplex z.im_pos).fun_comp F
  exact ⟨⟨g,fun z ↦ (meromorphicNFAt_congr (e z)).mpr
    (meromorphicNFOn_toMeromorphicNFOn _ _ z.im_pos)⟩,
    fun z ↦ ((e z).filter_mono nhdsWithin_le_nhds).trans
      (m.toMeromorphicNFOn_eq_self_on_nhdsNE z.im_pos)⟩

public def ofMeromorphic (f : ℍ → ℂ) (h : ∀ z : ℍ, MeromorphicAt (f ∘ ofComplex) (z:ℂ)) :
    Mer := (normal f h).val

public lemma germ_ofMeromorphic (f : ℍ → ℂ) (h) (z : ℍ) :
    ofMeromorphic f h ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] f ∘ ofComplex :=
  (normal f h).property z

def scalar (a : ℂ) : Mer := ⟨fun _ ↦ a, fun _ ↦ analyticAt_const.meromorphicNFAt⟩

section
-- Keep preliminary instances local.
local instance : Zero Mer := ⟨scalar 0⟩
local instance : One Mer := ⟨scalar 1⟩

local instance : Add Mer :=
  ⟨fun f g ↦ ofMeromorphic (fun z ↦ f z + g z) (fun z ↦ (f.meromorphic z).add (g.meromorphic z))⟩

local instance : Mul Mer :=
  ⟨fun f g ↦ ofMeromorphic (fun z ↦ f z * g z)
    (fun z ↦ (f.meromorphic z).mul (g.meromorphic z))⟩

local instance : Neg Mer :=
  ⟨fun f ↦ ofMeromorphic (fun z ↦ - f z) (fun z ↦ (f.meromorphic z).neg)⟩

local instance : Inv Mer := ⟨fun f ↦ ⟨fun z ↦ (f z)⁻¹,fun z ↦ (f.nf z).inv⟩⟩

lemma add_loc (f g : Mer) (z : ℍ) :
    (f+g) ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] f ∘ ofComplex + g ∘ ofComplex :=
  germ_ofMeromorphic _ _ _
lemma mul_loc (f g : Mer) (z : ℍ) :
    (f*g) ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] f ∘ ofComplex * g ∘ ofComplex :=
  germ_ofMeromorphic _ _ _
lemma neg_loc (f : Mer) (z : ℍ) :
    (-f) ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] -(f ∘ ofComplex) :=
  germ_ofMeromorphic _ _ _

def series (z : ℍ) (f : Mer) : ℂ⸨X⸩ :=
  (LocalSeries.meromorphic (f.meromorphic z)).choose

variable (z : ℍ)

lemma local_spec (f : Mer) : LocalSeries (f ∘ ofComplex) (z:ℂ) (series z f) :=
  (LocalSeries.meromorphic (f.meromorphic z)).choose_spec.1

lemma inj : Function.Injective (series z) := fun {f g} e ↦
  eq_of_germ z ((local_spec z f).ext (e.symm ▸ local_spec z g))

lemma series_scalar (a) : series z (scalar a) = HahnSeries.C a :=
  (local_spec z _).unique (LocalSeries.const a)

lemma series_zero : series z 0 = 0 := (local_spec z _).unique LocalSeries.zero
lemma series_one : series z 1 = 1 := (series_scalar z 1).trans (map_one _)
lemma series_add (f g) : series z (f+g) = series z f + series z g :=
  ((local_spec z _).congr (add_loc ..)).unique ((local_spec z f).add (local_spec z g))
lemma series_mul (f g) : series z (f*g) = series z f * series z g :=
  ((local_spec z _).congr (mul_loc ..)).unique ((local_spec z f).mul (local_spec z g))
lemma series_neg (f) : series z (-f) = -series z f :=
  ((local_spec z _).congr (neg_loc ..)).unique (local_spec z f).neg

lemma nonzero_near (f : Mer) (h : f ≠ 0) :
    ∀ᶠ x in 𝓝[≠] (z:ℂ), f (ofComplex x) ≠ 0 := by
  rcases (f.meromorphic z).eventually_eq_zero_or_eventually_ne_zero with H|H
  · exact (h (eq_of_germ z H)).elim
  · exact H

@[no_expose] public instance : Field Mer := Field.ofMinimalAxioms Mer
  (fun x y z ↦ inj I (by simp only [series_add,add_assoc]))
  (fun x ↦ inj I (by rw [series_add,series_zero,zero_add]))
  (fun x ↦ inj I (by rw [series_add,series_neg,series_zero,neg_add_cancel]))
  (fun x y z ↦ inj I (by simp only [series_mul,mul_assoc]))
  (fun x y ↦ inj I (by rw [series_mul,series_mul,mul_comm]))
  (fun x ↦ inj I (by rw [series_mul,series_one,one_mul]))
  (fun x h ↦ eq_of_germ I ((mul_loc ..).trans
    ((nonzero_near I x h).mono fun _ hn ↦ mul_inv_cancel₀ hn)))
  (ext fun _ ↦ inv_zero)
  (fun x y z ↦ inj I (by simp only [series_mul,series_add,left_distrib]))
  ⟨0,1,fun e ↦ (zero_ne_one (α := ℂ)) (congrArg (fun f : Mer ↦ f I) e)⟩

end

private def embed : ℂ →+* Mer where
  toFun := scalar
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := inj I (by rw [series_scalar,map_add,series_add,series_scalar,series_scalar])
  map_mul' _ _ := inj I (by rw [series_scalar,map_mul,series_mul,series_scalar,series_scalar])

@[no_expose] public instance : Algebra ℂ Mer := embed.toAlgebra

public def expansion (z : ℍ) : Mer →ₐ[ℂ] ℂ⸨X⸩ where
  toFun := series z
  map_add' := series_add z
  map_mul' := series_mul z
  map_zero' := series_zero z
  map_one' := series_one z
  commutes' a := (series_scalar z a).trans (LaurentSeries.algebraMap_apply ℂ a).symm

public section
variable (f g : Mer)

lemma expansion_spec (z : ℍ) :
    LocalSeries (f ∘ ofComplex) (z:ℂ) (expansion z f) := local_spec z f

lemma add_germ (z : ℍ) :
    (f+g) ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] f ∘ ofComplex + g ∘ ofComplex := add_loc ..
lemma mul_germ (z : ℍ) :
    (f*g) ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] f ∘ ofComplex * g ∘ ofComplex := mul_loc ..
lemma neg_germ (z : ℍ) :
    (-f) ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] -(f ∘ ofComplex) := neg_loc ..

@[simp] lemma zero_apply (z : ℍ) : (0 : Mer) z = 0 := by rfl
@[simp] lemma one_apply (z : ℍ) : (1 : Mer) z = 1 := by rfl
@[simp] lemma algebraMap_apply (a : ℂ) (z : ℍ) : algebraMap ℂ Mer a z = a := by rfl
@[simp] lemma inv_apply (z : ℍ) : (f⁻¹) z = (f z)⁻¹ := by rfl

@[expose] def Reg (f : Mer) (z : ℍ) := AnalyticAt ℂ (f ∘ ofComplex) (z:ℂ)
@[expose] def Hol (f : Mer) := ∀ z, Reg f z

lemma expansion_order (z : ℍ) :
    (expansion z f).orderTop = meromorphicOrderAt (f ∘ ofComplex) (z:ℂ) :=
  (expansion_spec ..).order (f.meromorphic z)

lemma reg_iff (z : ℍ) : f.Reg z ↔ 0 ≤ (expansion z f).orderTop := by
  rw [expansion_order,Reg,(f.nf z).meromorphicOrderAt_nonneg_iff_analyticAt]

lemma ne_zero_iff (z : ℍ) : f z ≠ 0 ↔ (expansion z f).orderTop = 0 := by
  rw [expansion_order,(f.nf z).meromorphicOrderAt_eq_zero_iff]
  simp

variable {f g} {z : ℍ}

namespace Reg

lemma coeff_zero (hf : f.Reg z) : (expansion z f).coeff 0 = f z := by
  simpa using (expansion_spec ..).coeff0 hf

lemma of_germ {a : ℂ → ℂ} (ha : AnalyticAt ℂ a (z:ℂ))
    (e : f ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] a) :
    f.Reg z ∧ f z = a z := by
  have h := ((f.nf z).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds ha.meromorphicNFAt).mp e
  exact ⟨ha.congr h.symm,by simpa using h.eq_of_nhds⟩

lemma add (hf : f.Reg z) (hg : g.Reg z) : (f+g).Reg z :=
  (of_germ (AnalyticAt.add hf hg) (add_germ ..)).1

lemma mul (hf : f.Reg z) (hg : g.Reg z) : (f*g).Reg z :=
  (of_germ (AnalyticAt.mul hf hg) (mul_germ ..)).1

lemma add_apply (hf : f.Reg z) (hg : g.Reg z) : (f+g) z = f z + g z := by
  simpa using (of_germ (AnalyticAt.add hf hg) (add_germ ..)).2

lemma mul_apply (hf : f.Reg z) (hg : g.Reg z) : (f*g) z = f z * g z := by
  simpa using (of_germ (AnalyticAt.mul hf hg) (mul_germ ..)).2

lemma neg (hf : f.Reg z) : (-f).Reg z :=
  (of_germ (AnalyticAt.neg hf) (neg_germ ..)).1

lemma of_ne (hf : f z ≠ 0) : f.Reg z := (f.reg_iff z).mpr ((f.ne_zero_iff z).mp hf).ge

lemma inv (hf : f z ≠ 0) : (f⁻¹).Reg z := of_ne (by simpa)

end Reg

lemma hol_const (a : ℂ) : Hol (algebraMap ℂ Mer a) :=
  fun _ ↦ analyticAt_const
lemma hol_zero : Hol 0 := map_zero (algebraMap ℂ Mer) ▸ hol_const 0
lemma hol_one : Hol 1 := map_one (algebraMap ℂ Mer) ▸ hol_const 1

lemma Hol.add (hf : Hol f) (hg : Hol g) : Hol (f+g) := fun z ↦ (hf z).add (hg z)
lemma Hol.mul (hf : Hol f) (hg : Hol g) : Hol (f*g) := fun z ↦ (hf z).mul (hg z)
lemma Hol.neg (hf : Hol f) : Hol (-f) := fun z ↦ (hf z).neg
lemma hol_inv (h : ∀ z, f z ≠ 0) : Hol f⁻¹ := fun z ↦ Reg.inv (h z)

@[expose] def holRing : Subalgebra ℂ Mer where
  carrier := {f | f.Hol}
  add_mem' := Hol.add
  mul_mem' := Hol.mul
  algebraMap_mem' := hol_const

@[expose] def eval (z : ℍ) : holRing →ₐ[ℂ] ℂ where
  toFun f := f.val z
  map_zero' := zero_apply _
  map_one' := one_apply _
  map_add' a b := (a.property z).add_apply (b.property z)
  map_mul' a b := (a.property z).mul_apply (b.property z)
  commutes' a := (algebraMap_apply a z).trans (Algebra.algebraMap_self_apply _).symm

@[expose] def ofHol (f : ℍ → ℂ)
    (h : ∀ z : ℍ, AnalyticAt ℂ (f ∘ ofComplex) (z:ℂ)) : Mer :=
  ⟨f,fun z ↦ (h z).meromorphicNFAt⟩

lemma hol_ofHol (f h) : Hol (ofHol f h) := h

end

end Mer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF
