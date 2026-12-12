module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberField

/-!
# Change of number field

Along an internal homomorphism `f : M.Hom K L`, absolute values
restrict correctly on the map of places, and means are unchanged
by pullback. See also the raw `NFHom` laws.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]
variable (L : Fam C) [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L]

namespace Hom

variable {M K L} [M.Basic] [M.NumberFieldTheory K] [M.NumberFieldTheory L] [M.NFHom K L]
variable (f : M.Hom K L)

/-- The induced homomorphism on fields in the model. -/
def map : M.ty K →+* M.ty L where
  toFun := f
  map_zero' := f.map_zero
  map_add' := f.map_add
  map_one' := f.map_one
  map_mul' := f.map_mul

lemma map_apply (x : M.ty K) : f.map x = f x := rfl

lemma injective : Function.Injective f := f.map.injective

lemma abv_comap (v : M.Place L) (x : M.ty K) : (f.comap v).abv x = v.abv (f x) :=
  NFHom.value_comap f v x

lemma logAbs_comap (v : M.Place L) (x : M.ty K) : M.logAbs x (f.comap v) = M.logAbs (f x) v := by
  rw [logAbs_apply, logAbs_apply, f.abv_comap]

lemma pull_logAbs (x : M.ty K) : f.pull (M.logAbs x) = M.logAbs (f x) := by
  ext v
  rw [f.pull_apply, f.logAbs_comap]

omit [M.Basic] [M.NumberFieldTheory K] [M.NumberFieldTheory L] in
lemma logP_comap (v : M.Place L) : (f.comap v).logP = v.logP := by
  simp [Place.logP]

/-! ### Pullback -/

section
omit [M.Basic]

lemma pull_mono {a b} (h : a ≤ b) : f.pull a ≤ f.pull b :=
  Cost.le_iff.mpr fun v => by
    rw [pull_apply, pull_apply]
    exact Cost.le_iff.mp h _

@[simp] lemma pull_zero : f.pull 0 = 0 := by
  ext; simp

@[simp] lemma pull_add (a b) : f.pull (a + b) = f.pull a + f.pull b := by
  ext; simp

@[simp] lemma pull_neg (a) : f.pull (-a) = -f.pull a := by
  ext; simp

@[simp] lemma pull_sub (a b) : f.pull (a - b) = f.pull a - f.pull b := by
  ext; simp

@[simp] lemma pull_smul (r : M.R) (a) : f.pull (r • a) = r • f.pull a := by
  ext; simp

@[simp] lemma pull_sup (a b) : f.pull (a ⊔ b) = f.pull a ⊔ f.pull b := by
  ext; simp

end

/-- Pullback as a linear map. -/
def pullLinear : M.Cost K →ₗ[M.R] M.Cost L where
  toFun := f.pull
  map_add' := pull_add f
  map_smul' := pull_smul f

@[simp] lemma pull_abs (a) : f.pull |a| = |f.pull a| := by
  ext; simp

@[simp] lemma pull_nsmul (n : ℕ) (a) : f.pull (n • a) = n • f.pull a :=
  f.pull_smul (n : M.R) a

variable {ι : Type*} (s : Finset ι)

lemma pull_sum (g : ι → M.Cost K) : f.pull (∑ i ∈ s, g i) = ∑ i ∈ s, f.pull (g i) :=
  map_sum f.pullLinear g s

lemma pull_fold_sup (a) (g : ι → M.Cost K) :
    f.pull (s.fold max a g) = s.fold max (f.pull a) (fun i => f.pull (g i)) := by
  ext; simp

variable {s}

lemma pull_sup' (hs : s.Nonempty) (g : ι → M.Cost K) :
    f.pull (s.sup' hs g) = s.sup' hs (fun i => f.pull (g i)) := by
  ext; simp

end Hom

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
