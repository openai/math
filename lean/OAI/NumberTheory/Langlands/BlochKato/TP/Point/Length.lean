module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Ring
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Additive length

`E.length X` is a length on modules over `E.R` (exact on short exact
sequences; continuous on directed unions). It need not detect zero
objects in general; see Compact. The key shear inequality
`Stable.le_h_diff` deals in arbitrary invariant subsets.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open Set

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point

variable {E : Point} {X Y : Type}
variable [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]

variable (E)

theorem equivar_linearMap (f : X →ₗ[E.R] Y) : E.Equivar f :=
  fun m => f.map_smul (E.of m)

theorem stable_submodule (A : Submodule E.R X) : E.Stable (A : Set X) :=
  fun m _ => A.smul_mem (E.of m)

variable {E}

theorem equivar_add : E.Equivar (fun p : X × X => p.1 + p.2) :=
  fun m p => (smul_add m p.1 p.2).symm

theorem equivar_sub : E.Equivar (fun p : X × X => p.1 - p.2) :=
  fun m p => (smul_sub m p.1 p.2).symm

theorem equivar_neg : E.Equivar (fun x : X => -x) :=
  fun m x => (smul_neg m x).symm

/-- An equivariant additive map is linear. -/
theorem Equivar.map_smul {f : X →+ Y} (hf : E.Equivar f) (r : E.R) (x : X) :
    f (r • x) = r • f x := by
  induction r using R.induction with
  | gen m => exact hf m x
  | zero => simp
  | neg _ ih => rw [neg_smul, neg_smul, map_neg, ih]
  | add _ _ ih jh => rw [add_smul, add_smul, map_add, ih, jh]

/-- Upgrade an equivariant additive map to linear. -/
def Equivar.linear {f : X →+ Y} (hf : E.Equivar f) : X →ₗ[E.R] Y :=
  { f with map_smul' := hf.map_smul }

theorem Stable.smul_mem {A : Set X} (ha : E.Stable A) (hz : 0 ∈ A)
    (hs : ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → x - y ∈ A)
    (r : E.R) {x : X} (hx : x ∈ A) : r • x ∈ A := by
  induction r using R.induction with
  | gen m => exact ha m hx
  | zero => simpa
  | neg _ ih => rw [neg_smul, ← zero_sub]; exact hs hz ih
  | add _ _ ih jh =>
    rw [add_smul, ← sub_neg_eq_add, ← zero_sub]
    exact hs ih (hs hz jh)

/-- An invariant subgroup is a submodule. -/
def Stable.submodule {A : Set X} (ha : E.Stable A) (hz : 0 ∈ A)
    (hs : ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → x - y ∈ A) : Submodule E.R X where
  carrier := A
  zero_mem' := hz
  add_mem' hx hy := by rw [← sub_neg_eq_add, ← zero_sub]; exact hs hx (hs hz hy)
  smul_mem' := ha.smul_mem hz hs

/-- Shear: if `C` contains all differences `A - B`, then its
entropy dominates the entropy of `B` plus cost of imposing `B` in `A`.
We need imposing zero in `A` to have finite cost. -/
theorem Stable.le_h_diff {A B C : Set X} (ha : E.Stable A) (hb : E.Stable B)
    (na : A.Nonempty) (nb : B.Nonempty) (hfin : E.h A {0} ≠ ⊤)
    (hd : ∀ a ∈ A, ∀ b ∈ B, a - b ∈ C) :
    E.h A B + E.h B {0} ≤ E.h C {0} := by
  have h := ha.h_chain hb na nb ((A ×ˢ B) ∩ (fun p => p.1 - p.2) ⁻¹' {0}) hfin
  rw [(ha.prod hb).h_local, equivar_sub.h_preimage] at h
  refine le_trans (add_le_add (E.h_mono Subset.rfl ?_) (E.h_mono Subset.rfl ?_))
    (h.trans (E.h_mono ?_ Subset.rfl))
  · rintro _ ⟨p, ⟨⟨-, pb⟩, pe⟩, rfl⟩
    rw [sub_eq_zero.mp pe]
    exact pb
  · rintro _ ⟨p, ⟨⟨-, pe⟩, pz⟩, rfl⟩
    rw [← sub_eq_zero.mp pe]
    exact pz
  · rintro _ ⟨p, ⟨pa, pb⟩, rfl⟩
    exact hd _ pa _ pb

theorem Stable.zero_mem {A : Set X} (ha : E.Stable A) (na : A.Nonempty)
    (hfin : E.h A {0} ≠ ⊤) : 0 ∈ A := by
  rw [← ha.h_local] at hfin
  by_contra h
  rw [inter_singleton_eq_empty.mpr h, E.h_empty_right na] at hfin
  exact hfin rfl

variable (E)

theorem length_submodule (A : Submodule E.R X) : E.length A = E.h (A : Set X) {0} := by
  have h := (E.equivar_linearMap A.subtype).h_preimage univ {0}
  have he : A.subtype ⁻¹' {0} = {0} :=
    Set.ext fun a => show a.val = (0 : A).val ↔ a = 0 from Subtype.ext_iff.symm
  rw [he] at h
  simpa [length] using h

theorem length_mono {A B : Submodule E.R X} (hab : A ≤ B) :
    E.length A ≤ E.length B := by
  rw [E.length_submodule, E.length_submodule]
  exact E.h_mono hab Subset.rfl

theorem length_submodule_le (A : Submodule E.R X) :
    E.length A ≤ E.length X := by
  rw [E.length_submodule]
  exact E.h_mono (subset_univ _) Subset.rfl

@[simp] theorem length_top :
    E.length (⊤ : Submodule E.R X) = E.length X := E.length_submodule _

theorem length_subsingleton (X : Type) [MulAction E.M X] [Zero X] [Subsingleton X] :
    E.length X = 0 :=
  stable_univ.h_subset (fun _ _ => Subsingleton.elim _ _)

@[simp] theorem length_bot : E.length (⊥ : Submodule E.R X) = 0 :=
  E.length_subsingleton _

/-- Exact cost for imposing any nonempty stable condition contained
in a module, plus cost of vanishing on it. -/
theorem h_add_h (A : Submodule E.R X) {B : Set X} (hb : E.Stable B)
    (nb : B.Nonempty) (hba : B ⊆ A) :
    E.h (A : Set X) B + E.h B {0} = E.length A := by
  rw [E.length_submodule]
  apply le_antisymm _ ((E.stable_submodule A).h_triangle B _)
  by_cases hf : E.h (A : Set X) {0} = ⊤
  · rw [hf]; exact le_top
  exact (E.stable_submodule A).le_h_diff hb (nb.mono hba) nb hf
    (fun _ ha _ hb => A.sub_mem ha (hba hb))

theorem h_add_length {A B : Submodule E.R X} (hba : B ≤ A) :
    E.h (A : Set X) B + E.length B = E.length A := by
  rw [E.length_submodule]
  exact E.h_add_h A (E.stable_submodule B) ⟨0, B.zero_mem⟩ hba

theorem h_add_length_inf (A B : Submodule E.R X) :
    E.h (A : Set X) B + E.length ↥(A ⊓ B) = E.length A := by
  rw [← (E.stable_submodule A).h_local]
  exact E.h_add_length (B := A ⊓ B) inf_le_left

theorem length_map (A : Submodule E.R X) (f : X →ₗ[E.R] Y) :
    E.length (A.map f) = E.h (A : Set X) f.ker := by
  rw [E.length_submodule]
  exact ((E.equivar_linearMap f).h_preimage A {0}).symm

theorem length_range (f : X →ₗ[E.R] Y) :
    E.length f.range = E.h univ (f.ker : Set X) := by
  rw [← Submodule.map_top, E.length_map]
  rfl

theorem length_range_add_length_ker (f : X →ₗ[E.R] Y) :
    E.length f.range + E.length f.ker = E.length X := by
  rw [E.length_range]
  simpa using E.h_add_length (le_top (a := f.ker))

theorem length_map_add_length (A : Submodule E.R X) (f : X →ₗ[E.R] Y) :
    E.length (A.map f) + E.length ↥(A ⊓ f.ker) = E.length A := by
  rw [E.length_map, E.h_add_length_inf]

theorem length_map_le (A : Submodule E.R X) (f : X →ₗ[E.R] Y) :
    E.length (A.map f) ≤ E.length A :=
  (le_self_add (b := _)).trans (E.length_map_add_length A f).le

theorem length_surjective (f : X →ₗ[E.R] Y) (hf : Function.Surjective f) :
    E.length Y + E.length f.ker = E.length X := by
  have h := E.length_range_add_length_ker f
  rwa [LinearMap.range_eq_top.mpr hf, E.length_top] at h

theorem length_range_of_injective (f : X →ₗ[E.R] Y) (hf : Function.Injective f) :
    E.length f.range = E.length X := by
  have h := E.length_range_add_length_ker f
  rwa [LinearMap.ker_eq_bot.mpr hf, E.length_bot, add_zero] at h

theorem length_le_of_injective (f : X →ₗ[E.R] Y) (hf : Function.Injective f) :
    E.length X ≤ E.length Y :=
  (E.length_range_of_injective f hf).ge.trans (E.length_submodule_le _)

theorem length_le_of_surjective (f : X →ₗ[E.R] Y) (hf : Function.Surjective f) :
    E.length Y ≤ E.length X :=
  (le_self_add (b := _)).trans (E.length_surjective f hf).le

theorem length_equiv (e : X ≃ₗ[E.R] Y) : E.length X = E.length Y :=
  le_antisymm (E.length_le_of_injective e.toLinearMap e.injective)
    (E.length_le_of_injective e.symm.toLinearMap e.symm.injective)

theorem length_exact {Z : Type} [AddCommGroup Z] [Module E.R Z]
    (f : X →ₗ[E.R] Y) (g : Y →ₗ[E.R] Z)
    (hf : Function.Injective f) (hex : f.range = g.ker) (hg : Function.Surjective g) :
    E.length Y = E.length X + E.length Z := by
  rw [← E.length_surjective g hg, ← hex, E.length_range_of_injective f hf, add_comm]

theorem length_quotient (A : Submodule E.R X) :
    E.length (X ⧸ A) = E.h univ (A : Set X) := by
  have h := E.length_range A.mkQ
  rwa [A.range_mkQ, E.length_top, A.ker_mkQ] at h

theorem length_quotient_add_length (A : Submodule E.R X) :
    E.length (X ⧸ A) + E.length A = E.length X := by
  have h := E.length_surjective A.mkQ A.mkQ_surjective
  rwa [A.ker_mkQ] at h

theorem length_quotient_le (A : Submodule E.R X) :
    E.length (X ⧸ A) ≤ E.length X :=
  E.length_le_of_surjective A.mkQ A.mkQ_surjective

theorem length_map_mkQ (A B : Submodule E.R X) :
    E.length (A.map B.mkQ) = E.h (A : Set X) B := by
  rw [E.length_map, B.ker_mkQ]

theorem h_sup_left (A B : Submodule E.R X) :
    E.h ((A ⊔ B : Submodule E.R X) : Set X) B = E.h (A : Set X) B := by
  rw [← E.length_map_mkQ, ← E.length_map_mkQ, Submodule.map_sup]
  have : B.map B.mkQ = ⊥ := by simp
  rw [this, sup_bot_eq]

theorem length_sup (A B : Submodule E.R X) :
    E.length ↥(A ⊔ B) = E.h (A : Set X) B + E.length B := by
  rw [← E.h_sup_left, E.h_add_length le_sup_right]

theorem length_sup_add_length_inf (A B : Submodule E.R X) :
    E.length ↥(A ⊔ B) + E.length ↥(A ⊓ B) = E.length A + E.length B := by
  rw [E.length_sup, add_right_comm, E.h_add_length_inf]

theorem length_sup_le (A B : Submodule E.R X) :
    E.length ↥(A ⊔ B) ≤ E.length A + E.length B :=
  le_self_add.trans (E.length_sup_add_length_inf A B).le

theorem length_iSup {ι : Sort*} (A : ι → Submodule E.R X) (hd : Directed (· ≤ ·) A) :
    E.length ↥(⨆ i, A i) = ⨆ i, E.length (A i) := by
  rcases isEmpty_or_nonempty ι with h|h
  · rw [iSup_of_empty, E.length_bot, iSup_of_empty]
    rfl
  simp only [E.length_submodule, Submodule.coe_iSup_of_directed A hd, E.h_iUnion]

theorem length_prod : E.length (X × Y) = E.length X + E.length Y := by
  have h := stable_univ.h_prod (E := E) stable_univ univ_nonempty univ_nonempty
    ({0} : Set X) ({0} : Set Y)
  rw [univ_prod_univ, singleton_prod_singleton] at h
  exact h

theorem length_pi {ι : Type} [Fintype ι] (X : ι → Type)
    [∀ i, AddCommGroup (X i)] [∀ i, Module E.R (X i)] :
    E.length (∀ i, X i) = ∑ i, E.length (X i) := by
  revert X
  refine Fintype.induction_empty_option
    (P := fun ι _ => ∀ (X : ι → Type) [∀ i, AddCommGroup (X i)] [∀ i, Module E.R (X i)],
      E.length (∀ i, X i) = ∑ i, E.length (X i)) ?_ ?_ ?_ ι
  · intro α β _ e ih X _ _
    rw [← E.length_equiv (LinearEquiv.piCongrLeft E.R X e), ih (fun i => X (e i))]
    let inst := Fintype.ofEquiv β e.symm
    exact Equiv.sum_comp e (fun i => E.length (X i))
  · intro X _ _
    rw [E.length_subsingleton, Fintype.sum_empty]
  · intro α _ ih X _ _
    rw [E.length_equiv (LinearEquiv.piOptionEquivProd E.R (M := X)), E.length_prod,
      Fintype.sum_option, ih (fun i => X (some i))]

end OAI.NumberTheory.Langlands.BlochKato.TP.Point
