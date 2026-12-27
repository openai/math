module

public import OAI.NumberTheory.BirchSwinnertonDyer.Iso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Abelian.Etale.Values

/-!
# Connected implies H⁰ is trivial of dimension one
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.DegreeZero

open BSDSpec.Moon Coh
open scoped BSDSpec.Abelian BSDSpec.Abelian.Etale
open Moon.Screen
open CategoryTheory AlgebraicGeometry
open Comparator.Abelian.Etale (basic res_basic red_basic basic_bij asExt asExt_send asExt_res)

variable {X : Scheme.{0}} {ℓ : Nat.Primes} {m n : ℕ}

def small : ZMod m →+ FinH X 0 m :=
  asExt.toAddMonoidHom.comp basic

lemma small_red (h : n ∣ m) (a : ZMod m) :
    reduce h (small (X := X) a) = small (ZMod.castHom h _ a) :=
  (asExt_send (BSDSpec.Abelian.Etale.red h) (basic a)).symm.trans
    (congrArg asExt (red_basic h a))

lemma small_pull (f : X ⟶ X) (a : ZMod m) :
    pre m f (small a) = small a :=
  (asExt_res f (basic a)).symm.trans (congrArg asExt (res_basic f a))

def embed : ℤ_[ℓ] →ₗ[ℤ_[ℓ]] H X 0 ℓ where
  toFun x := ⟨fun n => small (x.toZModPow n), fun n =>
    (small_red ..).trans (congrArg small
      (DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow n (n+1) n.le_succ) x))⟩
  map_add' x y := by
    apply Subtype.ext
    funext n
    change small ((x+y).toZModPow n) = _
    rw [map_add, map_add]
    rfl
  map_smul' x y := by
    apply Subtype.ext
    funext n
    rw [RingHom.id_apply, h_residue]
    change small ((x*y).toZModPow n) = _ • small _
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, map_mul]

variable [ConnectedSpace X]

lemma small_bij : Function.Bijective (small (X := X) (m := m)) :=
  asExt.bijective.comp basic_bij

lemma embed_bij : Function.Bijective (embed (X := X) (ℓ := ℓ)) := by
  constructor
  · intro x y e
    exact PadicInt.ext_of_toZModPow.mp (fun n => small_bij.1 (congrArg (·.val n) e))
  intro z
  have h (n) : ∃ i : ℤ, small (i : ZMod (ℓ.val^n)) = z.val n :=
    (small_bij.2.comp ZMod.intCast_surjective) _
  choose a ha using h
  have step (n : ℕ) : ((ℓ.val : ℤ)^n) ∣ a (n+1) - a n := by
    rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
    apply (small_bij (X := X)).1
    rw [ha, ← z.property n, ← ha, small_red, map_intCast]
  exact ⟨_, Subtype.ext (funext fun n =>
    (congrArg small (PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub a ℓ.val step n)).trans (ha n))⟩

lemma pull_trivial (f : X ⟶ X) (x : H X 0 ℓ) : pull f x = x := by
  obtain ⟨a,rfl⟩ := embed_bij.2 x
  exact Subtype.ext (funext fun n => small_pull f (a.toZModPow n))

omit [ConnectedSpace X] in
theorem computes {K : Type} [Field K] (f : X ⟶ Spec (.of K)) [ConnectedSpace (geo f)]
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] : Computes f 0 ℓ (.triv _) := by
  let i := (LinearEquiv.ofBijective embed (embed_bij (ℓ := ℓ) (X := geo f))).symm
  refine computes_iff.mpr ⟨(LinearEquiv.baseChange _ ℂ _ _ i).trans
    (TensorProduct.AlgebraTensorModule.rid _ _ _), fun σ x => ?_⟩
  rw [pull_trivial]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.DegreeZero
