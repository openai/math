module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Field
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal

/-!
# Local Galois on the quintic field

* Inertia outside eleven fixes the field (`unram`).
* Inertia at eleven induces every automorphism, even restricting to the part fixing √11
  (`eleven_lift`).
* For p ≡ 1 mod 11, obtain embeddings into ℚ_p (`split_emb`).

We deduce these facts from cyclotomic characters and the known quotient map for H
(`quotient_eq`).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber

open Common

section
attribute [local instance 2000] qAlg

private theorem prolong {K : Type} [Field K] [IsAlgClosed K]
    (ι : H →+* K) (i : H →ₐ[ℚ] AlgebraicClosure ℚ) :
    ∃ j : AlgebraicClosure ℚ →+* K, ∀ x, j (i x) = ι x := by
  let := i.toRingHom.toAlgebra
  have : IsScalarTower ℚ H (AlgebraicClosure ℚ) :=
    IsScalarTower.of_algebraMap_eq fun q => (i.commutes q).symm
  have := Algebra.IsAlgebraic.tower_top (K := ℚ) H (A := AlgebraicClosure ℚ)
  let := ι.toAlgebra
  let j : AlgebraicClosure ℚ →ₐ[H] K := IsAlgClosed.lift
  exact ⟨_, j.commutes⟩

/-- Local version of `quotient_eq`. -/
public theorem image_on_H {K : Type} [Field K] [CharZero K]
    (ι : H →+* AlgebraicClosure K) (g : GalAbs K) (x : H) :
    g (ι x) = ι (rot (ind (cycMod K 11 g)) x) := by
  let i : H →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  obtain ⟨j,hj⟩ := prolong ι i
  let g' := GalAbs.restrict j.toRatAlgHom g
  have h : j (g' (i x)) = g (j (i x)) := GalAbs.restrict_apply j.toRatAlgHom g (i x)
  rw [←hj, ←h, ←GalAbs.quotient_apply, quotient_eq, hj]
  simp only [g', cycMod_galRestrict]

end

private theorem fixes {K : Type} [Field K] [CharZero K]
    (ι : H →+* AlgebraicClosure K) {g : GalAbs K}
    (hg : cycMod K 11 g = 1) (x : H) : g (ι x) = ι x := by
  have p : rot 0 = 1 :=
    mul_left_cancel (a := rot 0) (by rw [mul_one]; exact orbit.mul 0 0)
  rw [image_on_H, hg, Units.val_one, show ind 1 = 0 by rfl, p]; rfl

variable (p : Nat.Primes)

private theorem norm11 (hp : p.val ≠ 11) :
    ‖(↑(11 : ℕ) : ℚ_[p])‖ = 1 := by
  rw [Padic.norm_natCast_eq_one_iff, p.2.coprime_iff_not_dvd]
  exact mt ((show Nat.Prime 11 by decide).dvd_iff_eq p.2.ne_one).mp (Ne.symm hp)

public theorem unram (hp : p.val ≠ 11) (ι : H →+* AlgebraicClosure ℚ_[p])
    (g) (hg : g ∈ localInertia ℚ_[p]) (x : H) :
    g (ι x) = ι x :=
  fixes ι (cycMod_localInertia (norm11 p hp) hg) x

private theorem highImage (hp : p.val = 11) :
    (localInertia ℚ_[p]).map (cycMod ℚ_[p] 11) = ⊤ := by
  have h :=
    index_localInertia_cycMod ℚ_[p] p.val 0
  rw [Module.finrank_self] at h
  have e : p = ⟨11, by decide⟩ := Subtype.ext hp
  subst p
  exact Subgroup.index_eq_one.mp (Nat.eq_one_of_dvd_one h)

public theorem eleven_lift (hp : p.val = 11)
    (ι : H →+* AlgebraicClosure ℚ_[p])
    (u) (hu : u^2 = (11 : AlgebraicClosure ℚ_[p])) (i : Five) :
    ∃ g ∈ localInertia ℚ_[p], g u = u ∧ ∀ x, g (ι x) = ι (rot i x) := by
  let j := 3*i
  let a := Units.mk0 _ (digit_ne j)
  obtain ⟨g,hg,e⟩ : a ∈ (localInertia ℚ_[p]).map (cycMod ℚ_[p] 11) := by
    rw [highImage p hp]
    trivial
  refine ⟨g*g, (localInertia ℚ_[p]).mul_mem hg hg, ?_, ?_⟩
  · change g (g u) = u
    have sq : (g u)^2 = u^2 := by rw [←map_pow, hu, map_ofNat]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
    · rw [h,h]
    · rw [h,map_neg,h,neg_neg]
  · intro x
    change g (g (ι x)) = _
    have ei : j+j=i := (show ∀ i:Five, 3*i+3*i=i by decide) i
    have h : ind (cycMod ℚ_[p] 11 g) = j := by rw [e]; exact ind_digit _
    have h' : rot j * rot j = rot i := by rw [←ei]; exact orbit.mul ..
    rw [image_on_H,image_on_H,h, ←h']
    rfl


private theorem trivial_mod (h : (↑p.val : ZMod 11) = 1) (g : GalAbs ℚ_[p]) :
    cycMod ℚ_[p] 11 g = 1 := by
  have hp : p.val ≠ 11 := fun e => by rw [e, ZMod.natCast_self] at h; exact zero_ne_one h
  refine g.local_induction (P := fun s => cycMod ℚ_[p] 11 s = 1) ?_ ?_ ?_ ?_
  · exact fun τ hτ => cycMod_localInertia (norm11 p hp) hτ
  · apply Units.ext
    rw [cycMod_localFrob (norm11 p hp),
      show Nat.card (LocalRes ℚ_[p]) = p.val from (ratPlace p).card_localRes]
    exact h
  · intro τ υ hτ hυ
    rw [map_mul,hτ,hυ,mul_one]
  · exact (cycMod ℚ_[p] 11).ker.isClosed_of_isOpen (cycMod_open_ker _ _)

public theorem split_emb (h : (↑p.val : ZMod 11) = 1) :
    Nonempty (H →+* ℚ_[p]) := by
  let ι : H →+* AlgebraicClosure ℚ_[p] := (IsAlgClosed.lift (R := ℚ)).toRingHom
  let i := algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])
  have desc (x : H) : ∃ y, i y = ι x :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
      fun g => fixes _ (trivial_mod p h g) x
  choose f hf using desc
  exact ⟨{
    toFun := f
    map_zero' := i.injective (by rw [hf,map_zero,map_zero])
    map_one' := i.injective (by rw [hf,map_one,map_one])
    map_mul' _ _ := i.injective (by rw [hf,map_mul,map_mul,hf,hf])
    map_add' _ _ := i.injective (by rw [hf,map_add,map_add,hf,hf])
  }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
