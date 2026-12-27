module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Margin.Chips
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.Formula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Bearings.Gauss
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ComparatorTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Models.Transport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Stage
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Criterion

/-!
# Simple zeros for A and for F'
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Margin

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSDSpec.Quintic BSDSpec.Quintic.Margins
open Common CategoryTheory Wheel

attribute [local instance] quad field

open Opening hiding L

attribute [local instance] Opening.field

open BSDSpec.P8 _root_.Representation Representation
attribute [local instance] AV.fg

local notation "G₅" => Gal(H/ℚ)
local notation "κ" => Opening.labeling

def wrap (j : Five) : Representation ℂ G₅ ℂ where
  toFun g := z (-j * (κ g).toAdd) • 1
  map_one' := by simp
  map_mul' := by simp [mul_add,z.map_add_eq_mul,smul_smul,mul_comm]

variable (E : AV ℚ)

def copies (j) := E.twistMultiplicity 1 (wrap j)

lemma primitive {i} (h : i ≠ 0) : IsPrimitiveRoot (z i) 5 :=
  by simpa only [orderOf_eq_prime (z_five i) (z_ne_one h)] using IsPrimitiveRoot.orderOf (z i)

lemma note (j g) : (wrap j).character g = z (-j * (κ g).toAdd) := by
  change LinearMap.trace ℂ ℂ (z _ • (1 : Module.End ℂ ℂ)) = _
  rw [map_smul,LinearMap.trace_one]
  simp

lemma common {i j} (hi : i ≠ 0) (hj : j ≠ 0) : copies E i = copies E j := by
  obtain ⟨g,hg⟩ := Bearings.primitive_auto
    (primitive (neg_ne_zero.mpr hj)) (primitive (neg_ne_zero.mpr hi))
  have h (k a : Five) : z (k*a) = z k ^ a.val := by
    rw [z_pow,ZMod.natCast_zmod_val,mul_comm]
  have := Models.move_multiplicity E 1 (wrap j) (wrap i) g.toRingHom fun σ => by
    rw [note,note,h,h,map_pow,← hg]; rfl
  rwa [map_one] at this

lemma size : Nat.card G₅ = 5 := (IsGalois.card_aut_eq_finrank ..).trans finrank_H

open scoped Classical in
lemma sum_note (g) : ∑ j, (wrap j).character g = if g = 1 then 5 else 0 := by
  simp_rw [note, neg_mul, ← mul_neg]
  rw [z,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar 5)]
  simp [ZMod.card]

local instance : Fintype G₅ := Fintype.ofFinite _

lemma count (j) :
    (copies E j : ℂ) = (Nat.card G₅ : ℂ)⁻¹ *
      ∑ g, (E.ptsRep ℂ H).character g * (wrap j).character g⁻¹ := by
  rw [copies, AV.twistMultiplicity_one, character_hom_dim]

lemma total_count :
    ∑ j, copies E j = (E.bc (algebraMap ℚ H)).rank := by
  classical
  have h : (E.ptsRep ℂ H).character 1 = (E.bc (algebraMap ℚ H)).rank := by
    rw [character,map_one,LinearMap.trace_one]
    exact congrArg _ ((E.bc (algebraMap ℚ H)).finrank_tensor_pts ℂ)
  apply_fun (Nat.cast : ℕ → ℂ)
  · rw [Nat.cast_sum]
    simp_rw [count]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_note]
    rw [size]
    simp [h]; ring
  · exact Nat.cast_injective

lemma origin_count : copies E 0 = E.rank := by
  let G := E.ptsRep ℂ H
  have e : G.invariants = (G.pull (⊤ : Subgroup G₅).subtype).invariants :=
    Submodule.ext fun _ => ⟨fun h g => h g, fun h g => h ⟨g,trivial⟩⟩
  have : copies E 0 = Module.finrank ℂ G.invariants :=
    Nat.cast_injective (R := ℂ) (by rw [count,← character_invariants_dim]; simp [note,G])
  rw [this,e,Rational.fixed_rank,IsGalois.fixedField_top]
  let i := IntermediateField.botEquiv ℚ H
  exact AV.rank_congr _ _ { E.mapPts i.toAlgHom with
    invFun := E.mapPts i.symm.toAlgHom
    left_inv := by intro; simp [GS.mapPts_mapPts]
    right_inv := by intro; simp [GS.mapPts_mapPts] }

lemma simple (gain : (E.bc (algebraMap ℚ H)).rank = E.rank + 4) :
    Simple fieldData E.spec := by
  refine ⟨gain, wrap, fun j a x => ?_, fun j hj => ?_⟩
  · change z (-j * rot.symm (rot a)) * x = _
    rw [Equiv.symm_apply_apply,Opening.weight]
  · have one : copies E j = 1 := by
      have h := (total_count E).trans gain
      have h' : ∑ k ∈ Finset.univ.erase 0, copies E k = 4 * copies E j := by
        rw [Finset.sum_congr rfl (fun k hk => common E (Finset.mem_erase.mp hk).1 hj),
          Finset.sum_const]
        rfl
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0),h',origin_count] at h
      omega
    have eq : BSDSpec.P8.multiplicity E.spec 1 (wrap j) = 1 := by
      rw [multiplicity_eq,map_one]
      exact one
    refine ⟨eq,fun art => ?_⟩
    have h := art E.spec 1 (wrap j) E.spec_isAV .one
    obtain ⟨D₀,v⟩ := h.existsUnique.exists
    refine ⟨_,v,?_⟩
    rw [←eq]; exact (h.leading _ v).exists

public lemma simple_twist (four : B.rank = 4) : Simple fieldData F'.spec := by
  apply simple
  rw [← four]
  exact (AV.rank_congr _ Y.X (evalPts F' κ cc.emb).symm).trans Y.absolute.rank_eq

public lemma simple_A : Simple fieldData A.spec := by
  let l : (Five → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun w => ∑ i, w i
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum] }
  have hi : Function.Surjective l := fun a => ⟨Pi.single 0 a, by simp [l]⟩
  have e : Function.Exact n.toIntLinearMap l := fun w => (range_n w).symm
  have r := l.ker.finrank_quotient_add_finrank
  rw [(l.quotKerEquivOfSurjective hi).finrank_eq,
    e.linearMap_ker_eq,LinearMap.finrank_range_of_inj (f := n.toIntLinearMap) n_inj,
    Module.finrank_self,Module.finrank_fintype_fun_eq_card,ZMod.card] at r
  have : Subsingleton (A.pts ℚ) := ⟨fun x y => (empty x).trans (empty y).symm⟩
  apply simple
  change Module.finrank ℤ (A.pts H) = Module.finrank ℤ (A.pts ℚ) + 4
  rw [Module.finrank_zero_of_subsingleton (M := A.pts ℚ)]
  exact Nat.add_left_cancel (n := 1) r

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Margin
