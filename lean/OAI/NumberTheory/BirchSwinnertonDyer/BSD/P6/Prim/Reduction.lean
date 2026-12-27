module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Places
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGlobal

/-!
# Arithmetic recovery: good primes and residues
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

open NumberField

section

variable [Plate]

theorem isIntegral_gField (x : gField) :
    IsIntegral ℤ x ↔ ∃ z, gVal z = x := by
  rw [← isIntegral_algebraMap_iff (A := gField) (B := Qa)]
  refine (gEmbed_order _ x.property).trans ?_
  exact exists_congr fun _ => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

def gOrder : Gauss ℤ →+* 𝓞 gField :=
  gVal.codRestrict _ fun x => (isIntegral_gField _).mpr ⟨x,rfl⟩

@[simp] theorem val_gOrder (x : Gauss ℤ) : (gOrder x : gField) = gVal x := rfl

theorem gOrder_surjective : Function.Surjective gOrder := by
  rintro ⟨x,h⟩
  obtain ⟨z,rfl⟩ := (isIntegral_gField x).mp h
  exact ⟨z,rfl⟩

theorem quotient_smul_gOrder (x : Gauss ℤ) {σ : GalAbs ℚ} (hs : σ ∉ gSub) :
    GalAbs.quotient gField.val σ • gOrder x = gOrder (star x) := by
  refine Subtype.ext (gField.val.injective ((GalAbs.quotient_apply _ σ (gVal x)).trans ?_))
  exact ((gEmbed_skew σ x).symm.trans (by rw [skew_neg hs]; rfl))

end

namespace Recover

variable [Palette] {q : Primes}

theorem delta_unit (hq : Sound q) : IsUnit (gDelta : Gd q) := by
  rw [← gCast_gDelta,isUnit_gCast_mod_norm, Nat.coprime_comm, q.prop.coprime_iff_not_dvd]
  let w := sheet q 1
  intro hd
  have h : (gNorm gDelta : 𝓞 gField) ∈ w.asIdeal :=
    (w.natCast_mem _).mpr (by rwa [p_sheet])
  rw [← map_natCast gOrder, gNorm_in, star_gDelta, mul_neg, map_neg,map_mul,
    neg_mem_iff] at h
  have dm : gOrder gDelta ∈ w.asIdeal :=
    or_self_iff.mp ((inferInstance : w.asIdeal.IsPrime).mem_or_mem h)
  have hj : GalAbs.quotient gField.val qbarConj ∈ w.inertiaOver ℚ := by
    intro x
    obtain ⟨x,rfl⟩ := gOrder_surjective x
    rw [quotient_smul_gOrder _ conj_not_mem, ← map_sub,
      show star x - x = -(x.im : Gauss ℤ) * gDelta by ext <;> simp <;> ring, map_mul]
    exact Ideal.mul_mem_left _ _ dm
  rw [Subgroup.card_eq_one.mp ((w.card_inertiaOver ℚ).trans
    (unramified q hq w (p_sheet ..))), Subgroup.mem_bot] at hj
  apply conj_not_mem
  rw [mem_gSub]
  have t := GalAbs.quotient_apply gField.val qbarConj ⟨gQa,gQa_mem⟩
  rw [hj] at t
  exact t.symm

theorem pow_inert (h : IsInert q) (x : Gd q) : x ^ q.val = star x := by
  let w := (ratPlace q).over gField.val
  have hw : w.p = q := by rw [← FPlace.p_below ℚ, FPlace.below_over]; rfl
  let m := Ideal.Quotient.mk w.asIdeal
  let f := (gCast (ZMod q)).liftOfSurjective (gCast_mod_surjective _)
    ⟨m.comp gOrder, fun z hz => by
      obtain ⟨z,rfl⟩ := (gCast_mod_eq_zero _).mp hz
      rw [RingHom.mem_ker,RingHom.comp_apply, map_mul,map_natCast,map_mul,
        show m (q.val : 𝓞 gField) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
          ((w.natCast_mem _).mpr (hw ▸ dvd_rfl)),
        zero_mul]⟩
  have fc (z) : f (gCast _ z) = m (gOrder z) := by
    change (f.comp (gCast _)) z = _
    rw [RingHom.liftOfSurjective_comp]
    rfl
  have fs : Function.Surjective f := by
    intro y
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨z,rfl⟩ := gOrder_surjective z
    exact ⟨_,fc z⟩
  have := Finite.of_surjective _ fs
  obtain ⟨e⟩ : Nonempty (Gd q ≃ 𝓞 gField ⧸ w.asIdeal) :=
    Finite.card_eq.mp (by
      change _ = Ideal.absNorm w.asIdeal
      rw [card_Gd, ← w.q_eq, w.q_eq_p_pow, hw,
        (degree_inert q h w hw).1])
  obtain ⟨z,rfl⟩ := gCast_mod_surjective _ x
  symm
  apply (Finite.injective_iff_surjective_of_equiv e).mpr fs
  rw [← gCast_star,map_pow,fc,fc, ← map_pow, ← sub_eq_zero, ← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have hf := (ratPlace q).quotient_arithFrob_spec gField.val
  rw [FPlace.isArithFrobAt_iff, FPlace.below_over] at hf
  specialize hf (gOrder z)
  rw [quotient_smul_gOrder _ h.frob] at hf
  exact hf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Recover
