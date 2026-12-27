module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Completions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law.StatementsP8LawArithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KFloor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Compare
public import OAI.NumberTheory.BirchSwinnertonDyer.ModLev

/-!
# Original points in the spec Selmer group
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law

open Common BSDSpec BSDSpec.Abelian BSDSpec.P8.Law BSDSpec.Conductor
open CategoryTheory Filter _root_.Function Function Set

section
variable {F : Type} [Field F] [NumberField F] [Places F] (A : AV F) (p : Nat.Primes)

theorem shaClean_spec : ShaClean A.spec p ↔ NoP A.Sha p := by
  constructor
  · intro h
    let C := Classical.choice (Completions.nonempty F)
    let e := (Sel.toSha A.toGS C).symm
    exact NoP.of_injective (h C) e e.injective
  · intro h C
    exact h.of_injective (Sel.toSha A.toGS C) (Sel.toSha A.toGS C).injective

end

variable (A : AV ℚ) (p : Nat.Primes) (F : Type) [Field F] [NumberField F] [Places F]
  (C : Completions F)

local notation "M" => (A.spec.over F)

def original : A.ShortMW p.val →+ Sel M C ((M).ntors p.val) :=
  let X := A.bc (algebraMap ℚ F)
  ((X.specSelLev C p.val).symm : _ →+ _).comp <|
    (X.selMod p.val).comp (Modn.map p.val (A.extend ℚ F)).toAddMonoidHom

theorem kummer_iff (x : A.pts ℚ) (u : Sel M C ((M).ntors p.val)) :
    Kummer (A := M) (includePts A.spec _ x) u ↔ u = original A p F C (Modn.mk p.val x) := by
  let X := A.bc (algebraMap ℚ F)
  exact (X.specSel_kummer_iff p.val (A.extend ℚ F x) u).trans
    ((X.specSelLev C p.val).eq_symm_apply.symm)

variable [IsGalois ℚ F] (h : NoP (A.pts F) p)
include h

theorem injective_original : Injective (original A p F C) := by
  let X := A.bc (algebraMap ℚ F)
  suffices Injective (Modn.map p.val (A.extend ℚ F)) from
    (X.specSelLev C p.val).symm.injective.comp ((X.injective_selMod _).comp this)
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨x,rfl⟩ := Modn.mk_surjective _ x
  rw [Modn.map_mk, Modn.mk_eq_zero, Modn.mk_eq_zero]
  rintro ⟨z, hz⟩
  have hz' (σ : Gal(F/ℚ)) : σ • z = z := h.injective <| by
    dsimp only
    rw [smul_comm, hz, GS.smul_extend]
  obtain ⟨z,rfl⟩ := A.gal_descend z hz'
  rw [← map_nsmul] at hz
  exact ⟨z, A.extend_injective _ _ hz⟩

theorem card_iff_original :
    Nat.card (Sel M C ((M).ntors p.val)) = p.val ^ A.spec.rank ↔
      Surjective (original A p F C) := by
  have := A.mordellWeil ℚ
  have e : Nat.card (A.ShortMW p.val) = p.val ^ A.spec.rank :=
    Modn.card_of_no_torsion p.val (h.of_injective _ (A.extend_injective ℚ F))
  have i := injective_original A p F C h
  rw [← e]
  constructor
  · intro E
    have := Nat.finite_of_card_ne_zero (E.symm ▸ Nat.card_pos.ne')
    exact ((Nat.bijective_iff_injective_and_card _).mpr ⟨i,E.symm⟩).2
  · exact fun s => (Nat.card_eq_of_bijective _ ⟨i,s⟩).symm

theorem card_iff_kummer :
    Nat.card (Sel M C ((M).ntors p.val)) = p.val ^ A.spec.rank ↔
    ∀ u : Sel M C ((M).ntors p.val), ∃ x, Kummer (A := M) (includePts A.spec _ x) u := by
  rw [card_iff_original A p F C h]
  apply forall_congr'
  intro u
  simp_rw [kummer_iff A p F C]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := Modn.mk_surjective _ x
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law
