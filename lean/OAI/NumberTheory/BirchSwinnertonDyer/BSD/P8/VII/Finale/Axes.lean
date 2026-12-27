module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale.Stage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ops

/-!
# The axes give a basis over the residue field
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale

open Common BSDSpec BSDSpec.Abelian BSDSpec.Conductor BSDSpec.P8.VII
open _root_.CategoryTheory CategoryTheory Filter _root_.Function Function Set

variable (J : AV ℚ) {F : Type} [Field F] [NumberField F]
local notation "B" => J.bc (algebraMap ℚ F)

private lemma bare (M : Type) [AddCommGroup M] [IsAddTorsionFree M] :
    Bijective (project (M := M)) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr (fun x h => ?_), QuotientAddGroup.mk'_surjective _⟩
  have hx : x ∈ Submodule.torsion ℤ M :=
    (QuotientAddGroup.eq_zero_iff _).mp h
  obtain ⟨⟨n,hn⟩,e⟩ := (Submodule.mem_torsion_iff _).mp hx
  exact (smul_eq_zero.mp (show n • x = 0 from e)).resolve_left (nonZeroDivisors.ne_zero hn)

private lemma bound [IsGalois ℚ F] :
    Fintype.card (Chars F ℚ) ≤ Module.finrank ℚ F := by
  let f (χ : Chars F ℚ) := (Units.coeHom _).comp χ
  have inj : Injective f := fun _ _ e => MonoidHom.ext fun x => Units.ext (DFunLike.congr_fun e x)
  have h := ((linearIndependent_monoidHom _ _).comp f inj).fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card (α := Gal(F/ℚ)),
    IsGalois.card_aut_eq_finrank] at h
  exact h

lemma axes [IsGalois ℚ F] (T : Twists J.spec F) (y : ∀ j, (T j).«B».rational)
    (gen : ∀ j, Generates (y j))
    (reg : Regular J.spec F)
    (free : IsAddTorsionFree ((B).pts F)) (p : Nat.Primes) (lt : Nat.card Gal(F/ℚ) < p.val) :
    ∃ b : Module.Basis (Chars F ℚ) (ZMod p.val) ((B).ShortMW p.val),
      ∀ j, b j = Modn.mk _ ((T j).embed (y j)) := by
  let pr := AddEquiv.ofBijective _ (bare ((B).pts F))
  let f := Modn.mk (A := (B).pts F) p.val
  let v j := f ((T j).embed (y j))
  let S := Submodule.span (ZMod p.val) (range v)
  have e : E (orbit J.spec F) ≤ S.toAddSubgroup.comap (f.comp pr.symm.toAddMonoidHom) := by
    refine iSup_le fun j => ?_
    rw [← (reg.twists (T j)).2.2.2]
    rintro _ ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    change f (pr.symm (pr ((T j).embed z))) ∈ S
    obtain ⟨n,rfl⟩ := (gen j).ge (AddSubgroup.mem_top z)
    rw [pr.symm_apply_apply, map_zsmul,map_zsmul]
    exact S.toAddSubgroup.zsmul_mem (Submodule.subset_span ⟨j,rfl⟩) _
  have top : ⊤ ≤ S := by
    rintro x -
    obtain ⟨z,rfl⟩ := Modn.mk_surjective _ x
    have h : f (pr.symm (Nat.card Gal(F/ℚ) • pr z)) ∈ S := e (reg.lattice.multiple _)
    have ne : (Nat.card Gal(F/ℚ) : ZMod p.val) ≠ 0 :=
      (ZMod.natCast_eq_zero_iff ..).not.mpr (Nat.not_dvd_of_pos_of_lt Nat.card_pos lt)
    exact (S.smul_mem_iff ne).mp (by rw [Nat.cast_smul_eq_nsmul]; simpa using h)
  have rank : (B).rank = Module.finrank ℚ F := reg.rank
  have li : LinearIndependent (ZMod p.val) v := by
    apply linearIndependent_of_top_le_span_of_card_le_finrank top
    rw [AV.finrank_shortMW, rank]
    · exact bound
    exact fun x h => (smul_eq_zero.mp h).resolve_left p.prop.ne_zero
  exact ⟨Module.Basis.mk li top, Module.Basis.mk_apply li top⟩

lemma rigid {e} (h : First J.spec e) (u : J.HomOver J.toGS F) : ∃ n : ℤ, u = n • 𝟙 _ := by
  let i : F →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  obtain ⟨n,en,-⟩ := h.endos (u.mapOver i).spec
  refine ⟨n, GS.mapOver_injective i ?_⟩
  dsimp only
  rw [GS.NatHom.zsmul_mapOver, GS.NatHom.id_mapOver]
  exact GS.spec_injective en

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale
