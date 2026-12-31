module

public import OAI.GroupTheory.Langlands.Global
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Packet

/-! # Finite discrete GS modules and coats -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX

open GroupTheory.Langlands

open Function

open GC (GMod)

variable {S : Finset VPlace}

abbrev coat (A : GMod (GS S)) [Finite A] [DiscreteTopology A] : Coat S where
  M := Coef.of A
  dye g := A.ρ (GS.pi S g)
  good := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · have lc : IsLocallyConstant (fun g x ↦ A.ρ (GS.pi S g) x) :=
        (IsLocallyConstant.iff_continuous _).mpr (continuous_pi
          (fun _ ↦ A.continuous_act_comp (map_continuous _) continuous_const))
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g
      exact (lc.eventually_eq g).mono fun _ h ↦ AddMonoidHom.ext (congrFun h)
    · intro x
      rw [map_one]
      exact A.act_one _
    · intro g h x
      rw [map_mul]
      exact A.act_mul ..
    · intro q h τ ht x
      have e := GS.loc_inertia S q h ht
      change A.ρ (GS.loc S _ τ) x = _
      rw [e]
      exact A.act_one _

lemma maps {A B : GMod (GS S)} [Finite A] [DiscreteTopology A] [Finite B] [DiscreteTopology B]
    (f : GMod.Hom A B) : (coat A).dye.Maps (coat B).dye f.f :=
  fun _ _ ↦ f.comm ..

lemma coat_exists (M : Coat S) :
    ∃ (A : GMod (GS S)) (_ : Finite A) (_ : DiscreteTopology A), coat A = M := by
  let : TopologicalSpace M.M := ⊥
  let : DiscreteTopology M.M := ⟨rfl⟩
  let B : GMod (AbsGal ℚ) := {
    carrier := M.M
    ρ := M.dye
    act_one := M.good.one
    act_mul := M.good.mul
    continuous_act := by
      have h : IsLocallyConstant (Prod.snd : AbsGal ℚ × M.M → M.M) :=
        (IsLocallyConstant.iff_continuous _).mpr continuous_snd
      exact (((M.good.locallyConstant.comp_continuous continuous_fst).prodMk h).comp
        (fun z ↦ z.1 z.2)).continuous }
  have d : GS.Descends S B := (GS.descends_iff ..).mpr M.good.unram
  refine ⟨d.down, inferInstance, inferInstance, ?_⟩
  have e : (coat d.down).dye = M.dye := funext fun g ↦ AddMonoidHom.ext (d.down_act g)
  exact (show ∀ (a b : Dye M.M) (ha hb), a = b →
      (⟨M.M,a,ha⟩ : Coat S) = ⟨M.M,b,hb⟩ by rintro _ _ _ _ rfl; rfl)
    _ _ (coat d.down).good M.good e

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX
