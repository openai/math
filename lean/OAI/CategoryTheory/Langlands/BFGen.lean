module

public import OAI.NumberTheory.Langlands.BF.BFLoc
public import OAI.NumberTheory.Langlands.GenericBasic

/-!
# Bounded arrows are generic arrows
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

universe u

variable [GenericSeed.{u}] (C : Ac.{u}) [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

theorem gen_inverts : (gen C).Inverts BF.Denom := by
  intro _ _ _ h
  cases h
  exact gen_tau_isIso _ _

@[instance_reducible] def bgen : AF (BF C) (FG C) :=
  (BF.loc C).desc (gen C) (gen_inverts C)

variable {C} {A B : FB C}

@[simp] theorem bgen_bd (f : Mor A B) :
    (bgen C).map ((bd C).map f) = (gen C).map f :=
  (BF.loc C).desc_map (gen C) (gen_inverts C) f

@[simp] theorem bgen_tau (t : ℝ) (X : BF C) :
    (bgen C).map (tau t X) = tau t (bgen C X) :=
  bgen_bd (tau t (BF.rep X))

@[simp] theorem bgen_tauIso (t : ℝ) (X : BF C) :
    (bgen C).map (tauIso t X).hom = (tauIso t (bgen C X)).hom :=
  (bgen C).map_tauIso (fun _ _ => bgen_tau ..) t

theorem bgen_faithful : (bgen C).Faithful := by
  intro X Y f g h
  obtain ⟨t,u,k⟩ := BF.exists_bound (A := BF.rep X) (B := BF.rep Y) (f-g)
  have hz : u = 0 := by
    apply gen_faithful
    rw [AF.map_zero, ← bgen_bd, k, AF.map_seq, AF.map_sub, h, sub_self, Mor.zero_seq]
  apply (tauIso t Y).hom_isIso.cancel_right.mp
  rw [← sub_eq_zero, ← Mor.sub_seq]
  rw [hz, AF.map_zero] at k
  exact k.symm

end OAI.CategoryTheory.Langlands
