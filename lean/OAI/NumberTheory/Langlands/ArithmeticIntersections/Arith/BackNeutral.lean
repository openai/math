module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedNeutrals
public import OAI.NumberTheory.Langlands.ETFun.Retracts.ERetractsStage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralFunctor

/-!
# Returning neutrals to the based part
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


variable {R S : Arith}

open Filter

variable [R.NeutralTensor] [S.NeutralTensor] {I : Type} {l : Filter I}
  {F : TFun R.N S.N} (m : EMeasuredRetract l F)

@[instance_reducible]
def backETFun : ETFun l S.N R.based.N where
  obj X i := toBasedN (m.g X i)
  map f := m.g.map f
  map_aid := m.g.map_aid
  map_seq := m.g.map_seq
  map_add := m.g.map_add
  mul := m.g.mul
  unit := m.g.unit
  iso_mul X Y := (m.g.iso_mul X Y).mono fun _ h => by
    obtain ⟨f,h,k⟩ := h; exact ⟨f,h,k⟩
  iso_unit := m.g.iso_unit.mono fun _ h => by
    obtain ⟨f,h,k⟩ := h; exact ⟨f,h,k⟩
  mul_nat := m.g.mul_nat
  assoc := m.g.assoc
  braid := m.g.braid
  lunit := m.g.lunit
  runit := m.g.runit

def backReturn : EMeasuredRetract l
    ((unbase_strong (R := R)).neutral.seq F) where
  g := backETFun m
  exact := fun _ _ _ _ _ h => (m.exact h).mono fun _ e => R.baseNeutrals_scales.exact e
  length := m.length
  ret := {
    back X := m.ret.back (unbase_strong.neutral X)
    iso X := (m.ret.iso (unbase_strong.neutral X)).mono fun _ h => by
      obtain ⟨f,h,k⟩ := h; exact ⟨f,h,k⟩
    natural f := m.ret.natural (unbase_strong.neutral.map f)
    mul X Y := by
      let U := (unbase_strong (R := R)).neutral
      change ∀ᶠ i in l, m.g.mul _ _ i ≫ₐ
        m.g.map ((F.mul _ _).hom ≫ₐ F.map (U.mul X Y).hom) i ≫ₐ
        m.ret.back _ i = _
      filter_upwards [m.g.map_seq (F.mul _ _).hom (F.map (U.mul X Y).hom),
        m.ret.natural (U.mul X Y).hom, m.ret.mul (U X) (U Y)] with i e h k
      rw [e, Mor.seq_assoc, h, raₐ% k]
      exact Mor.seq_aid (m.ret.back (U X) i ⊗ₐ m.ret.back (U Y) i)
    unit := by
      let U := (unbase_strong (R := R)).neutral
      change ∀ᶠ i in l, m.g.unit i ≫ₐ
        m.g.map (F.unit.hom ≫ₐ F.map U.unit.hom) i ≫ₐ
        m.ret.back _ i = U.unit.hom
      filter_upwards [m.g.map_seq F.unit.hom (F.map U.unit.hom),
        m.ret.natural U.unit.hom, m.ret.unit] with i e h k
      rw [e, Mor.seq_assoc, h, raₐ% k]
  }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
