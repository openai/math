module

public import OAI.NumberTheory.Langlands.WideA.TensorWide
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat

/-!
# Categories obtained by restricting generic arrows between bundles

For constructing categories on bundles with arrows required e.g. bounded at
a given place or by a given family of twists. If one allows all integral arrows,
the structural maps are automatically in, so one just has to check closure under
composition, addition and tensor product.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

structure ArrowClass (R : Arith) where
  allows (A B : R.Bundle) : Mor A.gen B.gen → Prop
  integral : ∀ ⦃A B : R.Bundle⦄ ⦃f⦄, A.Integral B f → allows A B f
  seq : ∀ ⦃A B C f g⦄, allows A B f → allows B C g → allows A C (f ≫ₐ g)
  add : ∀ ⦃A B f g⦄, allows A B f → allows A B g → allows A B (f + g)
  tensor : ∀ ⦃A B C D f g⦄, allows A C f → allows B D g →
    allows (A.tensor B) (C.tensor D) (f ⊗ₐ g)

namespace ArrowClass

open CategoryTheory.Langlands

variable {R : Arith} (S : ArrowClass R)

theorem allows_map (A B : R.Bundle) (f : Mor A.obj B.obj) :
    S.allows A B (A.map B f) := S.integral (A.integral_map ..)

theorem neg {A B f} (hf : S.allows A B f) : S.allows A B (-f) := by
  simpa using S.seq hf (S.allows_map B B (-aid _))

def wide : WideA R.GB where
  allows {A B} := S.allows A B
  zero A B := S.integral (Bundle.integral_zero A B)
  neg _ _ _ h := S.neg h
  add _ _ _ _ h k := S.add h k
  seq _ _ _ _ _ h k := S.seq h k
  id A := S.integral (Bundle.integral_aid A)
  fst A B := S.integral ⟨_, Bundle.map_fst A B⟩
  snd A B := S.integral ⟨_, Bundle.map_snd A B⟩
  inl A B := S.integral ⟨_, Bundle.map_inl A B⟩
  inr A B := S.integral ⟨_, Bundle.map_inr A B⟩

abbrev cat : Ac := S.wide.cat

instance : S.wide.TensorClosed where
  map _ _ _ _ _ _ h k := S.tensor h k
  assoc A B C := ⟨S.integral ⟨_, Bundle.map_tAssoc_hom A B C⟩,
    S.integral ⟨_, Bundle.map_tAssoc_inv A B C⟩⟩
  braid A B := ⟨S.integral ⟨_, Bundle.map_tBraid_hom A B⟩,
    S.integral ⟨_, Bundle.map_tBraid_inv A B⟩⟩
  lunit A := ⟨S.integral ⟨_, Bundle.map_tLUnit_hom A⟩,
    S.integral ⟨_, Bundle.map_tLUnit_inv A⟩⟩
  runit A := ⟨S.integral ⟨_, Bundle.map_tRUnit_hom A⟩,
    S.integral ⟨_, Bundle.map_tRUnit_inv A⟩⟩

/-- Inclusion of integral arrows. -/
def incl : AF R.B S.cat :=
  S.wide.lift R.weaken (fun {A B} f => S.allows_map A B f)

/-- Generic fiber on this category. -/
def gen : AF S.cat R.G :=
  S.wide.incl.seq R.gb

def genT : TFun S.cat R.G where
  toAF := S.gen
  mul _ _ := IsoA.refl _
  unit := IsoA.refl _
  mul_nat _ _ := by apply StrictTFun.mul_nat; rfl
  assoc _ _ _ := by apply StrictTFun.assoc; rfl
  braid _ _ := by apply StrictTFun.braid; rfl
  lunit _ := by apply StrictTFun.lunit; rfl
  runit _ := by apply StrictTFun.runit; rfl

def inclT : TFun R.B S.cat where
  toAF := S.incl
  mul _ _ := IsoA.refl _
  unit := IsoA.refl _
  mul_nat := by
    intro A C B D f g
    apply StrictTFun.mul_nat
    exact S.wide.faithful (Bundle.map_tensor A B C D f g)
  assoc A B C := by
    apply StrictTFun.assoc
    exact S.wide.faithful (Bundle.map_tAssoc_hom A B C)
  braid A B := by
    apply StrictTFun.braid
    exact S.wide.faithful (Bundle.map_tBraid_hom A B)
  lunit A := by
    apply StrictTFun.lunit
    exact S.wide.faithful (Bundle.map_tLUnit_hom A)
  runit A := by
    apply StrictTFun.runit
    exact S.wide.faithful (Bundle.map_tRUnit_hom A)

instance : QLinear S.wide.cat where
  isIso_nsmul_aid X n hn := by
    let A : R.B := X
    have h := S.incl.map_isIso (QLinear.isIso_nsmul_aid A n hn)
    have e : S.incl.map (n • aid A) = n • S.incl.map (aid A) :=
      map_nsmul (S.incl.mapHom A A) n (aid A)
    rw [e, AF.map_aid] at h
    exact h

end ArrowClass
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
