module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Scalar.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Unary

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Energy OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Linear KB] [C.Length]
  {V : C.Ob} {I Λ : Type} [Fintype I] [DecidableEq I]
  (g : Grid V I Λ) (A B : Atlas I Λ) (i : Λ)

/-- Cost by lane, in the single EI block. -/
def Atlas.cost : (1 : Beta).Form I := (1 : Beta).form (A.l i)

namespace Atlas

lemma cost_block (j) : A.cost i j = A.l i := rfl

lemma cost_quad (x : I → ℤ) : (A.cost i).quad (fun j ↦ x j) = A.width i x :=
  A.l_ev i x

def costHom (i : Λ) : Atlas I Λ →+ (1 : Beta).Form I :=
  (1 : Beta).form.toLinearMap.toAddMonoidHom.comp (lHom i)

lemma costHom_apply : costHom i A = A.cost i := rfl

@[simp] lemma zero_cost : (0 : Atlas I Λ).cost i = 0 :=
  map_zero (costHom (I := I) i)

@[simp] lemma add_cost : (A + B).cost i = A.cost i + B.cost i := map_add (costHom i) A B
@[simp] lemma sub_cost : (A - B).cost i = A.cost i - B.cost i := map_sub (costHom i) A B
@[simp] lemma neg_cost : (-A).cost i = -A.cost i := map_neg (costHom i) A

lemma nsmul_cost (n : ℕ) : (n • A).cost i = n • A.cost i := map_nsmul (costHom i) n A
lemma zsmul_cost (n : ℤ) : (n • A).cost i = n • A.cost i := map_zsmul (costHom i) n A

lemma sum_cost {J : Type*} (s : Finset J) (f : J → Atlas I Λ) :
    (∑ j ∈ s, f j).cost i = ∑ j ∈ s, (f j).cost i :=
  map_sum (costHom i) f s

end Atlas

namespace Grid

/-- Section degree, single block. -/
def d : Deg C.Cut ((1 : Beta).Form I) where
  Reg Y := ∀ x, (g.delta A x).Reg Y
  deg Y := Classical.epsilon fun D ↦ ∀ x : I → ℤ,
    D.quad (fun i ↦ x i) = (g.delta A x).deg Y

/-- Section degree on the letter lattice. -/
def dLat : Deg (Set.Iic V.full) ((1 : Beta).Form I) := (g.d A).comap Subtype.val

def euler [Fintype Λ] : (1 : Beta).Euler I :=
  ∑ i, len (g.lane.cut {i}) • (A.cost i).Q (A.cost i)

variable {g A}

theorem d_le {Y : C.Cut} (h : (g.d A).Reg Y) : Y ≤ V.full :=
  (h 0).1

variable (g A)

lemma dLat_reg (Y) : (g.dLat A).Reg Y ↔ (g.d A).Reg Y := .rfl
lemma dLat_deg (Y) : (g.dLat A).deg Y = (g.d A).deg Y := rfl

end Grid
end OAI.NumberTheory.BSD.RADCOM.C11
