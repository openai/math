module

public import OAI.NumberTheory.BSD.C11.C.Inputs.Defs
public import OAI.NumberTheory.BSD.Cat.Tensor

/-!
# Rows in gauge powers

We use axes literally `J × ι` (position × letter axis).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11

open AG AuxGeom ShaFiniteness Stage

variable {J ι ℓ : Type}

/-- Project to one row. -/
def rowMap (j : J) : Map (pow (J × ι)) (pow ι) :=
  .pi (fun i => .proj (j,i))

lemma rowMap_apply (j : J) (x : (pow (J × ι)).K) :
    rowMap j x = atRow x j := rfl

lemma rowMap_track (t : J × ι → Tors) (w : J × ι → ℤ) (j : J) :
    (rowMap j).comp (track t w) = track (atRow t j) (atRow w j) := rfl

/-- Product offset; theta lines and slopes are summed. -/
def Offset.power (O : Offset ι ℓ) (J : Type) [Fintype J] :
    Offset (J × ι) (J → ℓ) where
  theta l := ∑ j, (O.theta (l j)).pull (rowMap j).hom
  slope l w := ∑ j, O.slope (l j) (atRow w j)

/-- Product diagonal endomorphism for a label list. -/
def tensorProj {C : Stage} [C.Tensor] {W : C.Obj}
    (J : Type) [Finite J] (e : ℓ → W.End) (l : J → ℓ) :
    (Obj.tensor (fun _ : J => W)).End :=
  Obj.Hom.tensor (fun j => e (l j))

variable [Fintype J]

lemma Offset.power_slope (O : Offset ι ℓ) (l : J → ℓ) (w : J × ι → ℤ) :
    (O.power J).slope l w = ∑ j, O.slope (l j) (atRow w j) := rfl

lemma Offset.power_on (O : Offset ι ℓ) (l : J → ℓ)
    (t : J × ι → Tors) (w : J × ι → ℤ) :
    (O.power J).on l t w = ∑ j, O.on (l j) (atRow t j) (atRow w j) :=
  map_sum (Line.pullHom (track t w).hom)
    (fun j => (O.theta (l j)).pull (rowMap j).hom) _

variable [Fintype ι]

lemma pair_rows {X : AuxGeom.Shape} (p q : Map X (pow (J × ι))) :
    pair p q = ∑ j, pair ((rowMap j).comp p) ((rowMap j).comp q) := by
  rw [pair, Fintype.sum_prod_type]
  rfl

lemma taut_rows (t : J × ι → Tors) :
    taut t = ∑ j, (taut (atRow t j)).pull (rowMap j).hom := by
  rw [taut, pair_rows]
  apply Finset.sum_congr rfl
  intro j _
  rw [taut, pair_pull, Map.comp_const]
  rfl

lemma fiber_testLine_rows (t : J × ι → Tors) (w : J × ι → ℤ)
    (H : J → Line M.sp) (y : (pow (J × ι)).K) :
    fiber (testLine t w (∑ j, H j)) y =
      ∑ j, fiber (testLine (atRow t j) (atRow w j) (H j)) (atRow y j) := by
  simp_rw [fiber_testLine]
  rw [pair_rows, Finset.sum_add_distrib]
  simp_rw [rowMap_track, Map.comp_const, rowMap_apply]

end OAI.NumberTheory.BSD.C11
