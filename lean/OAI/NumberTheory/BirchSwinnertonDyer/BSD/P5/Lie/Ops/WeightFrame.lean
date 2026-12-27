module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.WeightDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightDefs

/-!
# Free matrix category

The free finite modules over the real operator ring, as a cost category.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops

open CategoryTheory P3.Vol

variable {p : Nat.Primes}

/-- A free finite module over `O.R`. -/
structure Frame (O : Ops p) where
  idx : Type
  [finite : Finite idx]

attribute [instance] Frame.finite

namespace Frame

variable {O : Ops p}

open scoped Classical

local instance (x : Frame O) : Fintype x.idx := Fintype.ofFinite _

instance : Category (Frame O) where
  Hom x y := Matrix y.idx x.idx O.R
  id _ := 1
  comp X Y := Y * X
  id_comp := Matrix.mul_one
  comp_id := Matrix.one_mul
  assoc X Y Z := (Matrix.mul_assoc Z Y X).symm

instance : Preadditive (Frame O) where
  homGroup x y := inferInstanceAs (AddCommGroup (Matrix y.idx x.idx O.R))
  add_comp _ _ _ X Y Z := Matrix.mul_add Z X Y
  comp_add _ _ _ X Y Z := Matrix.add_mul Y Z X

instance : Linear ℝ (Frame O) where
  homModule x y := inferInstanceAs (Module ℝ (Matrix y.idx x.idx O.R))
  smul_comp _ _ _ r X Y := Matrix.mul_smul Y r X
  comp_smul _ _ _ X r Y := Matrix.smul_mul r Y X

variable [O.Laws] [O.Complete]

instance : CostCat (Frame O) where
  ocost := O.cost
  ocost_zero := Laws.cost_zero
  ocost_neg := Laws.cost_neg
  ocost_add X Y := Laws.cost_add X Y
  ocost_comp {x y z} X Y s t := by
    rw [add_comm, add_comm (O.cost X s)]
    exact Laws.cost_mul Y X t s
  ocost_id x _ ht := by
    apply nonpos_iff_eq_zero.mp
    refine (Laws.cost_mono _ ht).trans (Laws.cost_wire ?_).le
    intro i
    exact .inr ⟨i, fun j => by
      change (1 : Matrix x.idx x.idx O.R) i j = _
      simp only [Matrix.one_apply, eq_comm]⟩
  ocost_mono := Laws.cost_mono
  ocost_sep := Complete.cost_sep
  ocost_tendsto := Complete.cost_tendsto
  ocost_series := Complete.cost_series

instance : CostLinear ℝ (Frame O) where
  ocost_smul r X _ _ h := Laws.cost_smul (r := r) X h

end Frame

variable (O : Ops p)

def frame (a : Type) [Finite a] : Frame O := ⟨a⟩

variable {a b c : Type} [Finite a] [Finite c]

def arrow [Finite b] : Matrix a b O.R ≃ₗ[ℝ] (O.frame b ⟶ O.frame a) :=
  LinearEquiv.refl _ _

lemma arrow_mul [bt : Fintype b] (X : Matrix a b O.R) (Y : Matrix b c O.R) :
    O.arrow (X * Y) = O.arrow Y ≫ O.arrow X := by
  let fb : Finite b := inferInstance
  have : bt = @Fintype.ofFinite b fb := Subsingleton.elim ..
  rw [this]
  rfl

variable {O}
lemma weight_iff [O.Laws] [O.Complete] {I : Type*}
    {a b : I → Type} [∀ i, Finite (a i)] [∀ i, Finite (b i)]
    {u w : I → ℝ} {X : ∀ i, Matrix (a i) (b i) O.R} :
    O.Weight u w X ↔ P3.Vol.Weight u w (fun i => O.arrow (X i)) :=
  by rw [P3.Vol.weight_iff]; rfl

alias ⟨Weight.arrow, Weight.of_arrow⟩ := weight_iff

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops
