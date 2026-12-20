module

public import OAI.NumberTheory.BSD.Central.Arith.Defs
public import OAI.NumberTheory.BSD.C03.Coord.More
import OAI.NumberTheory.BSD.C03.Coord.Global
import OAI.NumberTheory.BSD.C03.Lit.Consequences
import OAI.NumberTheory.BSD.C03.Faithful
import OAI.NumberTheory.BSD.Cat.Mat.Scalars

/-!
# Arithmetic constants

With coordinates, there are uncountably many integral scalars with unit
differences. With full coordinates, the unit admits the algebraic numbers;
this action induces the algebraic linear structure used throughout.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD
open ShaFiniteness Stage Filter Lit Lit.Space

namespace AC.Coord
variable {A : AC} [A.Tensor] (c : A.Coord ⊤)

theorem cost_alg (r : Kalg) :
    (Mat.scalar .unit (fun _ => (r : ℂ))).Cost (0 : Budget ⊤) :=
  Mat.cost_const trivial r.property

theorem good_alg (r : Kalg) (X) :
    (Mat.scalar X (fun _ => (r : ℂ))).Good ⊤ :=
  (cost_alg r).scalar.good rfl

def algMap : Kalg →+* A.unit.End where
  toFun r := (c.integral_scalar (cost_alg r)).lift
  map_zero' := Bundle.Hom.ext_fiber c.scalar_zero
  map_one' := Bundle.Hom.ext_fiber c.scalar_one
  map_add' r s := Bundle.Hom.ext_fiber (c.scalar_add (good_alg r _) (good_alg s _))
  map_mul' r s := Bundle.Hom.ext_fiber (c.scalar_mul (good_alg r _) (good_alg s _))

def klin : A.KLin Kalg :=
  KLin.ofUnit (A.unit.objEnd.comp c.algMap)

theorem klin_map_unit : c.klin.map A.unit = c.algMap := by
  ext r : 1
  apply Bundle.Hom.ext
  change c.klin.C.map A.C.unit r = _
  rw [klin, KLin.ofUnit_map]
  rfl

theorem klin_map_scalar (r : Kalg) :
    c.klin.G.map A.G.unit r = c.scalar (fun _ => (r : ℂ)) := by
  change (c.klin.map A.unit r).fiber = _
  rw [klin_map_unit]
  rfl

theorem map_scalar_alg (X) (r : Kalg) :
    c.map (.scalar X fun _ => (r : ℂ)) = c.klin.G.map (c.obj X).fiber r := by
  ext a
  obtain ⟨b,rfl⟩ := (c.obj X).fiber.unitLeft.bijective.2 a
  rw [← c.klin.G.comm_apply, c.klin.G.map_tens, klin_map_scalar]
  exact DFunLike.congr_fun (c.map_scalar_unitLeft (good_alg r _) X) b

private def floors (r : ℝ) (D : ℕ+) : ℂ := (⌊r * (D.val : ℝ)⌋ : ℤ)

private theorem floors_ne {x y : ℝ} (h : x ≠ y) :
    ∀ᶠ D in dlarge, floors x D ≠ floors y D := by
  wlog hlt : x < y
  · exact (this h.symm (lt_of_le_of_ne (le_of_not_gt hlt) h.symm)).mono fun _ hi => hi.symm
  have ht : Tendsto (fun D : ℕ+ => (D.val : ℝ)) dlarge atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_PNat_val_atTop_atTop.mono_left dlarge_le_atTop)
  filter_upwards [ht.eventually (eventually_ge_atTop (1 / (y - x)))] with D hD he
  have gap := (div_le_iff₀ (sub_pos.mpr hlt)).mp hD
  have he' : ⌊x * (D.val : ℝ)⌋ = ⌊y * (D.val : ℝ)⌋ := Int.cast_injective he
  have hlo := Int.floor_le (x * (D.val : ℝ))
  rw [he'] at hlo
  linarith [Int.lt_floor_add_one (y * (D.val : ℝ))]

theorem exists_scalars {Ω} (c : A.Coord Ω) :
    ∃ f : ℝ → A.C.unit.End, Pairwise fun x y => IsUnit (f x - f y) := by
  have cost (r) : (Mat.scalar .unit (floors r)).Cost (0 : Budget Ω) := Mat.cost_floor r
  have good (r) := (cost r).good (Ω := Ω) rfl
  let f (r : ℝ) : A.unit.End := (c.integral_scalar (cost r)).lift
  refine ⟨fun r => (f r).obj, ?_⟩
  intro x y h
  rw [Obj.Hom.isUnit_iff_bijective]
  apply Bundle.Hom.bijective_obj (f x - f y) _ le_rfl
  change Function.Bijective ⇑(c.scalar (floors x) - c.scalar (floors y))
  rw [← c.scalar_sub (good x) (good y)]
  have g : (Mat.scalar .unit (floors x - floors y)).Good Ω := by
    rw [Mat.scalar_sub]
    exact (good x).sub (good y)
  exact c.scalar_bijective g (((floors_ne h).filter_mono c.large).mono fun _ hi =>
    sub_ne_zero.mpr hi)

end AC.Coord

theorem ArithSys.exists_scalars (S : ArithSys) :
    ∃ f : ℝ → S.A.C.unit.End, Pairwise fun x y => IsUnit (f x - f y) :=
  S.coord.exists_scalars

end OAI.NumberTheory.BSD
