module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.ArenaCore
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
namespace Modular
open scoped UpperHalfPlane MatrixGroups

instance : Surface ℍ where
  atlas := {UpperHalfPlane.ofComplex}
  cover _ := ⟨_, rfl, trivial⟩
  compat := by
    rintro c rfl d rfl z hz _
    refine analyticAt_id.congr ?_
    filter_upwards [UpperHalfPlane.ofComplex.open_source.mem_nhds hz] with w hw using (UpperHalfPlane.ofComplex.left_inv hw).symm

def chart : Chart ℍ := Surface.patch (c:=UpperHalfPlane.ofComplex) rfl

@[simp] lemma coe_chart : (chart : ℂ → ℍ) = UpperHalfPlane.ofComplex := rfl
@[simp] lemma coe_chart_symm : (chart.symm : ℍ → ℂ) = UpperHalfPlane.coe := rfl
@[simp] lemma chart_target : chart.target = univ := rfl
@[simp] lemma chart_source : chart.source = {z | 0 < z.im} := by
  rw [← chart.symm_target, ← chart.symm.image_source]
  rw [Patch.symm_source, chart_target, image_univ, coe_chart_symm, UpperHalfPlane.range_coe]

abbrev group := ↥(CongruenceSubgroup.Gamma 6)


instance : Countable group := by
  let : Countable SL(2,ℤ) := by
    unfold Matrix.SpecialLinearGroup Matrix
    infer_instance
  infer_instance

structure Law (a : Arena ℍ group) (frame : a.Cusp → SL(2, ℤ)) : Prop where
  bottom : a.bottom = 1
  width (i) : a.width i = 6
  tube (i) (z : ℍ) : a.tube i z = frame i • z
  delta (i) : (a.delta i : SL(2, ℤ)) = frame i * ModularGroup.T ^ 6 * (frame i)⁻¹

end Modular
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
