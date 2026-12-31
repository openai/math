module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
public import OAI.NumberTheory.Langlands.RawPP.Over
public import OAI.NumberTheory.Langlands.TensorPP.PortPP
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.AFBasic

/-! # Generic-cut PP homomorphism of an arithmetic map -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith}

theorem AddMap.gen_bundleAF_map (m : AddMap R S) {X Y : R.B} (f : Mor X Y) :
    S.gen.map (m.bundleAF.map f) = m.g.map (R.gen.map f) :=
  m.bundle_map X Y f

def AddMap.genPP (m : AddMap R S) : R.gen.pp.Over m.bundleAF S.gen.pp where
  app p := m.g.sub p
  app_top := m.g.sub_top
  app_bot := m.g.sub_bot
  app_sup := m.exactG.sub_sup
  app_inf := m.exactG.sub_inf
  app_map f p := by
    change _ = (S.gen.map (m.bundleAF.map f)).push _
    rw [gen_bundleAF_map]
    exact m.exactG.sub_push (R.gen.map f) p
  app_pre f q := by
    change _ = (S.gen.map (m.bundleAF.map f)).pull _
    rw [gen_bundleAF_map]
    exact m.exactG.sub_pull (R.gen.map f) q


namespace TMap

variable (m : TMap R S) {X Y : R.B}

theorem gen_bundleT_mul (X Y : R.B) :
    S.gen.map (m.bundleT.mul X Y).hom = (m.gT.mul (R.gen X) (R.gen Y)).hom :=
  m.mul_hom X Y

theorem genPP_cyl (Y : R.B) (x : R.gen.pp.pred X) :
    m.genPP (R.genTensor.cyl Y x) =
      S.gen.pp.map (m.bundleT.mul X Y).hom
        (S.genTensor.cyl (m.bundleAF Y) (m.genPP x)) := by
  rw [R.genTensor_cyl, S.genTensor_cyl]
  change _ = (S.gen.map (m.bundleT.mul X Y).hom).push _
  rw [gen_bundleT_mul]
  change Sb (R.gen X) at x
  change m.g.sub ((tRight (R.gen Y)).sub x) =
    Mor.push _ ((tRight (m.g (R.gen Y))).sub (m.g.sub x))
  have h := m.gT.sub_tensor m.exactG.rightExact x (⊤ : Sb (R.gen Y))
  rw [AF.sub_top, Sb.tensor_top, Sb.tensor_top] at h
  exact h

theorem genPP_port (p : Port X Y) (x : R.gen.pp.pred X) :
    m.genPP (R.genTensor.port p x) = S.genTensor.port (p.map m.bundleT) (m.genPP x) := by
  cases p
  rw [TensorPP.port_mk, RawPP.Over.app_map, genPP_cyl, ← PP.map_seq,
    Port.map_mk, TensorPP.port_mk]
  rfl

end TMap
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
