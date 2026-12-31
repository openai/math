module

public import OAI.NumberTheory.Langlands.Port.PortPP
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenPP
public import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic
import OAI.NumberTheory.Langlands.Port.Laws
import OAI.NumberTheory.Langlands.PortLen

/-! # Arithmetic maps on array predicates -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Packet

variable {R S : Arith} {a : Mat}

namespace AddMap

variable (m : AddMap R S) (A : R.Bundle)

/-- Natural comparison from mapping an array to an array on the mapped bundle. -/
def arrayAI : AI (A.arrays.seq m.bundleAF) (m.bundle A).arrays :=
  Mat.liftAI _ _ (.refl _)

/-- Map on array predicates. -/
def arrayPP : A.arrayPP.Hom (m.bundle A).arrayPP :=
  (S.genTensor.arrayPort (A.arrays.seq m.bundleAF) (m.bundle A).arrays (.refl _)).comp
    (m.genPP.toHom.pull A.arrays)

theorem arrayPP_apply (x : A.arrayPP.pred a) :
    m.arrayPP A x = S.gen.pp.map ((m.arrayAI A).app a).hom (m.genPP x) := by
  change S.genTensor.port (Mat.liftPort _ _ (.ofIso _) _) _ = _
  erw [Mat.liftPort_ofIso, TensorPP.port_ofIso]
  rfl

theorem arrayPP_one (x : A.arrayPP.pred Mat.one) :
    m.arrayPP A x = m.genPP x := by
  change S.genTensor.port (Mat.liftPort (A.arrays.seq m.bundleAF) (m.bundle A).arrays
    (.refl _) Mat.one) (m.genPP x) = _
  erw [Mat.liftPort_one]
  exact S.genTensor.port_refl (X := m.bundleAF A.inB) _

end AddMap


namespace TMap

variable (m : TMap R S)

private theorem square (F G : AF Mat R.B) (H K : AF Mat S.B)
    (p : Port (F Mat.one) (G Mat.one))
    (q : Port (H Mat.one) (K Mat.one))
    (u : Port (m.bundleAF (F Mat.one)) (H Mat.one))
    (v : Port (m.bundleAF (G Mat.one)) (K Mat.one))
    (h : (p.map m.bundleT).trans v = u.trans q)
    (x : R.gen.pp.pred (F a)) :
    S.genTensor.port (Mat.liftPort (G.seq m.bundleT.toAF) K v a)
      (m.genPP (R.genTensor.port (Mat.liftPort F G p a) x)) =
    S.genTensor.port (Mat.liftPort H K q a)
      (S.genTensor.port (Mat.liftPort (F.seq m.bundleT.toAF) H u a) (m.genPP x)) := by
  rw [m.genPP_port, ← Mat.liftPort_map, ← TensorPP.port_trans, ← TensorPP.port_trans,
    ← Mat.liftPort_trans, ← Mat.liftPort_trans, h]

theorem arrayPP_port {A B : R.Bundle} (p : Port A.inB B.inB) (x : A.arrayPP.pred a) :
    m.arrayPP B (p.arrayPP x) = (p.map m.bundleT).arrayPP (m.arrayPP A x) :=
  square m A.arrays B.arrays (m.bundle A).arrays (m.bundle B).arrays p (p.map m.bundleT)
    (.refl _) (.refl _) ((Port.trans_refl _).trans (Port.refl_trans _).symm) x

end TMap

namespace Map

variable (m : Map R S) (A : R.Bundle)

theorem len_genPP {X : R.B} (x : R.gen.pp.pred X) :
    S.gen.rankPP.len (m.genPP x) = R.gen.rankPP.len x := by
  change Sb (R.gen X) at x
  change (len S.G).rk (m.g.map x.incl) = _
  rw [(len S.G).rk_monic (m.exactG.map_monic x.incl_monic)]
  exact m.rank_eq x.obj

theorem arrayRank_arrayPP (x : A.arrayPP.pred a) :
    (m.bundle A).arrayRank (m.arrayPP A x) = A.arrayRank x := by
  rw [AddMap.arrayPP_apply]
  exact (S.len_gen_iso ((m.arrayAI A).app a) _).trans (m.len_genPP (X := A.arrays a) x)

theorem arrayLen_arrayPP (x : A.arrayPP.pred a) :
    (m.bundle A).arrayLen (m.arrayPP A x) = A.arrayLen x :=
  congrArg₂ (· / ·) (m.arrayRank_arrayPP A x) (m.rank_eq A.gen)

end Map

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
