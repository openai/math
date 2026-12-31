module

public import OAI.NumberTheory.Langlands.LatticeModifications.SkySample.Sample
public import OAI.NumberTheory.Langlands.FormalSpecTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Wires
public import OAI.NumberTheory.Langlands.Low.Generic
public import OAI.NumberTheory.Langlands.WireSys.Over

import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.Low.LanternLabel
import OAI.NumberTheory.Langlands.ObsBasic

/-!
# Formal SkySample yields positive-window specialization

Including after pulling back along any wire embedding. Compare P5 Disk Portrait
for the special case requiring a *generic embedding* instead.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North

open CategoryTheory.Langlands
open ArithmeticIntersections Arith LatticeModifications Low Ranked
open scoped Ac

variable [GenericKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {R : Arith} [SlopeTensor R] [NeutralTensor R]
  {v : R.Place} [v.Central] [v.canSpec.Good]
  (s : SkySample v C)

def plate {X} (p : R.wires.pred X) : Sb (gen C (s.projection X)) :=
  v.canSpec.spGen s.h.toLocalExact (R.ofN X) p

variable [EvalRank]

private def skySpec : R.wires.Spec (genPort s.projection).sys where
  sp := plate s
  sp_bot := v.canSpec.spGen_bot ..
  sp_top := v.canSpec.spGen_top ..
  inc {X Y} f p q h :=
    Mor.sends_iff_push.mp
      (v.canSpec.spGen_sends s.h.toLocalExact (R.ofN X) p (R.ofN Y) (R.nObj.map f) q
        (Mor.sends_iff_push.mpr h))
  rk_sp {X} p := by
    change rk (plate s p) / 1 = _
    rw [div_one]
    exact v.canSpec.spGenRank_eval s.h.toLocalExact s.e s.k (R.ofN X) p
  sp_cyl Y {X} p := by
    have h := v.canSpec.spGen_tensor s.h (R.ofN X) (R.ofN Y) p ⊤
      (v.canSpec.spGenRank_eval s.h.toLocalExact s.e s.k)
    rw [v.canSpec.spGen_top] at h
    have ec : R.wires.ten.cyl Y p =
        Sb.tensor (X := (R.ofN X).gen) p (⊤ : (R.ofN Y).Cut) := by
      rw [R.wires_cyl, Sb.tensor_top]
    change _ = (genPort s.projection).cyl Y _
    rw [ec, genPort_cyl]
    symm
    refine Eq.trans ?_ h
    have ee : ((Specialization.genTarget s.h).mul (R.ofN X).inB (R.ofN Y).inB).hom =
        (gen C).map (s.projection.mul X Y).hom :=
      Mor.aid_seq ((gen C).map (s.projection.mul X Y).hom)
    rw [ee]
    rfl

theorem windowSpec {K : Ac.{0}} [Tensor K] {S : WireSys K}
    {F : TFun K R.N} (e : S.EmbOver F R.wires) {d} (hd : 0 < d) :
    ∃ g : S.Spec (port (F.seq s.projection) hd).sys,
      ∀ {X} (p : S.pred X), g.sp p = genRed d (plate s (e p)) := by
  let w := port s.projection hd
  let f : R.wires.Spec w.sys := (genSpec s.projection hd).comp (skySpec s)
  have h := port_seq F s.projection hd
  rw [h]
  let g : S.Spec (w.pull F).sys :=
    { sp := fun p => f.sp (e p)
      sp_bot := by intro; rw [e.app_bot, f.sp_bot]
      sp_top := by intro; rw [e.app_top, f.sp_top]
      inc := by
        intro X Y a p q h
        apply f.inc (F.map a)
        rw [← e.app_map]
        exact e.app_le_app.mpr h
      rk_sp := fun p => (f.rk_sp _).trans (e.rk_app p)
      sp_cyl := by
        intro Y X p
        rw [e.app_cyl, f.sp_map_iso, f.sp_cyl]
        rfl }
  exact ⟨g, fun _ => rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North
